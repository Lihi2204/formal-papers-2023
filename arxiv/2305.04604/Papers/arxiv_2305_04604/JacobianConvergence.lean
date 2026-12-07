module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Computation of Rate-Distortion-Perception Function under f-Divergence Perception
   Constraints", arXiv:2305.04604 (v1), https://arxiv.org/abs/2305.04604. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2305_04604.JacobianMatrix
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Order.IsLUB

/-!
# Spectral Bounds and Local Exponential Convergence for the Alternating Minimization Jacobian

Section IV (Theorems 6–7) of Serra, Stavrou, and Kountouris, *"Computation of
Rate-Distortion-Perception Function under $f$-Divergence Perception Constraints"*
(`arXiv:2305.04604v1`), under standard Lean axioms, including Implicit Function Theorem construction
of the local fixed-point update map (`jacobian_local_exponential_convergence_ift`,
`jacobian_local_exponential_convergence_ift_pmf`) and continuous-family interval existence
(`exists_approx_exponential_interval_of_continuous`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04604

open Matrix BigOperators Filter
open scoped Topology

variable {X : Type*}

/-! ### Section 4: Theorem 6 — Spectral Bounds over $\mathbb{R}, \mathbb{C}$ & Fréchet
  Convergence -/

private theorem one_sub_symMatrixM_mulVec_eq_smul [Fintype X] [DecidableEq X]
    (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ)
    (hq : ∀ i, 0 < qStar i) {u v z w : X → ℝ} {θ : ℝ}
    (hz : ∀ i, Real.sqrt (qStar i) * z i = u i) (hw : ∀ i, Real.sqrt (qStar i) * w i = v i)
    (hM : (1 - matrixM p qStar d s₁ s₂ f df).mulVec u = θ • v) :
    (1 - symMatrixM p qStar d s₁ s₂ f df).mulVec z = θ • w := by
  ext i; apply mul_left_cancel₀ (Real.sqrt_pos.mpr (hq i)).ne'
  have hm : (1 - matrixM p qStar d s₁ s₂ f df).mulVec (fun j ↦ Real.sqrt (qStar j) * z j) i =
      Real.sqrt (qStar i) * (1 - symMatrixM p qStar d s₁ s₂ f df).mulVec z i := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply,
      matrixM_mulVec_scale p qStar d s₁ s₂ f df (fun k ↦ (hq k).le) z i]; ring
  rw [(funext hz : (fun j ↦ Real.sqrt (qStar j) * z j) = u), hM] at hm
  rw [← hm, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← hw i]; ring

private theorem spectral_bound_of_one_sub_symMatrixM [Fintype X] [DecidableEq X] [Nonempty X]
    (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ i, 0 < qStar i)
    (hD : ∀ u, (distMatrix d s₁).mulVec u = 0 → u = 0)
    (hc : ∀ i, cFactor p qStar qStar d s₁ s₂ f df i ≤ 1)
    {z w : X → ℝ} {θ : ℝ} (hw : w ≠ 0)
    (hBz : (1 - symMatrixM p qStar d s₁ s₂ f df).mulVec z = θ • w)
    (h_le : (0 ≤ dotProduct z w ∧ dotProduct z w ≤ dotProduct w w) ∨
      θ * dotProduct z w ≤ θ * dotProduct w w)
    (h_eq_one : θ = 1 → dotProduct z w = dotProduct w w → z = w) : 0 ≤ θ ∧ θ < 1 := by
  let S := symMatrixM p qStar d s₁ s₂ f df
  have hnorm_le := one_sub_symMatrixM_norm_sq_le_quadForm p qStar d s₁ s₂ f df
    (fun x ↦ (hp x).le) (fun i ↦ (hq i).le) (denomZ_pos p qStar qStar d s₁ s₂ f df hq) hc z
  have hBnorm : dotProduct ((1 - S).mulVec z) ((1 - S).mulVec z) = θ ^ 2 * dotProduct w w := by
    rw [hBz, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hzB : dotProduct z ((1 - S).mulVec z) = θ * dotProduct z w := by
    rw [hBz, dotProduct_smul, smul_eq_mul]
  have hww_pos : 0 < dotProduct w w := dotProduct_self_pos hw
  have hθ2_nn : 0 ≤ θ ^ 2 * dotProduct w w := mul_nonneg (sq_nonneg θ) hww_pos.le
  have hθ_prod_le : θ * dotProduct z w ≤ θ * dotProduct w w := by
    rcases h_le with ⟨hzw_nn, hzw_le⟩ | h_direct
    · have hθ_nn : 0 ≤ θ := by
        by_cases hzw0 : dotProduct z w = 0
        · rw [hzw0, mul_zero] at hzB
          have hθ0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
            (le_antisymm (by linarith) hθ2_nn)).resolve_right hww_pos.ne'); linarith
        · exact nonneg_of_mul_nonneg_left (by linarith) (lt_of_le_of_ne hzw_nn (Ne.symm hzw0))
      exact mul_le_mul_of_nonneg_left hzw_le hθ_nn
    · exact h_direct
  have hθ_nn : 0 ≤ θ := nonneg_of_mul_nonneg_left (by linarith) hww_pos
  have hθ_le : θ ≤ 1 := by
    have h1 : 0 ≤ θ * (1 - θ) := nonneg_of_mul_nonneg_left (by nlinarith) hww_pos
    by_contra hgt; push Not at hgt
    linarith [mul_neg_of_pos_of_neg (by linarith : 0 < θ) (by linarith : 1 - θ < 0)]
  refine ⟨hθ_nn, lt_of_le_of_ne hθ_le fun hθ1 ↦ ?_⟩
  have hzw_eq : dotProduct z w = dotProduct w w := by subst hθ1; linarith
  rw [h_eq_one hθ1 hzw_eq, hθ1, one_smul] at hBz
  have hSw : S.mulVec w = 0 := by
    ext i; have hi := congrFun hBz i; rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hi
    simp only [Pi.zero_apply]; linarith
  have hpos := symMatrixM_posDef p qStar d s₁ s₂ f df hp hq hD hw
  rw [hSw, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

/-- $I + (I - M(q^*)) \Gamma(q^*)$ has trivial kernel whenever $p \ge 0, q^* > 0, c \le 1,
s_2 \ge 0$, and $\mathrm{secDeriv} \ge 0$. -/
theorem jacobian_lhs_ker_trivial [Fintype X] [DecidableEq X] [Nonempty X] (p qStar : X → ℝ)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (secDeriv : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ i, 0 < qStar i)
    (hc : ∀ i, cFactor p qStar qStar d s₁ s₂ f df i ≤ 1)
    (hs₂ : 0 ≤ s₂) (hsec : ∀ i, 0 ≤ secDeriv i) {v : X → ℝ}
    (hv : (1 + (1 - matrixM p qStar d s₁ s₂ f df) * matrixGamma s₂ secDeriv qStar).mulVec v = 0) :
    v = 0 := by
  let S := symMatrixM p qStar d s₁ s₂ f df; let Γ := matrixGamma s₂ secDeriv qStar
  let w : X → ℝ := fun i ↦ v i / Real.sqrt (qStar i); let u := Γ.mulVec w
  have hscale_v : ∀ i, Real.sqrt (qStar i) * w i = v i :=
    fun i ↦ mul_div_cancel₀ (v i) (Real.sqrt_pos.mpr (hq i)).ne'
  have hscale_Γ : (fun i ↦ Real.sqrt (qStar i) * (Γ.mulVec w i)) = Γ.mulVec v := by
    ext i; rw [matrixGamma_mulVec, matrixGamma_mulVec]; dsimp [w]
    have hne := (Real.sqrt_pos.mpr (hq i)).ne'; field_simp [hne]
  have hw_eq : ∀ i, w i + (1 - S).mulVec u i = 0 := fun i ↦ by
    have hvi := congrFun hv i
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hscale_Γ, Pi.add_apply,
      Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      matrixM_mulVec_scale p qStar d s₁ s₂ f df (fun k ↦ (hq k).le) u i] at hvi
    apply mul_left_cancel₀ (Real.sqrt_pos.mpr (hq i)).ne'
    rw [mul_add, hscale_v i, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, mul_sub, mul_zero]
    exact hvi
  have hu_dot : dotProduct u w + dotProduct u ((1 - S).mulVec u) = 0 := by
    rw [← dotProduct_add, (funext hw_eq : w + (1 - S).mulVec u = 0), dotProduct_zero]
  have h1S_nn : 0 ≤ dotProduct u ((1 - S).mulVec u) :=
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _).trans
      (one_sub_symMatrixM_norm_sq_le_quadForm p qStar d s₁ s₂ f df hp (fun i ↦ (hq i).le)
        (denomZ_pos p qStar qStar d s₁ s₂ f df hq) hc u)
  have hterm : ∀ i ∈ (Finset.univ : Finset X), 0 ≤ u i * w i := fun i _ ↦ by
    dsimp [u]; rw [matrixGamma_mulVec, show s₂ * (qStar i * secDeriv i) * w i * w i =
      s₂ * (qStar i * secDeriv i) * (w i) ^ 2 by ring]
    exact mul_nonneg (mul_nonneg hs₂ (mul_nonneg (hq i).le (hsec i))) (sq_nonneg _)
  have huw_nn : 0 ≤ dotProduct u w := Finset.sum_nonneg hterm
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp (by linarith : dotProduct u w = 0)
  have hu_zero : u = 0 := by
    ext i; have hi := hall i (Finset.mem_univ i); dsimp [u] at hi ⊢; rw [matrixGamma_mulVec] at hi ⊢
    rcases mul_eq_zero.mp hi with h1 | hw0
    · exact h1
    · rw [hw0, mul_zero]
  ext i; have hwi := hw_eq i; rw [hu_zero, Matrix.mulVec_zero, Pi.zero_apply, add_zero] at hwi
  rw [← hscale_v i, hwi, mul_zero]; rfl

/-- Theorem 6 (real eigenvalues): every real eigenvalue $\theta$ of
$J(q^*) = (I - M(q^*))(I - \Gamma(q^*) J(q^*))$ satisfies $0 \le \theta < 1$. -/
theorem jacobian_eigenvalue_bounds [Fintype X] [DecidableEq X] [Nonempty X]
    (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (secDeriv : X → ℝ)
    (J : Matrix X X ℝ)
    (hJ : J = (1 - matrixM p qStar d s₁ s₂ f df) * (1 - matrixGamma s₂ secDeriv qStar * J))
    (hp : ∀ x, 0 < p x) (hq : ∀ i, 0 < qStar i) (hD : IsUnit (distMatrix d s₁).det)
    (hc : ∀ i, cFactor p qStar qStar d s₁ s₂ f df i ≤ 1)
    (hs₂ : 0 ≤ s₂) (hsec : ∀ i, 0 ≤ secDeriv i)
    {θ : ℝ} (hθ : ∃ v ≠ 0, J.mulVec v = θ • v) : 0 ≤ θ ∧ θ < 1 := by
  obtain ⟨v, hv_ne, hv_eq⟩ := hθ
  let Γ := matrixGamma s₂ secDeriv qStar; let w : X → ℝ := fun i ↦ v i / Real.sqrt (qStar i)
  have hw_ne : w ≠ 0 := fun hw ↦ hv_ne (funext fun i ↦
    (div_eq_zero_iff.mp (congrFun hw i)).resolve_right (Real.sqrt_pos.mpr (hq i)).ne')
  let z : X → ℝ := fun i ↦ w i - θ * (Γ.mulVec w i)
  have hscale_z : ∀ i, Real.sqrt (qStar i) * z i = (v - θ • (Γ.mulVec v)) i := fun i ↦ by
    dsimp [z, w]; rw [matrixGamma_mulVec, matrixGamma_mulVec]
    have hne := (Real.sqrt_pos.mpr (hq i)).ne'; field_simp [hne]
  have hBz := one_sub_symMatrixM_mulVec_eq_smul p qStar d s₁ s₂ f df hq hscale_z
    (fun i ↦ mul_div_cancel₀ (v i) (Real.sqrt_pos.mpr (hq i)).ne') (by
      have hsub : v - θ • (Γ.mulVec v) = (1 - Γ * J).mulVec v := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hv_eq, Matrix.mulVec_smul]
      rw [hsub, Matrix.mulVec_mulVec, ← hJ, hv_eq])
  have hterm : ∀ i ∈ (Finset.univ : Finset X), 0 ≤ (Γ.mulVec w i) * w i := fun i _ ↦ by
    rw [matrixGamma_mulVec, show s₂ * (qStar i * secDeriv i) * w i * w i =
      s₂ * (qStar i * secDeriv i) * (w i) ^ 2 by ring]
    exact mul_nonneg (mul_nonneg hs₂ (mul_nonneg (hq i).le (hsec i))) (sq_nonneg _)
  have hΓ_nn : 0 ≤ dotProduct (Γ.mulVec w) w := Finset.sum_nonneg hterm
  have hzw_id : dotProduct z w = dotProduct w w - θ * dotProduct (Γ.mulVec w) w := by
    change dotProduct (w - θ • (Γ.mulVec w)) w =
      _; rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  refine spectral_bound_of_one_sub_symMatrixM p qStar d s₁ s₂ f df hp hq
    (fun _ hu ↦ mulVec_eq_zero_of_isUnit_det hD hu) hc hw_ne hBz
    (Or.inr (by
      rw [hzw_id, mul_sub, ← mul_assoc, ← sq]
      linarith [mul_nonneg (sq_nonneg θ) hΓ_nn])) ?_
  intro hθ1 hzw_eq; subst hθ1
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp
    (by linarith [hzw_id, hzw_eq] : dotProduct (Γ.mulVec w) w = 0)
  ext i; dsimp [z]; have hi := hall i (Finset.mem_univ i); rw [matrixGamma_mulVec] at hi ⊢
  rcases mul_eq_zero.mp hi with h1 | hw0
  · rw [h1, mul_zero, sub_zero]
  · rw [hw0, mul_zero, mul_zero, sub_zero]

/-- The $q^*$-weighted Euclidean norm $\|v\|_{q^*} = \sqrt{\sum_i v_i^2 / q^*(i)}$. -/
def weightedNorm [Fintype X] (qStar v : X → ℝ) : ℝ := Real.sqrt (∑ i : X, (v i) ^ 2 / qStar i)

theorem weightedNorm_def [Fintype X] (qStar v : X → ℝ) :
    weightedNorm qStar v = Real.sqrt (∑ i : X, (v i) ^ 2 / qStar i) := by rfl

theorem weightedNorm_nonneg [Fintype X] (qStar v : X → ℝ) : 0 ≤ weightedNorm qStar v :=
  Real.sqrt_nonneg _

private theorem weightedNorm_eq_euclidean [Fintype X] (qStar : X → ℝ) (hq : ∀ i, 0 < qStar i)
    (v : X → ℝ) : weightedNorm qStar v =
      ‖(WithLp.toLp 2 (fun i ↦ v i / Real.sqrt (qStar i)) : EuclideanSpace ℝ X)‖ := by
  rw [weightedNorm_def, EuclideanSpace.norm_eq]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (hq i).le]

theorem weightedNorm_add_le [Fintype X] (qStar : X → ℝ) (hq : ∀ i, 0 < qStar i) (u v : X → ℝ) :
    weightedNorm qStar (u + v) ≤ weightedNorm qStar u + weightedNorm qStar v := by
  simp only [weightedNorm_eq_euclidean qStar hq]
  rw [show (WithLp.toLp 2 (fun i ↦ (u + v) i / Real.sqrt (qStar i)) : EuclideanSpace ℝ X) =
      WithLp.toLp 2 (fun i ↦ u i / Real.sqrt (qStar i)) +
      WithLp.toLp 2 (fun i ↦ v i / Real.sqrt (qStar i)) by ext i; simp [Pi.add_apply, add_div]]
  exact norm_add_le _ _

theorem weightedNorm_equiv_norm [Fintype X] [Nonempty X] (qStar : X → ℝ) (hq : ∀ i, 0 < qStar i) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ v : X → ℝ,
      c₁ * ‖v‖ ≤ weightedNorm qStar v ∧ weightedNorm qStar v ≤ c₂ * ‖v‖ := by
  let qMin := Finset.univ.inf' Finset.univ_nonempty qStar
  let qMax := Finset.univ.sup' Finset.univ_nonempty qStar
  have hqMin : 0 < qMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hq i
  have hqMax : 0 < qMax := lt_of_lt_of_le (hq (Classical.arbitrary X))
    (Finset.le_sup' qStar (Finset.mem_univ _))
  have hcard : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨1 / Real.sqrt qMax, div_pos zero_lt_one (Real.sqrt_pos.mpr hqMax),
    Real.sqrt ((Fintype.card X : ℝ) / qMin), Real.sqrt_pos.mpr (div_pos hcard hqMin), fun v ↦ ⟨?_,
      ?_⟩⟩
  · rw [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hqMax),
      pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (weightedNorm_nonneg qStar v))]
    intro i
    have hsq : (v i) ^ 2 ≤ qMax * (weightedNorm qStar v) ^ 2 := by
      rw [weightedNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦
        div_nonneg (sq_nonneg _) (hq j).le)]
      calc (v i) ^ 2 = qStar i * ((v i) ^ 2 / qStar i) := (mul_div_cancel₀ _ (hq i).ne').symm
        _ ≤ qMax * (∑ j : X, (v j) ^ 2 / qStar j) := mul_le_mul
            (Finset.le_sup' qStar (Finset.mem_univ i))
            (Finset.single_le_sum (fun j _ ↦ div_nonneg (sq_nonneg _) (hq j).le)
              (Finset.mem_univ i))
            (div_nonneg (sq_nonneg _) (hq i).le) hqMax.le
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, ← Real.norm_eq_abs, Real.sqrt_mul hqMax.le,
      Real.sqrt_sq (weightedNorm_nonneg qStar v)] at this
  · rw [weightedNorm_def, ← Real.sqrt_sq (norm_nonneg v),
      ← Real.sqrt_mul (div_nonneg hcard.le hqMin.le)]
    apply Real.sqrt_le_sqrt
    calc ∑ i : X, (v i) ^ 2 / qStar i
        ≤ ∑ _i : X, ‖v‖ ^ 2 / qMin := Finset.sum_le_sum fun i _ ↦ div_le_div₀ (sq_nonneg ‖v‖)
            (by simpa [Real.norm_eq_abs] using sq_le_sq.mpr (by simpa using norm_le_pi_norm v i))
            hqMin (Finset.inf'_le qStar (Finset.mem_univ i))
      _ = (Fintype.card X : ℝ) / qMin * ‖v‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Symmetrized Jacobian $S_J = D_q^{-1/2} J D_q^{1/2}$. -/
def symJacobian [Fintype X] [DecidableEq X] (qStar : X → ℝ) (J : Matrix X X ℝ) : Matrix X X ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (qStar i))⁻¹) * J *
    Matrix.diagonal (fun i ↦ Real.sqrt (qStar i))

theorem symJacobian_def [Fintype X] [DecidableEq X] (qStar : X → ℝ) (J : Matrix X X ℝ) :
    symJacobian qStar J = Matrix.diagonal (fun i ↦ (Real.sqrt (qStar i))⁻¹) * J *
      Matrix.diagonal (fun i ↦ Real.sqrt (qStar i)) := by rfl

/-- $S_J = D_q^{-1/2} J D_q^{1/2}$ is real symmetric (`IsHermitian`) whenever
$J = (I - M)(I - \Gamma J)$. -/
theorem symJacobian_isHermitian [Fintype X] [DecidableEq X] [Nonempty X]
    (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (secDeriv : X → ℝ)
    (J : Matrix X X ℝ)
    (hJ : J = (1 - matrixM p qStar d s₁ s₂ f df) * (1 - matrixGamma s₂ secDeriv qStar * J))
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ i, 0 < qStar i)
    (hc : ∀ i, cFactor p qStar qStar d s₁ s₂ f df i ≤ 1)
    (hs₂ : 0 ≤ s₂) (hsec : ∀ i, 0 ≤ secDeriv i) : (symJacobian qStar J).IsHermitian := by
  let D := Matrix.diagonal (fun i ↦ Real.sqrt (qStar i))
  let Dinv := Matrix.diagonal (fun i ↦ (Real.sqrt (qStar i))⁻¹)
  let M := matrixM p qStar d s₁ s₂ f df; let S := symMatrixM p qStar d s₁ s₂ f df
  let B := 1 - S; let Γ := matrixGamma s₂ secDeriv qStar
  have hDDinv : D * Dinv = 1 := by
    ext i j; simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs <;> simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hq i)).ne']
  have hDinvD : Dinv * D = 1 := by
    ext i j; simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs <;> simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hq i)).ne']
  have hDcancel : ∀ K : Matrix X X ℝ, D * (Dinv * K) = K :=
    fun K ↦ by rw [← Matrix.mul_assoc, hDDinv, one_mul]
  have hDinvBD : Dinv * (1 - M) * D = B := by
    have hDinvMD : Dinv * M * D = S := by
      ext i j; simp only [Dinv, D, Matrix.diagonal_mul, Matrix.mul_diagonal, M, S,
        matrixM_apply, symMatrixM_apply]
      have hmul : (Real.sqrt (qStar i))⁻¹ * qStar i = Real.sqrt (qStar i) :=
        calc (Real.sqrt (qStar i))⁻¹ * qStar i
            = (Real.sqrt (qStar i))⁻¹ * (Real.sqrt (qStar i) * Real.sqrt (qStar i)) := by
              rw [Real.mul_self_sqrt (hq i).le]
          _ = Real.sqrt (qStar i) := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hq i)).ne' _
      calc (Real.sqrt (qStar i))⁻¹ * (qStar i * ∑ x, _) * Real.sqrt (qStar j)
          = ((Real.sqrt (qStar i))⁻¹ * qStar i) * (∑ x, _) * Real.sqrt (qStar j) := by ring
        _ = Real.sqrt (qStar i) * Real.sqrt (qStar j) * ∑ x, _ := by rw [hmul]; ring
    rw [mul_sub, mul_one, sub_mul, hDinvD, hDinvMD]
  have hDinvΓD : Dinv * Γ * D = Γ := by
    ext i j; simp only [Dinv, D, Γ, matrixGamma_def, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    split_ifs with h
    · have hne := (Real.sqrt_pos.mpr (hq i)).ne'; field_simp [hne]
    · rfl
  let A : Matrix X X ℝ := 1 + B * Γ
  have hAeq : A = Dinv * (1 + (1 - M) * Γ) * D := by
    calc A = Dinv * D + (Dinv * (1 - M) * D) * (Dinv * Γ * D) := by rw [hDinvD, hDinvBD, hDinvΓD]
      _ = Dinv * (1 + (1 - M) * Γ) * D := by
          simp only [add_mul, mul_add, Matrix.mul_assoc, hDcancel, mul_one]
  have hAsymJ : A * symJacobian qStar J = B := calc
    A * symJacobian qStar J = (Dinv * (1 + (1 - M) * Γ) * D) * (Dinv * J * D) := by rw [hAeq]; rfl
    _ = Dinv * ((1 + (1 - M) * Γ) * J) * D := by simp only [Matrix.mul_assoc, hDcancel]
    _ = B := by rw [(jacobian_fixedPoint_linear_eq M Γ J).mp hJ, hDinvBD]
  have hA_unit : IsUnit A := by
    rw [← Matrix.mulVec_injective_iff_isUnit]; intro u₁ u₂ hu
    have hDker : (1 + (1 - M) * Γ).mulVec (D.mulVec (u₁ - u₂)) = 0 := by
      have h1 : D.mulVec (A.mulVec (u₁ - u₂)) = 0 := by
        rw [Matrix.mulVec_sub, hu, sub_self, Matrix.mulVec_zero]
      rwa [hAeq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDDinv, one_mul,
        ← Matrix.mulVec_mulVec] at h1
    have hDu0 := jacobian_lhs_ker_trivial p qStar d s₁ s₂ f df secDeriv hp hq hc hs₂ hsec hDker
    exact sub_eq_zero.mp (by
      have := congrArg Dinv.mulVec hDu0
      rwa [Matrix.mulVec_mulVec, hDinvD, Matrix.one_mulVec, Matrix.mulVec_zero] at this)
  have hAt_unit : IsUnit Aᵀ := by
    obtain ⟨U, hU⟩ := hA_unit
    exact ⟨⟨U.1ᵀ, U.2ᵀ, by rw [← Matrix.transpose_mul, U.4, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, U.3, Matrix.transpose_one]⟩, by simp [hU]⟩
  have hB_symm : Bᵀ = B := by rw [Matrix.transpose_sub, Matrix.transpose_one, symMatrixM_transpose]
  have hΓ_symm : Γᵀ = Γ := by dsimp [Γ]; rw [matrixGamma_def]; exact Matrix.diagonal_transpose _
  have hsymJ_T : (symJacobian qStar J)ᵀ * Aᵀ = B := by
    have := congrArg Matrix.transpose hAsymJ; rwa [Matrix.transpose_mul, hB_symm] at this
  have hA_eq : A * symJacobian qStar J * Aᵀ = A * (symJacobian qStar J)ᵀ * Aᵀ := calc
    A * symJacobian qStar J * Aᵀ = B * Aᵀ := by rw [hAsymJ]
    _ = B * (1 + Γ * B) := by
        rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, hΓ_symm, hB_symm]
    _ = A * B := by rw [mul_add, mul_one, add_mul, one_mul, Matrix.mul_assoc]
    _ = A * ((symJacobian qStar J)ᵀ * Aᵀ) := by rw [hsymJ_T]
    _ = A * (symJacobian qStar J)ᵀ * Aᵀ := (Matrix.mul_assoc _ _ _).symm
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (hA_unit.mul_left_cancel (hAt_unit.mul_right_cancel hA_eq)).symm

/-- Theorem 6 (complex eigenvalues): every complex eigenvalue $\theta \in \mathbb{C}$ of
$J(q^*) = (I - M(q^*))(I - \Gamma(q^*) J(q^*))$ is real and satisfies $0 \le \theta < 1$. -/
theorem jacobian_complex_eigenvalue_bounds [Fintype X] [DecidableEq X] [Nonempty X]
    (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (secDeriv : X → ℝ)
    (J : Matrix X X ℝ)
    (hJ : J = (1 - matrixM p qStar d s₁ s₂ f df) * (1 - matrixGamma s₂ secDeriv qStar * J))
    (hp : ∀ x, 0 < p x) (hq : ∀ i, 0 < qStar i) (hD : IsUnit (distMatrix d s₁).det)
    (hc : ∀ i, cFactor p qStar qStar d s₁ s₂ f df i ≤ 1)
    (hs₂ : 0 ≤ s₂) (hsec : ∀ i, 0 ≤ secDeriv i)
    {θ : ℂ} (hθ : ∃ v ≠ 0, (J.map Complex.ofReal).mulVec v = θ • v) :
    θ.im = 0 ∧ 0 ≤ θ.re ∧ θ.re < 1 := by
  have hsym : (symJacobian qStar J)ᵀ = symJacobian qStar J := by
    have h := symJacobian_isHermitian p qStar d s₁ s₂ f df secDeriv J hJ (fun x ↦ (hp x).le) hq hc
      hs₂ hsec
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hθ_im := realSymm_similar_complex_im_zero qStar hq hsym (fun w i ↦ by
    simp only [symJacobian, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : (Real.sqrt (qStar i) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hq i)).ne'
    push_cast; field_simp [hne]) hθ
  exact ⟨hθ_im, jacobian_eigenvalue_bounds p qStar d s₁ s₂ f df secDeriv J hJ hp hq hD hc hs₂ hsec
    (exists_real_eigenvector_of_complex hθ_im hθ)⟩

/-- Spectral contraction bound in the $q^*$-weighted norm: $J$ has a largest eigenvalue
$\theta_{\max} \in [0, 1)$ with $\|J v\|_{q^*} \le \theta_{\max} \|v\|_{q^*}$. -/
theorem jacobian_exists_maxEigenvalue_contraction [Fintype X] [DecidableEq X] [Nonempty X]
    (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (secDeriv : X → ℝ)
    (J : Matrix X X ℝ)
    (hJ : J = (1 - matrixM p qStar d s₁ s₂ f df) * (1 - matrixGamma s₂ secDeriv qStar * J))
    (hp : ∀ x, 0 < p x) (hq : ∀ i, 0 < qStar i) (hD : IsUnit (distMatrix d s₁).det)
    (hc : ∀ i, cFactor p qStar qStar d s₁ s₂ f df i ≤ 1)
    (hs₂ : 0 ≤ s₂) (hsec : ∀ i, 0 ≤ secDeriv i) :
    ∃ θMax : ℝ, 0 ≤ θMax ∧ θMax < 1 ∧ (∃ v ≠ 0, J.mulVec v = θMax • v) ∧
      (∀ θ : ℝ, (∃ v ≠ 0, J.mulVec v = θ • v) → θ ≤ θMax) ∧
      (∀ v : X → ℝ, weightedNorm qStar (J.mulVec v) ≤ θMax * weightedNorm qStar v) := by
  have hHerm := symJacobian_isHermitian p qStar d s₁ s₂ f df secDeriv J hJ
    (fun x ↦ (hp x).le) hq hc hs₂ hsec
  let b := hHerm.eigenvectorBasis; let ev := hHerm.eigenvalues
  let θMax := Finset.univ.sup' Finset.univ_nonempty ev
  have hscale_J : ∀ w : X → ℝ, J.mulVec (fun j ↦ Real.sqrt (qStar j) * w j) =
      fun i ↦ Real.sqrt (qStar i) * (symJacobian qStar J).mulVec w i := fun w ↦ by
    ext i; simp only [symJacobian, Matrix.mulVec, dotProduct, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; have hne :=
      (Real.sqrt_pos.mpr (hq i)).ne'; field_simp [hne]
  have hev_eig : ∀ k : X, ∃ v ≠ 0, J.mulVec v = ev k • v := fun k ↦ by
    have hw_ne : (⇑(b k) : X → ℝ) ≠ 0 := fun hw ↦ by
      have h1 : ‖b k‖ = 1 := b.orthonormal.1 k
      rw [show b k = 0 from by ext i; exact congrFun hw i, norm_zero] at h1; exact zero_ne_one h1
    refine ⟨fun i ↦ Real.sqrt (qStar i) * b k i, fun hv ↦ hw_ne (funext fun i ↦
      (mul_eq_zero.mp (congrFun hv i)).resolve_left (Real.sqrt_pos.mpr (hq i)).ne'), ?_⟩
    rw [hscale_J]; ext i; have hi := congrFun (hHerm.mulVec_eigenvectorBasis k) i
    change Real.sqrt (qStar i) * ((symJacobian qStar J).mulVec (⇑(b k)) i) = _
    rw [hi, Pi.smul_apply, smul_eq_mul]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hev_bounds : ∀ k : X, 0 ≤ ev k ∧ ev k < 1 := fun k ↦
    jacobian_eigenvalue_bounds p qStar d s₁ s₂ f df secDeriv J hJ hp hq hD hc hs₂ hsec (hev_eig k)
  obtain ⟨kMax, _, hkMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ev
  have hθMax_eq : θMax = ev kMax := hkMax
  have hθMax_bounds : 0 ≤ θMax ∧ θMax < 1 := hθMax_eq ▸ hev_bounds kMax
  have hcontr : ∀ v : X → ℝ, weightedNorm qStar (J.mulVec v) ≤ θMax * weightedNorm qStar v := by
    intro v; let w : X → ℝ := fun i ↦ v i / Real.sqrt (qStar i)
    have hJv_scaled : (fun i ↦ J.mulVec v i / Real.sqrt (qStar i)) =
      (symJacobian qStar J).mulVec w := by
      ext i; rw [← show (fun j ↦ Real.sqrt (qStar j) * w j) = v from
        funext fun j ↦ mul_div_cancel₀ (v j) (Real.sqrt_pos.mpr (hq j)).ne', hscale_J w]
      exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hq i)).ne'
    let x : EuclideanSpace ℝ X := WithLp.toLp 2 w
    let y : EuclideanSpace ℝ X := ∑ k : X, (ev k * b.repr x k) • b k
    have hSw_eq : (symJacobian qStar J).mulVec w = y.ofLp := by
      rw [show w = ∑ k : X, (b.repr x k) • (⇑(b k) : X → ℝ) by
        ext i; simpa [x] using congrFun (congrArg WithLp.ofLp (b.sum_repr x).symm) i,
          Matrix.mulVec_sum]
      ext i; simp only [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y,
        WithLp.ofLp_sum, WithLp.ofLp_smul]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [congrFun (hHerm.mulVec_eigenvectorBasis k) i]; simp [ev]; ring
    have hrepr_y : ∀ k, b.repr y k = ev k * b.repr x k := fun k ↦ by
      simp [y, map_sum, map_smul, b.repr_self, Pi.single_apply]
    have hsq_le : ‖y‖ ^ 2 ≤ (θMax * ‖x‖) ^ 2 := by
      have hy_sq : ‖y‖ ^ 2 = ∑ k : X, (ev k * b.repr x k) ^ 2 := by
        have h := EuclideanSpace.norm_sq_eq (b.repr y); rw [b.repr.norm_map] at h
        simpa only [Real.norm_eq_abs, sq_abs, hrepr_y] using h
      have hx_sq : ‖x‖ ^ 2 = ∑ k : X, (b.repr x k) ^ 2 := by
        have h := EuclideanSpace.norm_sq_eq (b.repr x); rw [b.repr.norm_map] at h
        simpa only [Real.norm_eq_abs, sq_abs] using h
      rw [hy_sq, mul_pow, hx_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_; rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
        rw [abs_of_nonneg (hev_bounds k).1, abs_of_nonneg hθMax_bounds.1]
        exact Finset.le_sup' ev (Finset.mem_univ k))) (sq_nonneg _)
    have hnorm_le : ‖y‖ ≤ θMax * ‖x‖ := by
      have := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (norm_nonneg y),
        Real.sqrt_sq (mul_nonneg hθMax_bounds.1 (norm_nonneg x))] at this
    rw [weightedNorm_eq_euclidean qStar hq, weightedNorm_eq_euclidean qStar hq, hJv_scaled, hSw_eq]
    exact hnorm_le
  refine ⟨θMax, hθMax_bounds.1, hθMax_bounds.2, hθMax_eq ▸ hev_eig kMax, ?_, hcontr⟩
  rintro θ ⟨v, hv_ne, hv_eq⟩
  have hwn_pos : 0 < weightedNorm qStar v := by
    rw [weightedNorm_eq_euclidean qStar hq, norm_pos_iff]; intro h0; apply hv_ne; ext i
    exact (div_eq_zero_iff.mp (congrFun (congrArg WithLp.ofLp h0) i)).resolve_right
      (Real.sqrt_pos.mpr (hq i)).ne'
  have h1 := hcontr v; rw [hv_eq] at h1
  have hsmul : weightedNorm qStar (θ • v) = |θ| * weightedNorm qStar v := by
    rw [weightedNorm_eq_euclidean qStar hq, weightedNorm_eq_euclidean qStar hq, ← Real.norm_eq_abs,
      ← norm_smul]; congr 1; ext i; simp [mul_div_assoc]
  rw [hsmul] at h1; exact (le_abs_self θ).trans (le_of_mul_le_mul_right h1 hwn_pos)

private theorem norm_exp_bound_of_weighted [Fintype X] {qStar q₀ : X → ℝ} {S : (X → ℝ) → (X → ℝ)}
    {c₁ c₂ M γ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hM : 0 < M) (hγ : 0 < γ)
    (hequiv : ∀ v : X → ℝ, c₁ * ‖v‖ ≤ weightedNorm qStar v ∧ weightedNorm qStar v ≤ c₂ * ‖v‖)
    {n : ℕ} (hwn : weightedNorm qStar (S^[n] q₀ - qStar) ≤
      M * weightedNorm qStar (q₀ - qStar) * γ ^ n) :
    ‖S^[n] q₀ - qStar‖ ≤ (2 * M * (c₂ / c₁)) * ‖q₀ - qStar‖ * γ ^ n ∧
    (q₀ ≠ qStar → ‖S^[n] q₀ - qStar‖ < (2 * M * (c₂ / c₁)) * ‖q₀ - qStar‖ * γ ^ n) := by
  have hmain : ‖S^[n] q₀ - qStar‖ ≤ M * (c₂ / c₁) * ‖q₀ - qStar‖ * γ ^ n :=
    le_of_mul_le_mul_left (((hequiv _).1.trans (hwn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hequiv _).2 hM.le) (pow_nonneg hγ.le n)))).trans_eq
      (by field_simp [hc₁.ne'])) hc₁
  have hnn : 0 ≤ M * (c₂ / c₁) * ‖q₀ - qStar‖ * γ ^ n :=
    mul_nonneg (mul_nonneg (mul_nonneg hM.le (div_pos hc₂ hc₁).le) (norm_nonneg _))
      (pow_nonneg hγ.le n)
  have htwo : (2 * M * (c₂ / c₁)) * ‖q₀ - qStar‖ * γ ^ n =
      2 * (M * (c₂ / c₁) * ‖q₀ - qStar‖ * γ ^ n) := by ring
  exact ⟨by linarith, fun hne ↦ by
    have hpos : 0 < M * (c₂ / c₁) * ‖q₀ - qStar‖ * γ ^ n :=
      mul_pos (mul_pos (mul_pos hM (div_pos hc₂ hc₁)) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
        (pow_pos hγ n)
    linarith⟩

/-- Theorem 6 (local exponential convergence via Fréchet derivative): for every
$\gamma \in (\theta_{\max}, 1)$, there exist $\delta, K > 0$ such that
$\|S^{[n]}(q_0) - q^*\| \le K \|q_0 - q^*\| \gamma^n$ (strict when $q_0 \ne q^*$). -/
theorem jacobian_local_exponential_convergence [Fintype X] [DecidableEq X] [Nonempty X]
    (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (secDeriv : X → ℝ)
    (S : (X → ℝ) → (X → ℝ)) (L : (X → ℝ) →L[ℝ] (X → ℝ)) (J : Matrix X X ℝ)
    (hS_fix : S qStar = qStar) (hS_fderiv : HasFDerivAt S L qStar) (hL : ∀ v, L v = J.mulVec v)
    (hJ : J = (1 - matrixM p qStar d s₁ s₂ f df) * (1 - matrixGamma s₂ secDeriv qStar * J))
    (hp : ∀ x, 0 < p x) (hq : ∀ i, 0 < qStar i) (hD : IsUnit (distMatrix d s₁).det)
    (hc : ∀ i, cFactor p qStar qStar d s₁ s₂ f df i ≤ 1)
    (hs₂ : 0 ≤ s₂) (hsec : ∀ i, 0 ≤ secDeriv i) :
    ∃ θMax : ℝ, 0 ≤ θMax ∧ θMax < 1 ∧ (∃ v ≠ 0, J.mulVec v = θMax • v) ∧
      (∀ θ : ℝ, (∃ v ≠ 0, J.mulVec v = θ • v) → θ ≤ θMax) ∧
      (∀ γ ∈ Set.Ioo θMax 1,
        ∃ δ > 0, ∃ K > 0, ∀ q₀ : X → ℝ, ‖q₀ - qStar‖ ≤ δ → ∀ n : ℕ,
          ‖S^[n] q₀ - qStar‖ ≤ K * ‖q₀ - qStar‖ * γ ^ n ∧
          (q₀ ≠ qStar → ‖S^[n] q₀ - qStar‖ < K * ‖q₀ - qStar‖ * γ ^ n)) := by
  obtain ⟨θMax, hθ0, hθ1, heig, hmax, hcontr⟩ :=
    jacobian_exists_maxEigenvalue_contraction p qStar d s₁ s₂ f df secDeriv J hJ
      hp hq hD hc hs₂ hsec
  refine ⟨θMax, hθ0, hθ1, heig, hmax, fun γ hγ ↦ ?_⟩
  obtain ⟨c₁, hc₁, c₂, hc₂, hequiv⟩ := weightedNorm_equiv_norm qStar hq
  have hγ_pos : 0 < γ := lt_of_le_of_lt hθ0 hγ.1
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hS_fderiv))
      (div_pos (mul_pos (sub_pos.mpr hγ.1) hc₁) hc₂))
  let r : ℝ := r₀ / 2
  have hstep : ∀ q : X → ℝ, ‖q - qStar‖ ≤ r →
      weightedNorm qStar (S q - qStar) ≤ γ * weightedNorm qStar (q - qStar) := fun q hq_le ↦ by
    have hrem : ‖S q - qStar - J.mulVec (q - qStar)‖ ≤ ((γ - θMax) * c₁ / c₂) * ‖q - qStar‖ := by
      simpa [hS_fix,
        hL] using hr₀ (show dist q qStar < r₀ by rw [dist_eq_norm]; dsimp [r] at hq_le; linarith)
    have hsplit : S q - qStar = J.mulVec (q - qStar) + (S q - qStar - J.mulVec (q - qStar)) := by
      abel
    calc weightedNorm qStar (S q - qStar)
        ≤ weightedNorm qStar (J.mulVec (q - qStar)) +
            weightedNorm qStar (S q - qStar - J.mulVec (q - qStar)) := by
          nth_rw 1 [hsplit]; exact weightedNorm_add_le qStar hq _ _
      _ ≤ θMax * weightedNorm qStar (q - qStar) + c₂ * (((γ - θMax) * c₁ / c₂) * ‖q - qStar‖) :=
          add_le_add (hcontr _) ((hequiv _).2.trans (mul_le_mul_of_nonneg_left hrem hc₂.le))
      _ = θMax * weightedNorm qStar (q - qStar) + (γ - θMax) * (c₁ * ‖q - qStar‖) := by
          field_simp [hc₂.ne']
      _ ≤ θMax * weightedNorm qStar (q - qStar) + (γ - θMax) * weightedNorm qStar (q - qStar) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hequiv _).1 (sub_nonneg.mpr hγ.1.le))
      _ = γ * weightedNorm qStar (q - qStar) := by ring
  let δ : ℝ := (c₁ / c₂) * r
  have hδ_pos : 0 < δ := mul_pos (div_pos hc₁ hc₂) (half_pos hr₀_pos)
  refine ⟨δ, hδ_pos, 2 * 1 * (c₂ / c₁), by positivity, fun q₀ hq₀ ↦ ?_⟩
  have hind : ∀ n : ℕ, weightedNorm qStar (S^[n] q₀ - qStar) ≤
      weightedNorm qStar (q₀ - qStar) * γ ^ n ∧ ‖S^[n] q₀ - qStar‖ ≤ r := fun n ↦ by
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
      refine ⟨le_rfl, le_of_mul_le_mul_left ((hequiv _).1.trans ((hequiv _).2.trans ?_)) hc₁⟩
      have := mul_le_mul_of_nonneg_left hq₀ hc₂.le; dsimp [δ] at this
      field_simp [hc₂.ne'] at this; linarith
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hwn : weightedNorm qStar (S (S^[n] q₀) - qStar) ≤
          weightedNorm qStar (q₀ - qStar) * γ ^ (n + 1) :=
        (hstep _ ih.2).trans ((mul_le_mul_of_nonneg_left ih.1 hγ_pos.le).trans_eq
          (by rw [pow_succ]; ring))
      exact ⟨hwn, le_of_mul_le_mul_left ((hequiv _).1.trans (hwn.trans (calc
        weightedNorm qStar (q₀ - qStar) * γ ^ (n + 1) ≤ (c₂ * δ) * 1 :=
          mul_le_mul ((hequiv _).2.trans (mul_le_mul_of_nonneg_left hq₀ hc₂.le))
            (pow_le_one₀ hγ_pos.le hγ.2.le) (pow_nonneg hγ_pos.le _) (mul_nonneg hc₂.le hδ_pos.le)
        _ = c₁ * r := by dsimp [δ]; field_simp [hc₂.ne']))) hc₁⟩
  exact fun n ↦ norm_exp_bound_of_weighted hc₁ hc₂ zero_lt_one hγ_pos hequiv
    (by simpa [one_mul] using (hind n).1)

/-- Theorem 6 boundary refinement ($\gamma \in [\theta_{\max}, 1)$ when $\theta_{\max} > 0$):
under a local quadratic remainder bound, exponential convergence holds at $\gamma = \theta_{\max}$.
-/
theorem jacobian_local_exponential_convergence_boundary [Fintype X] [Nonempty X]
    (qStar : X → ℝ) (S : (X → ℝ) → (X → ℝ)) (J : Matrix X X ℝ) {θMax : ℝ}
    (hq : ∀ i, 0 < qStar i) (hθ_pos : 0 < θMax) (hθ_lt : θMax < 1)
    (hcontr : ∀ v : X → ℝ, weightedNorm qStar (J.mulVec v) ≤ θMax * weightedNorm qStar v)
    (hquad : ∃ C > 0, ∃ r > 0, ∀ q : X → ℝ, ‖q - qStar‖ ≤ r →
      ‖S q - qStar - J.mulVec (q - qStar)‖ ≤ C * ‖q - qStar‖ ^ 2)
    {γ : ℝ} (hγ : γ ∈ Set.Ico θMax 1) :
    ∃ δ > 0, ∃ K > 0, ∀ q₀ : X → ℝ, ‖q₀ - qStar‖ ≤ δ → ∀ n : ℕ,
      ‖S^[n] q₀ - qStar‖ ≤ K * ‖q₀ - qStar‖ * γ ^ n ∧
      (q₀ ≠ qStar → ‖S^[n] q₀ - qStar‖ < K * ‖q₀ - qStar‖ * γ ^ n) := by
  obtain ⟨C, hC, r, hr, hqbound⟩ := hquad
  obtain ⟨c₁, hc₁, c₂, hc₂, hequiv⟩ := weightedNorm_equiv_norm qStar hq
  let C' : ℝ := c₂ * C / c₁ ^ 2; have hC' : 0 < C' := div_pos (mul_pos hc₂ hC) (sq_pos_of_pos hc₁)
  have hstep : ∀ q : X → ℝ, ‖q - qStar‖ ≤ r → weightedNorm qStar (S q - qStar) ≤
      θMax * weightedNorm qStar (q - qStar) + C' * (weightedNorm qStar (q - qStar)) ^ 2 :=
        fun q hqr ↦ by
    have hsplit : S q - qStar = J.mulVec (q - qStar) + (S q - qStar - J.mulVec (q - qStar)) := by
      abel
    have hsq : ‖q - qStar‖ ^ 2 ≤ (weightedNorm qStar (q - qStar)) ^ 2 / c₁ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hc₁), ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hc₁.le)
        (by rw [mul_comm]; exact (hequiv _).1) 2
    calc weightedNorm qStar (S q - qStar)
        ≤ weightedNorm qStar (J.mulVec (q - qStar)) +
            weightedNorm qStar (S q - qStar - J.mulVec (q - qStar)) := by
          nth_rw 1 [hsplit]; exact weightedNorm_add_le qStar hq _ _
      _ ≤ θMax * weightedNorm qStar (q - qStar) + c₂ * (C * ‖q - qStar‖ ^ 2) :=
          add_le_add (hcontr _)
            ((hequiv _).2.trans (mul_le_mul_of_nonneg_left (hqbound q hqr) hc₂.le))
      _ ≤ θMax * weightedNorm qStar (q - qStar) +
            c₂ * (C * ((weightedNorm qStar (q - qStar)) ^ 2 / c₁ ^ 2)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hC.le) hc₂.le)
      _ = θMax * weightedNorm qStar (q - qStar) + C' * (weightedNorm qStar (q - qStar)) ^ 2 := by
          dsimp [C']; ring
  let γ₀ : ℝ := (θMax + 1) / 2
  have hγ₀_gt : θMax < γ₀ := by dsimp [γ₀]; linarith
  have hγ₀_lt : γ₀ < 1 := by dsimp [γ₀]; linarith
  have hγ₀_pos : 0 < γ₀ := hθ_pos.trans hγ₀_gt
  let δw : ℝ := min (c₁ * r) (min ((γ₀ - θMax) / C') ((1 - γ₀) * θMax / C'))
  have hδw_pos : 0 < δw := lt_min (mul_pos hc₁ hr)
    (lt_min (div_pos (sub_pos.mpr hγ₀_gt) hC') (div_pos (mul_pos (sub_pos.mpr hγ₀_lt) hθ_pos) hC'))
  let δ : ℝ := δw / c₂
  refine ⟨δ, div_pos hδw_pos hc₂, 2 * Real.exp 1 * (c₂ / c₁), by positivity, fun q₀ hq₀ ↦ ?_⟩
  let e : ℕ → ℝ := fun n ↦ weightedNorm qStar (S^[n] q₀ - qStar)
  have he0_le : e 0 ≤ δw := (hequiv _).2.trans (by
    have := mul_le_mul_of_nonneg_left hq₀ hc₂.le; dsimp [δ] at this
    rwa [mul_div_cancel₀ _ hc₂.ne'] at this)
  have hgeom : ∀ n : ℕ, e n ≤ e 0 * γ₀ ^ n ∧ e n ≤ δw ∧ ‖S^[n] q₀ - qStar‖ ≤ r := fun n ↦ by
    induction n with
    | zero => exact ⟨by simp [e], he0_le,
        le_of_mul_le_mul_left ((hequiv _).1.trans (he0_le.trans (min_le_left _ _))) hc₁⟩
    | succ n ih =>
      have hCδ : C' * e n ≤ γ₀ - θMax :=
        (mul_le_mul_of_nonneg_left (ih.2.1.trans ((min_le_right _ _).trans (min_le_left _ _)))
          hC'.le).trans_eq (mul_div_cancel₀ _ hC'.ne')
      have he_next : e (n + 1) ≤ e 0 * γ₀ ^ (n + 1) := by
        change weightedNorm qStar (S^[n + 1] q₀ - qStar) ≤ _; rw [Function.iterate_succ_apply']
        calc weightedNorm qStar (S (S^[n] q₀) - qStar)
            ≤ (θMax + C' * e n) * e n := by have := hstep (S^[n] q₀) ih.2.2; dsimp [e]; linarith
          _ ≤ γ₀ * e n := mul_le_mul_of_nonneg_right (by linarith) (weightedNorm_nonneg _ _)
          _ ≤ γ₀ * (e 0 * γ₀ ^ n) := mul_le_mul_of_nonneg_left ih.1 hγ₀_pos.le
          _ = e 0 * γ₀ ^ (n + 1) := by rw [pow_succ]; ring
      have he_δw : e (n + 1) ≤ δw := he_next.trans ((mul_le_mul he0_le
        (pow_le_one₀ hγ₀_pos.le hγ₀_lt.le)
          (pow_nonneg hγ₀_pos.le _) hδw_pos.le).trans_eq (mul_one _))
      exact ⟨he_next, he_δw,
        le_of_mul_le_mul_left ((hequiv _).1.trans (he_δw.trans (min_le_left _ _))) hc₁⟩
  have hprod : ∀ n : ℕ,
      e n ≤ Real.exp ((C' / θMax) * δw * ∑ k ∈ Finset.range n, γ₀ ^ k) * e 0 * θMax ^ n :=
        fun n ↦ by
    induction n with
    | zero => simp [e]
    | succ n ih =>
      have h1 : e (n + 1) ≤ θMax * (1 + (C' / θMax) * e n) * e n := by
        rw [show θMax * (1 + C' / θMax * e n) * e n = θMax * e n + C' * (e n) ^ 2 by
          field_simp [hθ_pos.ne']]
        change weightedNorm qStar (S^[n + 1] q₀ - qStar) ≤ _
        rw [Function.iterate_succ_apply']; exact hstep (S^[n] q₀) (hgeom n).2.2
      have hfac : 1 + (C' / θMax) * e n ≤ Real.exp ((C' / θMax) * δw * γ₀ ^ n) := by
        have hle : (C' / θMax) * e n ≤ (C' / θMax) * δw * γ₀ ^ n :=
          (mul_le_mul_of_nonneg_left ((hgeom n).1.trans (mul_le_mul_of_nonneg_right he0_le
            (pow_nonneg hγ₀_pos.le n))) (div_pos hC' hθ_pos).le).trans_eq (by ring)
        linarith [Real.add_one_le_exp ((C' / θMax) * δw * γ₀ ^ n)]
      calc e (n + 1) ≤ θMax * (1 + (C' / θMax) * e n) * e n := h1
        _ ≤ (θMax * Real.exp ((C' / θMax) * δw * γ₀ ^ n)) *
              (Real.exp ((C' / θMax) * δw * ∑ k ∈ Finset.range n, γ₀ ^ k) * e 0 * θMax ^ n) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfac hθ_pos.le) ih (weightedNorm_nonneg _ _)
              (mul_nonneg hθ_pos.le (Real.exp_pos _).le)
        _ = (Real.exp ((C' / θMax) * δw * ∑ k ∈ Finset.range n, γ₀ ^ k) *
              Real.exp ((C' / θMax) * δw * γ₀ ^ n)) * e 0 * (θMax ^ n * θMax) := by ring
        _ = Real.exp ((C' / θMax) * δw * ∑ k ∈ Finset.range (n + 1), γ₀ ^ k) * e 0 * θMax ^ (n +
          1) := by
            rw [← Real.exp_add, ← pow_succ, Finset.sum_range_succ]; congr 2; ring
  intro n
  have hsum_le : (C' / θMax) * δw * ∑ k ∈ Finset.range n, γ₀ ^ k ≤ 1 := by
    have hgs : ∑ k ∈ Finset.range n, γ₀ ^ k ≤ 1 / (1 - γ₀) := by
      rw [le_div_iff₀ (sub_pos.mpr hγ₀_lt)]; linarith [geom_sum_mul γ₀ n, pow_nonneg hγ₀_pos.le n]
    calc (C' / θMax) * δw * ∑ k ∈ Finset.range n, γ₀ ^ k
        ≤ (C' / θMax) * ((1 - γ₀) * θMax / C') * (1 / (1 - γ₀)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
            (div_pos hC' hθ_pos).le) hgs (Finset.sum_nonneg fun k _ ↦ pow_nonneg hγ₀_pos.le k)
            (mul_nonneg (div_pos hC' hθ_pos).le
              (div_pos (mul_pos (sub_pos.mpr hγ₀_lt) hθ_pos) hC').le)
      _ = 1 := by field_simp [hC'.ne', hθ_pos.ne', (sub_pos.mpr hγ₀_lt).ne']
  exact norm_exp_bound_of_weighted hc₁ hc₂ (Real.exp_pos 1) (hθ_pos.trans_le hγ.1) hequiv
    ((hprod n).trans (mul_le_mul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum_le)
      (weightedNorm_nonneg _ _)) (pow_le_pow_left₀ hθ_pos.le hγ.1 n) (pow_nonneg hθ_pos.le n)
      (mul_nonneg (Real.exp_pos 1).le (weightedNorm_nonneg _ _))))

/-- Canonical `PMF`-typed Theorem 6 combining `jacobian_fixedPoint_eq_pmf` and
`jacobian_local_exponential_convergence`. -/
theorem jacobian_local_exponential_convergence_pmf [Fintype X] [DecidableEq X] [Nonempty X]
    (p qStar : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df d2f : ℝ → ℝ)
    (S : (X → ℝ) → (X → ℝ)) (L : (X → ℝ) →L[ℝ] (X → ℝ)) (J : Matrix X X ℝ)
    (hp : IsStrictlyPositive p) (hq : IsStrictlyPositive qStar) (hD : IsUnit (distMatrix d s₁).det)
    (hs₂ : 0 ≤ s₂)
    (hf : ∀ k, HasDerivAt f (df ((p k).toReal / (qStar k).toReal))
      ((p k).toReal / (qStar k).toReal))
    (hdf : ∀ k, HasDerivAt df (d2f ((p k).toReal / (qStar k).toReal))
      ((p k).toReal / (qStar k).toReal))
    (hf'' : ∀ k, 0 ≤ d2f ((p k).toReal / (qStar k).toReal))
    (hS_fix : S (fun k ↦ (qStar k).toReal) = fun k ↦ (qStar k).toReal)
    (hS_eq : ∀ᶠ q in 𝓝 (fun k ↦ (qStar k).toReal),
      ∀ i, S q i = updateMap (fun x ↦ (p x).toReal) q (S q) d s₁ s₂ f df i)
    (hS_fderiv : HasFDerivAt S L (fun k ↦ (qStar k).toReal)) (hL : ∀ v, L v = J.mulVec v)
    (hc : ∀ i, scalingFactor f df p qStar qStar d s₁ s₂ i = 1) :
    ∃ θMax : ℝ, 0 ≤ θMax ∧ θMax < 1 ∧ (∃ v ≠ 0, J.mulVec v = θMax • v) ∧
      (∀ θ : ℝ, (∃ v ≠ 0, J.mulVec v = θ • v) → θ ≤ θMax) ∧
      (∀ γ ∈ Set.Ioo θMax 1,
        ∃ δ > 0, ∃ K > 0, ∀ q₀ : X → ℝ, ‖q₀ - fun k ↦ (qStar k).toReal‖ ≤ δ → ∀ n : ℕ,
          ‖S^[n] q₀ - fun k ↦ (qStar k).toReal‖ ≤ K * ‖q₀ - fun k ↦ (qStar k).toReal‖ * γ ^ n ∧
          (q₀ ≠ (fun k ↦ (qStar k).toReal) →
            ‖S^[n] q₀ - fun k ↦ (qStar k).toReal‖ <
              K * ‖q₀ - fun k ↦ (qStar k).toReal‖ * γ ^ n)) := by
  have hJ_part : ∀ i j, HasDerivAt
      (fun t : ℝ ↦ S (Function.update (fun k ↦ (qStar k).toReal) j t) i)
      (J i j) (qStar j).toReal := fun i j ↦ by
    let q0 : X → ℝ := fun k ↦ (qStar k).toReal
    have hu_eq : (fun t : ℝ ↦ Function.update q0 j t) =
        fun t ↦ q0 + (t - q0 j) • Pi.single j (1 : ℝ) := by
      funext t k; by_cases h : k = j
      · subst h; simp [Function.update_self, Pi.single_eq_same]
      · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
    have hu : HasDerivAt (fun t : ℝ ↦ Function.update q0 j t)
        (Pi.single j (1 : ℝ)) (q0 j) := by
      rw [hu_eq]
      simpa using (((hasDerivAt_id (q0 j)).sub_const (q0 j)).smul_const
        (Pi.single j (1 : ℝ))).const_add q0
    have hS_fd : HasFDerivAt S L (Function.update q0 j (q0 j)) := by
      simpa [Function.update_eq_self] using hS_fderiv
    have hSu : HasDerivAt (fun t : ℝ ↦ S (Function.update q0 j t))
        (L (Pi.single j (1 : ℝ))) (q0 j) :=
      hS_fd.comp_hasDerivAt (q0 j) hu
    have hSui : HasDerivAt (fun t : ℝ ↦ S (Function.update q0 j t) i)
        (L (Pi.single j (1 : ℝ)) i) (q0 j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        (q0 j) hSu
    have hval : L (Pi.single j (1 : ℝ)) i = J i j := by
      rw [hL, Matrix.mulVec, dotProduct]
      simp [Pi.single_apply]
    rwa [hval] at hSui
  exact jacobian_local_exponential_convergence (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal)
    d s₁ s₂ f df (fDivSecondPartial d2f (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal))
    S L J hS_fix hS_fderiv hL
    (jacobian_fixedPoint_eq_pmf p qStar d s₁ s₂ f df d2f hq hf hdf S J hS_fix hS_eq hJ_part hc)
    hp.toReal_pos hq.toReal_pos hD
    (fun i ↦ by rw [← scalingFactor_eq_cFactor, hc i]) hs₂
    (fun i ↦ fDivSecondPartial_nonneg d2f _ _ i (hq.toReal_pos i) (hf'' i))

private lemma hasStrictDerivAt_const_div (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasStrictDerivAt (fun t : ℝ ↦ c / t) (-c / x ^ 2) x :=
  (show (0 * x - c * 1) / x ^ 2 = -c / x ^ 2 by ring) ▸
    HasStrictDerivAt.div (hasStrictDerivAt_const x c) (hasStrictDerivAt_id x) hx

private lemma hasStrictDerivAt_gTerm_coord (p q : X → ℝ) (f df d2f : ℝ → ℝ) (i : X)
    (hq : q i ≠ 0)
    (hf : HasStrictDerivAt f (df (p i / q i)) (p i / q i))
    (hdf : HasStrictDerivAt df (d2f (p i / q i)) (p i / q i)) :
    HasStrictDerivAt (fun t : ℝ ↦ f (p i / t) - (p i / t) * df (p i / t))
      (fDivSecondPartial d2f p q i) (q i) := by
  have hdiv := hasStrictDerivAt_const_div (p i) hq
  exact (show df (p i / q i) * (-p i / (q i) ^ 2) - ((-p i / (q i) ^ 2) * df (p i / q i) +
      (p i / q i) * (d2f (p i / q i) * (-p i / (q i) ^ 2))) = fDivSecondPartial d2f p q i by
    rw [fDivSecondPartial_apply]; field_simp [hq]; ring) ▸
    (hf.comp (q i) hdiv).sub (hdiv.mul (hdf.comp (q i) hdiv))

private lemma hasStrictFDerivAt_updateMap_prod [Fintype X] [DecidableEq X]
    (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (secDeriv : X → ℝ)
    (hg : ∀ k, HasStrictDerivAt (fun r : ℝ ↦ f (p k / r) - (p k / r) * df (p k / r))
      (secDeriv k) (qStar k))
    (hZ : ∀ x, denomZ p qStar qStar d s₁ s₂ f df x ≠ 0)
    (hc : ∀ i, cFactor p qStar qStar d s₁ s₂ f df i = 1) :
    let M : Matrix X X ℝ := matrixM p qStar d s₁ s₂ f df
    let Γ : Matrix X X ℝ := matrixGamma s₂ secDeriv qStar
    let T₁ : (X → ℝ) →L[ℝ] (X → ℝ) := (1 - M).mulVecLin.toContinuousLinearMap
    let T₂ : (X → ℝ) →L[ℝ] (X → ℝ) := (1 + (1 - M) * Γ).mulVecLin.toContinuousLinearMap
    let G' : (X → ℝ) × (X → ℝ) →L[ℝ] (X → ℝ) :=
      T₂.comp (.snd ℝ (X → ℝ) (X → ℝ)) - T₁.comp (.fst ℝ (X → ℝ) (X → ℝ))
    HasStrictFDerivAt (fun qu : (X → ℝ) × (X → ℝ) ↦ qu.2 - updateMap p qu.1 qu.2 d s₁ s₂ f df)
      G' (qStar, qStar) := by
  intro M Γ T₁ T₂ G'
  let π₁ : X → (X → ℝ) × (X → ℝ) →L[ℝ] ℝ :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) k).comp
      (.fst ℝ (X → ℝ) (X → ℝ))
  let π₂ : X → (X → ℝ) × (X → ℝ) →L[ℝ] ℝ :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) k).comp
      (.snd ℝ (X → ℝ) (X → ℝ))
  have hπ₁ : ∀ k, HasStrictFDerivAt (fun qu : (X → ℝ) × (X → ℝ) ↦ qu.1 k)
      (π₁ k) (qStar, qStar) := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) k).hasStrictFDerivAt.comp
      (qStar, qStar) hasStrictFDerivAt_fst
  have hπ₂ : ∀ k, HasStrictFDerivAt (fun qu : (X → ℝ) × (X → ℝ) ↦ qu.2 k)
      (π₂ k) (qStar, qStar) := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) k).hasStrictFDerivAt.comp
      (qStar, qStar) hasStrictFDerivAt_snd
  have hg_prod : ∀ k, HasStrictFDerivAt (fun qu : (X → ℝ) × (X → ℝ) ↦ gTerm p qu.2 f df k)
      (secDeriv k • π₂ k) (qStar, qStar) := fun k ↦ by
    have hg_eq : (fun qu : (X → ℝ) × (X → ℝ) ↦ gTerm p qu.2 f df k) =
        (fun r : ℝ ↦ f (p k / r) - (p k / r) * df (p k / r)) ∘ fun qu ↦ qu.2 k :=
      funext fun qu ↦ gTerm_apply p qu.2 f df k
    rw [hg_eq]
    exact (hg k).comp_hasStrictFDerivAt (qStar, qStar) (hπ₂ k)
  let A := boltzmannFactor p qStar d s₁ s₂ f df
  let Z := denomZ p qStar qStar d s₁ s₂ f df
  have hA_prod : ∀ x k, HasStrictFDerivAt
      (fun qu : (X → ℝ) × (X → ℝ) ↦ boltzmannFactor p qu.2 d s₁ s₂ f df x k)
      ((-s₂ * secDeriv k * A x k) • π₂ k) (qStar, qStar) := fun x k ↦ by
    have hexp := ((hasStrictFDerivAt_const (-s₁ * d x k) (qStar, qStar)).sub
      ((hg_prod k).const_mul s₂)).exp
    convert hexp using 1
    · funext qu; simp [boltzmannFactor_apply]
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [boltzmannFactor_apply, A, FunLike.coe_smul, FunLike.coe_neg,
        Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, zero_sub, smul_eq_mul]
      ring
  let vL : X → (X → ℝ) × (X → ℝ) →L[ℝ] ℝ :=
    fun k ↦ π₁ k - (s₂ * qStar k * secDeriv k) • π₂ k
  have hZ_prod : ∀ x, HasStrictFDerivAt
      (fun qu : (X → ℝ) × (X → ℝ) ↦ denomZ p qu.1 qu.2 d s₁ s₂ f df x)
      (∑ k : X, A x k • vL k) (qStar, qStar) := fun x ↦ by
    have hterm : ∀ k : X, HasStrictFDerivAt
        (fun qu : (X → ℝ) × (X → ℝ) ↦ qu.1 k * boltzmannFactor p qu.2 d s₁ s₂ f df x k)
        (A x k • vL k) (qStar, qStar) := fun k ↦ by
      have hm := (hπ₁ k).mul (hA_prod x k)
      convert hm using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [vL, A, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add,
        Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      ring
    convert HasStrictFDerivAt.sum (u := Finset.univ) fun k _ ↦ hterm k using 1
    funext qu
    simp [denomZ_apply]
  refine hasStrictFDerivAt_pi'.mpr fun i ↦ ?_
  have hquot : ∀ x : X, HasStrictFDerivAt
      (fun qu : (X → ℝ) × (X → ℝ) ↦
        p x * boltzmannFactor p qu.2 d s₁ s₂ f df x i / denomZ p qu.1 qu.2 d s₁ s₂ f df x)
      ((-s₂ * secDeriv i * (p x * A x i / Z x)) • π₂ i -
        ∑ k : X, (p x * (A x i * A x k) / (Z x) ^ 2) • vL k) (qStar, qStar) := fun x ↦ by
    have hZ_inv : HasStrictFDerivAt
        (fun qu : (X → ℝ) × (X → ℝ) ↦ (denomZ p qu.1 qu.2 d s₁ s₂ f df x)⁻¹)
        ((-(Z x ^ 2)⁻¹) • ∑ k : X, A x k • vL k) (qStar, qStar) :=
      (hasStrictDerivAt_inv (hZ x)).comp_hasStrictFDerivAt (qStar, qStar) (hZ_prod x)
    have hmul := ((hA_prod x i).const_mul (p x)).mul hZ_inv
    convert hmul using 1
    · funext qu; simp [div_eq_mul_inv]
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      have hZx : Z x ≠ 0 := hZ x
      simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, A, Z]
      change -s₂ * secDeriv i * (p x * A x i / Z x) * π₂ i v -
          ∑ k : X, p x * (A x i * A x k) / Z x ^ 2 * vL k v =
        p x * A x i * (-(Z x ^ 2)⁻¹ * ∑ k : X, A x k * vL k v) +
          (Z x)⁻¹ * (p x * (-s₂ * secDeriv i * A x i * π₂ i v))
      have hsum : ∑ k : X, p x * (A x i * A x k) / Z x ^ 2 * vL k v =
          (p x * A x i * ∑ k : X, A x k * vL k v) / Z x ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum]
      field_simp [hZx]
      ring
  have hc_prod : HasStrictFDerivAt
      (fun qu : (X → ℝ) × (X → ℝ) ↦ cFactor p qu.1 qu.2 d s₁ s₂ f df i)
      ((-s₂ * secDeriv i) • π₂ i -
        ∑ k : X, (∑ x : X, p x * (A x i * A x k) / (Z x) ^ 2) • vL k) (qStar, qStar) := by
    have hs := HasStrictFDerivAt.sum (u := Finset.univ) fun x _ ↦ hquot x
    convert hs using 1
    · funext qu; simp [cFactor_apply]
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [FunLike.coe_sum, FunLike.coe_sub, FunLike.coe_smul,
        Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hci : ∑ x : X, p x * A x i / Z x = 1 := by
        simpa only [cFactor_apply] using hc i
      rw [show ∑ x : X, -s₂ * secDeriv i * (p x * A x i / Z x) = -s₂ * secDeriv i by
        rw [← Finset.mul_sum, hci, mul_one]]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
  have hupd_prod : HasStrictFDerivAt
      (fun qu : (X → ℝ) × (X → ℝ) ↦ updateMap p qu.1 qu.2 d s₁ s₂ f df i)
      (vL i - ∑ k : X, M i k • vL k) (qStar, qStar) := by
    have hm := (hπ₁ i).mul hc_prod
    convert hm using 1
    · funext qu; simp [updateMap_apply]
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_sum,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, M]
      rw [hc i]
      have hM_sum : ∑ k : X, matrixM p qStar d s₁ s₂ f df i k * vL k v =
          qStar i * ∑ k : X, (∑ x : X, p x * (A x i * A x k) / (Z x) ^ 2) * vL k v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [matrixM_apply]
        change qStar i * (∑ x : X, p x * (A x i * A x k) / (Z x) ^ 2) * vL k v = _
        ring
      rw [hM_sum]
      simp only [vL, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hsub := (hπ₂ i).sub hupd_prod
  convert hsub using 1
  refine ContinuousLinearMap.ext fun ⟨dq, du⟩ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    FunLike.coe_sub, FunLike.coe_sum, FunLike.coe_smul,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, G', T₁, T₂, vL, π₁, π₂,
    smul_eq_mul]
  change ((1 + (1 - M) * Γ).mulVec du) i - ((1 - M).mulVec dq) i =
    du i - (dq i - s₂ * qStar i * secDeriv i * du i -
      ∑ k : X, M i k * (dq k - s₂ * qStar k * secDeriv k * du k))
  rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  dsimp only [Γ]
  have hdiag : (matrixGamma s₂ secDeriv qStar).mulVec du =
      fun k ↦ s₂ * (qStar k * secDeriv k) * du k := by
    rw [matrixGamma_def]
    exact funext (Matrix.mulVec_diagonal _ _)
  rw [hdiag]
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct]
  have hsum_eq : ∑ k : X, M i k * (dq k - s₂ * qStar k * secDeriv k * du k) =
      ∑ k : X, M i k * dq k - ∑ k : X, M i k * (s₂ * (qStar k * secDeriv k) * du k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_eq]
  ring

/-- **Theorem 6 (IFT-derived local exponential convergence)**: under $C^2$-type strict
differentiability of `f` and `df` at `p_k / q^*_k` and full-rank distortion matrix `D`, the
Implicit Function Theorem yields a unique local implicit map $S$ solving $S[q] = F(q, S[q])$ near
$q^*$ with $S[q^*] = q^*$, whose Jacobian $J$ satisfies $J = (I - M)(I - \Gamma J)$ and has real
spectrum in $[0, \theta_{\max}] \subset [0, 1)$, guaranteeing local exponential convergence of
$S^n(q_0)$ to $q^*$ for every $\gamma \in (\theta_{\max}, 1)$. -/
theorem jacobian_local_exponential_convergence_ift [Fintype X] [DecidableEq X] [Nonempty X]
    (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (secDeriv : X → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ i, 0 < qStar i) (hD : IsUnit (distMatrix d s₁).det)
    (hc : ∀ i, cFactor p qStar qStar d s₁ s₂ f df i = 1)
    (hs₂ : 0 ≤ s₂) (hsec : ∀ i, 0 ≤ secDeriv i)
    (hg : ∀ k, HasStrictDerivAt (fun r : ℝ ↦ f (p k / r) - (p k / r) * df (p k / r))
      (secDeriv k) (qStar k)) :
    ∃ (S : (X → ℝ) → (X → ℝ)) (L : (X → ℝ) →L[ℝ] (X → ℝ)) (J : Matrix X X ℝ),
      S qStar = qStar ∧
      (∀ᶠ q in 𝓝 qStar, ∀ i, S q i = updateMap p q (S q) d s₁ s₂ f df i) ∧
      HasStrictFDerivAt S L qStar ∧
      (∀ v, L v = J.mulVec v) ∧
      J = (1 - matrixM p qStar d s₁ s₂ f df) * (1 - matrixGamma s₂ secDeriv qStar * J) ∧
      ∃ θMax : ℝ, 0 ≤ θMax ∧ θMax < 1 ∧ (∃ v ≠ 0, J.mulVec v = θMax • v) ∧
        (∀ θ : ℝ, (∃ v ≠ 0, J.mulVec v = θ • v) → θ ≤ θMax) ∧
        (∀ γ ∈ Set.Ioo θMax 1,
          ∃ δ > 0, ∃ K > 0, ∀ q₀ : X → ℝ, ‖q₀ - qStar‖ ≤ δ → ∀ n : ℕ,
            ‖S^[n] q₀ - qStar‖ ≤ K * ‖q₀ - qStar‖ * γ ^ n ∧
            (q₀ ≠ qStar → ‖S^[n] q₀ - qStar‖ < K * ‖q₀ - qStar‖ * γ ^ n)) := by
  have hZ : ∀ x, denomZ p qStar qStar d s₁ s₂ f df x ≠ 0 :=
    fun x ↦ (denomZ_pos p qStar qStar d s₁ s₂ f df hq x).ne'
  let M : Matrix X X ℝ := matrixM p qStar d s₁ s₂ f df
  let Γ : Matrix X X ℝ := matrixGamma s₂ secDeriv qStar
  let T₁ : (X → ℝ) →L[ℝ] (X → ℝ) := (1 - M).mulVecLin.toContinuousLinearMap
  let T₂ : (X → ℝ) →L[ℝ] (X → ℝ) := (1 + (1 - M) * Γ).mulVecLin.toContinuousLinearMap
  let G : (X → ℝ) × (X → ℝ) → (X → ℝ) := fun qu ↦ qu.2 - updateMap p qu.1 qu.2 d s₁ s₂ f df
  let G' : (X → ℝ) × (X → ℝ) →L[ℝ] (X → ℝ) :=
    T₂.comp (.snd ℝ (X → ℝ) (X → ℝ)) - T₁.comp (.fst ℝ (X → ℝ) (X → ℝ))
  have hG_deriv : HasStrictFDerivAt G G' (qStar, qStar) :=
    hasStrictFDerivAt_updateMap_prod p qStar d s₁ s₂ f df secDeriv hg hZ hc
  have hG2_eq : G' ∘L .inr ℝ (X → ℝ) (X → ℝ) = T₂ := by
    ext v i; simp [G', T₂, T₁]
  have hG2_ker : LinearMap.ker (G' ∘L .inr ℝ (X → ℝ) (X → ℝ) : (X → ℝ) →ₗ[ℝ] (X → ℝ)) = ⊥ := by
    rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
    intro v hv
    rw [hG2_eq] at hv
    exact jacobian_lhs_ker_trivial p qStar d s₁ s₂ f df secDeriv
      (fun x ↦ (hp x).le) hq (fun i ↦ (hc i).le) hs₂ hsec hv
  have hG2_range : LinearMap.range
      (G' ∘L .inr ℝ (X → ℝ) (X → ℝ) : (X → ℝ) →ₗ[ℝ] (X → ℝ)) = ⊤ :=
    LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hG2_ker))
  let e₂ : (X → ℝ) ≃L[ℝ] (X → ℝ) :=
    ContinuousLinearEquiv.ofBijective (G' ∘L .inr ℝ (X → ℝ) (X → ℝ)) hG2_ker hG2_range
  have if₂ : (G' ∘L .inr ℝ (X → ℝ) (X → ℝ)).IsInvertible := ⟨e₂, rfl⟩
  let S : (X → ℝ) → (X → ℝ) := hG_deriv.implicitFunctionOfProdDomain if₂
  let L : (X → ℝ) →L[ℝ] (X → ℝ) :=
    -(G' ∘L .inr ℝ (X → ℝ) (X → ℝ)).inverse ∘L (G' ∘L .inl ℝ (X → ℝ) (X → ℝ))
  let J : Matrix X X ℝ := Matrix.of fun i j ↦ L (Pi.single j (1 : ℝ)) i
  have hS_fix : S qStar = qStar :=
    eq_of_tendsto_nhds (hG_deriv.tendsto_implicitFunctionOfProdDomain if₂)
  have hG_self : G (qStar, qStar) = 0 := by
    ext i
    simp only [G, Pi.sub_apply, Pi.zero_apply, updateMap_apply, hc i, mul_one, sub_self]
  have hS_eq : ∀ᶠ q in 𝓝 qStar, ∀ i, S q i = updateMap p q (S q) d s₁ s₂ f df i := by
    refine (hG_deriv.eventually_apply_implicitFunctionOfProdDomain if₂).mono fun q hq_ev i ↦ ?_
    rw [hG_self] at hq_ev
    have hi := congr_fun hq_ev i
    simp only [G, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi
    exact hi
  have hS_sderiv : HasStrictFDerivAt S L qStar :=
    hG_deriv.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂
  have hS_fderiv : HasFDerivAt S L qStar := hS_sderiv.hasFDerivAt
  have hL : ∀ v, L v = J.mulVec v := fun v ↦ by
    ext i
    have hv_sum : v = ∑ j : X, v j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_sum, map_sum]
    simp only [Finset.sum_apply, map_smul, smul_eq_mul,
      Pi.smul_apply, Matrix.mulVec, dotProduct, J, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hJ_part : ∀ i j, HasDerivAt (fun t : ℝ ↦ S (Function.update qStar j t) i)
      (J i j) (qStar j) := fun i j ↦ by
    have hu_eq : (fun t : ℝ ↦ Function.update qStar j t) =
        fun t ↦ qStar + (t - qStar j) • Pi.single j (1 : ℝ) := by
      funext t k; by_cases h : k = j
      · subst h; simp [Function.update_self, Pi.single_eq_same]
      · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
    have hu : HasDerivAt (fun t : ℝ ↦ Function.update qStar j t)
        (Pi.single j (1 : ℝ)) (qStar j) := by
      rw [hu_eq]
      simpa using (((hasDerivAt_id (qStar j)).sub_const (qStar j)).smul_const
        (Pi.single j (1 : ℝ))).const_add qStar
    have hS_fd : HasFDerivAt S L (Function.update qStar j (qStar j)) := by
      simpa [Function.update_eq_self] using hS_fderiv
    have hSu : HasDerivAt (fun t : ℝ ↦ S (Function.update qStar j t))
        (L (Pi.single j (1 : ℝ))) (qStar j) :=
      hS_fd.comp_hasDerivAt (qStar j) hu
    have hSui : HasDerivAt (fun t : ℝ ↦ S (Function.update qStar j t) i)
        (L (Pi.single j (1 : ℝ)) i) (qStar j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        (qStar j) hSu
    have hval : L (Pi.single j (1 : ℝ)) i = J i j := by
      rw [hL, Matrix.mulVec, dotProduct]
      simp [Pi.single_apply]
    rwa [hval] at hSui
  have hJ_eq : J = (1 - M) * (1 - Γ * J) :=
    jacobian_fixedPoint_eq p qStar d s₁ s₂ f df secDeriv S J hS_fix hS_eq hJ_part
      (fun k ↦ (hg k).hasDerivAt) hZ hc
  obtain ⟨θMax, hθMax⟩ :=
    jacobian_local_exponential_convergence p qStar d s₁ s₂ f df secDeriv S L J hS_fix hS_fderiv
      hL hJ_eq hp hq hD (fun i ↦ (hc i).le) hs₂ hsec
  exact ⟨S, L, J, hS_fix, hS_eq, hS_sderiv, hL, hJ_eq, θMax, hθMax⟩

/-- Canonical `PMF`-typed IFT Theorem 6: derives the local implicit map `S`, its fixed-point
equation, and its strict Fréchet derivative `L = J.mulVec` directly from Mathlib's Implicit
Function Theorem without taking `S`, `L`, or `HasFDerivAt S L` as hypotheses. -/
theorem jacobian_local_exponential_convergence_ift_pmf [Fintype X] [DecidableEq X] [Nonempty X]
    (p qStar : PMF X) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df d2f : ℝ → ℝ)
    (hp : IsStrictlyPositive p) (hq : IsStrictlyPositive qStar) (hD : IsUnit (distMatrix d s₁).det)
    (hs₂ : 0 ≤ s₂)
    (hf : ∀ k, HasStrictDerivAt f (df ((p k).toReal / (qStar k).toReal))
      ((p k).toReal / (qStar k).toReal))
    (hdf : ∀ k, HasStrictDerivAt df (d2f ((p k).toReal / (qStar k).toReal))
      ((p k).toReal / (qStar k).toReal))
    (hf'' : ∀ k, 0 ≤ d2f ((p k).toReal / (qStar k).toReal))
    (hc : ∀ i, scalingFactor f df p qStar qStar d s₁ s₂ i = 1) :
    ∃ (S : (X → ℝ) → (X → ℝ)) (L : (X → ℝ) →L[ℝ] (X → ℝ)) (J : Matrix X X ℝ),
      S (fun k ↦ (qStar k).toReal) = (fun k ↦ (qStar k).toReal) ∧
      (∀ᶠ q in 𝓝 (fun k ↦ (qStar k).toReal),
        ∀ i, S q i = updateMap (fun x ↦ (p x).toReal) q (S q) d s₁ s₂ f df i) ∧
      HasStrictFDerivAt S L (fun k ↦ (qStar k).toReal) ∧
      (∀ v, L v = J.mulVec v) ∧
      J = (1 - matrixM (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal) d s₁ s₂ f df) *
        (1 - matrixGamma s₂
          (fDivSecondPartial d2f (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal))
          (fun i ↦ (qStar i).toReal) * J) ∧
      ∃ θMax : ℝ, 0 ≤ θMax ∧ θMax < 1 ∧ (∃ v ≠ 0, J.mulVec v = θMax • v) ∧
        (∀ θ : ℝ, (∃ v ≠ 0, J.mulVec v = θ • v) → θ ≤ θMax) ∧
        (∀ γ ∈ Set.Ioo θMax 1,
          ∃ δ > 0, ∃ K > 0, ∀ q₀ : X → ℝ, ‖q₀ - fun k ↦ (qStar k).toReal‖ ≤ δ → ∀ n : ℕ,
            ‖S^[n] q₀ - fun k ↦ (qStar k).toReal‖ ≤ K * ‖q₀ - fun k ↦ (qStar k).toReal‖ * γ ^ n ∧
            (q₀ ≠ (fun k ↦ (qStar k).toReal) →
              ‖S^[n] q₀ - fun k ↦ (qStar k).toReal‖ <
                K * ‖q₀ - fun k ↦ (qStar k).toReal‖ * γ ^ n)) :=
  jacobian_local_exponential_convergence_ift (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal)
    d s₁ s₂ f df (fDivSecondPartial d2f (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal))
    hp.toReal_pos hq.toReal_pos hD
    (fun i ↦ by rw [← scalingFactor_eq_cFactor, hc i]) hs₂
    (fun i ↦ fDivSecondPartial_nonneg d2f _ _ i (hq.toReal_pos i) (hf'' i))
    (fun k ↦ hasStrictDerivAt_gTerm_coord (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal)
      f df d2f k (hq.toReal_ne_zero k) (hf k) (hdf k))

/-! ### Section 5: Theorem 7 — Spectral Bounds for $J_a(q^*)$ over $\mathbb{R}, \mathbb{C}$ &
  $I_{s_2}^{\epsilon'}$ -/

/-- Theorem 7 (real eigenvalues): when $D$ has full rank and $0 \le \Gamma_{i,i} \le 1$, every
real eigenvalue $\theta_a$ of $J_a(q^*)$ satisfies $0 \le \theta_a < 1$. -/
theorem jacobianApprox_eigenvalue_bounds [Fintype X] [DecidableEq X] [Nonempty X]
    (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (secDeriv : X → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ i, 0 < qStar i) (hD : IsUnit (distMatrix d s₁).det)
    (hc : ∀ i, cFactor p qStar qStar d s₁ s₂ f df i ≤ 1)
    (hs₂ : 0 ≤ s₂) (hsec : ∀ i, 0 ≤ secDeriv i)
    (hΓ_le : ∀ i, matrixGamma s₂ secDeriv qStar i i ≤ 1)
    {θa : ℝ} (hθa : ∃ v ≠ 0, (jacobianApprox p qStar d s₁ s₂ f df secDeriv).mulVec v = θa • v) :
    0 ≤ θa ∧ θa < 1 := by
  obtain ⟨v, hv_ne, hv_eq⟩ := hθa
  let Γ := matrixGamma s₂ secDeriv qStar; let w : X → ℝ := fun i ↦ v i / Real.sqrt (qStar i)
  have hw_ne : w ≠ 0 := fun hw ↦ hv_ne (funext fun i ↦
    (div_eq_zero_iff.mp (congrFun hw i)).resolve_right (Real.sqrt_pos.mpr (hq i)).ne')
  let z : X → ℝ := fun i ↦ (1 - Γ i i) * w i
  have hscale_z : ∀ i, Real.sqrt (qStar i) * z i = ((1 - Γ).mulVec v) i := fun i ↦ by
    dsimp [z, w, Γ]; rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      matrixGamma_mulVec, matrixGamma_apply_same]
    have hne := (Real.sqrt_pos.mpr (hq i)).ne'; field_simp [hne]
  have hBz := one_sub_symMatrixM_mulVec_eq_smul p qStar d s₁ s₂ f df hq hscale_z
    (fun i ↦ mul_div_cancel₀ (v i) (Real.sqrt_pos.mpr (hq i)).ne')
    (by rw [jacobianApprox_def] at hv_eq; rw [Matrix.mulVec_mulVec]; exact hv_eq)
  have hΓ_nn : ∀ i, 0 ≤ Γ i i := fun i ↦ by
    dsimp [Γ]; rw [matrixGamma_apply_same]; exact mul_nonneg hs₂ (mul_nonneg (hq i).le (hsec i))
  have hzw_nn : 0 ≤ dotProduct z w := Finset.sum_nonneg fun i _ ↦ by
    change 0 ≤ (1 - Γ i i) * w i * w i
    rw [show (1 - Γ i i) * w i * w i = (1 - Γ i i) * (w i) ^ 2 by ring]
    exact mul_nonneg (sub_nonneg.mpr (hΓ_le i)) (sq_nonneg _)
  have hzw_le : dotProduct z w ≤ dotProduct w w := Finset.sum_le_sum fun i _ ↦ by
    change (1 - Γ i i) * w i * w i ≤ w i * w i
    rw [show (1 - Γ i i) * w i * w i = (1 - Γ i i) * (w i * w i) by ring]
    simpa using mul_le_mul_of_nonneg_right (sub_le_self 1 (hΓ_nn i)) (mul_self_nonneg (w i))
  refine spectral_bound_of_one_sub_symMatrixM p qStar d s₁ s₂ f df hp hq
    (fun _ hu ↦ mulVec_eq_zero_of_isUnit_det hD hu) hc hw_ne hBz (Or.inl ⟨hzw_nn, hzw_le⟩) ?_
  intro _ hzw_eq
  have hdiff : ∑ i : X, Γ i i * (w i) ^ 2 = 0 := by
    have h1 : dotProduct w w - dotProduct z w = ∑ i : X, Γ i i * (w i) ^ 2 := by
      simp only [dotProduct, ← Finset.sum_sub_distrib,
        z]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hall :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hΓ_nn i) (sq_nonneg (w i))).mp hdiff
  ext i; dsimp [z]
  rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with hγ0 | hw0
  · rw [hγ0, sub_zero, one_mul]
  · rw [sq_eq_zero_iff.mp hw0, mul_zero]

/-- Theorem 7 (complex eigenvalues): when $D$ has full rank and $0 \le \Gamma_{i,i} \le 1$, every
complex eigenvalue $\theta_a \in \mathbb{C}$ of $J_a(q^*)$ is real and satisfies
$0 \le \theta_a < 1$. -/
theorem jacobianApprox_complex_eigenvalue_bounds [Fintype X] [DecidableEq X] [Nonempty X]
    (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (secDeriv : X → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ i, 0 < qStar i) (hD : IsUnit (distMatrix d s₁).det)
    (hc : ∀ i, cFactor p qStar qStar d s₁ s₂ f df i ≤ 1)
    (hs₂ : 0 ≤ s₂) (hsec : ∀ i, 0 ≤ secDeriv i)
    (hΓ_le : ∀ i, matrixGamma s₂ secDeriv qStar i i ≤ 1) {θa : ℂ}
    (hθa : ∃ v ≠ 0,
      ((jacobianApprox p qStar d s₁ s₂ f df secDeriv).map Complex.ofReal).mulVec v = θa • v) :
    θa.im = 0 ∧ 0 ≤ θa.re ∧ θa.re < 1 := by
  obtain ⟨v, hv_ne, hv_eq⟩ := hθa
  let Γ := matrixGamma s₂ secDeriv qStar; let S := symMatrixM p qStar d s₁ s₂ f df
  let w : X → ℂ := fun i ↦ v i / (Real.sqrt (qStar i) : ℂ)
  have hsqrt_ne : ∀ i, (Real.sqrt (qStar i) : ℂ) ≠ 0 :=
    fun i ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hq i)).ne'
  have hw_ne : w ≠ 0 := fun hw ↦ hv_ne (funext fun i ↦
    (div_eq_zero_iff.mp (congrFun hw i)).resolve_right (hsqrt_ne i))
  let u : X → ℂ := fun i ↦ ((1 - Γ i i : ℝ) : ℂ) * w i
  have hBu : ((1 - S).map Complex.ofReal).mulVec u = θa • w := by
    have hscale_u : (fun j ↦ (Real.sqrt (qStar j) : ℂ) * u j) =
        ((1 - Γ).map Complex.ofReal).mulVec v := by
      ext j; rw [map_ofReal_sub, map_ofReal_one, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      have hΓv : (Γ.map Complex.ofReal).mulVec v j = ((Γ j j : ℝ) : ℂ) * v j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Γ, matrixGamma_def,
          Matrix.diagonal_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hΓv]; dsimp [u, w]; push_cast; field_simp [hsqrt_ne j]
    have hv_step : ((1 - matrixM p qStar d s₁ s₂ f df).map Complex.ofReal).mulVec
        (((1 - Γ).map Complex.ofReal).mulVec v) = θa • v := by
      rw [Matrix.mulVec_mulVec, ← map_ofReal_mul, ← jacobianApprox_def]; exact hv_eq
    ext i; apply mul_left_cancel₀ (hsqrt_ne i)
    have hm : ((1 - matrixM p qStar d s₁ s₂ f df).map Complex.ofReal).mulVec
        (fun j ↦ (Real.sqrt (qStar j) : ℂ) * u j) i =
        (Real.sqrt (qStar i) : ℂ) * ((1 - S).map Complex.ofReal).mulVec u i := by
      rw [map_ofReal_sub, map_ofReal_sub, map_ofReal_one, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.sub_apply,
        matrixM_complex_scale p qStar d s₁ s₂ f df hq u i]; ring
    rw [← hm, hscale_u, hv_step, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp [w]; field_simp [hsqrt_ne i]
  by_cases hu0 : u = 0
  · rw [hu0, Matrix.mulVec_zero] at hBu
    have hθ0 : θa = 0 := by
      by_contra hne; apply hw_ne; funext i
      exact (smul_eq_zero.mp (congrFun hBu.symm i)).resolve_left hne
    simp [hθ0]
  · have him0 := dotProduct_star_realSymm_im
      (by rw [Matrix.transpose_sub, Matrix.transpose_one, symMatrixM_transpose] : (1 - S)ᵀ =
        1 - S) u
    rw [hBu, dotProduct_smul, smul_eq_mul, Complex.mul_im] at him0
    have hdot_eq : dotProduct (star u) w = ∑ i : X, ((1 - Γ i i : ℝ) : ℂ) * (star (w i) * w i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [Pi.star_apply, u, map_mul, Complex.star_def, Complex.conj_ofReal]; ring
    have huw_re : (dotProduct (star u) w).re =
        ∑ i : X, (1 - Γ i i) * ((w i).re ^ 2 + (w i).im ^ 2) := by
      rw [hdot_eq, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]; ring
    have huw_im : (dotProduct (star u) w).im = 0 := by
      rw [hdot_eq, Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]; ring
    have huw_pos : 0 < (dotProduct (star u) w).re := by
      rw [huw_re]
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hΓ_le i))
        (add_nonneg (sq_nonneg _) (sq_nonneg _))) (Ne.symm fun h0 ↦ hu0 ?_)
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hΓ_le i))
        (add_nonneg (sq_nonneg ((w i).re)) (sq_nonneg ((w i).im)))).mp h0
      funext i; dsimp [u]
      rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with h1 | h2
      · rw [h1]; simp
      · have hw0 : w i = 0 := Complex.ext
          (by simp; nlinarith [sq_nonneg (w i).re, sq_nonneg (w i).im])
          (by simp; nlinarith [sq_nonneg (w i).re, sq_nonneg (w i).im])
        rw [hw0, mul_zero]
    rw [huw_im, mul_zero, zero_add] at him0
    have hθa_im : θa.im = 0 := (mul_eq_zero.mp him0).resolve_right huw_pos.ne'
    exact ⟨hθa_im, jacobianApprox_eigenvalue_bounds p qStar d s₁ s₂ f df secDeriv hp hq hD hc
      hs₂ hsec hΓ_le (exists_real_eigenvector_of_complex hθa_im ⟨v, hv_ne, hv_eq⟩)⟩

/-- Theorem 7 (existence of $I_{s_2}^{\epsilon'}$ for an $s_2$-dependent family $q^*(s_2)$):
given `qStar : ℝ → PMF X` uniformly bounded below by `qMin > 0` on $[0, s_{2,\max}]$ and $f''$
continuous and non-negative on $(0, \infty)$, there exists $\epsilon' \in (0, s_{2,\max})$ such
that for every $s_2 \in [0, s_{2,\max} - \epsilon']$, every complex eigenvalue $\theta_a$ of
$J_a(q^*(s_2))$ (using `fDivSecondPartial f''`) is real and satisfies $0 \le \theta_a < 1$. -/
theorem exists_approx_exponential_interval [Fintype X] [DecidableEq X] [Nonempty X]
    (p : PMF X) (qStar : ℝ → PMF X) (d : X → X → ℝ) (s₁ s₂Max qMin : ℝ) (f df f'' : ℝ → ℝ)
    (hs₂Max : 0 < s₂Max) (hp : IsStrictlyPositive p) (hqMin_pos : 0 < qMin)
    (hqMin : ∀ s₂ ∈ Set.Icc 0 s₂Max, ∀ i : X, qMin ≤ (qStar s₂ i).toReal)
    (hD : IsUnit (distMatrix d s₁).det)
    (hf''_cont : ContinuousOn f'' (Set.Ioi 0)) (hf''_nonneg : ∀ t > 0, 0 ≤ f'' t) :
    ∃ ε' ∈ Set.Ioo 0 s₂Max, ∀ s₂ ∈ Set.Icc 0 (s₂Max - ε'),
      (∀ i, cFactor (fun x ↦ (p x).toReal) (fun i ↦ (qStar s₂ i).toReal)
        (fun i ↦ (qStar s₂ i).toReal) d s₁ s₂ f df i ≤ 1) →
      ∀ θa : ℂ,
        (∃ v ≠ 0,
          (jacobianApprox (fun x ↦ (p x).toReal) (fun i ↦ (qStar s₂ i).toReal) d s₁ s₂ f df
            (fDivSecondPartial f'' (fun x ↦ (p x).toReal) (fun i ↦ (qStar s₂ i).toReal))).map
            Complex.ofReal *ᵥ v = θa • v) →
        θa.im = 0 ∧ 0 ≤ θa.re ∧ θa.re < 1 := by
  let pMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (p i).toReal)
  have hpMin_pos : 0 < pMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hp.toReal_pos i
  have hle1 : ∀ (q : PMF X) (i : X), (q i).toReal ≤ 1 := fun q i ↦
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one q i)
  have hpMin_le_hi : pMin ≤ 1 / qMin :=
    ((Finset.inf'_le (fun i ↦ (p i).toReal) (Finset.mem_univ (Classical.arbitrary X))).trans
      (hle1 p _)).trans ((le_div_iff₀ hqMin_pos).mpr
      (by linarith [hqMin 0 ⟨le_refl 0, hs₂Max.le⟩ (Classical.arbitrary X),
                    hle1 (qStar 0) (Classical.arbitrary X)]))
  have hsub : Set.Icc pMin (1 / qMin) ⊆ Set.Ioi 0 := fun _ ht ↦ lt_of_lt_of_le hpMin_pos ht.1
  obtain ⟨tMax, htMax_mem, htMax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hpMin_le_hi) (hf''_cont.mono hsub)
  let B : ℝ := (1 / qMin) ^ 2 * f'' tMax
  have hB_nn : 0 ≤ B := mul_nonneg (sq_nonneg _) (hf''_nonneg tMax (hsub htMax_mem))
  have hdenom_gt : 1 < 2 * (1 + s₂Max * B) := by linarith [mul_nonneg hs₂Max.le hB_nn]
  let δ : ℝ := s₂Max / (2 * (1 + s₂Max * B))
  have hδ_pos : 0 < δ := div_pos hs₂Max (zero_lt_one.trans hdenom_gt)
  have hδ_lt : δ < s₂Max := div_lt_self hs₂Max hdenom_gt
  refine ⟨s₂Max - δ, ⟨sub_pos.mpr hδ_lt, sub_lt_self s₂Max hδ_pos⟩, fun s₂ hs₂ hc θa hθa ↦ ?_⟩
  have hs₂_le_δ : s₂ ≤ δ := by linarith [hs₂.2]
  have hs₂_mem : s₂ ∈ Set.Icc 0 s₂Max := ⟨hs₂.1, hs₂_le_δ.trans hδ_lt.le⟩
  have hq_pos : ∀ i, 0 < (qStar s₂ i).toReal :=
    fun i ↦ lt_of_lt_of_le hqMin_pos (hqMin s₂ hs₂_mem i)
  have hratio_mem : ∀ i, (p i).toReal / (qStar s₂ i).toReal ∈ Set.Icc pMin (1 / qMin) := fun i ↦
    ⟨(Finset.inf'_le (fun j ↦ (p j).toReal) (Finset.mem_univ i)).trans
        ((div_one _).symm.trans_le (div_le_div_of_nonneg_left (hp.toReal_pos i).le (hq_pos i)
          (hle1 (qStar s₂) i))),
      div_le_div₀ zero_le_one (hle1 p i) hqMin_pos (hqMin s₂ hs₂_mem i)⟩
  have hΓ_le : ∀ i, matrixGamma s₂
      (fDivSecondPartial f'' (fun x ↦ (p x).toReal) (fun j ↦ (qStar s₂ j).toReal))
      (fun j ↦ (qStar s₂ j).toReal) i i ≤ 1 := fun i ↦ by
    rw [matrixGamma_apply_same, fDivSecondPartial_apply]
    have hqi_ne : (qStar s₂ i).toReal ≠ 0 := (hq_pos i).ne'
    rw [show (qStar s₂ i).toReal * ((p i).toReal ^ 2 / (qStar s₂ i).toReal ^ 3 *
        f'' ((p i).toReal / (qStar s₂ i).toReal)) =
        ((p i).toReal / (qStar s₂ i).toReal) ^ 2 * f'' ((p i).toReal / (qStar s₂ i).toReal) by
      field_simp [hqi_ne]]
    have hf''_i : 0 ≤ f'' ((p i).toReal / (qStar s₂ i).toReal) :=
      hf''_nonneg _ (div_pos (hp.toReal_pos i) (hq_pos i))
    have hprod_le : ((p i).toReal / (qStar s₂ i).toReal) ^ 2 *
        f'' ((p i).toReal / (qStar s₂ i).toReal) ≤ B :=
      mul_le_mul (pow_le_pow_left₀ (div_nonneg (hp.toReal_pos i).le (hq_pos i).le)
        (hratio_mem i).2 2) (htMax (hratio_mem i)) hf''_i (sq_nonneg _)
    calc s₂ * (((p i).toReal / (qStar s₂ i).toReal) ^ 2 *
            f'' ((p i).toReal / (qStar s₂ i).toReal))
        ≤ δ * B := mul_le_mul hs₂_le_δ hprod_le (mul_nonneg (sq_nonneg _) hf''_i) hδ_pos.le
      _ = (s₂Max * B) / (2 * (1 + s₂Max * B)) := by dsimp [δ]; ring
      _ ≤ 1 := (div_le_one (zero_lt_one.trans hdenom_gt)).mpr
          (by linarith [mul_nonneg hs₂Max.le hB_nn])
  exact jacobianApprox_complex_eigenvalue_bounds (fun x ↦ (p x).toReal)
    (fun i ↦ (qStar s₂ i).toReal) d s₁ s₂ f df
    (fDivSecondPartial f'' (fun x ↦ (p x).toReal) (fun i ↦ (qStar s₂ i).toReal))
    hp.toReal_pos hq_pos hD hc hs₂.1
    (fun i ↦ fDivSecondPartial_nonneg f'' _ _ i (hq_pos i)
      (hf''_nonneg _ (div_pos (hp.toReal_pos i) (hq_pos i)))) hΓ_le hθa

/-- Theorem 7 (continuous strictly positive family corollary): if `qStar : ℝ → PMF X` has
continuous coordinates and is strictly positive on $[0, s_{2,\max}]$, compactness automatically
supplies a uniform positive lower bound `qMin > 0`, yielding the interval $I_{s_2}^{\epsilon'}$. -/
theorem exists_approx_exponential_interval_of_continuous [Fintype X] [DecidableEq X] [Nonempty X]
    (p : PMF X) (qStar : ℝ → PMF X) (d : X → X → ℝ) (s₁ s₂Max : ℝ) (f df f'' : ℝ → ℝ)
    (hs₂Max : 0 < s₂Max) (hp : IsStrictlyPositive p)
    (hqCont : ∀ i : X, ContinuousOn (fun s₂ ↦ (qStar s₂ i).toReal) (Set.Icc 0 s₂Max))
    (hqPos : ∀ s₂ ∈ Set.Icc 0 s₂Max, IsStrictlyPositive (qStar s₂))
    (hD : IsUnit (distMatrix d s₁).det)
    (hf''_cont : ContinuousOn f'' (Set.Ioi 0)) (hf''_nonneg : ∀ t > 0, 0 ≤ f'' t) :
    ∃ ε' ∈ Set.Ioo 0 s₂Max, ∀ s₂ ∈ Set.Icc 0 (s₂Max - ε'),
      (∀ i, cFactor (fun x ↦ (p x).toReal) (fun i ↦ (qStar s₂ i).toReal)
        (fun i ↦ (qStar s₂ i).toReal) d s₁ s₂ f df i ≤ 1) →
      ∀ θa : ℂ,
        (∃ v ≠ 0,
          (jacobianApprox (fun x ↦ (p x).toReal) (fun i ↦ (qStar s₂ i).toReal) d s₁ s₂ f df
            (fDivSecondPartial f'' (fun x ↦ (p x).toReal) (fun i ↦ (qStar s₂ i).toReal))).map
            Complex.ofReal *ᵥ v = θa • v) →
        θa.im = 0 ∧ 0 ≤ θa.re ∧ θa.re < 1 := by
  have hne : (Set.Icc (0 : ℝ) s₂Max).Nonempty := ⟨0, le_rfl, hs₂Max.le⟩
  have hmin_ex : ∀ i : X, ∃ m > 0, ∀ s₂ ∈ Set.Icc 0 s₂Max, m ≤ (qStar s₂ i).toReal := fun i ↦ by
    obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn hne (hqCont i)
    exact ⟨(qStar s₀ i).toReal, (hqPos s₀ hs₀_mem).toReal_pos i, fun s₂ hs₂ ↦ hs₀_min hs₂⟩
  choose m hm_pos hm_le using hmin_ex
  let qMin : ℝ := Finset.univ.inf' Finset.univ_nonempty m
  have hqMin_pos : 0 < qMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hm_pos i
  have hqMin_le : ∀ s₂ ∈ Set.Icc 0 s₂Max, ∀ i : X, qMin ≤ (qStar s₂ i).toReal :=
    fun s₂ hs₂ i ↦ (Finset.inf'_le m (Finset.mem_univ i)).trans (hm_le i s₂ hs₂)
  exact exists_approx_exponential_interval p qStar d s₁ s₂Max qMin f df f'' hs₂Max hp hqMin_pos
    hqMin_le hD hf''_cont hf''_nonneg

end Papers.arxiv_2305_04604
end
