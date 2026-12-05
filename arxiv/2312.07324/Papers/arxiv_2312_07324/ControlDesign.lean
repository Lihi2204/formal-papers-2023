module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Sébastien Brouillon, Andrea Martin,
   John Lygeros, Florian Dörfler, Giancarlo Ferrari Trecate, "Distributionally robust
   infinite-horizon control: from a pool of samples to the design of dependable controllers",
   arXiv:2312.07324, https://arxiv.org/abs/2312.07324. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07324.Defs
public import Papers.arxiv_2312_07324.SLS
public import Papers.arxiv_2312_07324.SLSController
public import Papers.arxiv_2312_07324.LinearDRO
public import Papers.arxiv_2312_07324.ShadowCost
public import Papers.arxiv_2312_07324.QuadraticDRO

/-!
# Distributionally Robust Infinite-Horizon Control Synthesis (`arXiv:2312.07324`)

Formalizes Lemma 5 (`lem:drinc_cost`, Eq. (21)), Theorem 7 (`thm:drinc`, Eq. (23)), and the
Section 4 double-integrator benchmark witness of Brouillon et al. (`arXiv:2312.07324`) under
standard Lean axioms inside `namespace Papers.arxiv_2312_07324`:

* **Lemma 5 (`lem:drinc_cost`, Eq. (21))**: Schur-complement LMI epigraph `QuadCostLMIFeasible`,
  exact minimization over `Q ⪰ Φᵀ D Φ` (`lemma5_quadRisk_eq_sInf_Q`), continuity squeeze as
  `η → 0` on bounded supports (`lemma5_tendsto_quadRisk_add_abs_eta`), combined value equality
  (`lemma5_drinc_cost_eq`), and argmin equivalence (`lemma5_argmin_equiv`).
* **Theorem 7 (`thm:drinc`, Eq. (23))**: full DRInC SDP feasibility predicate `DRInCSDPFeasible`,
  achievability, joint/individual CVaR safety, and risk upper bound
  (`thm7_drinc_achievable_safe_and_bound`), Proposition 8 controller realization link
  (`thm7_drinc_controller_realization`), global optimality under the strict eigenvalue condition
  `maxEigenvalue (ΦStarᵀ D ΦStar) < lamStar` (`thm7_drinc_global_optimality`), and unconditional
  global optimality in the Proposition 2 small-`ε` regime
  (`thm7_drinc_global_optimality_of_avgBoundarySqDist`).
* **Section 4 double-integrator witness (`exists_doubleIntegrator_drinc_witness`)**: joint
  non-vacuity certificate on the exact discrete-time double integrator (`A, B, C, D`, `T = 3`,
  `γ = 1/10`, Section 4 state safety box) demonstrating simultaneous FIR achievability, bounded
  full-dimensional polyhedral support, Proposition 2 radius bound, CVaR safety, and strict-gap
  DRInC SDP feasibility.
-/

open scoped ENNReal Filter Matrix MatrixOrder RealInnerProductSpace Topology
open Filter MeasureTheory ProbabilityTheory Optimization

public section

namespace Papers.arxiv_2312_07324

section Helpers

private lemma norm_sq_euclidean {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖ξ‖ ^ 2 = ξ.ofLp ⬝ᵥ ξ.ofLp := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

private lemma transpose_mulVec_dotProduct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose Aᵀ u, Matrix.transpose_transpose]

private lemma quadForm_transpose_mul_mul {p d : ℕ} (D : Matrix (Fin p) (Fin p) ℝ)
    (Φ : Matrix (Fin p) (Fin d) ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ (Φᵀ * D * Φ) *ᵥ x = (Φ *ᵥ x) ⬝ᵥ D *ᵥ (Φ *ᵥ x) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_comm, transpose_mulVec_dotProduct, dotProduct_comm]

/-- Symmetry/Hermitianness of the congruence `Φᵀ * D * Φ` when `D.IsHermitian`. -/
theorem isHermitian_transpose_mul_mul {p d : ℕ} {D : Matrix (Fin p) (Fin p) ℝ}
    (hD : D.IsHermitian) (Φ : Matrix (Fin p) (Fin d) ℝ) :
    (Φᵀ * D * Φ).IsHermitian := by
  refine isHermitian_of_isSymm ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hD.isSymm.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of the congruence `Φᵀ * D * Φ` when `D.PosSemidef`. -/
theorem posSemidef_transpose_mul_mul {p d : ℕ} {D : Matrix (Fin p) (Fin p) ℝ}
    (hD : D.PosSemidef) (Φ : Matrix (Fin p) (Fin d) ℝ) :
    (Φᵀ * D * Φ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_transpose_mul_mul hD.isHermitian Φ, fun x ↦ ?_⟩
  rw [star_trivial, quadForm_transpose_mul_mul]
  simpa using hD.dotProduct_mulVec_nonneg (Φ *ᵥ x)

private lemma wassersteinBall_eq_transportAmbiguityBall {nH d N : ℕ}
    (H : Matrix (Fin nH) (Fin d) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 ≤ ε) :
    transportAmbiguityBall
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2 ^ (2 : ℝ))
        (polyhedralSupport H h) (empiricalNoiseMeasure ξHat) ε =
      wassersteinBall H h ξHat ε := by
  have hball := transportAmbiguityBall_edist_rpow_eq_wassersteinAmbiguityBall
    (Ξ := EuclideanSpace ℝ (Fin d)) (p := 2) (by norm_num) (by simp)
    (polyhedralSupport H h) (empiricalNoiseMeasure ξHat) hε
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num,
    show ε ^ (2⁻¹ : ℝ) = Real.sqrt ε by rw [Real.sqrt_eq_rpow, one_div]] at hball
  rwa [← wassersteinBall_def] at hball

private lemma quadForm_convex_comb {p d : ℕ} {D : Matrix (Fin p) (Fin p) ℝ}
    (hD : D.PosSemidef) (Φ₀ Φ₁ : Matrix (Fin p) (Fin d) ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (x : Fin d → ℝ) :
    x ⬝ᵥ (((1 - t) • Φ₀ + t • Φ₁)ᵀ * D * ((1 - t) • Φ₀ + t • Φ₁)) *ᵥ x ≤
      (1 - t) * (x ⬝ᵥ (Φ₀ᵀ * D * Φ₀) *ᵥ x) + t * (x ⬝ᵥ (Φ₁ᵀ * D * Φ₁) *ᵥ x) := by
  rw [quadForm_transpose_mul_mul, quadForm_transpose_mul_mul, quadForm_transpose_mul_mul]
  set v₀ : Fin p → ℝ := Φ₀ *ᵥ x
  set v₁ : Fin p → ℝ := Φ₁ *ᵥ x
  have hlin : ((1 - t) • Φ₀ + t • Φ₁) *ᵥ x = (1 - t) • v₀ + t • v₁ := by
    simp [v₀, v₁, Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [hlin]
  have hsym : v₀ ⬝ᵥ D *ᵥ v₁ = v₁ ⬝ᵥ D *ᵥ v₀ := by
    rw [← transpose_mulVec_dotProduct D, hD.isHermitian.isSymm.eq, dotProduct_comm]
  have hdiff_nn : 0 ≤ (1 - t) * t * ((v₀ - v₁) ⬝ᵥ D *ᵥ (v₀ - v₁)) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1) ht0)
      (by simpa using hD.dotProduct_mulVec_nonneg (v₀ - v₁))
  have hid : (1 - t) * (v₀ ⬝ᵥ D *ᵥ v₀) + t * (v₁ ⬝ᵥ D *ᵥ v₁) -
      ((1 - t) • v₀ + t • v₁) ⬝ᵥ D *ᵥ ((1 - t) • v₀ + t • v₁) =
      (1 - t) * t * ((v₀ - v₁) ⬝ᵥ D *ᵥ (v₀ - v₁)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
    ring
  linarith

private def firConvComb {n m p T : ℕ} (t : ℝ)
    (Φ₀ Φ₁ : FIRSystemResponse n m p T) : FIRSystemResponse n m p T where
  phiXW k := (1 - t) • Φ₀.phiXW k + t • Φ₁.phiXW k
  phiXV k := (1 - t) • Φ₀.phiXV k + t • Φ₁.phiXV k
  phiUW k := (1 - t) • Φ₀.phiUW k + t • Φ₁.phiUW k
  phiUV k := (1 - t) • Φ₀.phiUV k + t • Φ₁.phiUV k

private lemma firConvComb_toMatrix {n m p T : ℕ} (t : ℝ)
    (Φ₀ Φ₁ : FIRSystemResponse n m p T) :
    (firConvComb t Φ₀ Φ₁).toMatrix = (1 - t) • Φ₀.toMatrix + t • Φ₁.toMatrix := by
  ext r c
  rw [FIRSystemResponse.toMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    FIRSystemResponse.toMatrix_apply, FIRSystemResponse.toMatrix_apply]
  cases h1 : (stateInputEquiv n m).symm r with
  | inl i =>
      cases h2 : (noiseWindowEquiv n p T).symm c with
      | inl kj => rcases kj with ⟨k, j⟩; simp [firConvComb]
      | inr kj => rcases kj with ⟨k, j⟩; simp [firConvComb]
  | inr i =>
      cases h2 : (noiseWindowEquiv n p T).symm c with
      | inl kj => rcases kj with ⟨k, j⟩; simp [firConvComb]
      | inr kj => rcases kj with ⟨k, j⟩; simp [firConvComb]

private lemma coeffAt_convComb {r c T : ℕ} (t : ℝ)
    (M₀ M₁ : Fin (T + 1) → Matrix (Fin r) (Fin c) ℝ) (k : ℕ) :
    coeffAt (fun j ↦ (1 - t) • M₀ j + t • M₁ j) k =
      (1 - t) • coeffAt M₀ k + t • coeffAt M₁ k := by
  by_cases hk : k ≤ T
  · simp [hk]
  · have hgt : T < k := Nat.lt_of_not_ge hk
    simp [hgt]

private lemma isMatrixAchievable_firConvComb {n m p T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {Φ₀ Φ₁ : FIRSystemResponse n m p T} (h₀ : Φ₀.IsMatrixAchievable A B C)
    (h₁ : Φ₁.IsMatrixAchievable A B C) (t : ℝ) :
    (firConvComb t Φ₀ Φ₁).IsMatrixAchievable A B C := by
  rw [prop9_matrixAchievable_iff_coeffAchievable] at h₀ h₁ ⊢
  rcases h₀ with ⟨⟨hxw0₀, hxv0₀, huw0₀⟩, ⟨hxw1₀, hxv1₀, huw1₀⟩, hrec₀⟩
  rcases h₁ with ⟨⟨hxw0₁, hxv0₁, huw0₁⟩, ⟨hxw1₁, hxv1₁, huw1₁⟩, hrec₁⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun k hk1 hkT ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [firConvComb, hxw0₀, hxw0₁]
  · simp [firConvComb, hxv0₀, hxv0₁]
  · simp [firConvComb, huw0₀, huw0₁]
  · change coeffAt (fun j ↦ (1 - t) • Φ₀.phiXW j + t • Φ₁.phiXW j) 1 = 1
    rw [coeffAt_convComb, hxw1₀, hxw1₁, ← add_smul]
    simp
  · change coeffAt (fun j ↦ (1 - t) • Φ₀.phiXV j + t • Φ₁.phiXV j) 1 =
      B * ((1 - t) • Φ₀.phiUV 0 + t • Φ₁.phiUV 0)
    rw [coeffAt_convComb, hxv1₀, hxv1₁, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  · change coeffAt (fun j ↦ (1 - t) • Φ₀.phiUW j + t • Φ₁.phiUW j) 1 =
      ((1 - t) • Φ₀.phiUV 0 + t • Φ₁.phiUV 0) * C
    rw [coeffAt_convComb, huw1₀, huw1₁, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
  · change coeffAt (fun j ↦ (1 - t) • Φ₀.phiXW j + t • Φ₁.phiXW j) (k + 1) = _
    rw [coeffAt_convComb, (hrec₀ k hk1 hkT).1, (hrec₁ k hk1 hkT).1]
    simp only [firConvComb, Matrix.mul_add, Matrix.mul_smul, smul_add]
    abel
  · change coeffAt (fun j ↦ (1 - t) • Φ₀.phiXV j + t • Φ₁.phiXV j) (k + 1) = _
    rw [coeffAt_convComb, (hrec₀ k hk1 hkT).2.1, (hrec₁ k hk1 hkT).2.1]
    simp only [firConvComb, Matrix.mul_add, Matrix.mul_smul, smul_add]
    abel
  · change coeffAt (fun j ↦ (1 - t) • Φ₀.phiXW j + t • Φ₁.phiXW j) (k + 1) = _
    rw [coeffAt_convComb, (hrec₀ k hk1 hkT).2.2.1, (hrec₁ k hk1 hkT).2.2.1]
    simp only [firConvComb, Matrix.add_mul, Matrix.smul_mul, smul_add]
    abel
  · change coeffAt (fun j ↦ (1 - t) • Φ₀.phiUW j + t • Φ₁.phiUW j) (k + 1) = _
    rw [coeffAt_convComb, (hrec₀ k hk1 hkT).2.2.2, (hrec₁ k hk1 hkT).2.2.2]
    simp only [firConvComb, Matrix.add_mul, Matrix.smul_mul, smul_add]
    abel

private lemma continuous_finset_sup' {ι X : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
      simp_rw [Finset.sup'_cons ht]
      exact (hf a (Finset.mem_cons_self a t)).sup
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma jointSafetyLoss_integrable_of_mem_wassersteinBall {nH d N p J : ℕ}
    (hN : 0 < N) (hJ : 0 < J) {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 ≤ ε)
    {G : Fin J → Fin p → ℝ} {g : Fin J → ℝ} (Φ : Matrix (Fin p) (Fin d) ℝ)
    {Q : Measure (EuclideanSpace ℝ (Fin d))} (hQ : Q ∈ wassersteinBall H h ξHat ε) :
    Integrable (jointSafetyLoss hJ G g Φ) Q := by
  have hcont : Continuous (jointSafetyLoss hJ G g Φ) := by
    have heq : jointSafetyLoss hJ G g Φ = fun ξ ↦
        Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
          (fun j : Fin J ↦ G j ⬝ᵥ (Φ *ᵥ ξ.ofLp) - g j) :=
      rfl
    rw [heq]
    refine continuous_finset_sup' _ fun j _ ↦ ?_
    have hcont_ofLp : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp) :=
      PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)
    have hcont_mul : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Φ *ᵥ ξ.ofLp) :=
      (Matrix.mulVecLin Φ).continuous_of_finiteDimensional.comp hcont_ofLp
    have hcont_dot : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ G j ⬝ᵥ (Φ *ᵥ ξ.ofLp)) := by
      simpa [dotProduct] using continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul ((continuous_apply k).comp hcont_mul)
    exact hcont_dot.sub continuous_const
  let C₁ : ℝ := ∑ j : Fin J, (|g j| + ∑ k : Fin d, |(Φᵀ *ᵥ G j) k|)
  let C₂ : ℝ := ∑ j : Fin J, ∑ k : Fin d, |(Φᵀ *ᵥ G j) k|
  refine integrable_of_mem_wassersteinBall_of_quadGrowth hN hε hQ hcont.measurable
    (C₁ := C₁) (C₂ := C₂) fun ξ _ ↦ ?_
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
    (fun j : Fin J ↦ G j ⬝ᵥ (Φ *ᵥ ξ.ofLp) - g j)
  have hval : jointSafetyLoss hJ G g Φ ξ = (Φᵀ *ᵥ G j) ⬝ᵥ ξ.ofLp - g j := by
    rw [jointSafetyLoss_def, hj, transpose_mulVec_dotProduct]
  rw [hval]
  have hdot : |(Φᵀ *ᵥ G j) ⬝ᵥ ξ.ofLp| ≤ (∑ k : Fin d, |(Φᵀ *ᵥ G j) k|) * ‖ξ‖ := calc
    |∑ k : Fin d, (Φᵀ *ᵥ G j) k * ξ.ofLp k| ≤ ∑ k, |(Φᵀ *ᵥ G j) k * ξ.ofLp k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |(Φᵀ *ᵥ G j) k| * ‖ξ‖ := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ k) (abs_nonneg _)
    _ = (∑ k, |(Φᵀ *ᵥ G j) k|) * ‖ξ‖ := by rw [← Finset.sum_mul]
  have hK_le : ∑ k : Fin d, |(Φᵀ *ᵥ G j) k| ≤ C₂ :=
    Finset.single_le_sum (f := fun j' ↦ ∑ k, |(Φᵀ *ᵥ G j') k|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  have hgj_le : |g j| + ∑ k : Fin d, |(Φᵀ *ᵥ G j) k| ≤ C₁ :=
    Finset.single_le_sum (f := fun j' ↦ |g j'| + ∑ k, |(Φᵀ *ᵥ G j') k|)
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (Finset.mem_univ j)
  have hnorm : ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ‖ - 1 / 2)]
  have hK_nn : 0 ≤ ∑ k : Fin d, |(Φᵀ *ᵥ G j) k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have habs_sub : |(Φᵀ *ᵥ G j) ⬝ᵥ ξ.ofLp - g j| ≤ |(Φᵀ *ᵥ G j) ⬝ᵥ ξ.ofLp| + |g j| :=
    abs_sub _ _
  nlinarith [mul_le_mul_of_nonneg_left hnorm hK_nn,
    mul_le_mul_of_nonneg_right hK_le (sq_nonneg ‖ξ‖)]

private lemma jointCVaRSafe_convComb {nH d N p J : ℕ} (hN : 0 < N) (hJ : 0 < J)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 < γ)
    {G : Fin J → Fin p → ℝ} {g : Fin J → ℝ} {Φ₀ Φ₁ : Matrix (Fin p) (Fin d) ℝ}
    (hsafe₀ : JointCVaRSafe H h ξHat ε γ hJ G g Φ₀)
    (hsafe₁ : JointCVaRSafe H h ξHat ε γ hJ G g Φ₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    JointCVaRSafe H h ξHat ε γ hJ G g ((1 - t) • Φ₀ + t • Φ₁) := by
  intro Q hQ
  obtain ⟨hint₀, t₀, ht₀⟩ := hsafe₀ Q hQ
  obtain ⟨hint₁, t₁, ht₁⟩ := hsafe₁ Q hQ
  have := isProbabilityMeasure_of_mem_wassersteinBall hQ
  have hint_t := jointSafetyLoss_integrable_of_mem_wassersteinBall hN hJ hε (G := G) (g := g)
    ((1 - t) • Φ₀ + t • Φ₁) hQ
  refine ⟨hint_t, (1 - t) * t₀ + t * t₁, ?_⟩
  rw [ChanceConstrained.cvarShiftObj_apply] at ht₀ ht₁ ⊢
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d),
      max (jointSafetyLoss hJ G g ((1 - t) • Φ₀ + t • Φ₁) ξ + ((1 - t) * t₀ + t * t₁)) 0 ≤
        (1 - t) * max (jointSafetyLoss hJ G g Φ₀ ξ + t₀) 0 +
          t * max (jointSafetyLoss hJ G g Φ₁ ξ + t₁) 0 := fun ξ ↦ by
    have hf_le : jointSafetyLoss hJ G g ((1 - t) • Φ₀ + t • Φ₁) ξ ≤
        (1 - t) * jointSafetyLoss hJ G g Φ₀ ξ + t * jointSafetyLoss hJ G g Φ₁ ξ := by
      rw [jointSafetyLoss_def]
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have hterm : G j ⬝ᵥ (((1 - t) • Φ₀ + t • Φ₁) *ᵥ ξ.ofLp) - g j =
          (1 - t) * (G j ⬝ᵥ (Φ₀ *ᵥ ξ.ofLp) - g j) + t * (G j ⬝ᵥ (Φ₁ *ᵥ ξ.ofLp) - g j) := by
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
        ring
      rw [hterm]
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun k : Fin J ↦ G k ⬝ᵥ (Φ₀ *ᵥ ξ.ofLp) - g k) (Finset.mem_univ j))
          (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun k : Fin J ↦ G k ⬝ᵥ (Φ₁ *ᵥ ξ.ofLp) - g k) (Finset.mem_univ j)) ht0)
    refine max_le ?_ (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (le_max_right _ _))
      (mul_nonneg ht0 (le_max_right _ _)))
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (jointSafetyLoss hJ G g Φ₀ ξ + t₀) 0)
      (sub_nonneg.mpr ht1)
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (jointSafetyLoss hJ G g Φ₁ ξ + t₁) 0) ht0
    linarith
  have hint_m0 : Integrable (fun ξ ↦ max (jointSafetyLoss hJ G g Φ₀ ξ + t₀) 0) Q :=
    (hint₀.add (integrable_const t₀)).sup (integrable_const 0)
  have hint_m1 : Integrable (fun ξ ↦ max (jointSafetyLoss hJ G g Φ₁ ξ + t₁) 0) Q :=
    (hint₁.add (integrable_const t₁)).sup (integrable_const 0)
  have hint_mt : Integrable
      (fun ξ ↦ max (jointSafetyLoss hJ G g ((1 - t) • Φ₀ + t • Φ₁) ξ + ((1 - t) * t₀ + t * t₁)) 0)
      Q :=
    (hint_t.add (integrable_const _)).sup (integrable_const 0)
  have hint_le : ∫ ξ, max (jointSafetyLoss hJ G g ((1 - t) • Φ₀ + t • Φ₁) ξ +
        ((1 - t) * t₀ + t * t₁)) 0 ∂Q ≤
      (1 - t) * (∫ ξ, max (jointSafetyLoss hJ G g Φ₀ ξ + t₀) 0 ∂Q) +
        t * (∫ ξ, max (jointSafetyLoss hJ G g Φ₁ ξ + t₁) 0 ∂Q) := by
    calc ∫ ξ, max (jointSafetyLoss hJ G g ((1 - t) • Φ₀ + t • Φ₁) ξ +
            ((1 - t) * t₀ + t * t₁)) 0 ∂Q
        ≤ ∫ ξ, ((1 - t) * max (jointSafetyLoss hJ G g Φ₀ ξ + t₀) 0 +
            t * max (jointSafetyLoss hJ G g Φ₁ ξ + t₁) 0) ∂Q :=
          integral_mono hint_mt ((hint_m0.const_mul (1 - t)).add (hint_m1.const_mul t)) hpt
      _ = (1 - t) * (∫ ξ, max (jointSafetyLoss hJ G g Φ₀ ξ + t₀) 0 ∂Q) +
            t * (∫ ξ, max (jointSafetyLoss hJ G g Φ₁ ξ + t₁) 0 ∂Q) := by
          rw [integral_add (hint_m0.const_mul (1 - t)) (hint_m1.const_mul t),
            integral_const_mul, integral_const_mul]
  have hγinv : 0 < γ⁻¹ := inv_pos.mpr hγ
  nlinarith [mul_le_mul_of_nonneg_left hint_le hγinv.le,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) ht₀,
    mul_nonpos_of_nonneg_of_nonpos ht0 ht₁]

end Helpers

section Lemma5

/-- Schur-complement LMI epigraph `[[Q, Φᵀ D^{1/2}], [D^{1/2} Φ, I]] ⪰ 0` for the quadratic cost
matrix `Q ⪰ Φᵀ D Φ` in Lemma 5 (`lem:drinc_cost`, Eq. (21b)). -/
def QuadCostLMIFeasible {p d : ℕ} (D : Matrix (Fin p) (Fin p) ℝ)
    (Φ : Matrix (Fin p) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (Matrix.fromBlocks Q (Φᵀ * (CFC.sqrt D)ᵀ) (CFC.sqrt D * Φ)
    (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef

/-- Definitional unfolding of `QuadCostLMIFeasible`. -/
theorem quadCostLMIFeasible_def {p d : ℕ} (D : Matrix (Fin p) (Fin p) ℝ)
    (Φ : Matrix (Fin p) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    QuadCostLMIFeasible D Φ Q =
      (Matrix.fromBlocks Q (Φᵀ * (CFC.sqrt D)ᵀ) (CFC.sqrt D * Φ)
        (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := by
  simp only [QuadCostLMIFeasible]

/-- Characterization of `QuadCostLMIFeasible`. -/
@[simp]
theorem quadCostLMIFeasible_iff {p d : ℕ} {D : Matrix (Fin p) (Fin p) ℝ}
    {Φ : Matrix (Fin p) (Fin d) ℝ} {Q : Matrix (Fin d) (Fin d) ℝ} :
    QuadCostLMIFeasible D Φ Q ↔
      (Matrix.fromBlocks Q (Φᵀ * (CFC.sqrt D)ᵀ) (CFC.sqrt D * Φ)
        (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef :=
  Iff.rfl

/-- Schur-complement characterization of `QuadCostLMIFeasible`: for `D.PosSemidef`, the block LMI
of Eq. (21b) holds if and only if `Q` is symmetric and `Q - Φᵀ * D * Φ` is positive semidefinite. -/
theorem quadCostLMIFeasible_iff_posSemidef_sub {p d : ℕ} {D : Matrix (Fin p) (Fin p) ℝ}
    (hD : D.PosSemidef) (Φ : Matrix (Fin p) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    QuadCostLMIFeasible D Φ Q ↔ Q.IsSymm ∧ (Q - Φᵀ * D * Φ).PosSemidef := by
  have hR_psd : (CFC.sqrt D).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)
  have hR_symm : (CFC.sqrt D).IsSymm := hR_psd.isHermitian.isSymm
  have hRR : (CFC.sqrt D)ᵀ * CFC.sqrt D = D := by
    simpa [hR_symm.eq] using hD.sqrt_mul_transpose_sqrt
  have hB : (CFC.sqrt D * Φ)ᵀ = Φᵀ * (CFC.sqrt D)ᵀ := Matrix.transpose_mul (CFC.sqrt D) Φ
  have hBB : (CFC.sqrt D * Φ)ᵀ * (CFC.sqrt D * Φ) = Φᵀ * D * Φ := by
    rw [hB, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt D)ᵀ, hRR, ← Matrix.mul_assoc]
  rw [quadCostLMIFeasible_iff, ← hB, posSemidef_fromBlocks_bottomOne_iff (CFC.sqrt D * Φ), hBB]

/-- **Lemma 5 (Part 1, Eq. (21))**: minimizing `quadRisk H h ξHat ε Q` over `QuadCostLMIFeasible`
recovers `quadRisk H h ξHat ε (Φᵀ * D * Φ)`, attained at `Q = Φᵀ * D * Φ`. -/
theorem lemma5_quadRisk_eq_sInf_Q {nH d N p : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 ≤ ε) {D : Matrix (Fin p) (Fin p) ℝ} (hD : D.PosSemidef)
    (Φ : Matrix (Fin p) (Fin d) ℝ) :
    let S : Set ℝ := {v | ∃ Q, QuadCostLMIFeasible D Φ Q ∧ v = quadRisk H h ξHat ε Q}
    quadRisk H h ξHat ε (Φᵀ * D * Φ) = sInf S ∧
      IsLeast S (quadRisk H h ξHat ε (Φᵀ * D * Φ)) := by
  intro S
  have hM_psd : (Φᵀ * D * Φ).PosSemidef := posSemidef_transpose_mul_mul hD Φ
  have hmem : quadRisk H h ξHat ε (Φᵀ * D * Φ) ∈ S := by
    refine ⟨Φᵀ * D * Φ, (quadCostLMIFeasible_iff_posSemidef_sub hD Φ _).mpr ?_, rfl⟩
    refine ⟨hM_psd.isHermitian.isSymm, ?_⟩
    rw [sub_self]
    exact Matrix.PosSemidef.zero
  have hlb : ∀ v ∈ S, quadRisk H h ξHat ε (Φᵀ * D * Φ) ≤ v := by
    rintro _ ⟨Q, hQ, rfl⟩
    have hsub := ((quadCostLMIFeasible_iff_posSemidef_sub hD Φ Q).mp hQ).2
    refine quadRisk_le_quadRisk_of_le hN hξ hε fun ξ ↦ ?_
    have hnn := hsub.dotProduct_mulVec_nonneg ξ
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnn
    linarith
  have hleast : IsLeast S (quadRisk H h ξHat ε (Φᵀ * D * Φ)) := ⟨hmem, hlb⟩
  exact ⟨hleast.csInf_eq.symm, hleast⟩

/-- **Lemma 5 (Part 2, Appendix F squeeze inequality)**: on a bounded polyhedral support `Ξ`,
`quadRisk H h ξHat ε (Q + |η| • 1)` converges to `quadRisk H h ξHat ε Q` as `η → 0`. -/
theorem lemma5_tendsto_quadRisk_add_abs_eta {nH d N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : Bornology.IsBounded (polyhedralSupport H h))
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun η : ℝ ↦ quadRisk H h ξHat ε (Q + |η| • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (𝓝 0) (𝓝 (quadRisk H h ξHat ε Q)) := by
  obtain ⟨R', hR'⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R' 0
  have hR_nn : 0 ≤ R := le_max_right R' 0
  have hR_bd : ∀ ξ ∈ polyhedralSupport H h, ‖ξ‖ ^ 2 ≤ R ^ 2 := fun ξ hξm ↦ by
    have hle : ‖ξ‖ ≤ R := by
      have h0 : ‖ξ‖ ≤ R' := by simpa [Metric.mem_closedBall, dist_zero_right] using hR' hξm
      exact h0.trans (le_max_left R' 0)
    exact pow_le_pow_left₀ (norm_nonneg ξ) hle 2
  have hlow : ∀ η : ℝ,
      quadRisk H h ξHat ε Q ≤ quadRisk H h ξHat ε (Q + |η| • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    intro η
    refine quadRisk_le_quadRisk_of_le hN hξ hε fun ξ ↦ ?_
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have hnn : 0 ≤ |η| * (ξ ⬝ᵥ ξ) :=
      mul_nonneg (abs_nonneg η) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    linarith
  have hhigh : ∀ η : ℝ,
      quadRisk H h ξHat ε (Q + |η| • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤
        quadRisk H h ξHat ε Q + |η| * R ^ 2 := by
    intro η
    rw [quadRisk_def]
    refine csSup_le ((wassersteinBall_nonempty hN hξ hε).image _) ?_
    rintro _ ⟨Q', hQ', rfl⟩
    have := isProbabilityMeasure_of_mem_wassersteinBall hQ'
    have hintQ : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp) Q' :=
      integrable_of_mem_wassersteinBall_of_quadGrowth hN hε hQ' (measurable_quadForm Q)
        (C₁ := 0) (C₂ := ∑ i, ∑ j, |Q i j|)
        (fun ξ _ ↦ by simpa using quadForm_abs_le_opNorm_norm_sq Q ξ)
    have hintI : Integrable
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp ⬝ᵥ ((|η| • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
          ξ.ofLp)) Q' :=
      integrable_of_mem_wassersteinBall_of_quadGrowth hN hε hQ'
        (measurable_quadForm (|η| • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (C₁ := 0) (C₂ := ∑ i, ∑ j, |(|η| • (1 : Matrix (Fin d) (Fin d) ℝ)) i j|)
        (fun ξ _ ↦ by
          simpa using quadForm_abs_le_opNorm_norm_sq (|η| • (1 : Matrix (Fin d) (Fin d) ℝ)) ξ)
    have hsplit : (∫ ξ, ξ.ofLp ⬝ᵥ (Q + |η| • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ.ofLp ∂Q') =
        (∫ ξ, ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp ∂Q') +
          ∫ ξ, ξ.ofLp ⬝ᵥ ((|η| • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ.ofLp) ∂Q' := by
      have hcongr : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
            ξ.ofLp ⬝ᵥ (Q + |η| • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ.ofLp) =
          fun ξ ↦ ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp +
            ξ.ofLp ⬝ᵥ ((|η| • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ.ofLp) := by
        ext ξ
        simp [Matrix.add_mulVec, dotProduct_add]
      rw [hcongr, integral_add hintQ hintI]
    have hQ_le : ∫ ξ, ξ.ofLp ⬝ᵥ Q *ᵥ ξ.ofLp ∂Q' ≤ quadRisk H h ξHat ε Q :=
      le_csSup (bddAbove_quadRisk_set hN ξHat hε Q) ⟨Q', hQ', rfl⟩
    have hI_le : ∫ ξ, ξ.ofLp ⬝ᵥ ((|η| • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ.ofLp) ∂Q' ≤
        |η| * R ^ 2 := by
      have hae : ∀ᵐ ξ ∂Q',
          ξ.ofLp ⬝ᵥ ((|η| • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ.ofLp) ≤ |η| * R ^ 2 := by
        filter_upwards [ae_mem_of_mem_wassersteinBall hQ'] with ξ hξm
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
          ← norm_sq_euclidean]
        exact mul_le_mul_of_nonneg_left (hR_bd ξ hξm) (abs_nonneg η)
      exact (integral_mono_ae hintI (integrable_const (|η| * R ^ 2)) hae).trans_eq (by simp)
    linarith
  have htend_hi : Tendsto (fun η : ℝ ↦ quadRisk H h ξHat ε Q + |η| * R ^ 2)
      (𝓝 0) (𝓝 (quadRisk H h ξHat ε Q)) := by
    have h0 : Tendsto (fun η : ℝ ↦ quadRisk H h ξHat ε Q + |η| * R ^ 2)
        (𝓝 0) (𝓝 (quadRisk H h ξHat ε Q + |(0 : ℝ)| * R ^ 2)) :=
      tendsto_const_nhds.add ((continuous_abs.tendsto 0).mul tendsto_const_nhds)
    simpa using h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_hi hlow hhigh

/-- **Lemma 5 (`lem:drinc_cost`, Eq. (21), combined value equality)**: on a bounded polyhedral
support `Ξ`, `quadRisk H h ξHat ε (Φᵀ * D * Φ)` equals the attained infimum of
`lim_{η → 0} quadRisk H h ξHat ε (Q + |η| • 1)` over all `Q` satisfying `QuadCostLMIFeasible`. -/
theorem lemma5_drinc_cost_eq {nH d N p : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin d) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin d)} (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : Bornology.IsBounded (polyhedralSupport H h))
    {D : Matrix (Fin p) (Fin p) ℝ} (hD : D.PosSemidef) (Φ : Matrix (Fin p) (Fin d) ℝ) :
    let S : Set ℝ := {v | ∃ Q, QuadCostLMIFeasible D Φ Q ∧
      Tendsto (fun η : ℝ ↦ quadRisk H h ξHat ε (Q + |η| • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (𝓝 0) (𝓝 v)}
    quadRisk H h ξHat ε (Φᵀ * D * Φ) = sInf S ∧
      IsLeast S (quadRisk H h ξHat ε (Φᵀ * D * Φ)) := by
  intro S
  have hS_eq : S = {v | ∃ Q, QuadCostLMIFeasible D Φ Q ∧ v = quadRisk H h ξHat ε Q} := by
    ext v
    constructor
    · rintro ⟨Q, hQ, hv⟩
      exact ⟨Q, hQ, tendsto_nhds_unique hv
        (lemma5_tendsto_quadRisk_add_abs_eta hN hξ hε hb Q)⟩
    · rintro ⟨Q, hQ, rfl⟩
      exact ⟨Q, hQ, lemma5_tendsto_quadRisk_add_abs_eta hN hξ hε hb Q⟩
  rw [hS_eq]
  exact lemma5_quadRisk_eq_sInf_Q hN hξ hε hD Φ

/-- **Lemma 5 (`lem:drinc_cost`, Eq. (21), argmin equivalence)**: over any feasible family `ℱ` of
FIR system responses, `ΦStar` minimizes `quadRisk H h ξHat ε (Φᵀ * D * Φ)` if and only if
`ΦStar` together with some `QStar` satisfying `QuadCostLMIFeasible` minimizes
`lim_{η → 0} quadRisk H h ξHat ε (Q + |η| • 1)`. -/
theorem lemma5_argmin_equiv {n m p T nH N : ℕ} (hN : 0 < N)
    {H : Matrix (Fin nH) (Fin ((n + p) * (T + 1))) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin ((n + p) * (T + 1)))}
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : Bornology.IsBounded (polyhedralSupport H h))
    {D : Matrix (Fin (n + m)) (Fin (n + m)) ℝ} (hD : D.PosSemidef)
    (ℱ : Set (FIRSystemResponse n m p T)) (ΦStar : FIRSystemResponse n m p T) :
    (ΦStar ∈ ℱ ∧ ∀ Φ ∈ ℱ,
        quadRisk H h ξHat ε (ΦStar.toMatrixᵀ * D * ΦStar.toMatrix) ≤
          quadRisk H h ξHat ε (Φ.toMatrixᵀ * D * Φ.toMatrix)) ↔
      (ΦStar ∈ ℱ ∧ ∃ QStar vStar, QuadCostLMIFeasible D ΦStar.toMatrix QStar ∧
        Tendsto (fun η : ℝ ↦ quadRisk H h ξHat ε (QStar + |η| • 1)) (𝓝 0) (𝓝 vStar) ∧
        ∀ Φ ∈ ℱ, ∀ Q v, QuadCostLMIFeasible D Φ.toMatrix Q →
          Tendsto (fun η : ℝ ↦ quadRisk H h ξHat ε (Q + |η| • 1)) (𝓝 0) (𝓝 v) →
          vStar ≤ v) := by
  constructor
  · rintro ⟨hmem, hopt⟩
    have hM_feas : QuadCostLMIFeasible D ΦStar.toMatrix
        (ΦStar.toMatrixᵀ * D * ΦStar.toMatrix) := by
      refine (quadCostLMIFeasible_iff_posSemidef_sub hD _ _).mpr ?_
      refine ⟨(posSemidef_transpose_mul_mul hD ΦStar.toMatrix).isHermitian.isSymm, ?_⟩
      rw [sub_self]
      exact Matrix.PosSemidef.zero
    refine ⟨hmem, ΦStar.toMatrixᵀ * D * ΦStar.toMatrix,
      quadRisk H h ξHat ε (ΦStar.toMatrixᵀ * D * ΦStar.toMatrix), hM_feas,
      lemma5_tendsto_quadRisk_add_abs_eta hN hξ hε hb _, fun Φ hΦ Q v hQ hv ↦ ?_⟩
    have hleast := (lemma5_drinc_cost_eq hN hξ hε hb hD Φ.toMatrix).2
    exact (hopt Φ hΦ).trans (hleast.2 ⟨Q, hQ, hv⟩)
  · rintro ⟨hmem, QStar, vStar, hQStar, hvStar, hopt⟩
    refine ⟨hmem, fun Φ hΦ ↦ ?_⟩
    have hleastStar := (lemma5_drinc_cost_eq hN hξ hε hb hD ΦStar.toMatrix).2
    have hM_feas : QuadCostLMIFeasible D Φ.toMatrix (Φ.toMatrixᵀ * D * Φ.toMatrix) := by
      refine (quadCostLMIFeasible_iff_posSemidef_sub hD _ _).mpr ?_
      refine ⟨(posSemidef_transpose_mul_mul hD Φ.toMatrix).isHermitian.isSymm, ?_⟩
      rw [sub_self]
      exact Matrix.PosSemidef.zero
    have hle1 : quadRisk H h ξHat ε (ΦStar.toMatrixᵀ * D * ΦStar.toMatrix) ≤ vStar :=
      hleastStar.2 ⟨QStar, hQStar, hvStar⟩
    have hle2 : vStar ≤ quadRisk H h ξHat ε (Φ.toMatrixᵀ * D * Φ.toMatrix) :=
      hopt Φ hΦ _ _ hM_feas (lemma5_tendsto_quadRisk_add_abs_eta hN hξ hε hb _)
    exact hle1.trans hle2

end Lemma5

section Theorem7

/-- Full DRInC SDP feasibility predicate of Theorem 7 (`thm:drinc`, Eq. (23)), coupling FIR
achievability, quadratic cost LMI epigraph (`QuadCostLMIFeasible`), Lemma 3 quadratic DRO SDP
(`QuadDROSDPFeasible`), and Lemma 6 shared-`(ρ, τ)` CVaR safety LMIs (`SharedCVaRLMIFeasible`). -/
def DRInCSDPFeasible {n m p T nH N J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin (n + m)) (Fin (n + m)) ℝ)
    (H : Matrix (Fin nH) (Fin ((n + p) * (T + 1))) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin ((n + p) * (T + 1)))) (ε γ : ℝ)
    (G : Fin J → Fin (n + m) → ℝ) (g : Fin J → ℝ)
    (Φ : FIRSystemResponse n m p T)
    (Q : Matrix (Fin ((n + p) * (T + 1))) (Fin ((n + p) * (T + 1))) ℝ)
    (lam α : ℝ) (s : Fin N → ℝ) (ψ μ : Fin N → Fin nH → ℝ) : Prop :=
  Φ.IsMatrixAchievable A B C ∧
    QuadCostLMIFeasible D Φ.toMatrix Q ∧
    QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ∧
    SharedCVaRLMIFeasible H h ξHat ε γ Φ.toMatrix G g

/-- Definitional unfolding of `DRInCSDPFeasible`. -/
theorem drincSDPFeasible_def {n m p T nH N J : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin (n + m)) (Fin (n + m)) ℝ)
    (H : Matrix (Fin nH) (Fin ((n + p) * (T + 1))) ℝ) (h : Fin nH → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin ((n + p) * (T + 1)))) (ε γ : ℝ)
    (G : Fin J → Fin (n + m) → ℝ) (g : Fin J → ℝ)
    (Φ : FIRSystemResponse n m p T)
    (Q : Matrix (Fin ((n + p) * (T + 1))) (Fin ((n + p) * (T + 1))) ℝ)
    (lam α : ℝ) (s : Fin N → ℝ) (ψ μ : Fin N → Fin nH → ℝ) :
    DRInCSDPFeasible A B C D H h ξHat ε γ G g Φ Q lam α s ψ μ =
      (Φ.IsMatrixAchievable A B C ∧
        QuadCostLMIFeasible D Φ.toMatrix Q ∧
        QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ∧
        SharedCVaRLMIFeasible H h ξHat ε γ Φ.toMatrix G g) := by
  simp only [DRInCSDPFeasible]

/-- Characterization of `DRInCSDPFeasible`. -/
@[simp]
theorem drincSDPFeasible_iff {n m p T nH N J : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {D : Matrix (Fin (n + m)) (Fin (n + m)) ℝ}
    {H : Matrix (Fin nH) (Fin ((n + p) * (T + 1))) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin ((n + p) * (T + 1)))} {ε γ : ℝ}
    {G : Fin J → Fin (n + m) → ℝ} {g : Fin J → ℝ}
    {Φ : FIRSystemResponse n m p T}
    {Q : Matrix (Fin ((n + p) * (T + 1))) (Fin ((n + p) * (T + 1))) ℝ}
    {lam α : ℝ} {s : Fin N → ℝ} {ψ μ : Fin N → Fin nH → ℝ} :
    DRInCSDPFeasible A B C D H h ξHat ε γ G g Φ Q lam α s ψ μ ↔
      Φ.IsMatrixAchievable A B C ∧
        QuadCostLMIFeasible D Φ.toMatrix Q ∧
        QuadDROSDPFeasible H h ξHat Q lam α s ψ μ ∧
        SharedCVaRLMIFeasible H h ξHat ε γ Φ.toMatrix G g :=
  Iff.rfl

/-- **Theorem 7 (`thm:drinc`, Part 1: achievability, CVaR safety, and risk upper bound)**:
every feasible tuple of the DRInC SDP Eq. (23) yields a Laurent- and matrix-achievable FIR
closed-loop map satisfying both joint and individual distributionally robust CVaR safety
constraints, with worst-case quadratic risk upper-bounded by the SDP objective. -/
theorem thm7_drinc_achievable_safe_and_bound {n m p T nH N J : ℕ} (hN : 0 < N) (hJ : 0 < J)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {D : Matrix (Fin (n + m)) (Fin (n + m)) ℝ} (hD : D.PosSemidef)
    {H : Matrix (Fin nH) (Fin ((n + p) * (T + 1))) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin ((n + p) * (T + 1)))}
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h) {ε γ : ℝ} (hε : 0 < ε)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {G : Fin J → Fin (n + m) → ℝ} {g : Fin J → ℝ}
    {Φ : FIRSystemResponse n m p T}
    {Q : Matrix (Fin ((n + p) * (T + 1))) (Fin ((n + p) * (T + 1))) ℝ}
    {lam α : ℝ} {s : Fin N → ℝ} {ψ μ : Fin N → Fin nH → ℝ}
    (hfeas : DRInCSDPFeasible A B C D H h ξHat ε γ G g Φ Q lam α s ψ μ) :
    (Φ.IsLaurentAchievable A B C ∧ Φ.IsMatrixAchievable A B C) ∧
      JointCVaRSafe H h ξHat ε γ hJ G g Φ.toMatrix ∧
      IndividualCVaRSafe H h ξHat ε γ G g Φ.toMatrix ∧
      quadRisk H h ξHat ε (Φ.toMatrixᵀ * D * Φ.toMatrix) ≤
        lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i := by
  rcases drincSDPFeasible_iff.mp hfeas with ⟨hach, hQ, hsdp, hcvar⟩
  refine ⟨⟨(prop9_laurentAchievable_iff_matrixAchievable A B C Φ).mpr hach, hach⟩,
    (lemma6_jointCVaRSafe_iff_sharedLMI hN hJ hξ hε hγ G g Φ.toMatrix).mpr hcvar,
    lemma6_sharedLMI_implies_individualCVaRSafe hN hJ hξ hε hγ hcvar, ?_⟩
  have hle_Q : quadRisk H h ξHat ε (Φ.toMatrixᵀ * D * Φ.toMatrix) ≤ quadRisk H h ξHat ε Q :=
    (lemma5_quadRisk_eq_sInf_Q hN hξ hε.le hD Φ.toMatrix).2.2 ⟨Q, hQ, rfl⟩
  exact hle_Q.trans (lemma3_quadRisk_le_obj_of_sdpFeasible hN hξ hε.le hsdp)

/-- **Theorem 7 (`thm:drinc`, Proposition 8 controller link)**: for `1 ≤ T`, any `DRInCSDPFeasible`
FIR response `Φ` is realized in closed loop for all `t ≥ T` by the state-space controller
`(controllerAK, controllerBK, controllerCK)` of Proposition 8 (Eq. (24)). -/
theorem thm7_drinc_controller_realization {n m p T nH N J : ℕ} (hT : 1 ≤ T)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {D : Matrix (Fin (n + m)) (Fin (n + m)) ℝ}
    {H : Matrix (Fin nH) (Fin ((n + p) * (T + 1))) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin ((n + p) * (T + 1)))} {ε γ : ℝ}
    {G : Fin J → Fin (n + m) → ℝ} {g : Fin J → ℝ}
    {Φ : FIRSystemResponse n m p T}
    {Q : Matrix (Fin ((n + p) * (T + 1))) (Fin ((n + p) * (T + 1))) ℝ}
    {lam α : ℝ} {s : Fin N → ℝ} {ψ μ : Fin N → Fin nH → ℝ}
    (hfeas : DRInCSDPFeasible A B C D H h ξHat ε γ G g Φ Q lam α s ψ μ)
    (w : ℕ → Fin n → ℝ) (v : ℕ → Fin p → ℝ)
    (x : ℕ → Fin n → ℝ) (y : ℕ → Fin p → ℝ)
    (xK : ℕ → CtrlState n p T → ℝ) (u : ℕ → Fin m → ℝ)
    (hxK0 : xK 0 = 0)
    (hy : ∀ t, y t = C *ᵥ x t + v t)
    (hxKstep : ∀ t, xK (t + 1) = controllerAK hT Φ *ᵥ xK t + controllerBK hT Φ *ᵥ y t)
    (hu : ∀ t, u t = controllerCK hT C Φ *ᵥ xK (t + 1))
    (hxstep : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t + w t) :
    ∀ t ≥ T, x t = Φ.toXMatrix *ᵥ noiseWindowVec w v T t ∧
      u t = Φ.toUMatrix *ᵥ noiseWindowVec w v T t :=
  (prop8_closedLoop_eq_fir hT A B C Φ hfeas.1 w v x y xK u hxK0 hy hxKstep hu hxstep).2

/-- **Theorem 7 (`thm:drinc`, Part 2: zero relaxation gap and global optimality)**: on a bounded
polyhedral support `Ξ`, if a DRInC SDP global minimizer `(ΦStar, QStar, lamStar, ...)` satisfies
the strict spectral gap `maxEigenvalue (ΦStarᵀ * D * ΦStar) < lamStar`, then the SDP relaxation
is exact and `ΦStar` globally minimizes `quadRisk H h ξHat ε (Φᵀ * D * Φ)` over all achievable
`JointCVaRSafe` FIR system responses `Φ`. -/
theorem thm7_drinc_global_optimality {n m p T nH N J : ℕ} (hN : 0 < N) (hJ : 0 < J)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {D : Matrix (Fin (n + m)) (Fin (n + m)) ℝ} (hD : D.PosSemidef)
    {H : Matrix (Fin nH) (Fin ((n + p) * (T + 1))) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin ((n + p) * (T + 1)))}
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h) {ε γ : ℝ} (hε : 0 < ε)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hb : Bornology.IsBounded (polyhedralSupport H h))
    {G : Fin J → Fin (n + m) → ℝ} {g : Fin J → ℝ}
    {ΦStar : FIRSystemResponse n m p T}
    {QStar : Matrix (Fin ((n + p) * (T + 1))) (Fin ((n + p) * (T + 1))) ℝ}
    {lamStar αStar : ℝ} {sStar : Fin N → ℝ} {ψStar μStar : Fin N → Fin nH → ℝ}
    (hfeasStar : DRInCSDPFeasible A B C D H h ξHat ε γ G g ΦStar QStar lamStar αStar sStar
      ψStar μStar)
    (hmin : ∀ Φ Q lam α s ψ μ,
      DRInCSDPFeasible A B C D H h ξHat ε γ G g Φ Q lam α s ψ μ →
      lamStar * ε + (1 / (N : ℝ)) * ∑ i : Fin N, sStar i ≤
        lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i)
    (hstrict : maxEigenvalue (ΦStar.toMatrixᵀ * D * ΦStar.toMatrix)
      (posSemidef_transpose_mul_mul hD ΦStar.toMatrix).isHermitian < lamStar) :
    quadRisk H h ξHat ε (ΦStar.toMatrixᵀ * D * ΦStar.toMatrix) =
        lamStar * ε + (1 / (N : ℝ)) * ∑ i : Fin N, sStar i ∧
      ∀ Φ : FIRSystemResponse n m p T,
        Φ.IsMatrixAchievable A B C →
        JointCVaRSafe H h ξHat ε γ hJ G g Φ.toMatrix →
        quadRisk H h ξHat ε (ΦStar.toMatrixᵀ * D * ΦStar.toMatrix) ≤
          quadRisk H h ξHat ε (Φ.toMatrixᵀ * D * Φ.toMatrix) := by
  let d : ℕ := (n + p) * (T + 1)
  let objStar : ℝ := lamStar * ε + (1 / (N : ℝ)) * ∑ i : Fin N, sStar i
  let M : FIRSystemResponse n m p T → Matrix (Fin d) (Fin d) ℝ :=
    fun Φ ↦ Φ.toMatrixᵀ * D * Φ.toMatrix
  let F : FIRSystemResponse n m p T → ℝ → ℝ := fun Φ lam ↦
    quadWassersteinDualObj (polyhedralSupport H h) ξHat (fun _ ↦ (1 : ℝ) / N) ε
      (fun ξ ↦ ξ.ofLp ⬝ᵥ M Φ *ᵥ ξ.ofLp) lam
  have hstar_prop := thm7_drinc_achievable_safe_and_bound hN hJ hD hξ hε hγ hfeasStar
  have hstar_le_obj : quadRisk H h ξHat ε (M ΦStar) ≤ objStar := hstar_prop.2.2.2
  have hF_star_le : F ΦStar lamStar ≤ objStar := by
    dsimp only [F, objStar]
    rw [quadWassersteinDualObj_apply, Finset.mul_sum]
    have hsub := ((quadCostLMIFeasible_iff_posSemidef_sub hD ΦStar.toMatrix QStar).mp
      hfeasStar.2.1).2
    have hsup_le : ∀ i : Fin N,
        sSup ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ξ.ofLp ⬝ᵥ M ΦStar *ᵥ ξ.ofLp - lamStar * ‖ξ - ξHat i‖ ^ 2) '' polyhedralSupport H h) ≤
          sStar i := fun i ↦ by
      refine csSup_le ⟨_, ξHat i, hξ i, rfl⟩ ?_
      rintro _ ⟨ξ, hξm, rfl⟩
      have hQ_le := lemma3_quadForm_le_of_sdpFeasible hfeasStar.2.2.1 i hξm
      have hdiff_nn := hsub.dotProduct_mulVec_nonneg ξ.ofLp
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hdiff_nn
      linarith
    have hsum_le : ∑ i : Fin N, (1 : ℝ) / N * sSup ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ξ.ofLp ⬝ᵥ M ΦStar *ᵥ ξ.ofLp - lamStar * ‖ξ - ξHat i‖ ^ 2) '' polyhedralSupport H h) ≤
        ∑ i : Fin N, (1 : ℝ) / N * sStar i :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hsup_le i) (by positivity : (0 : ℝ) ≤ 1 / N)
    linarith
  have hobj_le_risk : ∀ Φ₁ : FIRSystemResponse n m p T,
      Φ₁.IsMatrixAchievable A B C →
      JointCVaRSafe H h ξHat ε γ hJ G g Φ₁.toMatrix →
      objStar ≤ quadRisk H h ξHat ε (M Φ₁) := by
    intro Φ₁ hach₁ hsafe₁
    obtain ⟨lam₁, hlam₁_mem, _, hatt₁⟩ := exists_isLeast_quadWassersteinDualObj_of_pos hξ
      (isWeightVec_uniform hN) hε (measurable_quadForm (M Φ₁))
      (C₁ := 0) (C₂ := ∑ i, ∑ j, |(M Φ₁) i j|)
      (fun ξ _ ↦ by simpa using quadForm_abs_le_opNorm_norm_sq (M Φ₁) ξ)
    have hF₁_eq : F Φ₁ lam₁ = quadRisk H h ξHat ε (M Φ₁) := by
      rw [quadRisk_def, ← wassersteinBall_eq_transportAmbiguityBall H h ξHat hε.le,
        empiricalNoiseMeasure_def]
      exact hatt₁
    let hMstar_psd := posSemidef_transpose_mul_mul hD ΦStar.toMatrix
    let hM₁_psd := posSemidef_transpose_mul_mul hD Φ₁.toMatrix
    let δ : ℝ := lamStar - maxEigenvalue (M ΦStar) hMstar_psd.isHermitian
    have hδ : 0 < δ := sub_pos.mpr hstrict
    let K : ℝ := max 0 (maxEigenvalue (M Φ₁) hM₁_psd.isHermitian - lam₁)
    have hK : 0 ≤ K := le_max_left _ _
    let t₀ : ℝ := δ / (δ + K + 1)
    have ht₀_pos : 0 < t₀ := div_pos hδ (by linarith)
    have ht₀_le : t₀ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    let Φt : FIRSystemResponse n m p T := firConvComb t₀ ΦStar Φ₁
    let lamt : ℝ := (1 - t₀) * lamStar + t₀ * lam₁
    have hlamStar0 : 0 ≤ lamStar := (quadDROSDPFeasible_iff.mp hfeasStar.2.2.1).1
    have hlamt0 : 0 ≤ lamt := add_nonneg (mul_nonneg (sub_nonneg.mpr ht₀_le) hlamStar0)
      (mul_nonneg ht₀_pos.le hlam₁_mem.1)
    have hMt_psd : (M Φt).PosSemidef := posSemidef_transpose_mul_mul hD Φt.toMatrix
    have hsub_t : (lamt • (1 : Matrix (Fin d) (Fin d) ℝ) - M Φt).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_of_isSymm ((Matrix.isSymm_one.smul lamt).sub hMt_psd.isHermitian.isSymm),
        fun x ↦ ?_⟩
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hconv : x ⬝ᵥ M Φt *ᵥ x ≤
          (1 - t₀) * (x ⬝ᵥ M ΦStar *ᵥ x) + t₀ * (x ⬝ᵥ M Φ₁ *ᵥ x) := by
        simpa [M, Φt, firConvComb_toMatrix] using
          quadForm_convex_comb hD ΦStar.toMatrix Φ₁.toMatrix ht₀_pos.le ht₀_le x
      have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have heig₀ := dotProduct_mulVec_le_maxEigenvalue hMstar_psd.isHermitian x
      have heig₁ := dotProduct_mulVec_le_maxEigenvalue hM₁_psd.isHermitian x
      have hK_ge : maxEigenvalue (M Φ₁) hM₁_psd.isHermitian - lam₁ ≤ K := le_max_right _ _
      have hgap_pos : 0 ≤ (1 - t₀) * δ - t₀ * K := by
        have hcalc : (1 - t₀) * δ - t₀ * K = δ / (δ + K + 1) := by
          dsimp only [t₀]
          have hne : δ + K + 1 ≠ 0 := by linarith
          field_simp
          ring
        rw [hcalc]
        exact ht₀_pos.le
      have hcomb_ge : 0 ≤ ((1 - t₀) * δ + t₀ * (lam₁ - maxEigenvalue (M Φ₁) hM₁_psd.isHermitian)) *
          (x ⬝ᵥ x) :=
        mul_nonneg (by nlinarith) hxx
      have h1t : 0 ≤ 1 - t₀ := sub_nonneg.mpr ht₀_le
      nlinarith [mul_le_mul_of_nonneg_left heig₀ h1t, mul_le_mul_of_nonneg_left heig₁ ht₀_pos.le]
    obtain ⟨st, ψt, μt, αt, hsdp_t, hst_sup⟩ :=
      lemma3_exists_sdp_of_posSemidef_sub hN hξ hMt_psd hb hlamt0 hsub_t
    have hach_t : Φt.IsMatrixAchievable A B C :=
      isMatrixAchievable_firConvComb hfeasStar.1 hach₁ t₀
    have hcost_t : QuadCostLMIFeasible D Φt.toMatrix (M Φt) := by
      refine (quadCostLMIFeasible_iff_posSemidef_sub hD Φt.toMatrix (M Φt)).mpr ?_
      refine ⟨hMt_psd.isHermitian.isSymm, ?_⟩
      rw [sub_self]
      exact Matrix.PosSemidef.zero
    have hsafe_t : JointCVaRSafe H h ξHat ε γ hJ G g Φt.toMatrix := by
      rw [firConvComb_toMatrix]
      exact jointCVaRSafe_convComb hN hJ hε.le hγ.1 hstar_prop.2.1 hsafe₁ ht₀_pos.le ht₀_le
    have hcvar_t : SharedCVaRLMIFeasible H h ξHat ε γ Φt.toMatrix G g :=
      (lemma6_jointCVaRSafe_iff_sharedLMI hN hJ hξ hε hγ G g Φt.toMatrix).mp hsafe_t
    have hfeas_t : DRInCSDPFeasible A B C D H h ξHat ε γ G g Φt (M Φt) lamt αt st ψt μt :=
      ⟨hach_t, hcost_t, hsdp_t, hcvar_t⟩
    have hmin_t : objStar ≤ lamt * ε + (1 / (N : ℝ)) * ∑ i : Fin N, st i :=
      hmin Φt (M Φt) lamt αt st ψt μt hfeas_t
    have hobj_t_eq : lamt * ε + (1 / (N : ℝ)) * ∑ i : Fin N, st i = F Φt lamt := by
      dsimp only [F]
      rw [quadWassersteinDualObj_apply, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hst_sup i]
    have hF_conv : F Φt lamt ≤ (1 - t₀) * F ΦStar lamStar + t₀ * F Φ₁ lam₁ := by
      have hcomp : IsCompact (polyhedralSupport H h) := isCompact_polyhedralSupport_of_isBounded hb
      have hbdd_sup : ∀ (Φ' : FIRSystemResponse n m p T) (lam' : ℝ) (i : Fin N),
          BddAbove ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
            ξ.ofLp ⬝ᵥ M Φ' *ᵥ ξ.ofLp - lam' * ‖ξ - ξHat i‖ ^ 2) '' polyhedralSupport H h) :=
        fun Φ' lam' i ↦ by
          have hcont_ofLp : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ.ofLp) :=
            PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)
          have hcont_mul : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ M Φ' *ᵥ ξ.ofLp) :=
            (Matrix.mulVecLin (M Φ')).continuous_of_finiteDimensional.comp hcont_ofLp
          have hcont_q : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
              ξ.ofLp ⬝ᵥ M Φ' *ᵥ ξ.ofLp) := by
            simpa [dotProduct] using continuous_finsetSum Finset.univ fun k _ ↦
              ((continuous_apply k).comp hcont_ofLp).mul ((continuous_apply k).comp hcont_mul)
          have hcont_sub : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
              ξ.ofLp ⬝ᵥ M Φ' *ᵥ ξ.ofLp - lam' * ‖ξ - ξHat i‖ ^ 2) :=
            hcont_q.sub (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
          exact (hcomp.image hcont_sub).bddAbove
      have hsup_i : ∀ i : Fin N,
          sSup ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
              ξ.ofLp ⬝ᵥ M Φt *ᵥ ξ.ofLp - lamt * ‖ξ - ξHat i‖ ^ 2) '' polyhedralSupport H h) ≤
            (1 - t₀) * sSup ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
              ξ.ofLp ⬝ᵥ M ΦStar *ᵥ ξ.ofLp - lamStar * ‖ξ - ξHat i‖ ^ 2) '' polyhedralSupport H h) +
            t₀ * sSup ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
              ξ.ofLp ⬝ᵥ M Φ₁ *ᵥ ξ.ofLp - lam₁ * ‖ξ - ξHat i‖ ^ 2) '' polyhedralSupport H h) :=
        fun i ↦ by
          refine csSup_le ⟨_, ξHat i, hξ i, rfl⟩ ?_
          rintro _ ⟨ξ, hξm, rfl⟩
          have hq := quadForm_convex_comb hD ΦStar.toMatrix Φ₁.toMatrix ht₀_pos.le ht₀_le ξ.ofLp
          rw [← firConvComb_toMatrix] at hq
          have h0 := le_csSup (hbdd_sup ΦStar lamStar i) ⟨ξ, hξm, rfl⟩
          have h1 := le_csSup (hbdd_sup Φ₁ lam₁ i) ⟨ξ, hξm, rfl⟩
          dsimp only at h0 h1
          have h1t : 0 ≤ 1 - t₀ := sub_nonneg.mpr ht₀_le
          dsimp only [M, Φt, lamt]
          nlinarith [mul_le_mul_of_nonneg_left h0 h1t, mul_le_mul_of_nonneg_left h1 ht₀_pos.le]
      dsimp only [F]
      rw [quadWassersteinDualObj_apply, quadWassersteinDualObj_apply, quadWassersteinDualObj_apply]
      have hsum_conv :
          ∑ i : Fin N, (1 : ℝ) / N * sSup ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
              ξ.ofLp ⬝ᵥ M Φt *ᵥ ξ.ofLp - lamt * ‖ξ - ξHat i‖ ^ 2) '' polyhedralSupport H h) ≤
          (1 - t₀) * ∑ i : Fin N, (1 : ℝ) / N * sSup ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
              ξ.ofLp ⬝ᵥ M ΦStar *ᵥ ξ.ofLp - lamStar * ‖ξ - ξHat i‖ ^ 2) '' polyhedralSupport H h) +
          t₀ * ∑ i : Fin N, (1 : ℝ) / N * sSup ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
              ξ.ofLp ⬝ᵥ M Φ₁ *ᵥ ξ.ofLp - lam₁ * ‖ξ - ξHat i‖ ^ 2) '' polyhedralSupport H h) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi := mul_le_mul_of_nonneg_left (hsup_i i) (by positivity : (0 : ℝ) ≤ 1 / N)
        linarith
      dsimp only [lamt]
      linarith
    have hstep : objStar ≤ (1 - t₀) * objStar + t₀ * F Φ₁ lam₁ := by
      have h1t : 0 ≤ 1 - t₀ := sub_nonneg.mpr ht₀_le
      nlinarith [mul_le_mul_of_nonneg_left hF_star_le h1t]
    rw [← hF₁_eq]
    nlinarith
  have heq : quadRisk H h ξHat ε (M ΦStar) = objStar :=
    le_antisymm hstar_le_obj (hobj_le_risk ΦStar hfeasStar.1 hstar_prop.2.1)
  exact ⟨heq, fun Φ₁ hach₁ hsafe₁ ↦ heq ▸ hobj_le_risk Φ₁ hach₁ hsafe₁⟩

/-- **Theorem 7 + Proposition 2 small-`ε` corollary**: on a full-dimensional bounded polytope with
`0 < (n + p) * (T + 1)` and `0 < ε < avgBoundarySqDist H h ξHat`, any DRInC SDP minimizer
automatically has zero relaxation gap and globally optimizes `quadRisk H h ξHat ε (Φᵀ * D * Φ)`
over all achievable `JointCVaRSafe` FIR system responses (without requiring an a posteriori strict
eigenvalue check). -/
theorem thm7_drinc_global_optimality_of_avgBoundarySqDist {n m p T nH N J : ℕ}
    (hd : 0 < (n + p) * (T + 1)) (hN : 0 < N) (hJ : 0 < J)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {D : Matrix (Fin (n + m)) (Fin (n + m)) ℝ} (hD : D.PosSemidef)
    {H : Matrix (Fin nH) (Fin ((n + p) * (T + 1))) ℝ} {h : Fin nH → ℝ}
    {ξHat : Fin N → EuclideanSpace ℝ (Fin ((n + p) * (T + 1)))}
    (hξ : ∀ i, ξHat i ∈ polyhedralSupport H h) {ε γ : ℝ} (hε : 0 < ε)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hΞ : IsFullDimPolytope H h)
    (hgap : ε < avgBoundarySqDist H h ξHat)
    {G : Fin J → Fin (n + m) → ℝ} {g : Fin J → ℝ}
    {ΦStar : FIRSystemResponse n m p T}
    {QStar : Matrix (Fin ((n + p) * (T + 1))) (Fin ((n + p) * (T + 1))) ℝ}
    {lamStar αStar : ℝ} {sStar : Fin N → ℝ} {ψStar μStar : Fin N → Fin nH → ℝ}
    (hfeasStar : DRInCSDPFeasible A B C D H h ξHat ε γ G g ΦStar QStar lamStar αStar sStar
      ψStar μStar)
    (hmin : ∀ Φ Q lam α s ψ μ,
      DRInCSDPFeasible A B C D H h ξHat ε γ G g Φ Q lam α s ψ μ →
      lamStar * ε + (1 / (N : ℝ)) * ∑ i : Fin N, sStar i ≤
        lam * ε + (1 / (N : ℝ)) * ∑ i : Fin N, s i) :
    quadRisk H h ξHat ε (ΦStar.toMatrixᵀ * D * ΦStar.toMatrix) =
        lamStar * ε + (1 / (N : ℝ)) * ∑ i : Fin N, sStar i ∧
      ∀ Φ : FIRSystemResponse n m p T,
        Φ.IsMatrixAchievable A B C →
        JointCVaRSafe H h ξHat ε γ hJ G g Φ.toMatrix →
        quadRisk H h ξHat ε (ΦStar.toMatrixᵀ * D * ΦStar.toMatrix) ≤
          quadRisk H h ξHat ε (Φ.toMatrixᵀ * D * Φ.toMatrix) := by
  have hstar_prop := thm7_drinc_achievable_safe_and_bound hN hJ hD hξ hε hγ hfeasStar
  have hobj_le_risk : ∀ Φ : FIRSystemResponse n m p T,
      Φ.IsMatrixAchievable A B C →
      JointCVaRSafe H h ξHat ε γ hJ G g Φ.toMatrix →
      lamStar * ε + (1 / (N : ℝ)) * ∑ i : Fin N, sStar i ≤
        quadRisk H h ξHat ε (Φ.toMatrixᵀ * D * Φ.toMatrix) := by
    intro Φ hach hsafe
    have hM_psd := posSemidef_transpose_mul_mul hD Φ.toMatrix
    have hleast := (lemma3_quadRisk_eq_sInf_of_avgBoundarySqDist hd hN hξ hε hΞ hgap hM_psd).2
    rcases hleast.1 with ⟨lam, α, s, ψ, μ, hsdp, hobj⟩
    have hcost : QuadCostLMIFeasible D Φ.toMatrix (Φ.toMatrixᵀ * D * Φ.toMatrix) := by
      refine (quadCostLMIFeasible_iff_posSemidef_sub hD _ _).mpr ⟨hM_psd.isHermitian.isSymm, ?_⟩
      rw [sub_self]
      exact Matrix.PosSemidef.zero
    have hcvar := (lemma6_jointCVaRSafe_iff_sharedLMI hN hJ hξ hε hγ G g Φ.toMatrix).mp hsafe
    have hle := hmin Φ (Φ.toMatrixᵀ * D * Φ.toMatrix) lam α s ψ μ ⟨hach, hcost, hsdp, hcvar⟩
    linarith
  have heq : quadRisk H h ξHat ε (ΦStar.toMatrixᵀ * D * ΦStar.toMatrix) =
      lamStar * ε + (1 / (N : ℝ)) * ∑ i : Fin N, sStar i :=
    le_antisymm hstar_prop.2.2.2 (hobj_le_risk ΦStar hfeasStar.1 hstar_prop.2.1)
  exact ⟨heq, fun Φ hach hsafe ↦ heq ▸ hobj_le_risk Φ hach hsafe⟩

end Theorem7

section DoubleIntegratorWitness

private def symBoxH (d : ℕ) : Matrix (Fin (d + d)) (Fin d) ℝ :=
  Matrix.of fun k j ↦
    if k.val < d then
      if k.val = j.val then 1 else 0
    else
      if k.val - d = j.val then -1 else 0

private def symBoxh (d : ℕ) (r : ℝ) : Fin (d + d) → ℝ := fun _ ↦ r

private lemma symBoxH_mulVec_of_lt {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    (symBoxH d *ᵥ x) ⟨i.val, by omega⟩ = x i := by
  simp only [Matrix.mulVec, dotProduct, symBoxH, Matrix.of_apply, i.isLt, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : i.val ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
    simp [hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i))

private lemma symBoxH_mulVec_of_ge {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    (symBoxH d *ᵥ x) ⟨d + i.val, by omega⟩ = -x i := by
  have hge : ¬(d + i.val < d) := by omega
  have hsub : d + i.val - d = i.val := by omega
  simp only [Matrix.mulVec, dotProduct, symBoxH, Matrix.of_apply, hge, ↓reduceIte, hsub]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : i.val ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
    simp [hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i))

private lemma mem_symBoxSupport_iff {d : ℕ} {r : ℝ} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ polyhedralSupport (symBoxH d) (symBoxh d r) ↔ ∀ i : Fin d, |ξ.ofLp i| ≤ r := by
  constructor
  · intro hξ i
    have h1 : ξ.ofLp i ≤ r := by
      have hk := hξ ⟨i.val, by omega⟩
      rwa [symBoxH_mulVec_of_lt] at hk
    have h2 : -ξ.ofLp i ≤ r := by
      have hk := hξ ⟨d + i.val, by omega⟩
      rwa [symBoxH_mulVec_of_ge] at hk
    exact abs_le.mpr ⟨by linarith, h1⟩
  · intro hξ k
    by_cases hk : k.val < d
    · have hk_eq : k = ⟨k.val, by omega⟩ := rfl
      have hle := (abs_le.mp (hξ ⟨k.val, hk⟩)).2
      have hmul := symBoxH_mulVec_of_lt ξ.ofLp ⟨k.val, hk⟩
      simpa [symBoxh, hmul] using hle
    · let i : Fin d := ⟨k.val - d, by omega⟩
      have hk_eq : k = ⟨d + i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hle := (abs_le.mp (hξ i)).1
      rw [hk_eq, symBoxH_mulVec_of_ge]
      simpa [symBoxh] using neg_le.mpr hle

private lemma isFullDimPolytope_symBox {d : ℕ} {r : ℝ} (hr : 0 < r) :
    IsFullDimPolytope (symBoxH d) (symBoxh d r) := by
  refine ⟨⟨0, mem_interior.mpr ⟨Metric.ball 0 r, fun ξ hξ ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hr⟩⟩,
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
      (r := (d : ℝ) * r + 1)).subset fun ξ hξ ↦ ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hξ
    refine mem_symBoxSupport_iff.mpr fun i ↦ ?_
    have hi : |ξ.ofLp i| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
    exact hi.trans hξ.le
  · have habs := mem_symBoxSupport_iff.mp hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖ξ‖ ^ 2 ≤ ((d : ℝ) * r + 1) ^ 2 := by
      rw [norm_sq_euclidean, dotProduct]
      have hsum : ∑ i : Fin d, ξ.ofLp i * ξ.ofLp i ≤ (d : ℝ) * r ^ 2 := by
        calc ∑ i : Fin d, ξ.ofLp i * ξ.ofLp i
            ≤ ∑ _ : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              have hi := abs_le.mp (habs i)
              nlinarith
          _ = (d : ℝ) * r ^ 2 := by simp
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
      have hmul : (d : ℝ) * r ^ 2 ≤ ((d : ℝ) * r + 1) ^ 2 := by
        by_cases hd0 : d = 0
        · subst hd0; simp
        · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
          nlinarith [mul_nonneg hd_nn hr.le]
      exact hsum.trans hmul
    have hrad : 0 ≤ (d : ℝ) * r + 1 := by positivity
    nlinarith [norm_nonneg ξ]

private lemma polyBoundarySqDist_symBox_ge {d : ℕ} (hd : 0 < d) {r c : ℝ} (hc : |c| < r) :
    (r - |c|) ^ 2 ≤ polyBoundarySqDist (symBoxH d) (symBoxh d r)
      (WithLp.toLp 2 (fun _ : Fin d ↦ c)) := by
  let ξ₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ c)
  have hne : (polyBoundary (symBoxH d) (symBoxh d r)).Nonempty :=
    nonempty_polyBoundary_of_isBounded hd
      (isFullDimPolytope_symBox (by linarith [abs_nonneg c])).nonempty
      (isFullDimPolytope_symBox (by linarith [abs_nonneg c])).2
  rw [polyBoundarySqDist_apply]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨ζ, hζ, rfl⟩
  dsimp only
  rcases (mem_polyBoundary_iff.mp hζ).2 with ⟨k, hk⟩
  have hex : ∃ i : Fin d, |ζ.ofLp i| = r := by
    by_cases hlt : k.val < d
    · let i : Fin d := ⟨k.val, hlt⟩
      have hk_eq : k = ⟨i.val, by omega⟩ := rfl
      rw [hk_eq, symBoxH_mulVec_of_lt] at hk
      have hval : ζ.ofLp i = r := by simpa [symBoxh] using hk
      exact ⟨i, by rw [hval, abs_of_pos (by linarith [abs_nonneg c])]⟩
    · let i : Fin d := ⟨k.val - d, by omega⟩
      have hk_eq : k = ⟨d + i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hk_eq, symBoxH_mulVec_of_ge] at hk
      have hval : ζ.ofLp i = -r := by dsimp [symBoxh] at hk; linarith
      exact ⟨i, by rw [hval, abs_neg, abs_of_pos (by linarith [abs_nonneg c])]⟩
  rcases hex with ⟨i, hi⟩
  have hcoord : |c - ζ.ofLp i| ≤ ‖ξ₀ - ζ‖ := by
    have h := PiLp.norm_apply_le (ξ₀ - ζ) i
    simpa [ξ₀, Real.norm_eq_abs] using h
  have hgap : r - |c| ≤ |c - ζ.ofLp i| := by
    have htri : |ζ.ofLp i| - |c| ≤ |ζ.ofLp i - c| := abs_sub_abs_le_abs_sub (ζ.ofLp i) c
    rw [hi, abs_sub_comm] at htri
    exact htri
  exact pow_le_pow_left₀ (by linarith) (hgap.trans hcoord) 2

/-- **Section 4 double-integrator joint non-vacuity witness**: for the exact discrete-time double
integrator `A = ![![1, 1], ![0, 1]]`, `B = ![![0], ![1]]`, `C = ![![1, 0]]`, quadratic cost
`D = diag(1, 4, 1)` (`D.PosDef`), FIR horizon `T = 3`, Section 4 state safety box
`-6.4 ≤ x₁ ≤ 6.4`, `-64 ≤ x₂ ≤ 64`, risk level `γ = 1/10`, and bounded full-dimensional
disturbance polytope `Ξ = [-1/5, 1/5]^12` with `N = 2` interior samples and `ε = 1/100`, there
exists an explicit achievable FIR response `Φ` and DRInC SDP tuple satisfying every hypothesis of
Theorem 7 (including `IsLaurentAchievable`, `IsMatrixAchievable`, `DRInCSDPFeasible`, strict
eigenvalue gap `maxEigenvalue (Φᵀ * D * Φ) < lam`, and Proposition 2 small-`ε` bound
`ε < avgBoundarySqDist`). -/
theorem exists_doubleIntegrator_drinc_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := ![![0], ![1]]
    let C : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 0]]
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 4, 1]
    let Φ : FIRSystemResponse 2 1 1 3 :=
      { phiXW := ![0, 1, ![![1, 1], ![-3, 1]], ![![-2, 2], ![2, -2]]]
        phiXV := ![0, ![![0], ![-3]], ![![-3], ![5]], ![![2], ![-2]]]
        phiUW := ![0, ![![-3, 0]], ![![5, -3]], ![![-2, 2]]]
        phiUV := ![![![-3]], ![![8]], ![![-7]], ![![2]]] }
    let G : Fin 4 → Fin 3 → ℝ := ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0]]
    let g : Fin 4 → ℝ := ![32 / 5, 32 / 5, 64, 64]
    let ξHat : Fin 2 → EuclideanSpace ℝ (Fin 12) :=
      ![WithLp.toLp 2 (fun _ ↦ 0), WithLp.toLp 2 (fun _ ↦ 1 / 10)]
    let ε : ℝ := 1 / 100
    let γ : ℝ := 1 / 10
    D.PosDef ∧
      0 < ε ∧
      γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      Φ.IsMatrixAchievable A B C ∧
      Φ.IsLaurentAchievable A B C ∧
      ∃ (H : Matrix (Fin 24) (Fin 12) ℝ) (h : Fin 24 → ℝ)
        (Q : Matrix (Fin 12) (Fin 12) ℝ) (lam α : ℝ) (s : Fin 2 → ℝ)
        (ψ μ : Fin 2 → Fin 24 → ℝ),
        IsFullDimPolytope H h ∧
        (∀ i, ξHat i ∈ polyhedralSupport H h) ∧
        ε < avgBoundarySqDist H h ξHat ∧
        DRInCSDPFeasible A B C D H h ξHat ε γ G g Φ Q lam α s ψ μ ∧
        maxEigenvalue (Φ.toMatrixᵀ * D * Φ.toMatrix)
          (isHermitian_transpose_mul_mul
            (Matrix.isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _))
            Φ.toMatrix) < lam := by
  intro A B C D Φ G g ξHat ε γ
  let H : Matrix (Fin 24) (Fin 12) ℝ := symBoxH 12
  let h : Fin 24 → ℝ := symBoxh 12 (1 / 5)
  have hD_posDef : D.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _), fun x hx ↦ ?_⟩
    simp only [D, star_trivial, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hD : D.PosSemidef := hD_posDef.posSemidef
  have hfull : IsFullDimPolytope H h := isFullDimPolytope_symBox (by norm_num)
  have hξ : ∀ i, ξHat i ∈ polyhedralSupport H h := fun i ↦ by
    fin_cases i
    · exact mem_symBoxSupport_iff.mpr fun _ ↦ by simp [ξHat]
    · exact mem_symBoxSupport_iff.mpr fun _ ↦ by simp [ξHat]; norm_num
  have hgap : ε < avgBoundarySqDist H h ξHat := by
    rw [avgBoundarySqDist_apply, Fin.sum_univ_two]
    have h0 : (1 / 5 - |(0 : ℝ)|) ^ 2 ≤ polyBoundarySqDist H h (ξHat 0) :=
      polyBoundarySqDist_symBox_ge (d := 12) (r := 1 / 5) (c := 0) (by norm_num) (by norm_num)
    have h1 : (1 / 5 - |(1 / 10 : ℝ)|) ^ 2 ≤ polyBoundarySqDist H h (ξHat 1) :=
      polyBoundarySqDist_symBox_ge (d := 12) (r := 1 / 5) (c := 1 / 10)
        (by norm_num) (by norm_num)
    rw [polyBoundarySqDist_apply, polyBoundarySqDist_apply]
    norm_num at h0 h1
    dsimp only [ε]
    linarith
  have hγ : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [γ], by norm_num [γ]⟩
  have hach : Φ.IsMatrixAchievable A B C := by
    rw [prop9_matrixAchievable_iff_coeffAchievable, FIRSystemResponse.isCoeffAchievable_def]
    refine ⟨⟨rfl, rfl, rfl⟩, ⟨?_, ?_, ?_⟩, fun k hk1 hk3 ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Φ]
    · ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [Φ, B]
    · ext i j; rw [Matrix.mul_apply]; fin_cases i; fin_cases j <;> simp [Φ, C]
    · have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · refine ⟨?_, ?_, ?_, ?_⟩
        · ext i j; simp only [Matrix.add_apply, Matrix.mul_apply]
          fin_cases i <;> fin_cases j <;> simp [Φ, A, B, Fin.sum_univ_two]
        · ext i j; simp only [Matrix.add_apply, Matrix.mul_apply]
          fin_cases i <;> fin_cases j <;> simp [Φ, A, B, Fin.sum_univ_two]; norm_num
        · ext i j; simp only [Matrix.add_apply, Matrix.mul_apply]
          fin_cases i <;> fin_cases j <;> simp [Φ, A, C, Fin.sum_univ_two]
        · ext i j; simp only [Matrix.add_apply, Matrix.mul_apply]
          fin_cases i; fin_cases j <;> simp [Φ, A, C, Fin.sum_univ_two]; norm_num
      · refine ⟨?_, ?_, ?_, ?_⟩
        · ext i j; simp only [Matrix.add_apply, Matrix.mul_apply]
          fin_cases i <;> fin_cases j <;> simp [Φ, A, B, Fin.sum_univ_two] <;> norm_num
        · ext i j; simp only [Matrix.add_apply, Matrix.mul_apply]
          fin_cases i <;> fin_cases j <;> simp [Φ, A, B, Fin.sum_univ_two] <;> norm_num
        · ext i j; simp only [Matrix.add_apply, Matrix.mul_apply]
          fin_cases i <;> fin_cases j <;> simp [Φ, A, C, Fin.sum_univ_two] <;> norm_num
        · ext i j; simp only [Matrix.add_apply, Matrix.mul_apply]
          fin_cases i; fin_cases j <;> simp [Φ, A, C, Fin.sum_univ_two] <;> norm_num
      · refine ⟨?_, ?_, ?_, ?_⟩
        · ext i j; simp only [Matrix.add_apply, Matrix.mul_apply]
          fin_cases i <;> fin_cases j <;> simp [Φ, A, B, Fin.sum_univ_two]
        · ext i j; simp only [Matrix.add_apply, Matrix.mul_apply]
          fin_cases i <;> fin_cases j <;> simp [Φ, A, B, Fin.sum_univ_two]
        · ext i j; simp only [Matrix.add_apply, Matrix.mul_apply]
          fin_cases i <;> fin_cases j <;> simp [Φ, A, C, Fin.sum_univ_two]
        · ext i j; simp only [Matrix.add_apply, Matrix.mul_apply]
          fin_cases i; fin_cases j <;> simp [Φ, A, C, Fin.sum_univ_two]
  have hlau : Φ.IsLaurentAchievable A B C :=
    (prop9_laurentAchievable_iff_matrixAchievable A B C Φ).mpr hach
  have hrow0 : ∑ c : Fin 12, |Φ.toXMatrix 0 c| = 12 := by
    rw [← (noiseWindowEquiv 2 1 3).sum_comp, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [FIRSystemResponse.toXMatrix_apply_inl, FIRSystemResponse.toXMatrix_apply_inr,
      Fin.sum_univ_two, Fin.sum_univ_one]
    simp [Φ, Fin.rev, Fin.sum_univ_four]
    norm_num
  have hrow1 : ∑ c : Fin 12, |Φ.toXMatrix 1 c| = 19 := by
    rw [← (noiseWindowEquiv 2 1 3).sum_comp, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [FIRSystemResponse.toXMatrix_apply_inl, FIRSystemResponse.toXMatrix_apply_inr,
      Fin.sum_univ_two, Fin.sum_univ_one]
    simp [Φ, Fin.rev, Fin.sum_univ_four]
    norm_num
  have hloss_le : ∀ ξ ∈ polyhedralSupport H h,
      jointSafetyLoss (by norm_num) G g Φ.toMatrix ξ ≤ 0 := fun ξ hξm ↦ by
    have habs := mem_symBoxSupport_iff.mp hξm
    have hx_bd : ∀ i : Fin 2, |(Φ.toXMatrix *ᵥ ξ.ofLp) i| ≤
        (∑ c : Fin 12, |Φ.toXMatrix i c|) * (1 / 5) := fun i ↦ calc
      |∑ c : Fin 12, Φ.toXMatrix i c * ξ.ofLp c|
          ≤ ∑ c : Fin 12, |Φ.toXMatrix i c * ξ.ofLp c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : Fin 12, |Φ.toXMatrix i c| * (1 / 5) := Finset.sum_le_sum fun c _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (habs c) (abs_nonneg _)
      _ = (∑ c : Fin 12, |Φ.toXMatrix i c|) * (1 / 5) := by rw [← Finset.sum_mul]
    have hx0 : |(Φ.toXMatrix *ᵥ ξ.ofLp) 0| ≤ 12 / 5 := by
      have h0 := hx_bd 0
      rw [hrow0] at h0
      linarith
    have hx1 : |(Φ.toXMatrix *ᵥ ξ.ofLp) 1| ≤ 19 / 5 := by
      have h1 := hx_bd 1
      rw [hrow1] at h1
      linarith
    have hm0 : (Φ.toMatrix *ᵥ ξ.ofLp) 0 = (Φ.toXMatrix *ᵥ ξ.ofLp) 0 :=
      Φ.toMatrix_mulVec_inl ξ.ofLp 0
    have hm1 : (Φ.toMatrix *ᵥ ξ.ofLp) 1 = (Φ.toXMatrix *ᵥ ξ.ofLp) 1 :=
      Φ.toMatrix_mulVec_inl ξ.ofLp 1
    rw [jointSafetyLoss_def]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    fin_cases j
    · simp [G, g, dotProduct, Fin.sum_univ_three, hm0]
      linarith [(abs_le.mp hx0).2]
    · simp [G, g, dotProduct, Fin.sum_univ_three, hm0]
      linarith [(abs_le.mp hx0).1]
    · simp [G, g, dotProduct, Fin.sum_univ_three, hm1]
      linarith [(abs_le.mp hx1).2]
    · simp [G, g, dotProduct, Fin.sum_univ_three, hm1]
      linarith [(abs_le.mp hx1).1]
  have hsafe : JointCVaRSafe H h ξHat ε γ (by norm_num) G g Φ.toMatrix := by
    intro Q' hQ'
    have := isProbabilityMeasure_of_mem_wassersteinBall hQ'
    refine ⟨jointSafetyLoss_integrable_of_mem_wassersteinBall (by norm_num) (by norm_num)
      (by norm_num [ε]) (G := G) (g := g) Φ.toMatrix hQ', 0, ?_⟩
    rw [ChanceConstrained.cvarShiftObj_apply]
    have hae_zero : ∀ᵐ ξ ∂Q', max (jointSafetyLoss (by norm_num) G g Φ.toMatrix ξ + 0) 0 = 0 := by
      filter_upwards [ae_mem_of_mem_wassersteinBall hQ'] with ξ hξm
      rw [add_zero, max_eq_right (hloss_le ξ hξm)]
    rw [integral_congr_ae hae_zero]
    simp
  have hcvar : SharedCVaRLMIFeasible H h ξHat ε γ Φ.toMatrix G g :=
    (lemma6_jointCVaRSafe_iff_sharedLMI (by norm_num) (by norm_num) hξ (by norm_num [ε]) hγ
      G g Φ.toMatrix).mp hsafe
  let Q : Matrix (Fin 12) (Fin 12) ℝ := Φ.toMatrixᵀ * D * Φ.toMatrix
  have hQ_psd : Q.PosSemidef := posSemidef_transpose_mul_mul hD Φ.toMatrix
  have hcost : QuadCostLMIFeasible D Φ.toMatrix Q := by
    refine (quadCostLMIFeasible_iff_posSemidef_sub hD Φ.toMatrix Q).mpr
      ⟨hQ_psd.isHermitian.isSymm, ?_⟩
    rw [sub_self]
    exact Matrix.PosSemidef.zero
  let lam : ℝ := maxEigenvalue Q hQ_psd.isHermitian + 1
  have hlam0 : 0 ≤ lam := by linarith [maxEigenvalue_nonneg_of_posSemidef hQ_psd]
  have hsub : (lam • (1 : Matrix (Fin 12) (Fin 12) ℝ) - Q).PosSemidef :=
    posSemidef_smul_one_sub_of_maxEigenvalue_le hQ_psd.isHermitian (by dsimp [lam]; linarith)
  obtain ⟨s, ψ, μ, α, hsdp, _⟩ :=
    lemma3_exists_sdp_of_posSemidef_sub (by norm_num) hξ hQ_psd hfull.2 hlam0 hsub
  refine ⟨hD_posDef, by norm_num [ε], hγ, hach, hlau,
    H, h, Q, lam, α, s, ψ, μ, hfull, hξ, hgap, ⟨hach, hcost, hsdp, hcvar⟩, ?_⟩
  dsimp only [lam, Q]
  linarith

end DoubleIntegratorWitness

end Papers.arxiv_2312_07324
