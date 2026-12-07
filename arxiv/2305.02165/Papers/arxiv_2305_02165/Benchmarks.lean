module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihao Lu, Jinwen Yang, "On a Unified and
   Simplified Proof for the Ergodic Convergence Rates of PPM, PDHG and ADMM", arXiv:2305.02165,
   https://arxiv.org/abs/2305.02165v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02165.Extensions

/-!
# Counterexample and Non-Stationary Ergodic Witnesses (`arXiv:2305.02165`)

Provides three concrete verification theorems complementing the main formalization of Lu--Yang
(`arXiv:2305.02165`, Section 3):

1. **Diagonal-metric counterexample (`average_rate.tex:564`)**:
   `Papers.arxiv_2305_02165.linearizedPdhg_diagMetric_counterexample` refutes the prose formula
   claiming Linearized PDHG satisfies
   `IsLinearizedUpdate ((1 / η) • ContinuousLinearMap.id ℝ _) F z`: on `EuclideanSpace ℝ (Fin 1)`
   with `A = I`, `η = 1 / 2`, and `z 0 = (1, 0)`, step `k = 0` yields `(0, 1) ≠ (1 / 2, 1)`.
2. **Non-stationary, non-zero-potential joint witness on `EuclideanSpace ℝ (Fin 2)`**:
   `Papers.arxiv_2305_02165.euclideanFin2_nonstationary_ergodic_witness` constructs genuinely
   moving trajectories (`z 1 ≠ z 0`) with strictly positive initial potentials across gradient
   descent, Linearized PDHG (`A ≠ 0`), three-block ADMM (`b ≠ 0`), and inexact PDHG (`eps 1 ≠ 0`
   on bounded closed balls `Metric.closedBall 0 1`).
3. **Additional PPM, PDHG, ADMM Remark 1, and inexact ADMM joint witness**:
   `Papers.arxiv_2305_02165.euclideanFin2_ppm_pdhg_admm_remark_witness` witnesses non-vacuity
   and non-stationarity on `EuclideanSpace ℝ (Fin 2)` for PPM (`ppm_ergodic_rate`), real PDHG
   (`pdhg_ergodic_rate_real`, `A ≠ 0`), ADMM Remark 1 saddle-point optimality and feasibility
   (`b ≠ 0`), and inexact ADMM (`inexact_admm_ergodic_rate`, `b ≠ 0`, `eps 1 ≠ 0`, `z 1 ≠ z 0`)
   on `Metric.closedBall 0 3`.

## Source correspondence

Compiled source: `average_rate.tex` (`arXiv:2305.02165`, Section 3;
see also `Papers/arxiv_2305_02165/README.md`, `## Formalization Notes`).
-/

public section

open Filter Set Topology PaperLib
open scoped InnerProductSpace

namespace Papers.arxiv_2305_02165

/-! ### Private Quadratic Helpers -/

section Helpers

private lemma convexOn_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    ConvexOn ℝ Set.univ (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid :
      a * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖y‖ ^ 2) -
        (1 / 2 : ℝ) * ‖a • x + b • y‖ ^ 2 = (1 / 2 : ℝ) * (a * b * ‖x - y‖ ^ 2) := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm y x]
    ring
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * (a * b * ‖x - y‖ ^ 2) := by positivity
  linarith

private lemma hasLipschitzGrad_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    TauCeti.HasLipschitzGrad 1 (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) id := by
  convert TauCeti.hasLipschitzGrad_half_norm_sq (E := H) using 1
  ext x; ring

private lemma isMinOn_admm_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c r : H) :
    IsMinOn (fun u : H ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 - ⟪c, u⟫_ℝ + (1 / 2 : ℝ) * ‖u + r‖ ^ 2)
      Set.univ ((1 / 2 : ℝ) • (c - r)) := by
  rw [isMinOn_univ_iff]
  intro u
  have hid :
      ((1 / 2 : ℝ) * ‖u‖ ^ 2 - ⟪c, u⟫_ℝ + (1 / 2 : ℝ) * ‖u + r‖ ^ 2) -
        ((1 / 2 : ℝ) * ‖(1 / 2 : ℝ) • (c - r)‖ ^ 2 - ⟪c, (1 / 2 : ℝ) • (c - r)⟫_ℝ +
          (1 / 2 : ℝ) * ‖(1 / 2 : ℝ) • (c - r) + r‖ ^ 2) =
      ‖u - (1 / 2 : ℝ) • (c - r)‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm r u, real_inner_comm r c, real_inner_comm u c]
    ring
  have hnonneg : 0 ≤ ‖u - (1 / 2 : ℝ) • (c - r)‖ ^ 2 := sq_nonneg _
  linarith

private lemma half_norm_sq_add_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x₁ x' : H) :
    (1 / 2 : ℝ) * ‖x₁‖ ^ 2 + ⟪x' - x₁, x₁⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x'‖ ^ 2 := by
  have hid :
      (1 / 2 : ℝ) * ‖x'‖ ^ 2 - ((1 / 2 : ℝ) * ‖x₁‖ ^ 2 + ⟪x' - x₁, x₁⟫_ℝ) =
        (1 / 2 : ℝ) * ‖x' - x₁‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_comm x₁ x']
    ring
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖x' - x₁‖ ^ 2 := by positivity
  linarith

private lemma ofLp_add_fin {n : ℕ} (x y : WithLp 2 (Fin n → ℝ)) (i : Fin n) :
    (x + y).ofLp i = x.ofLp i + y.ofLp i := by
  rw [WithLp.ofLp_add]; rfl

private lemma ofLp_sub_fin {n : ℕ} (x y : WithLp 2 (Fin n → ℝ)) (i : Fin n) :
    (x - y).ofLp i = x.ofLp i - y.ofLp i := by
  rw [WithLp.ofLp_sub]; rfl

private lemma ofLp_smul_fin {n : ℕ} (c : ℝ) (x : WithLp 2 (Fin n → ℝ)) (i : Fin n) :
    (c • x).ofLp i = c * x.ofLp i := by
  rw [WithLp.ofLp_smul]; rfl

private lemma ofLp_neg_fin {n : ℕ} (x : WithLp 2 (Fin n → ℝ)) (i : Fin n) :
    (-x).ofLp i = -x.ofLp i := by
  rw [WithLp.ofLp_neg]; rfl

private lemma ofLp_zero_fin {n : ℕ} (i : Fin n) :
    (0 : WithLp 2 (Fin n → ℝ)).ofLp i = 0 :=
  rfl

end Helpers

/-! ### Case-1 Counterexample to the Diagonal Metric Formula (`average_rate.tex:564`) -/

section Counterexample

/-- **Refutation of the diagonal metric prose formula (`average_rate.tex:564`)**:
On `E₁ := EuclideanSpace ℝ (Fin 1)` with `f = g* = 0`, `A = I`, `η = 1 / 2`, and `z 0 = (1, 0)`,
the Linearized PDHG sequence satisfies `IsLinearizedPdhgIter`, yet at
`k = 0` we have `(1 / η) • (z 0 - z 1) = (0, 1) ≠ (1 / 2, 1) = F 1`. -/
theorem linearizedPdhg_diagMetric_counterexample :
    let E₁ := EuclideanSpace ℝ (Fin 1)
    let A : E₁ →L[ℝ] E₁ := ContinuousLinearMap.id ℝ E₁
    let z : ℕ → WithLp 2 (E₁ × E₁) :=
      Nat.rec (WithLp.toLp 2 (WithLp.toLp 2 ![1], 0)) fun _ zk ↦
        WithLp.toLp 2
          (zk.ofLp.1 + (1 / 2 : ℝ) • zk.ofLp.2,
           zk.ofLp.2 -
             (1 / 2 : ℝ) • ((2 : ℝ) • (zk.ofLp.1 + (1 / 2 : ℝ) • zk.ofLp.2) - zk.ofLp.1))
    IsLinearizedPdhgIter (fun _ ↦ (0 : E₁)) (fun _ ↦ (0 : E₁)) A A (1 / 2 : ℝ) z ∧
      ¬ IsLinearizedUpdate
          ((1 / (1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ (WithLp 2 (E₁ × E₁)))
          (fun k ↦ WithLp.toLp 2 (-A (z k).ofLp.2, A (z k).ofLp.1)) z := by
  intro E₁ A z
  refine ⟨fun _ ↦ ⟨by simp [z, A], by simp [z, A]⟩, fun hupd ↦ ?_⟩
  have h0 := congrArg (fun p : WithLp 2 (E₁ × E₁) ↦ p.ofLp.1.ofLp 0) (hupd 0)
  change (1 / (1 / 2 : ℝ)) * ((!₂[1] : E₁) - ((!₂[1] : E₁) + (1 / 2 : ℝ) • (0 : E₁))).ofLp 0 =
    (-(0 - (1 / 2 : ℝ) •
      ((2 : ℝ) • ((!₂[1] : E₁) + (1 / 2 : ℝ) • (0 : E₁)) - (!₂[1] : E₁)))).ofLp 0 at h0
  simp at h0
  norm_num at h0

end Counterexample

/-! ### Non-Stationary, Non-Zero-Potential Joint Witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonStationaryWitness

/-- **Non-stationary, non-zero-potential witness on `E₂ := EuclideanSpace ℝ (Fin 2)`**:
Constructs non-stationary trajectories (`z 1 ≠ z 0`) with strictly positive initial potentials
for gradient descent (`η = 1 / 2`), Linearized PDHG (`A (x₀, x₁) = (x₁, 0)`, `η = 1 / 2`),
three-block ADMM (`A = B = I`, `b = (3, 0)`, `η = 1`), and inexact PDHG on bounded closed balls
`X₀ = Λ₀ = closedBall 0 1` (`eps 1 ≠ 0`, `η = 1`). -/
theorem euclideanFin2_nonstationary_ergodic_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let f_gd : E₂ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let x_gd : ℕ → E₂ := fun k ↦ (1 / 2 : ℝ) ^ k • WithLp.toLp 2 ![2, 0]
    let A : E₂ →L[ℝ] E₂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 1, 0]
          map_add' := fun _ _ ↦ by
            apply WithLp.ofLp_injective 2; ext i
            fin_cases i <;> (rw [ofLp_add_fin, ofLp_add_fin]; simp)
          map_smul' := fun _ _ ↦ by
            apply WithLp.ofLp_injective 2; ext i
            fin_cases i <;> (rw [ofLp_smul_fin, ofLp_smul_fin]; simp) }
    let A_adj : E₂ →L[ℝ] E₂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun lam ↦ WithLp.toLp 2 ![0, lam.ofLp 0]
          map_add' := fun _ _ ↦ by
            apply WithLp.ofLp_injective 2; ext i
            fin_cases i <;> (rw [ofLp_add_fin, ofLp_add_fin]; simp)
          map_smul' := fun _ _ ↦ by
            apply WithLp.ofLp_injective 2; ext i
            fin_cases i <;> (rw [ofLp_smul_fin, ofLp_smul_fin]; simp) }
    let z_lpdhg : ℕ → WithLp 2 (E₂ × E₂) :=
      Nat.rec (WithLp.toLp 2 (WithLp.toLp 2 ![0, 4], 0)) fun _ zk ↦
        let xNext := zk.ofLp.1 - (1 / 2 : ℝ) • (zk.ofLp.1 - A_adj zk.ofLp.2)
        let lamNext := zk.ofLp.2 - (1 / 2 : ℝ) • (zk.ofLp.2 + A ((2 : ℝ) • xNext - zk.ofLp.1))
        WithLp.toLp 2 (xNext, lamNext)
    let b : E₂ := WithLp.toLp 2 ![3, 0]
    let z_admm : ℕ → WithLp 2 (E₂ × WithLp 2 (E₂ × E₂)) :=
      Nat.rec (WithLp.toLp 2 (0, WithLp.toLp 2 (0, 0))) fun _ zk ↦
        let yNext := (1 / 2 : ℝ) • (zk.ofLp.2.ofLp.2 - (zk.ofLp.2.ofLp.1 - b))
        let lamNext := zk.ofLp.2.ofLp.2 - (zk.ofLp.2.ofLp.1 + yNext - b)
        let xNext := (1 / 2 : ℝ) • (lamNext - (yNext - b))
        WithLp.toLp 2 (yNext, WithLp.toLp 2 (xNext, lamNext))
    let w_admm : WithLp 2 (E₂ × WithLp 2 (E₂ × E₂)) :=
      WithLp.toLp 2 (WithLp.toLp 2 ![1, 0], WithLp.toLp 2 (WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![1,
        0]))
    let X₀ : Set E₂ := Metric.closedBall 0 1
    let Λ₀ : Set E₂ := Metric.closedBall 0 1
    let eps : ℕ → WithLp 2 (E₂ × E₂) :=
      fun k ↦ WithLp.toLp 2 (WithLp.toLp 2 ![(2 / 3 : ℝ) * (3 / 4 : ℝ) ^ (k + 1), 0], 0)
    let z_inexact : ℕ → WithLp 2 (E₂ × E₂) :=
      fun k ↦ WithLp.toLp 2 (WithLp.toLp 2 ![(3 / 4 : ℝ) ^ (k + 1), 0], 0)
    (ConvexOn ℝ Set.univ f_gd ∧ TauCeti.HasLipschitzGrad 1 f_gd id ∧
      x_gd 1 ≠ x_gd 0 ∧ 0 < ‖(0 : E₂) - x_gd 0‖ ^ 2 ∧
      IsGradientDescentIter id (1 / 2 : ℝ) x_gd) ∧
    (A ≠ 0 ∧ (∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ) ∧
      (1 / 2 : ℝ) * (1 + ‖A‖) ≤ 1 ∧ z_lpdhg 1 ≠ z_lpdhg 0 ∧
      0 < Optimization.psdNormSq (Optimization.symmBlockOp (1 / (1 / 2 : ℝ)) A A_adj)
        (0 - z_lpdhg 0) ∧
      IsLinearizedPdhgIter id id A A_adj (1 / 2 : ℝ) z_lpdhg) ∧
    (b ≠ 0 ∧
      (ContinuousLinearMap.id ℝ E₂) w_admm.ofLp.2.ofLp.1 +
        (ContinuousLinearMap.id ℝ E₂) w_admm.ofLp.1 = b ∧
      z_admm 1 ≠ z_admm 0 ∧
      0 < Optimization.psdNormSq
        (Optimization.admmBlockOp (Y := E₂) 1
          (ContinuousLinearMap.id ℝ E₂) (ContinuousLinearMap.id ℝ E₂))
        (w_admm - z_admm 0) ∧
      IsAdmmIterReal f_gd f_gd
        (ContinuousLinearMap.id ℝ E₂) (ContinuousLinearMap.id ℝ E₂)
        (ContinuousLinearMap.id ℝ E₂) (ContinuousLinearMap.id ℝ E₂) b 1 z_admm) ∧
    (Bornology.IsBounded X₀ ∧ Bornology.IsBounded Λ₀ ∧
      eps 1 ≠ 0 ∧ z_inexact 1 ≠ z_inexact 0 ∧
      0 < Optimization.psdNormSq
        (Optimization.symmBlockOp (1 / (1 : ℝ)) (0 : E₂ →L[ℝ] E₂) 0) (0 - z_inexact 0) ∧
      IsInexactProxIter
        (Optimization.symmBlockOp (1 / (1 : ℝ)) (0 : E₂ →L[ℝ] E₂) 0)
        (Optimization.constrainedSaddleSubdiff X₀ Λ₀ (pdhgLagReal f_gd 0 f_gd))
        eps z_inexact) := by
  intro E₂ f_gd x_gd A A_adj z_lpdhg b z_admm w_admm X₀ Λ₀ eps z_inexact
  refine ⟨⟨convexOn_half_norm_sq, hasLipschitzGrad_half_norm_sq, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, fun _ ↦ ⟨rfl, rfl⟩⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨Metric.isBounded_closedBall, Metric.isBounded_closedBall, ?_, ?_, ?_, ?_⟩⟩
  · intro h0
    have h0' := congrArg (fun v : E₂ ↦ v.ofLp 0) h0
    simp only [x_gd] at h0'
    rw [ofLp_smul_fin, ofLp_smul_fin] at h0'
    simp at h0'
  · rw [EuclideanSpace.norm_eq]
    simp only [x_gd, Fin.sum_univ_two, pow_zero, one_smul, zero_sub]
    rw [ofLp_neg_fin, ofLp_neg_fin]
    simp
  · intro k
    dsimp only [x_gd, id_eq]
    rw [pow_succ', ← smul_smul]
    module
  · intro hA0
    have h0 := congrArg (fun T : E₂ →L[ℝ] E₂ ↦ (T (WithLp.toLp 2 ![0, 1])).ofLp 0) hA0
    simp only [A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, zero_apply] at h0
    rw [ofLp_zero_fin] at h0
    norm_num at h0
  · intro x lam
    dsimp only [A, A_adj]
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  · have hnormA : ‖A‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, one_mul,
        Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp only [A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [sq_nonneg (x.ofLp 0)]
    linarith
  · intro h0
    have h0' := congrArg (fun p : WithLp 2 (E₂ × E₂) ↦ p.ofLp.1.ofLp 1) h0
    change (!₂[0, 4] - (1 / 2 : ℝ) • (!₂[0, 4] - !₂[0, (0 : E₂).ofLp 0])).ofLp 1 =
      (!₂[0, 4] : E₂).ofLp 1 at h0'
    rw [ofLp_sub_fin, ofLp_smul_fin, ofLp_sub_fin] at h0'
    simp at h0'
  · have hzl0 : z_lpdhg 0 = WithLp.toLp 2 (!₂[0, 4], 0) := rfl
    rw [Optimization.psdNormSq_def, Optimization.symmBlockOp_apply, WithLp.prod_inner_apply, hzl0]
    simp only [zero_sub, WithLp.ofLp_neg, Prod.fst_neg, Prod.snd_neg, A, A_adj,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [ofLp_add_fin, ofLp_add_fin, ofLp_smul_fin, ofLp_smul_fin, ofLp_neg_fin, ofLp_neg_fin,
      ofLp_neg_fin, ofLp_neg_fin]
    simp
  · intro hb
    have hb0 := congrArg (fun v : E₂ ↦ v.ofLp 0) hb
    simp only [b, Matrix.cons_val_zero] at hb0
    rw [ofLp_zero_fin] at hb0
    norm_num at hb0
  · apply WithLp.ofLp_injective 2; ext i
    fin_cases i
    · simp only [w_admm, b, ContinuousLinearMap.id_apply]; rw [ofLp_add_fin]; simp; norm_num
    · simp only [w_admm, b, ContinuousLinearMap.id_apply]; rw [ofLp_add_fin]; simp
  · intro h0
    have h0' := congrArg (fun p : WithLp 2 (E₂ × WithLp 2 (E₂ × E₂)) ↦ p.ofLp.1.ofLp 0) h0
    change ((1 / 2 : ℝ) • ((0 : E₂) - ((0 : E₂) - b))).ofLp 0 = (0 : E₂).ofLp 0 at h0'
    simp only [b, zero_sub, neg_neg] at h0'
    rw [ofLp_smul_fin] at h0'
    simp at h0'
  · have hz0 : z_admm 0 = WithLp.toLp 2 (0, WithLp.toLp 2 (0, 0)) := rfl
    rw [Optimization.psdNormSq_def, Optimization.admmBlockOp_apply, hz0]
    simp only [w_admm, ContinuousLinearMap.id_apply, WithLp.prod_inner_apply,
      WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, one_div, inv_one, one_smul]
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [ofLp_sub_fin, ofLp_sub_fin, ofLp_sub_fin, ofLp_sub_fin, ofLp_add_fin, ofLp_add_fin,
      ofLp_neg_fin, ofLp_neg_fin, ofLp_sub_fin, ofLp_sub_fin]
    simp
    norm_num
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · have hrew : ∀ y : E₂,
          (z_admm k).ofLp.2.ofLp.1 + y - b = y + ((z_admm k).ofLp.2.ofLp.1 - b) :=
        fun y ↦ by abel
      have hmin := isMinOn_admm_half_norm_sq (z_admm k).ofLp.2.ofLp.2
        ((z_admm k).ofLp.2.ofLp.1 - b)
      simpa only [f_gd, ContinuousLinearMap.id_apply, hrew] using hmin
    · simp only [z_admm, ContinuousLinearMap.id_apply, one_smul]
    · have hrew : ∀ x : E₂,
          x + (z_admm (k + 1)).ofLp.1 - b = x + ((z_admm (k + 1)).ofLp.1 - b) :=
        fun x ↦ by abel
      have hmin := isMinOn_admm_half_norm_sq (z_admm (k + 1)).ofLp.2.ofLp.2
        ((z_admm (k + 1)).ofLp.1 - b)
      simpa only [f_gd, ContinuousLinearMap.id_apply, hrew] using hmin
  · intro heps
    have h0 := congrArg (fun p : WithLp 2 (E₂ × E₂) ↦ p.ofLp.1.ofLp 0) heps
    simp [eps] at h0
  · intro h0
    have h0' := congrArg (fun p : WithLp 2 (E₂ × E₂) ↦ p.ofLp.1.ofLp 0) h0
    simp [z_inexact] at h0'
    norm_num at h0'
  · rw [Optimization.psdNormSq_def, Optimization.symmBlockOp_apply]
    simp only [z_inexact, zero_sub, WithLp.ofLp_neg, Prod.fst_neg, Prod.snd_neg,
      WithLp.prod_inner_apply, zero_apply, add_zero, zero_add,
      inner_neg_left, inner_neg_right, one_div, inv_one, one_smul,
      real_inner_self_eq_norm_sq, inner_zero_left]
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
    norm_num
  · intro k
    rw [Optimization.mem_constrainedSaddleSubdiff_iff]
    have hx_mem : (z_inexact (k + 1)).ofLp.1 ∈ X₀ := by
      simp only [X₀, z_inexact, Metric.mem_closedBall, dist_zero_right]
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      have hpow_le : (3 / 4 : ℝ) ^ (k + 1 + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hpow_nonneg : 0 ≤ (3 / 4 : ℝ) ^ (k + 1 + 1) := by positivity
      have hsq : ((3 / 4 : ℝ) ^ (k + 1 + 1)) ^ 2 + 0 ^ 2 ≤ 1 := by nlinarith
      calc Real.sqrt (((3 / 4 : ℝ) ^ (k + 1 + 1)) ^ 2 + 0 ^ 2)
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
        _ = 1 := Real.sqrt_one
    have hlam_mem : (z_inexact (k + 1)).ofLp.2 ∈ Λ₀ := by simp [Λ₀, z_inexact]
    have hw1 :
        (Optimization.symmBlockOp (1 / (1 : ℝ)) (0 : E₂ →L[ℝ] E₂) 0
          (z_inexact k - z_inexact (k + 1)) + eps (k + 1)).ofLp.1 =
        (z_inexact (k + 1)).ofLp.1 := by
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i
      · simp only [Optimization.symmBlockOp_apply, z_inexact, eps, pow_succ,
          zero_apply, add_zero, WithLp.ofLp_add, WithLp.ofLp_sub,
          Prod.fst_add, Prod.fst_sub, one_div, inv_one, one_smul]
        rw [ofLp_add_fin, ofLp_sub_fin]
        simp
        ring
      · simp only [Optimization.symmBlockOp_apply, z_inexact, eps, pow_succ,
          zero_apply, add_zero, WithLp.ofLp_add, WithLp.ofLp_sub,
          Prod.fst_add, Prod.fst_sub, one_div, inv_one, one_smul]
        rw [ofLp_add_fin, ofLp_sub_fin]
        simp
    have hw2 :
        (Optimization.symmBlockOp (1 / (1 : ℝ)) (0 : E₂ →L[ℝ] E₂) 0
          (z_inexact k - z_inexact (k + 1)) + eps (k + 1)).ofLp.2 = 0 := by
      simp [Optimization.symmBlockOp_apply, z_inexact, eps]
    refine ⟨hx_mem, hlam_mem, fun x' _ ↦ ?_, fun lam' _ ↦ ?_⟩
    · rw [hw1]
      simp only [pdhgLagReal_def, f_gd, z_inexact, zero_apply, inner_zero_right, sub_zero,
        norm_zero, zero_pow two_ne_zero, mul_zero]
      exact half_norm_sq_add_inner_le _ x'
    · rw [hw2]
      simp only [pdhgLagReal_def, f_gd, z_inexact, zero_apply, inner_zero_right, sub_zero,
        norm_zero, zero_pow two_ne_zero, mul_zero]
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖lam'‖ ^ 2 := by positivity
      linarith

end NonStationaryWitness

/-! ### Additional PPM, PDHG, ADMM Remark 1, and Inexact ADMM Joint Witness -/

section AdditionalWitnesses

private lemma isMinOn_pdhg_quad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c x₀ : H) :
    IsMinOn (fun u : H ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪c, u - x₀⟫_ℝ + ‖u - x₀‖ ^ 2)
      Set.univ ((1 / 3 : ℝ) • ((2 : ℝ) • x₀ - c)) := by
  rw [isMinOn_univ_iff]
  intro u
  have hid :
      ((1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪c, u - x₀⟫_ℝ + ‖u - x₀‖ ^ 2) -
        ((1 / 2 : ℝ) * ‖(1 / 3 : ℝ) • ((2 : ℝ) • x₀ - c)‖ ^ 2 +
          ⟪c, (1 / 3 : ℝ) • ((2 : ℝ) • x₀ - c) - x₀⟫_ℝ +
          ‖(1 / 3 : ℝ) • ((2 : ℝ) • x₀ - c) - x₀‖ ^ 2) =
      (3 / 2 : ℝ) * ‖u - (1 / 3 : ℝ) • ((2 : ℝ) • x₀ - c)‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x₀ u, real_inner_comm c u, real_inner_comm c x₀]
    ring
  have hnonneg :
      0 ≤ (3 / 2 : ℝ) * ‖u - (1 / 3 : ℝ) • ((2 : ℝ) • x₀ - c)‖ ^ 2 := by
    positivity
  linarith

private lemma mem_closedBall_fin2_of_abs_le {c : ℝ} (hc : |c| ≤ 3) :
    !₂[c, 0] ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [Real.sqrt_sq_eq_abs]
  exact hc

/-- **Joint witness on `E₂ := EuclideanSpace ℝ (Fin 2)` for PPM, real PDHG, ADMM Remark 1,
and inexact ADMM**:
constructs non-stationary trajectories (`z 1 ≠ z 0`) with strictly positive initial potentials for
PPM (`ppm_ergodic_rate`), real PDHG (`pdhg_ergodic_rate_real`, `A ≠ 0`), ADMM Remark 1
saddle-point optimality and feasibility (`b ≠ 0`), and inexact ADMM (`inexact_admm_ergodic_rate`,
`b ≠ 0`, `eps 1 ≠ 0`) on `Metric.closedBall 0 3`. -/
theorem euclideanFin2_ppm_pdhg_admm_remark_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let L_ppm : E₂ → E₂ → ℝ := fun x lam ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖lam‖ ^ 2
    let z_ppm : ℕ → WithLp 2 (E₂ × E₂) :=
      fun k ↦ WithLp.toLp 2 ((1 / 2 : ℝ) ^ k • !₂[2, 0], (1 / 2 : ℝ) ^ k • !₂[0, 2])
    let f_quad : E₂ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let A : E₂ →L[ℝ] E₂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ !₂[x.ofLp 1, 0]
          map_add' := fun _ _ ↦ by
            apply WithLp.ofLp_injective 2; ext i
            fin_cases i <;> (rw [ofLp_add_fin, ofLp_add_fin]; simp)
          map_smul' := fun _ _ ↦ by
            apply WithLp.ofLp_injective 2; ext i
            fin_cases i <;> (rw [ofLp_smul_fin, ofLp_smul_fin]; simp) }
    let A_adj : E₂ →L[ℝ] E₂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun lam ↦ !₂[0, lam.ofLp 0]
          map_add' := fun _ _ ↦ by
            apply WithLp.ofLp_injective 2; ext i
            fin_cases i <;> (rw [ofLp_add_fin, ofLp_add_fin]; simp)
          map_smul' := fun _ _ ↦ by
            apply WithLp.ofLp_injective 2; ext i
            fin_cases i <;> (rw [ofLp_smul_fin, ofLp_smul_fin]; simp) }
    let z_pdhg : ℕ → WithLp 2 (E₂ × E₂) :=
      Nat.rec (WithLp.toLp 2 (!₂[0, 6], !₂[3, 0])) fun _ zk ↦
        let xNext := (1 / 3 : ℝ) • ((2 : ℝ) • zk.ofLp.1 + A_adj zk.ofLp.2)
        let lamNext := (1 / 3 : ℝ) • ((2 : ℝ) • zk.ofLp.2 - A ((2 : ℝ) • xNext - zk.ofLp.1))
        WithLp.toLp 2 (xNext, lamNext)
    let b_admm : E₂ := !₂[3, 0]
    let xStar : E₂ := !₂[3 / 2, 0]
    let yStar : E₂ := !₂[3 / 2, 0]
    let lamStar : E₂ := !₂[3 / 2, 0]
    let b_iadmm : E₂ := !₂[2, 0]
    let Z₀ : Set E₂ := Metric.closedBall 0 3
    let z_iadmm : ℕ → WithLp 2 (E₂ × WithLp 2 (E₂ × E₂)) := fun k ↦
      WithLp.toLp 2 (!₂[1 - (1 / 2 : ℝ) ^ k, 0],
        WithLp.toLp 2 (!₂[1 - (1 / 2 : ℝ) ^ k, 0], !₂[1 + (1 / 2 : ℝ) ^ k, 0]))
    let eps_iadmm : ℕ → WithLp 2 (E₂ × WithLp 2 (E₂ × E₂)) := fun k ↦
      WithLp.toLp 2 (!₂[-(2 * (1 / 2 : ℝ) ^ k), 0],
        WithLp.toLp 2 (0, !₂[-(4 * (1 / 2 : ℝ) ^ k), 0]))
    let w_iadmm : WithLp 2 (E₂ × WithLp 2 (E₂ × E₂)) :=
      WithLp.toLp 2 (!₂[1, 0], WithLp.toLp 2 (!₂[1, 0], !₂[1, 0]))
    ((∀ lam, ConvexOn ℝ Set.univ (fun x ↦ L_ppm x lam)) ∧
      (∀ x, ConcaveOn ℝ Set.univ (fun lam ↦ L_ppm x lam)) ∧
      z_ppm 1 ≠ z_ppm 0 ∧
      0 < ‖(0 : WithLp 2 (E₂ × E₂)) - z_ppm 0‖ ^ 2 ∧
      IsPpmIter L_ppm 1 z_ppm) ∧
    (A ≠ 0 ∧ (∀ x lam, ⟪A x, lam⟫_ℝ = ⟪x, A_adj lam⟫_ℝ) ∧
      (1 / 2 : ℝ) * ‖A‖ ≤ 1 ∧ z_pdhg 1 ≠ z_pdhg 0 ∧
      0 < Optimization.psdNormSq (Optimization.symmBlockOp (1 / (1 / 2 : ℝ)) A A_adj)
        (0 - z_pdhg 0) ∧
      IsPdhgIterReal f_quad f_quad A A_adj (1 / 2 : ℝ) z_pdhg) ∧
    (b_admm ≠ 0 ∧ lamStar ≠ 0 ∧
      ContinuousLinearMap.id ℝ E₂ xStar + ContinuousLinearMap.id ℝ E₂ yStar = b_admm ∧
      ∀ x y : E₂, f_quad xStar + f_quad yStar ≤ f_quad x + f_quad y -
        ⟪lamStar, ContinuousLinearMap.id ℝ E₂ x + ContinuousLinearMap.id ℝ E₂ y - b_admm⟫_ℝ) ∧
    (b_iadmm ≠ 0 ∧ eps_iadmm 1 ≠ 0 ∧ z_iadmm 1 ≠ z_iadmm 0 ∧
      w_iadmm ∈ {z | z.ofLp.1 ∈ Z₀ ∧ z.ofLp.2.ofLp.1 ∈ Z₀ ∧ z.ofLp.2.ofLp.2 ∈ Z₀} ∧
      (∀ k : ℕ, z_iadmm (k + 1) ∈
        {z | z.ofLp.1 ∈ Z₀ ∧ z.ofLp.2.ofLp.1 ∈ Z₀ ∧ z.ofLp.2.ofLp.2 ∈ Z₀}) ∧
      0 < Optimization.psdNormSq
        (Optimization.admmBlockOp (Y := E₂) 1
          (ContinuousLinearMap.id ℝ E₂) (ContinuousLinearMap.id ℝ E₂))
        (w_iadmm - z_iadmm 0) ∧
      IsInexactProxIter
        (Optimization.admmBlockOp (Y := E₂) 1
          (ContinuousLinearMap.id ℝ E₂) (ContinuousLinearMap.id ℝ E₂))
        (admmSaddleSubdiff (fun x ↦ (f_quad x : EReal)) (fun y ↦ (f_quad y : EReal))
          (ContinuousLinearMap.id ℝ E₂) (ContinuousLinearMap.id ℝ E₂)
          (ContinuousLinearMap.id ℝ E₂) (ContinuousLinearMap.id ℝ E₂) b_iadmm)
        eps_iadmm z_iadmm) := by
  intro E₂ L_ppm z_ppm f_quad A A_adj z_pdhg b_admm xStar yStar lamStar
    b_iadmm Z₀ z_iadmm eps_iadmm w_iadmm
  have h_ppm_ne : z_ppm 1 ≠ z_ppm 0 := by
    intro h0
    have h0' := congrArg (fun p : WithLp 2 (E₂ × E₂) ↦ p.ofLp.1.ofLp 0) h0
    simp only [z_ppm] at h0'
    rw [ofLp_smul_fin, ofLp_smul_fin] at h0'
    simp at h0'
  refine ⟨⟨?_, ?_, h_ppm_ne, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro lam
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    have h := (convexOn_half_norm_sq (H := E₂)).2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    dsimp only [smul_eq_mul] at h ⊢
    dsimp only [L_ppm]
    have hc : a * ((1 / 2 : ℝ) * ‖lam‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖lam‖ ^ 2) =
        (1 / 2 : ℝ) * ‖lam‖ ^ 2 := by
      rw [← add_mul, hab, one_mul]
    linarith
  · intro x
    refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
    have h := (convexOn_half_norm_sq (H := E₂)).2
      (Set.mem_univ lam₁) (Set.mem_univ lam₂) ha hb hab
    dsimp only [smul_eq_mul] at h ⊢
    dsimp only [L_ppm]
    have hc : a * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖x‖ ^ 2) =
        (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
      rw [← add_mul, hab, one_mul]
    linarith
  · have hz0 : z_ppm 0 ≠ 0 := by
      intro h0
      have h0' := congrArg (fun p : WithLp 2 (E₂ × E₂) ↦ p.ofLp.1.ofLp 0) h0
      simp [z_ppm] at h0'
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz0)))
  · intro k
    refine ⟨?_, ?_⟩
    · have hx_step : (z_ppm (k + 1)).ofLp.1 = (1 / 2 : ℝ) • (z_ppm k).ofLp.1 := by
        dsimp only [z_ppm]
        rw [pow_succ', ← smul_smul]
      rw [isMinOn_univ_iff]
      intro x
      have hmin := (isMinOn_univ_iff.1
        (isMinOn_admm_half_norm_sq (0 : E₂) (-(z_ppm k).ofLp.1))) x
      have hx_arg : (1 / 2 : ℝ) • ((0 : E₂) - -(z_ppm k).ofLp.1) = (z_ppm (k + 1)).ofLp.1 := by
        rw [zero_sub, neg_neg, ← hx_step]
      rw [hx_arg] at hmin
      simp only [inner_zero_left, sub_zero, ← sub_eq_add_neg] at hmin
      rw [mul_one]
      dsimp only [L_ppm]
      linarith
    · have hlam_step : (z_ppm (k + 1)).ofLp.2 = (1 / 2 : ℝ) • (z_ppm k).ofLp.2 := by
        dsimp only [z_ppm]
        rw [pow_succ', ← smul_smul]
      rw [isMinOn_univ_iff]
      intro lam
      have hmin := (isMinOn_univ_iff.1
        (isMinOn_admm_half_norm_sq (0 : E₂) (-(z_ppm k).ofLp.2))) lam
      have hlam_arg :
          (1 / 2 : ℝ) • ((0 : E₂) - -(z_ppm k).ofLp.2) = (z_ppm (k + 1)).ofLp.2 := by
        rw [zero_sub, neg_neg, ← hlam_step]
      rw [hlam_arg] at hmin
      simp only [inner_zero_left, sub_zero, ← sub_eq_add_neg] at hmin
      rw [mul_one]
      dsimp only [L_ppm]
      linarith
  · intro hA0
    have h0 := congrArg (fun T : E₂ →L[ℝ] E₂ ↦ (T !₂[0, 1]).ofLp 0) hA0
    simp only [A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, zero_apply] at h0
    rw [ofLp_zero_fin] at h0
    norm_num at h0
  · intro x lam
    dsimp only [A, A_adj]
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  · have hnormA : ‖A‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, one_mul,
        Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp only [A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [sq_nonneg (x.ofLp 0)]
    linarith
  · intro h0
    have h0' := congrArg (fun p : WithLp 2 (E₂ × E₂) ↦ p.ofLp.1.ofLp 1) h0
    change ((1 / 3 : ℝ) • ((2 : ℝ) • (!₂[0, 6] : E₂) + A_adj !₂[3, 0])).ofLp 1 =
      (!₂[0, 6] : E₂).ofLp 1 at h0'
    rw [ofLp_smul_fin, ofLp_add_fin, ofLp_smul_fin] at h0'
    simp [A_adj] at h0'
    norm_num at h0'
  · have hzp0 : z_pdhg 0 = WithLp.toLp 2 (!₂[0, 6], !₂[3, 0]) := rfl
    rw [Optimization.psdNormSq_def, Optimization.symmBlockOp_apply, WithLp.prod_inner_apply, hzp0]
    simp only [zero_sub, WithLp.ofLp_neg, Prod.fst_neg, Prod.snd_neg, A, A_adj,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    repeat (first | rw [ofLp_add_fin] | rw [ofLp_smul_fin] | rw [ofLp_neg_fin])
    simp
    norm_num
  · intro k
    refine ⟨?_, ?_⟩
    · have hmin := isMinOn_pdhg_quad (-A_adj (z_pdhg k).ofLp.2) (z_pdhg k).ofLp.1
      have hgoal :
          (1 / 3 : ℝ) • ((2 : ℝ) • (z_pdhg k).ofLp.1 - -A_adj (z_pdhg k).ofLp.2) =
            (z_pdhg (k + 1)).ofLp.1 := by
        rw [sub_neg_eq_add]
      rw [hgoal] at hmin
      have hhalf : (1 / (2 * (1 / 2 : ℝ))) = 1 := by norm_num
      simpa only [f_quad, hhalf, one_mul, inner_neg_left, ← sub_eq_add_neg] using hmin
    · have hmin := isMinOn_pdhg_quad
        (A ((2 : ℝ) • (z_pdhg (k + 1)).ofLp.1 - (z_pdhg k).ofLp.1)) (z_pdhg k).ofLp.2
      have hhalf : (1 / (2 * (1 / 2 : ℝ))) = 1 := by norm_num
      simpa only [f_quad, hhalf, one_mul] using hmin
  · intro hb
    have hb0 := congrArg (fun v : E₂ ↦ v.ofLp 0) hb
    simp only [b_admm, Matrix.cons_val_zero] at hb0
    rw [ofLp_zero_fin] at hb0
    norm_num at hb0
  · intro hlam
    have hlam0 := congrArg (fun v : E₂ ↦ v.ofLp 0) hlam
    simp only [lamStar, Matrix.cons_val_zero] at hlam0
    rw [ofLp_zero_fin] at hlam0
    norm_num at hlam0
  · apply WithLp.ofLp_injective 2; ext i
    fin_cases i
    · simp only [xStar, yStar, b_admm, ContinuousLinearMap.id_apply]
      rw [ofLp_add_fin]; simp
    · simp only [xStar, yStar, b_admm, ContinuousLinearMap.id_apply]
      rw [ofLp_add_fin]; simp
  · intro x y
    have hfeas : b_admm = xStar + yStar := by
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i
      · simp only [b_admm, xStar, yStar]; rw [ofLp_add_fin]; simp
      · simp only [b_admm, xStar, yStar]; rw [ofLp_add_fin]; simp
    have hinner :
        ⟪lamStar, ContinuousLinearMap.id ℝ E₂ x + ContinuousLinearMap.id ℝ E₂ y - b_admm⟫_ℝ =
          ⟪x - xStar, xStar⟫_ℝ + ⟪y - yStar, yStar⟫_ℝ := by
      rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hfeas,
        show x + y - (xStar + yStar) = (x - xStar) + (y - yStar) by abel,
        inner_add_right, real_inner_comm lamStar (x - xStar),
        real_inner_comm lamStar (y - yStar)]
    rw [hinner]
    dsimp only [f_quad]
    linarith [half_norm_sq_add_inner_le xStar x, half_norm_sq_add_inner_le yStar y]
  · intro hb
    have hb0 := congrArg (fun v : E₂ ↦ v.ofLp 0) hb
    simp only [b_iadmm, Matrix.cons_val_zero] at hb0
    rw [ofLp_zero_fin] at hb0
    norm_num at hb0
  · intro heps
    have h0 := congrArg (fun p : WithLp 2 (E₂ × WithLp 2 (E₂ × E₂)) ↦ p.ofLp.1.ofLp 0) heps
    simp [eps_iadmm] at h0
  · intro h0
    have h0' := congrArg (fun p : WithLp 2 (E₂ × WithLp 2 (E₂ × E₂)) ↦ p.ofLp.1.ofLp 0) h0
    simp [z_iadmm] at h0'
    norm_num at h0'
  · refine ⟨mem_closedBall_fin2_of_abs_le (by norm_num),
      mem_closedBall_fin2_of_abs_le (by norm_num),
      mem_closedBall_fin2_of_abs_le (by norm_num)⟩
  · intro k
    have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨mem_closedBall_fin2_of_abs_le ?_, mem_closedBall_fin2_of_abs_le ?_,
      mem_closedBall_fin2_of_abs_le ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  · rw [Optimization.psdNormSq_admmBlockOp_eq zero_lt_one (fun _ _ ↦ rfl)]
    simp only [Real.sqrt_one, one_smul, inv_one, ContinuousLinearMap.id_apply,
      w_iadmm, z_iadmm, pow_zero, WithLp.ofLp_sub, Prod.snd_sub, Prod.fst_sub]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    rw [ofLp_sub_fin, ofLp_sub_fin, ofLp_sub_fin, ofLp_sub_fin, ofLp_sub_fin, ofLp_sub_fin]
    simp
  · intro k
    rw [mem_admmSaddleSubdiff_iff]
    have hsub : ∀ u : E₂, u ∈ TauCeti.subdifferential (innerₗ E₂)
        (fun x ↦ (f_quad x : EReal)) u := by
      intro u
      rw [TauCeti.mem_subdifferential_iff]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x' ↦ ?_⟩
      rw [innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact half_norm_sq_add_inner_le u x'
    have hy_eq :
        (Optimization.admmBlockOp (Y := E₂) 1
          (ContinuousLinearMap.id ℝ E₂) (ContinuousLinearMap.id ℝ E₂)
          (z_iadmm k - z_iadmm (k + 1)) + eps_iadmm (k + 1)).ofLp.1 +
          (ContinuousLinearMap.id ℝ E₂) (z_iadmm (k + 1)).ofLp.2.ofLp.2 =
        (z_iadmm (k + 1)).ofLp.1 := by
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i
      · simp only [Optimization.admmBlockOp_apply, z_iadmm, eps_iadmm, pow_succ,
          ContinuousLinearMap.id_apply, WithLp.ofLp_add, Prod.fst_add, zero_add]
        rw [ofLp_add_fin]; simp; ring
      · simp only [Optimization.admmBlockOp_apply, z_iadmm, eps_iadmm, pow_succ,
          ContinuousLinearMap.id_apply, WithLp.ofLp_add, Prod.fst_add, zero_add]
        rw [ofLp_add_fin]; simp
    have hx_eq :
        (Optimization.admmBlockOp (Y := E₂) 1
          (ContinuousLinearMap.id ℝ E₂) (ContinuousLinearMap.id ℝ E₂)
          (z_iadmm k - z_iadmm (k + 1)) + eps_iadmm (k + 1)).ofLp.2.ofLp.1 +
          (ContinuousLinearMap.id ℝ E₂) (z_iadmm (k + 1)).ofLp.2.ofLp.2 =
        (z_iadmm (k + 1)).ofLp.2.ofLp.1 := by
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i
      · simp only [Optimization.admmBlockOp_apply, z_iadmm, eps_iadmm, pow_succ,
          ContinuousLinearMap.id_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
          Prod.snd_add, Prod.fst_add, Prod.snd_sub, Prod.fst_sub, one_smul]
        repeat (first | rw [ofLp_add_fin] | rw [ofLp_sub_fin] | rw [ofLp_zero_fin])
        simp; ring
      · simp only [Optimization.admmBlockOp_apply, z_iadmm, eps_iadmm, pow_succ,
          ContinuousLinearMap.id_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
          Prod.snd_add, Prod.fst_add, Prod.snd_sub, Prod.fst_sub, one_smul]
        repeat (first | rw [ofLp_add_fin] | rw [ofLp_sub_fin] | rw [ofLp_zero_fin])
        simp
    have hlam_eq :
        (Optimization.admmBlockOp (Y := E₂) 1
          (ContinuousLinearMap.id ℝ E₂) (ContinuousLinearMap.id ℝ E₂)
          (z_iadmm k - z_iadmm (k + 1)) + eps_iadmm (k + 1)).ofLp.2.ofLp.2 =
        (ContinuousLinearMap.id ℝ E₂) (z_iadmm (k + 1)).ofLp.2.ofLp.1 +
          (ContinuousLinearMap.id ℝ E₂) (z_iadmm (k + 1)).ofLp.1 - b_iadmm := by
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i
      · simp only [Optimization.admmBlockOp_apply, z_iadmm, eps_iadmm, b_iadmm, pow_succ,
          ContinuousLinearMap.id_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
          Prod.snd_add, Prod.snd_sub, Prod.fst_sub, one_div, inv_one, one_smul]
        repeat (first | rw [ofLp_add_fin] | rw [ofLp_sub_fin] | rw [ofLp_neg_fin])
        simp; ring
      · simp only [Optimization.admmBlockOp_apply, z_iadmm, eps_iadmm, b_iadmm, pow_succ,
          ContinuousLinearMap.id_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
          Prod.snd_add, Prod.snd_sub, Prod.fst_sub, one_div, inv_one, one_smul]
        repeat (first | rw [ofLp_add_fin] | rw [ofLp_sub_fin] | rw [ofLp_neg_fin])
        simp
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      ?_, ?_, hlam_eq⟩
    · rw [hy_eq]; exact hsub _
    · rw [hx_eq]; exact hsub _

end AdditionalWitnesses

end Papers.arxiv_2305_02165
