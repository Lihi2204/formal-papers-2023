module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Scieur, "Adaptive Quasi-Newton and
   Anderson Acceleration Framework with Explicit Global (Accelerated) Convergence Rates",
   arXiv:2305.19179 (v1), https://arxiv.org/abs/2305.19179. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19179.AcceleratedTrajectory
public import Papers.arxiv_2305_19179.StochasticConvergence

/-!
# Accelerated Parameter Bounds, Convergence Rates, and Joint Non-Vacuity Witness

Formalization under standard Lean axioms of the adaptive regularization parameter bounds
(`\label{prop:bound_lambdas}` in `missingproofs.tex:672-720`), the global accelerated convex
convergence rate (`\label{thm:rate_acc_sketch}` in `ms.tex:442-453`,
`missingproofs.tex:1051-1077`), and an explicit 2D joint non-vacuity witness for Damien Scieur,
*Adaptive Quasi-Newton and Anderson Acceleration Framework with Explicit Global (Accelerated)
Convergence Rates* (`arXiv:2305.19179v1`).

## Main declarations

* `accelOutOfSubspaceErr`, `accelSubspaceSup`, `accelRateConst`: out-of-subspace Hessian error
  `‖(I - P) ∇²f(y) P‖`, maximum error along outer steps `1 ≤ i < t` and inner trials
  `r ≤ m i`, and constant `C₄ = 30 κ (δ max(M₀, 4L) + S_t)`.
* `bound_lambdas`, `bound_lambdas_paper`: upper bounds on `λ_t^(1)` and `λ_t^(2)` along any
  `IsAccelTrajectory` (`\label{prop:bound_lambdas}`).
* `rate_acc_sketch_sharp`, `rate_acc_sketch`: global `O(1/t^3 + 1/t^2)` accelerated convex
  convergence rates (`\label{thm:rate_acc_sketch}`).
* `accel_nonvacuity_witness`: concrete 2D quadratic trajectory on `EuclideanSpace ℝ (Fin 2)`
  establishing joint satisfiability of all hypotheses and non-degeneracy (`x₁ ≠ x₀`, `x₂ ≠ x₁`,
  `f x₂ < f x₁ < f x₀`, `∇f x₂ ≠ 0`, `0 < lam₂ 2`).

## Source notes

* `missingproofs.tex:673` omits the convexity assumption `ConvexOn ℝ Set.univ f` used via
  `\label{prop:recursion_phi}`, writes `b_{t+1}^2 / B_t` instead of the sharper `b_t^2 / B_{t+1}`
  bound, states `λ_t^(2) ≤ (L/2) δ + ...` at line 676 (which is false at `L = 0`), and writes
  `(\sqrt{3} + 1)/(\sqrt{3} - 1)` instead of `1 + 4/(\sqrt{3} - 1)` at line 697;
  `IsAccelTrajectory` uses the repaired `(b_t, B_{t+1})` weight thresholds from
  `missingproofs.tex:646, 665`.
* `ms.tex:445-446` writes `(t + 1)^3` instead of `B_t = t(t+1)(t+2)/6` in the `\tilde λ` remainder
  term, and line 451 writes `\nabla f(x_i)` instead of `\nabla^2 f(y_{i,r})`; `rate_acc_sketch`
  keeps the printed `9 max(M₀, 2L)` cubic coefficient (derived from `2 max(M₀, 4L)` in
  `rate_acc_sketch_sharp`) while repairing the remainder denominator and subspace sup index.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_19179

open Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

section AcceleratedRateDefinitions

variable {d N : ℕ}

/-- Out-of-subspace Hessian error `‖(I - P) ∇²f(z) P‖` at point `z` and direction matrix `D`. -/
def accelOutOfSubspaceErr (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Matrix (Fin d) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖(1 - gramProj D) * hessianMatrix f z * gramProj D‖

theorem accelOutOfSubspaceErr_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Matrix (Fin d) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    accelOutOfSubspaceErr f D z = ‖(1 - gramProj D) * hessianMatrix f z * gramProj D‖ := rfl

theorem accelOutOfSubspaceErr_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Matrix (Fin d) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ accelOutOfSubspaceErr f D z := norm_nonneg _

/-- Supremum of `accelOutOfSubspaceErr` over all active outer steps `1 ≤ i < t` and inner trials
`r ≤ m i` (`0` when `t ≤ 1`). -/
def accelSubspaceSup (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ → ℕ) (t : ℕ) : ℝ :=
  if h : 2 ≤ t then
    Finset.sup' (Finset.Ico 1 t) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, h⟩⟩ fun i ↦
      Finset.sup' (Finset.range (m i + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun r ↦
        accelOutOfSubspaceErr f (dirMatrix (Y_tr i r) (Z_tr i r)) (y_tr i r)
  else 0

theorem accelSubspaceSup_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ → ℕ) (t : ℕ) :
    accelSubspaceSup f Y_tr Z_tr y_tr m t =
      if h : 2 ≤ t then
        Finset.sup' (Finset.Ico 1 t) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, h⟩⟩ fun i ↦
          Finset.sup' (Finset.range (m i + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun r ↦
            accelOutOfSubspaceErr f (dirMatrix (Y_tr i r) (Z_tr i r)) (y_tr i r)
      else 0 := rfl

theorem accelSubspaceSup_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ → ℕ) (t : ℕ) :
    0 ≤ accelSubspaceSup f Y_tr Z_tr y_tr m t := by
  rw [accelSubspaceSup_def]
  split_ifs with h
  · refine le_trans (accelOutOfSubspaceErr_nonneg f (dirMatrix (Y_tr 1 0) (Z_tr 1 0)) (y_tr 1 0))
      ?_
    refine le_trans (Finset.le_sup' (fun r ↦ accelOutOfSubspaceErr f
      (dirMatrix (Y_tr 1 r) (Z_tr 1 r)) (y_tr 1 r)) (Finset.mem_range.mpr (Nat.succ_pos (m 1))))
      ?_
    exact Finset.le_sup' (fun i ↦ Finset.sup' (Finset.range (m i + 1))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun r ↦
        accelOutOfSubspaceErr f (dirMatrix (Y_tr i r) (Z_tr i r)) (y_tr i r))
      (Finset.mem_Ico.mpr ⟨le_rfl, h⟩)
  · exact le_rfl

theorem accelOutOfSubspaceErr_le_accelSubspaceSup (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ → ℕ)
    {i t r : ℕ} (hi1 : 1 ≤ i) (hit : i < t) (hr : r ≤ m i) :
    accelOutOfSubspaceErr f (dirMatrix (Y_tr i r) (Z_tr i r)) (y_tr i r) ≤
      accelSubspaceSup f Y_tr Z_tr y_tr m t := by
  have h2 : 2 ≤ t := by omega
  rw [accelSubspaceSup_def]
  split_ifs
  refine le_trans (Finset.le_sup' (fun s ↦ accelOutOfSubspaceErr f
    (dirMatrix (Y_tr i s) (Z_tr i s)) (y_tr i s)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))) ?_
  exact Finset.le_sup' (fun j ↦ Finset.sup' (Finset.range (m j + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun s ↦
      accelOutOfSubspaceErr f (dirMatrix (Y_tr j s) (Z_tr j s)) (y_tr j s))
    (Finset.mem_Ico.mpr ⟨hi1, hit⟩)

theorem accelSubspaceSup_mono (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ → ℕ) {i t : ℕ} (hit : i ≤ t) :
    accelSubspaceSup f Y_tr Z_tr y_tr m i ≤ accelSubspaceSup f Y_tr Z_tr y_tr m t := by
  by_cases hi2 : 2 ≤ i
  · have ht2 : 2 ≤ t := hi2.trans hit
    rw [accelSubspaceSup_def, accelSubspaceSup_def]
    split_ifs
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    obtain ⟨hj1, hji⟩ := Finset.mem_Ico.mp hj
    exact Finset.le_sup' (fun k ↦ Finset.sup' (Finset.range (m k + 1))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun s ↦
        accelOutOfSubspaceErr f (dirMatrix (Y_tr k s) (Z_tr k s)) (y_tr k s))
      (Finset.mem_Ico.mpr ⟨hj1, lt_of_lt_of_le hji hit⟩)
  · have heq : accelSubspaceSup f Y_tr Z_tr y_tr m i = 0 := by
      rw [accelSubspaceSup_def]; split_ifs; rfl
    rw [heq]
    exact accelSubspaceSup_nonneg f Y_tr Z_tr y_tr m t

/-- Constant `C₄` in `\label{thm:rate_acc_sketch}` (`ms.tex:451`). -/
def accelRateConst (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ → ℕ)
    (M₀ L δ κ : ℝ) (t : ℕ) : ℝ :=
  30 * κ * (δ * max M₀ (4 * L) + accelSubspaceSup f Y_tr Z_tr y_tr m t)

theorem accelRateConst_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ → ℕ)
    (M₀ L δ κ : ℝ) (t : ℕ) :
    accelRateConst f Y_tr Z_tr y_tr m M₀ L δ κ t =
      30 * κ * (δ * max M₀ (4 * L) + accelSubspaceSup f Y_tr Z_tr y_tr m t) := rfl

theorem accelRateConst_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ → ℕ)
    {M₀ L δ κ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (t : ℕ) :
    0 ≤ accelRateConst f Y_tr Z_tr y_tr m M₀ L δ κ t := by
  rw [accelRateConst_def]
  have hsup := accelSubspaceSup_nonneg f Y_tr Z_tr y_tr m t
  have hmax : 0 ≤ max M₀ (4 * L) := le_trans (by positivity) (le_max_right M₀ (4 * L))
  positivity

end AcceleratedRateDefinitions

section LambdaBoundsAndAcceleratedRates

variable {d N : ℕ}

private lemma isAccelTrajectory_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : EuclideanSpace ℝ (Fin N)} {k₀ : ℕ}
    {m : ℕ → ℕ} {y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M lam₁ lam₂ : ℕ → ℝ} {t T : ℕ} (htT : t ≤ T)
    (htraj : IsAccelTrajectory f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ T) :
    IsAccelTrajectory f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ t :=
  ⟨htraj.1, htraj.2.1, htraj.2.2.1, fun i hi hit ↦ htraj.2.2.2 i hi (lt_of_lt_of_le hit htT)⟩

private lemma accelStepWeight_cube_div_cumWeight_succ_sq_mono {i t : ℕ} (hit : i ≤ t) :
    accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2 ≤
      accelStepWeight t ^ 3 / accelCumWeight (t + 1) ^ 2 := by
  have hi3 : (0 : ℝ) < (i : ℝ) + 3 := by positivity
  have ht3 : (0 : ℝ) < (t : ℝ) + 3 := by positivity
  have hid : ∀ j : ℕ, accelStepWeight j ^ 3 / accelCumWeight (j + 1) ^ 2 =
      (9 / 2) * (((j : ℝ) + 1) * ((j : ℝ) + 2) / ((j : ℝ) + 3) ^ 2) := fun j ↦ by
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hj3 : (0 : ℝ) < (j : ℝ) + 3 := by positivity
    rw [accelStepWeight_def, accelCumWeight_def]; push_cast
    field_simp [hj1.ne', hj2.ne', hj3.ne']; ring
  rw [hid i, hid t]
  refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (sq_pos_of_pos hi3)
    (sq_pos_of_pos ht3)).mpr ?_) (by norm_num)
  have hit_r : (i : ℝ) ≤ t := Nat.cast_le.mpr hit
  have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hdiff : ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((i : ℝ) + 3) ^ 2 -
      ((i : ℝ) + 1) * ((i : ℝ) + 2) * ((t : ℝ) + 3) ^ 2 =
      ((t : ℝ) - i) * (3 * t * i + 7 * (t + i) + 15) := by ring
  have hnn : 0 ≤ ((t : ℝ) - i) * (3 * t * i + 7 * (t + i) + 15) :=
    mul_nonneg (sub_nonneg.mpr hit_r) (by positivity)
  linarith only [hdiff, hnn]

private lemma accelStepWeight_sq_div_cumWeight_succ_le_next_prev (t : ℕ) (ht : 1 ≤ t) :
    accelStepWeight t ^ 2 / accelCumWeight (t + 1) ≤
      accelStepWeight (t + 1) ^ 2 / accelCumWeight t := by
  have hb : accelStepWeight t ≤ accelStepWeight (t + 1) := accelStepWeight_le_succ t
  have hBt : 0 < accelCumWeight t := accelCumWeight_pos ht
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (accelStepWeight_pos t).le hb 2)
    hBt (accelCumWeight_le_succ t)

private lemma six_add_four_sqrt_three_le_thirteen : 6 + 4 * Real.sqrt 3 ≤ 13 := by
  have h4sq : 4 * Real.sqrt 3 ≤ 7 := by
    refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linarith only [h4sq]

private lemma inv_three_sqrt_three_const_le_two :
    (4 / (3 * Real.sqrt 3)) * ((5 / 4 : ℝ) ^ 3) ≤ 2 := by
  have h3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlhs : (4 / (3 * Real.sqrt 3)) * ((5 / 4 : ℝ) ^ 3) = 125 / (48 * Real.sqrt 3) := by ring
  rw [hlhs, div_le_iff₀ (by positivity)]
  have hsq : (125 : ℝ) ≤ 2 * (48 * Real.sqrt 3) := by
    refine (sq_le_sq₀ (by norm_num) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact hsq

private lemma accelOuterStep_lam_bound {L δ κ M_max S : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f) (hN : 0 < N)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {i m_i : ℕ}
    {y_i : ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_i Z_i : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M_in l1_in l2_in M_out l1_out l2_out : ℝ} {x_out : EuclideanSpace ℝ (Fin d)}
    (hM_pos : 0 < M_in) (hM_le : M_in ≤ M_max) (h4L : 4 * L ≤ M_max)
    (hδ : 0 ≤ δ) (hκ_nn : 0 ≤ κ) (hS_nn : 0 ≤ S)
    (hl1_nn : 0 ≤ l1_in) (hl2_nn : 0 ≤ l2_in)
    (hl1_in : l1_in ≤ 13 * (accelStepWeight i ^ 2 / accelCumWeight (i + 1)) *
      κ * (δ * M_max + S))
    (hl2_in : l2_in ≤ (8 / Real.sqrt 3) *
      (accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2) * M_max)
    (hlow_in : ∀ w, accelCumWeight i * f (x i) ≤ accelPhi f x l1_in l2_in i w)
    (hD : ∀ r ≤ m_i, IsUnit ((dirMatrix (Y_i r) (Z_i r))ᵀ * dirMatrix (Y_i r) (Z_i r)))
    (hP : ∀ r ≤ m_i, ReqProjectorGrad f (dirMatrix (Y_i r) (Z_i r)) (y_i r))
    (hε : ∀ r ≤ m_i, ReqBoundedEpsilon (dirMatrix (Y_i r) (Z_i r))
      (errorVector (Y_i r) (Z_i r) (y_i r)) δ)
    (hκ : ∀ r ≤ m_i, ReqBoundedCond (dirMatrix (Y_i r) (Z_i r)) κ)
    (hS : ∀ r ≤ m_i, accelOutOfSubspaceErr f (dirMatrix (Y_i r) (Z_i r)) (y_i r) ≤ S)
    (hstep : AccelOuterStep f x i m_i y_i Y_i Z_i M_in l1_in l2_in M_out l1_out l2_out x_out) :
    l1_out ≤ 13 * (accelStepWeight i ^ 2 / accelCumWeight (i + 1)) * κ * (δ * M_max + S) ∧
      l2_out ≤ (8 / Real.sqrt 3) *
        (accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2) * M_max := by
  obtain ⟨v_tr, L1, L2, k_tr, flag_tr, M_tr, α_tr, x_tr, hL1_0, hL2_0, htr, hfail, _, _, hl1o,
    hl2o, _⟩ := hstep
  have hL : 0 ≤ L := hf.nonneg
  have hM_max_nn : 0 ≤ M_max := (mul_nonneg (by norm_num) hL).trans h4L
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt1 : 0 < Real.sqrt 3 - 1 := by
    have h : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith only [h]
  have hb_pos : 0 < accelStepWeight i := accelStepWeight_pos i
  have hB1_pos : 0 < accelCumWeight (i + 1) := accelCumWeight_pos (Nat.succ_pos i)
  have hinv : ∀ r ≤ m_i,
      0 ≤ L1 r ∧ 0 ≤ L2 r ∧ l1_in ≤ L1 r ∧ l2_in ≤ L2 r ∧
      L1 r ≤ 13 * (accelStepWeight i ^ 2 / accelCumWeight (i + 1)) * κ * (δ * M_max + S) ∧
      L2 r ≤ (8 / Real.sqrt 3) *
        (accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2) * M_max := fun r hr ↦ by
    induction r with
    | zero =>
      rw [hL1_0, hL2_0]
      exact ⟨hl1_nn, hl2_nn, le_rfl, le_rfl, hl1_in, hl2_in⟩
    | succ r ih =>
      have hlt : r < m_i := hr
      obtain ⟨hl1_r, hl2_r, hl1_le, hl2_le, hl1_bd, hl2_bd⟩ := ih hlt.le
      obtain ⟨-, hv_min, hy_eq, hsub_r⟩ := htr r hlt.le
      have hMr_pos : 0 < M_tr r := accelSubroutineStep_pos_M (half_pos hM_pos) hsub_r
      have hMr_le : M_tr r ≤ M_max := by
        have hsb := accelSubroutineStep_bound hf hN (hD r hlt.le) (hP r hlt.le)
          (half_pos hM_pos) hsub_r
        have hmax_eq : max (2 * (M_in / 2)) (4 * L) ≤ M_max := by
          rw [show 2 * (M_in / 2) = M_in by ring]
          exact max_le hM_le h4L
        exact hsb.le.trans hmax_eq
      have hlow_r : accelCumWeight i * f (x i) ≤ accelPhi f x (L1 r) (L2 r) i (v_tr r) :=
        (hlow_in (v_tr r)).trans (accelPhi_mono_lam f x hl1_le hl2_le i (v_tr r))
      have hx_eq : x_tr r = y_i r + (dirMatrix (Y_i r) (Z_i r)).toEuclideanLin (α_tr r) :=
        hsub_r.2.1
      obtain ⟨hnot, hmatch⟩ := hfail r hlt
      cases hfl : flag_tr r <;> simp only [hfl] at hmatch
      · obtain ⟨h1_eq, h2_eq⟩ := hmatch
        have hlarge : IsAccelLargeStep f (dirMatrix (Y_i r) (Z_i r))
            (M_tr r) (y_i r) (α_tr r) := by
          have ha := hsub_r.2.2.2.1
          change (flag_tr r).Accepts _ _ _ _ _ _ _ at ha
          rwa [hfl, AccelExitFlag.accepts_largeStep] at ha
        have h2_lt : L2 r < (4 / Real.sqrt 3) *
            (accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2) * M_tr r := by
          by_contra hge
          exact hnot fun w ↦ recursion_phi_step_trial hf.differentiable hf_conv hl1_r hl2_r
            le_rfl le_rfl hMr_pos (G := gradDiffMatrix f (Y_i r) (Z_i r))
            (ε := errorVector (Y_i r) (Z_i r) (y_i r)) hv_min hlow_r hy_eq hx_eq
            (Or.inl ⟨hlarge, not_lt.mp hge⟩) w
        have hthr_le : (4 / Real.sqrt 3) *
            (accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2) * M_tr r ≤
            (4 / Real.sqrt 3) * (accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2) * M_max :=
          mul_le_mul_of_nonneg_left hMr_le (by positivity)
        have h2_bd' : L2 (r + 1) ≤ (8 / Real.sqrt 3) *
            (accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2) * M_max := by
          rw [h2_eq]
          split_ifs
          · calc (4 / Real.sqrt 3) * (accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2) * M_tr r
                ≤ (4 / Real.sqrt 3) * (accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2) *
                    M_max := hthr_le
              _ ≤ (8 / Real.sqrt 3) * (accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2) *
                    M_max := by
                  have hnn : 0 ≤ (accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2) * M_max := by
                    positivity
                  have h48 : 4 / Real.sqrt 3 ≤ 8 / Real.sqrt 3 :=
                    div_le_div_of_nonneg_right (by norm_num) hsqrt3_pos.le
                  linarith only [mul_le_mul_of_nonneg_right h48 hnn,
                    show (4 / Real.sqrt 3) * (accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2) *
                      M_max = (4 / Real.sqrt 3) * ((accelStepWeight i ^ 3 /
                      accelCumWeight (i + 1) ^ 2) * M_max) by ring,
                    show (8 / Real.sqrt 3) * (accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2) *
                      M_max = (8 / Real.sqrt 3) * ((accelStepWeight i ^ 3 /
                      accelCumWeight (i + 1) ^ 2) * M_max) by ring]
          · calc 2 * L2 r ≤ 2 * ((4 / Real.sqrt 3) *
                    (accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2) * M_max) := by
                  linarith only [h2_lt, hthr_le]
              _ = (8 / Real.sqrt 3) *
                    (accelStepWeight i ^ 3 / accelCumWeight (i + 1) ^ 2) * M_max := by ring
        have h2_nn : 0 ≤ L2 (r + 1) := by
          rw [h2_eq]; split_ifs
          · rw [accelLam2Weight_def]; positivity
          · linarith only [hl2_r]
        have h2_ge : L2 r ≤ L2 (r + 1) := by
          by_cases h0 : L2 r = 0
          · rw [h0]; exact h2_nn
          · rw [h2_eq, ite_eq_right h0]; linarith only [hl2_r]
        exact ⟨h1_eq ▸ hl1_r, h2_nn, h1_eq ▸ hl1_le, hl2_le.trans h2_ge, h1_eq ▸ hl1_bd, h2_bd'⟩
      · obtain ⟨h2_eq, h1_eq⟩ := hmatch
        have hsmall : IsAccelSmallStep f (dirMatrix (Y_i r) (Z_i r))
            (gradDiffMatrix f (Y_i r) (Z_i r)) (errorVector (Y_i r) (Z_i r) (y_i r))
            (M_tr r) (y_i r) (α_tr r) := by
          have ha := hsub_r.2.2.2.1
          change (flag_tr r).Accepts _ _ _ _ _ _ _ at ha
          rwa [hfl, AccelExitFlag.accepts_smallStep] at ha
        set D := dirMatrix (Y_i r) (Z_i r)
        set G := gradDiffMatrix f (Y_i r) (Z_i r)
        set ε := errorVector (Y_i r) (Z_i r) (y_i r)
        set γ := accelGamma D G ε (M_tr r)
        have h1_lt : L1 r < (accelStepWeight i ^ 2 / (2 * accelCumWeight (i + 1))) * M_tr r *
            (γ + ‖D.toEuclideanLin (α_tr r)‖) := by
          by_contra hge
          exact hnot fun w ↦ recursion_phi_step_trial hf.differentiable hf_conv hl1_r hl2_r
            le_rfl le_rfl hMr_pos hv_min hlow_r hy_eq hx_eq (Or.inr ⟨hsmall, not_lt.mp hge⟩) w
        have hD_unit : IsUnit (Dᵀ * D) := hD r hlt.le
        have hD_pos : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg _)
          (l2_opNorm_ne_zero_of_isUnit_transpose_mul_self hN hD_unit).symm
        have hγ_nn : 0 ≤ γ := accelGamma_nonneg D G ε hMr_pos.le
        have hstep_le := ((isAccelSmallStep_iff).mp hsmall).2.2
        have hsum_γ : γ + ‖D.toEuclideanLin (α_tr r)‖ ≤ (1 + 4 / (Real.sqrt 3 - 1)) * γ := by
          linarith only [hstep_le, show (1 + 4 / (Real.sqrt 3 - 1)) * γ =
            γ + 4 * γ / (Real.sqrt 3 - 1) by ring]
        have hsec_div : ‖(1 - gramProj D) * G‖ / ‖D‖ ≤ (L / 2) * δ + S := by
          have h1 := norm_one_sub_gramProj_mul_gradDiffMatrix_div_le hf hN hD_unit (y_i r)
            (hε r hlt.le)
          have hproj_bd : ‖(1 - gramProj D) * hessianMatrix f (y_i r) * gramProj D‖ ≤ S :=
            hS r hlt.le
          linarith only [h1, hproj_bd]
        have hMγ_le : M_tr r * γ ≤ κ * (2 * (δ * M_max + S)) := by
          have hε_div : ‖ε‖ / ‖D‖ ≤ δ := (div_le_iff₀ hD_pos).mpr (hε r hlt.le).2
          have heq : M_tr r * γ = condNumber D * ((3 / 2) * M_tr r * (‖ε‖ / ‖D‖) +
              2 * (‖(1 - gramProj D) * G‖ / ‖D‖)) := by
            dsimp only [γ]; rw [accelGamma_def]; field_simp [hD_pos.ne', hMr_pos.ne']
          have h32L : (3 / 2 : ℝ) * M_max + L ≤ 2 * M_max := by linarith only [h4L, hM_max_nn]
          have hinner_le : (3 / 2) * M_tr r * (‖ε‖ / ‖D‖) +
              2 * (‖(1 - gramProj D) * G‖ / ‖D‖) ≤ 2 * (δ * M_max + S) := by
            have hm1 : (3 / 2) * M_tr r * (‖ε‖ / ‖D‖) ≤ (3 / 2) * M_max * δ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hMr_le (by norm_num)) hε_div
                (div_nonneg (norm_nonneg _) hD_pos.le) (by positivity)
            have hmL : ((3 / 2 : ℝ) * M_max + L) * δ ≤ 2 * M_max * δ :=
              mul_le_mul_of_nonneg_right h32L hδ
            linarith only [hm1, hsec_div, hmL]
          have hinner_nn : 0 ≤ (3 / 2) * M_tr r * (‖ε‖ / ‖D‖) +
              2 * (‖(1 - gramProj D) * G‖ / ‖D‖) := by positivity
          rw [heq]
          exact mul_le_mul (hκ r hlt.le).2 hinner_le hinner_nn hκ_nn
        have hsqrt_id : (1 + 4 / (Real.sqrt 3 - 1)) * 2 = 6 + 4 * Real.sqrt 3 := by
          have hrat : (Real.sqrt 3 - 1) * (Real.sqrt 3 + 1) = 2 := by
            nlinarith only [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          have hne : Real.sqrt 3 - 1 ≠ 0 := hsqrt_gt1.ne'
          field_simp [hne]
          nlinarith only [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        have hthr_le : (accelStepWeight i ^ 2 / (2 * accelCumWeight (i + 1))) * M_tr r *
            (γ + ‖D.toEuclideanLin (α_tr r)‖) ≤
            (13 / 2) * (accelStepWeight i ^ 2 / accelCumWeight (i + 1)) *
              κ * (δ * M_max + S) := by
          have h1 : (accelStepWeight i ^ 2 / (2 * accelCumWeight (i + 1))) * M_tr r *
              (γ + ‖D.toEuclideanLin (α_tr r)‖) ≤
              (accelStepWeight i ^ 2 / (2 * accelCumWeight (i + 1))) *
                (1 + 4 / (Real.sqrt 3 - 1)) * (M_tr r * γ) := by
            calc (accelStepWeight i ^ 2 / (2 * accelCumWeight (i + 1))) * M_tr r *
                  (γ + ‖D.toEuclideanLin (α_tr r)‖)
                ≤ (accelStepWeight i ^ 2 / (2 * accelCumWeight (i + 1))) * M_tr r *
                    ((1 + 4 / (Real.sqrt 3 - 1)) * γ) :=
                  mul_le_mul_of_nonneg_left hsum_γ (by positivity)
              _ = (accelStepWeight i ^ 2 / (2 * accelCumWeight (i + 1))) *
                    (1 + 4 / (Real.sqrt 3 - 1)) * (M_tr r * γ) := by ring
          have h2 : (accelStepWeight i ^ 2 / (2 * accelCumWeight (i + 1))) *
              (1 + 4 / (Real.sqrt 3 - 1)) * (M_tr r * γ) ≤
              (accelStepWeight i ^ 2 / (2 * accelCumWeight (i + 1))) *
                (1 + 4 / (Real.sqrt 3 - 1)) * (κ * (2 * (δ * M_max + S))) :=
            mul_le_mul_of_nonneg_left hMγ_le (by positivity)
          have h3 : (accelStepWeight i ^ 2 / (2 * accelCumWeight (i + 1))) *
              (1 + 4 / (Real.sqrt 3 - 1)) * (κ * (2 * (δ * M_max + S))) =
              ((6 + 4 * Real.sqrt 3) / 2) *
                ((accelStepWeight i ^ 2 / accelCumWeight (i + 1)) * κ * (δ * M_max + S)) := by
            calc (accelStepWeight i ^ 2 / (2 * accelCumWeight (i + 1))) *
                  (1 + 4 / (Real.sqrt 3 - 1)) * (κ * (2 * (δ * M_max + S)))
                = ((1 + 4 / (Real.sqrt 3 - 1)) * 2 / 2) *
                    ((accelStepWeight i ^ 2 / accelCumWeight (i + 1)) * κ * (δ * M_max + S)) := by
                  ring
              _ = ((6 + 4 * Real.sqrt 3) / 2) *
                    ((accelStepWeight i ^ 2 / accelCumWeight (i + 1)) * κ * (δ * M_max + S)) := by
                  rw [hsqrt_id]
          have htail_nn : 0 ≤ (accelStepWeight i ^ 2 / accelCumWeight (i + 1)) *
              κ * (δ * M_max + S) := by positivity
          have hhalf13 : (6 + 4 * Real.sqrt 3) / 2 ≤ 13 / 2 :=
            div_le_div_of_nonneg_right six_add_four_sqrt_three_le_thirteen zero_le_two
          calc (accelStepWeight i ^ 2 / (2 * accelCumWeight (i + 1))) * M_tr r *
                (γ + ‖D.toEuclideanLin (α_tr r)‖)
              ≤ ((6 + 4 * Real.sqrt 3) / 2) *
                  ((accelStepWeight i ^ 2 / accelCumWeight (i + 1)) * κ * (δ * M_max + S)) :=
                (h1.trans h2).trans_eq h3
            _ ≤ (13 / 2) *
                  ((accelStepWeight i ^ 2 / accelCumWeight (i + 1)) * κ * (δ * M_max + S)) :=
                mul_le_mul_of_nonneg_right hhalf13 htail_nn
            _ = (13 / 2) * (accelStepWeight i ^ 2 / accelCumWeight (i + 1)) *
                  κ * (δ * M_max + S) := by ring
        have h1_bd' : L1 (r + 1) ≤ 13 * (accelStepWeight i ^ 2 / accelCumWeight (i + 1)) *
            κ * (δ * M_max + S) := by
          rw [h1_eq]; split_ifs
          · rw [accelLam1Weight_def]
            have htail_nn : 0 ≤ (accelStepWeight i ^ 2 / accelCumWeight (i + 1)) *
                κ * (δ * M_max + S) := by positivity
            linarith only [hthr_le, htail_nn]
          · linarith only [h1_lt, hthr_le]
        have h1_nn : 0 ≤ L1 (r + 1) := by
          rw [h1_eq]; split_ifs
          · have hgam := accelGamma_nonneg D G ε hMr_pos.le
            rw [accelLam1Weight_def]; positivity
          · linarith only [hl1_r]
        have h1_ge : L1 r ≤ L1 (r + 1) := by
          by_cases h0 : L1 r = 0
          · rw [h0]; exact h1_nn
          · rw [h1_eq, ite_eq_right h0]; linarith only [hl1_r]
        exact ⟨h1_nn, h2_eq ▸ hl2_r, hl1_le.trans h1_ge, h2_eq ▸ hl2_le, h1_bd', h2_eq ▸ hl2_bd⟩
  have hm := hinv m_i le_rfl
  exact ⟨hl1o ▸ hm.2.2.2.2.1, hl2o ▸ hm.2.2.2.2.2⟩

/-- Sharp parameter bounds along an `IsAccelTrajectory` (`\label{prop:bound_lambdas}`,
`missingproofs.tex:672-720` with the `(b_{t-1}, B_t)` step indexing and corrected `λ_t^(2)` bound):
for every `1 ≤ i ≤ t`,
- `lam₁ i ≤ 13 * (b (i - 1)^2 / B i) * κ * (δ * max (M 0) (4 * L) + S_t)` and
- `lam₂ i ≤ (if i ≤ 1 then 0 else (8 / √3) * (b (i - 1)^3 / B i^2) * max (M 0) (4 * L))`. -/
theorem bound_lambdas {L δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f) (hN : 0 < N)
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : EuclideanSpace ℝ (Fin N)} {k₀ : ℕ}
    {m : ℕ → ℕ} {y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M lam₁ lam₂ : ℕ → ℝ} {t T : ℕ} (htT : t ≤ T) (hM₀ : 0 < M 0)
    (hδ : 0 ≤ δ) (hκ_nn : 0 ≤ κ)
    (hP₀ : ReqProjectorGrad f (dirMatrix y₀ z₀) (x 0))
    (hε₀ : ReqBoundedEpsilon (dirMatrix y₀ z₀) (errorVector y₀ z₀ (x 0)) δ)
    (hκ₀ : ReqBoundedCond (dirMatrix y₀ z₀) κ)
    (hD : ∀ i, 1 ≤ i → i < t → ∀ r ≤ m i,
      IsUnit ((dirMatrix (Y_tr i r) (Z_tr i r))ᵀ * dirMatrix (Y_tr i r) (Z_tr i r)))
    (hP : ∀ i, 1 ≤ i → i < t → ∀ r ≤ m i,
      ReqProjectorGrad f (dirMatrix (Y_tr i r) (Z_tr i r)) (y_tr i r))
    (hε : ∀ i, 1 ≤ i → i < t → ∀ r ≤ m i, ReqBoundedEpsilon (dirMatrix (Y_tr i r) (Z_tr i r))
      (errorVector (Y_tr i r) (Z_tr i r) (y_tr i r)) δ)
    (hκ : ∀ i, 1 ≤ i → i < t → ∀ r ≤ m i, ReqBoundedCond (dirMatrix (Y_tr i r) (Z_tr i r)) κ)
    (htraj : IsAccelTrajectory f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ T) :
    let M_max := max (M 0) (4 * L)
    let S_t := accelSubspaceSup f Y_tr Z_tr y_tr m t
    ∀ i, 1 ≤ i → i ≤ t →
      lam₁ i ≤ 13 * (accelStepWeight (i - 1) ^ 2 / accelCumWeight i) * κ * (δ * M_max + S_t) ∧
      lam₂ i ≤ if i ≤ 1 then 0 else
        (8 / Real.sqrt 3) * (accelStepWeight (i - 1) ^ 3 / accelCumWeight i ^ 2) * M_max := by
  intro M_max S_t i hi hit
  have htraj_t := isAccelTrajectory_le htT htraj
  have hL : 0 ≤ L := hf.nonneg
  have hS_nn : 0 ≤ S_t := accelSubspaceSup_nonneg f Y_tr Z_tr y_tr m t
  have hM_max_nn : 0 ≤ M_max := le_trans (by positivity) (le_max_right (M 0) (4 * L))
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrec := htraj_t.recursion_phi hf hf_conv hM₀ rfl hP₀ hε₀ hκ₀
  have hM_le_all := htraj_t.M_le_max hf hN hM₀ hκ₀.1 hD hP
  induction i, hi using Nat.le_induction with
  | base =>
    rw [htraj.2.1, htraj.2.2.1]
    refine ⟨?_, by simp⟩
    have hb0 : 0 ≤ accelStepWeight 0 := (accelStepWeight_pos 0).le
    have hB1 : 0 ≤ accelCumWeight 1 := (accelCumWeight_pos le_rfl).le
    positivity
  | succ k hk ih =>
    have hkt : k < t := hit
    have hk_le : k ≤ t := hkt.le
    obtain ⟨ih1, ih2⟩ := ih hk_le
    have hprev1 : lam₁ k ≤ 13 * (accelStepWeight k ^ 2 / accelCumWeight (k + 1)) *
        κ * (δ * M_max + S_t) := by
      have hmono := accelStepWeight_sq_div_cumWeight_succ_mono (Nat.sub_le k 1)
      rw [Nat.sub_add_cancel hk] at hmono
      have htail : 0 ≤ κ * (δ * M_max + S_t) := by positivity
      calc lam₁ k ≤ 13 * (accelStepWeight (k - 1) ^ 2 / accelCumWeight k) *
            κ * (δ * M_max + S_t) := ih1
        _ = 13 * (accelStepWeight (k - 1) ^ 2 / accelCumWeight k) * (κ * (δ * M_max + S_t)) := by
            ring
        _ ≤ 13 * (accelStepWeight k ^ 2 / accelCumWeight (k + 1)) * (κ * (δ * M_max + S_t)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by norm_num)) htail
        _ = 13 * (accelStepWeight k ^ 2 / accelCumWeight (k + 1)) * κ * (δ * M_max + S_t) := by
            ring
    have hprev2 : lam₂ k ≤ (8 / Real.sqrt 3) *
        (accelStepWeight k ^ 3 / accelCumWeight (k + 1) ^ 2) * M_max := by
      have hk_b := (accelStepWeight_pos k).le
      have hk_B := (accelCumWeight_pos (Nat.succ_pos k)).le
      split_ifs at ih2 with hk1
      · exact ih2.trans (by positivity)
      · have hmono := accelStepWeight_cube_div_cumWeight_succ_sq_mono (Nat.sub_le k 1)
        rw [Nat.sub_add_cancel hk] at hmono
        calc lam₂ k ≤ (8 / Real.sqrt 3) *
              (accelStepWeight (k - 1) ^ 3 / accelCumWeight k ^ 2) * M_max := ih2
          _ ≤ (8 / Real.sqrt 3) *
                (accelStepWeight k ^ 3 / accelCumWeight (k + 1) ^ 2) * M_max :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by positivity))
                hM_max_nn
    have hnn := htraj_t.nn_lam hM₀ k hk (le_max_of_le_right hkt.le)
    have hstep_res := accelOuterStep_lam_bound hf hf_conv hN
      (htraj_t.pos_M hM₀ k hkt.le) (hM_le_all k hkt.le) (le_max_right (M 0) (4 * L))
      hδ hκ_nn hS_nn hnn.1 hnn.2 hprev1 hprev2 (fun w ↦ (hrec k hk hkt.le w).1)
      (hD k hk hkt) (hP k hk hkt) (hε k hk hkt) (hκ k hk hkt)
      (fun r hr ↦ accelOutOfSubspaceErr_le_accelSubspaceSup f Y_tr Z_tr y_tr m hk hkt hr)
      (htraj_t.2.2.2 k hk hkt)
    have hk_succ_not_le : ¬ k + 1 ≤ 1 := by omega
    rw [Nat.add_sub_cancel]
    split_ifs
    exact hstep_res

/-- Corollary matching the `(b_{t+1}, B_t)` and uniform `12 * √3 * max(M₀, 4L)` upper bounds
for `\label{prop:bound_lambdas}` (`missingproofs.tex:675`, repaired). -/
theorem bound_lambdas_paper {L δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f) (hN : 0 < N)
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : EuclideanSpace ℝ (Fin N)} {k₀ : ℕ}
    {m : ℕ → ℕ} {y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M lam₁ lam₂ : ℕ → ℝ} {t T : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (hM₀ : 0 < M 0)
    (hδ : 0 ≤ δ) (hκ_nn : 0 ≤ κ)
    (hP₀ : ReqProjectorGrad f (dirMatrix y₀ z₀) (x 0))
    (hε₀ : ReqBoundedEpsilon (dirMatrix y₀ z₀) (errorVector y₀ z₀ (x 0)) δ)
    (hκ₀ : ReqBoundedCond (dirMatrix y₀ z₀) κ)
    (hD : ∀ i, 1 ≤ i → i < t → ∀ r ≤ m i,
      IsUnit ((dirMatrix (Y_tr i r) (Z_tr i r))ᵀ * dirMatrix (Y_tr i r) (Z_tr i r)))
    (hP : ∀ i, 1 ≤ i → i < t → ∀ r ≤ m i,
      ReqProjectorGrad f (dirMatrix (Y_tr i r) (Z_tr i r)) (y_tr i r))
    (hε : ∀ i, 1 ≤ i → i < t → ∀ r ≤ m i, ReqBoundedEpsilon (dirMatrix (Y_tr i r) (Z_tr i r))
      (errorVector (Y_tr i r) (Z_tr i r) (y_tr i r)) δ)
    (hκ : ∀ i, 1 ≤ i → i < t → ∀ r ≤ m i, ReqBoundedCond (dirMatrix (Y_tr i r) (Z_tr i r)) κ)
    (htraj : IsAccelTrajectory f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ T) :
    let M_max := max (M 0) (4 * L)
    let C₄ := accelRateConst f Y_tr Z_tr y_tr m (M 0) L δ κ t
    lam₁ t ≤ 13 * (accelStepWeight t ^ 2 / accelCumWeight (t + 1)) *
        κ * (δ * M_max + accelSubspaceSup f Y_tr Z_tr y_tr m t) ∧
      lam₁ t ≤ C₄ * (accelStepWeight (t + 1) ^ 2 / accelCumWeight t) ∧
      lam₂ t ≤ 12 * Real.sqrt 3 * M_max := by
  intro M_max C₄
  obtain ⟨hl1, hl2⟩ := bound_lambdas hf hf_conv hN htT hM₀ hδ hκ_nn hP₀ hε₀ hκ₀
    hD hP hε hκ htraj t ht le_rfl
  have hL : 0 ≤ L := hf.nonneg
  have hS_nn : 0 ≤ accelSubspaceSup f Y_tr Z_tr y_tr m t :=
    accelSubspaceSup_nonneg f Y_tr Z_tr y_tr m t
  have hM_max_nn : 0 ≤ M_max := le_trans (by positivity) (le_max_right (M 0) (4 * L))
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hl1_succ : lam₁ t ≤ 13 * (accelStepWeight t ^ 2 / accelCumWeight (t + 1)) *
      κ * (δ * M_max + accelSubspaceSup f Y_tr Z_tr y_tr m t) := by
    have hmono := accelStepWeight_sq_div_cumWeight_succ_mono (Nat.sub_le t 1)
    rw [Nat.sub_add_cancel ht] at hmono
    have htail : 0 ≤ κ * (δ * M_max + accelSubspaceSup f Y_tr Z_tr y_tr m t) := by positivity
    calc lam₁ t ≤ 13 * (accelStepWeight (t - 1) ^ 2 / accelCumWeight t) *
          κ * (δ * M_max + accelSubspaceSup f Y_tr Z_tr y_tr m t) := hl1
      _ = 13 * (accelStepWeight (t - 1) ^ 2 / accelCumWeight t) *
            (κ * (δ * M_max + accelSubspaceSup f Y_tr Z_tr y_tr m t)) := by ring
      _ ≤ 13 * (accelStepWeight t ^ 2 / accelCumWeight (t + 1)) *
            (κ * (δ * M_max + accelSubspaceSup f Y_tr Z_tr y_tr m t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by norm_num)) htail
      _ = 13 * (accelStepWeight t ^ 2 / accelCumWeight (t + 1)) *
            κ * (δ * M_max + accelSubspaceSup f Y_tr Z_tr y_tr m t) := by ring
  have hl1_paper : lam₁ t ≤ C₄ * (accelStepWeight (t + 1) ^ 2 / accelCumWeight t) := by
    have hnext := accelStepWeight_sq_div_cumWeight_succ_le_next_prev t ht
    have htail : 0 ≤ κ * (δ * M_max + accelSubspaceSup f Y_tr Z_tr y_tr m t) := by positivity
    have ht_b := (accelStepWeight_pos t).le
    have ht_B := (accelCumWeight_pos (Nat.succ_pos t)).le
    calc lam₁ t ≤ 13 * (accelStepWeight t ^ 2 / accelCumWeight (t + 1)) *
          (κ * (δ * M_max + accelSubspaceSup f Y_tr Z_tr y_tr m t)) := by linarith only [hl1_succ]
      _ ≤ 30 * (accelStepWeight (t + 1) ^ 2 / accelCumWeight t) *
            (κ * (δ * M_max + accelSubspaceSup f Y_tr Z_tr y_tr m t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) hnext (by positivity) (by norm_num))
            htail
      _ = C₄ * (accelStepWeight (t + 1) ^ 2 / accelCumWeight t) := by
          dsimp only [C₄]; rw [accelRateConst_def]; ring
  have hl2_unif : lam₂ t ≤ 12 * Real.sqrt 3 * M_max := by
    split_ifs at hl2 with ht1
    · exact hl2.trans (by positivity)
    · have hcube := accelStepWeight_cube_div_cumWeight_succ_sq_le (t - 1)
      rw [Nat.sub_add_cancel ht] at hcube
      have h3sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hid : (8 / Real.sqrt 3) * (9 / 2 : ℝ) = 12 * Real.sqrt 3 := by
        field_simp [hsqrt3_pos.ne']
        nlinarith only [h3sq]
      calc lam₂ t ≤ (8 / Real.sqrt 3) * (accelStepWeight (t - 1) ^ 3 / accelCumWeight t ^ 2) *
            M_max := hl2
        _ ≤ (8 / Real.sqrt 3) * (9 / 2) * M_max :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (by positivity)) hM_max_nn
        _ = 12 * Real.sqrt 3 * M_max := by rw [hid]
  exact ⟨hl1_succ, hl1_paper, hl2_unif⟩

/-- Sharp accelerated convex convergence rate (`\label{thm:rate_acc_sketch}`, `ms.tex:442-453`,
`missingproofs.tex:1051-1077`) with tight leading constants `26` and `2` and the exact
`1 / B_t` remainder denominator. -/
theorem rate_acc_sketch_sharp {L R δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f) (hN : 0 < N)
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : EuclideanSpace ℝ (Fin N)} {k₀ : ℕ}
    {m : ℕ → ℕ} {y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M lam₁ lam₂ : ℕ → ℝ} {t T : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (hM₀ : 0 < M 0)
    (hsub : HasBoundedSublevel f (x 0) xStar R)
    (hP₀ : ReqProjectorGrad f (dirMatrix y₀ z₀) (x 0))
    (hε₀ : ReqBoundedEpsilon (dirMatrix y₀ z₀) (errorVector y₀ z₀ (x 0)) δ)
    (hκ₀ : ReqBoundedCond (dirMatrix y₀ z₀) κ)
    (hD : ∀ i, 1 ≤ i → i < t → ∀ r ≤ m i,
      IsUnit ((dirMatrix (Y_tr i r) (Z_tr i r))ᵀ * dirMatrix (Y_tr i r) (Z_tr i r)))
    (hP : ∀ i, 1 ≤ i → i < t → ∀ r ≤ m i,
      ReqProjectorGrad f (dirMatrix (Y_tr i r) (Z_tr i r)) (y_tr i r))
    (hε : ∀ i, 1 ≤ i → i < t → ∀ r ≤ m i, ReqBoundedEpsilon (dirMatrix (Y_tr i r) (Z_tr i r))
      (errorVector (Y_tr i r) (Z_tr i r) (y_tr i r)) δ)
    (hκ : ∀ i, 1 ≤ i → i < t → ∀ r ≤ m i, ReqBoundedCond (dirMatrix (Y_tr i r) (Z_tr i r)) κ)
    (htraj : IsAccelTrajectory f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ T) :
    let S_t := accelSubspaceSup f Y_tr Z_tr y_tr m t
    let til₁ := accelTilLam1 f (dirMatrix y₀ z₀) (x 0) L δ κ (M 1)
    let til₂ := accelTilLam2 L (M 1)
    f (x t) - f xStar ≤
      (26 * κ * (δ * max (M 0) (4 * L) + S_t)) * ((3 * R) / ((t : ℝ) + 3)) ^ 2 +
        2 * max (M 0) (4 * L) * ((3 * R) / ((t : ℝ) + 3)) ^ 3 +
        (til₁ * R ^ 2 / 2 + til₂ * R ^ 3 / 6) / accelCumWeight t := by
  intro S_t til₁ til₂
  have hL : 0 ≤ L := hf.nonneg
  have hR : 0 ≤ R := hsub.1
  have hδ : 0 ≤ δ := hε₀.1
  have hκ_nn : 0 ≤ κ := (condNumber_nonneg _).trans hκ₀.2
  have hS_nn : 0 ≤ S_t := accelSubspaceSup_nonneg f Y_tr Z_tr y_tr m t
  have hM_max_nn : 0 ≤ max (M 0) (4 * L) := le_trans (by positivity) (le_max_right _ _)
  have hM₁_nn : 0 ≤ M 1 := (htraj.pos_M hM₀ 1 (ht.trans htT)).le
  have htil₁_nn : 0 ≤ til₁ := accelTilLam1_nonneg f (dirMatrix y₀ z₀) (x 0) hL hδ hκ_nn hM₁_nn
  have htil₂_nn : 0 ≤ til₂ := by dsimp only [til₂]; rw [accelTilLam2_def]; positivity
  have hBt_pos : 0 < accelCumWeight t := accelCumWeight_pos ht
  have hxstar_dist : ‖xStar - x 0‖ ≤ R := by
    rw [norm_sub_rev]
    exact hsub.2 (x 0) le_rfl
  have hrec := (htraj.recursion_phi hf hf_conv hM₀ rfl hP₀ hε₀ hκ₀ t ht htT xStar)
  have hlam_nn := htraj.nn_lam hM₀ t ht (le_max_of_le_right htT)
  have hnorm_sq : ‖xStar - x 0‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxstar_dist 2
  have hnorm_cb : ‖xStar - x 0‖ ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hxstar_dist 3
  have hbase_div : f (x t) - f xStar ≤
      (lam₁ t / (2 * accelCumWeight t)) * R ^ 2 +
        (lam₂ t / (6 * accelCumWeight t)) * R ^ 3 +
        (til₁ * R ^ 2 / 2 + til₂ * R ^ 3 / 6) / accelCumWeight t := by
    have hmul_sum : accelCumWeight t * f (x t) ≤ accelCumWeight t * f xStar +
        ((lam₁ t + til₁) / 2) * R ^ 2 + ((lam₂ t + til₂) / 6) * R ^ 3 := by
      have h1 : ((lam₁ t + til₁) / 2) * ‖xStar - x 0‖ ^ 2 ≤ ((lam₁ t + til₁) / 2) * R ^ 2 :=
        mul_le_mul_of_nonneg_left hnorm_sq (by linarith only [hlam_nn.1, htil₁_nn])
      have h2 : ((lam₂ t + til₂) / 6) * ‖xStar - x 0‖ ^ 3 ≤ ((lam₂ t + til₂) / 6) * R ^ 3 :=
        mul_le_mul_of_nonneg_left hnorm_cb (by linarith only [hlam_nn.2, htil₂_nn])
      linarith only [hrec.1, hrec.2, h1, h2]
    have hdiff_mul : accelCumWeight t * (f (x t) - f xStar) ≤
        ((lam₁ t + til₁) / 2) * R ^ 2 + ((lam₂ t + til₂) / 6) * R ^ 3 := by
      linarith only [hmul_sum]
    have hdiv := (le_div_iff₀' hBt_pos).mpr hdiff_mul
    have hrhs_eq : (((lam₁ t + til₁) / 2) * R ^ 2 + ((lam₂ t + til₂) / 6) * R ^ 3) /
          accelCumWeight t =
        (lam₁ t / (2 * accelCumWeight t)) * R ^ 2 + (lam₂ t / (6 * accelCumWeight t)) * R ^ 3 +
          (til₁ * R ^ 2 / 2 + til₂ * R ^ 3 / 6) / accelCumWeight t := by
      field_simp [hBt_pos.ne']; ring
    exact hdiv.trans_eq hrhs_eq
  obtain ⟨hl1, hl2⟩ := bound_lambdas hf hf_conv hN htT hM₀ hδ hκ_nn hP₀ hε₀ hκ₀
    hD hP hε hκ htraj t ht le_rfl
  have hl1_term : (lam₁ t / (2 * accelCumWeight t)) * R ^ 2 ≤
      (26 * κ * (δ * max (M 0) (4 * L) + S_t)) * ((3 * R) / ((t : ℝ) + 3)) ^ 2 := by
    have hmono := accelStepWeight_sq_div_cumWeight_succ_mono (Nat.sub_le t 1)
    rw [Nat.sub_add_cancel ht] at hmono
    have htail : 0 ≤ κ * (δ * max (M 0) (4 * L) + S_t) := by positivity
    have hl1' : lam₁ t ≤ 13 * (accelStepWeight t ^ 2 / accelCumWeight (t + 1)) *
        κ * (δ * max (M 0) (4 * L) + S_t) := by
      calc lam₁ t ≤ 13 * (accelStepWeight (t - 1) ^ 2 / accelCumWeight t) *
            κ * (δ * max (M 0) (4 * L) + S_t) := hl1
        _ = 13 * (accelStepWeight (t - 1) ^ 2 / accelCumWeight t) *
              (κ * (δ * max (M 0) (4 * L) + S_t)) := by ring
        _ ≤ 13 * (accelStepWeight t ^ 2 / accelCumWeight (t + 1)) *
              (κ * (δ * max (M 0) (4 * L) + S_t)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by norm_num)) htail
        _ = 13 * (accelStepWeight t ^ 2 / accelCumWeight (t + 1)) *
              κ * (δ * max (M 0) (4 * L) + S_t) := by ring
    have hdiv_step := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hl1' (by positivity : 0 ≤ 2 * accelCumWeight t)) (sq_nonneg R)
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have ht2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
    have ht3 : (0 : ℝ) < (t : ℝ) + 3 := by positivity
    have hid : (13 * (accelStepWeight t ^ 2 / accelCumWeight (t + 1)) *
          κ * (δ * max (M 0) (4 * L) + S_t) / (2 * accelCumWeight t)) * R ^ 2 =
        ((13 / 2) * κ * (δ * max (M 0) (4 * L) + S_t) * (3 * R) ^ 2) *
          (1 / ((t : ℝ) * ((t : ℝ) + 3))) := by
      rw [accelStepWeight_def, accelCumWeight_def, accelCumWeight_def]
      push_cast; field_simp [ht_pos.ne', ht1.ne', ht2.ne', ht3.ne']; ring
    have hinv_le := one_div_mul_three_add_le_four_div_sq ht
    have hmul_inv := mul_le_mul_of_nonneg_left hinv_le
      (by positivity : 0 ≤ (13 / 2) * κ * (δ * max (M 0) (4 * L) + S_t) * (3 * R) ^ 2)
    refine (hdiv_step.trans_eq hid).trans (hmul_inv.trans_eq ?_)
    field_simp [ht3.ne']; ring
  have hl2_term : (lam₂ t / (6 * accelCumWeight t)) * R ^ 3 ≤
      2 * max (M 0) (4 * L) * ((3 * R) / ((t : ℝ) + 3)) ^ 3 := by
    split_ifs at hl2 with ht1
    · have hle0 : (lam₂ t / (6 * accelCumWeight t)) * R ^ 3 ≤ 0 := by
        have h1 : lam₂ t / (6 * accelCumWeight t) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hl2 (by positivity)
        exact mul_nonpos_of_nonpos_of_nonneg h1 (pow_nonneg hR 3)
      exact hle0.trans (by positivity)
    · have ht2_nat : 2 ≤ t := by omega
      have hdiv_step := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hl2 (by positivity : 0 ≤ 6 * accelCumWeight t))
        (pow_nonneg hR 3)
      have hkm1 : t - 1 + 1 = t := Nat.sub_add_cancel ht
      have hmix : accelStepWeight (t - 1) / accelCumWeight t = 3 / ((t : ℝ) + 2) := by
        have h := accelMixBeta_eq_div (t - 1)
        rw [hkm1, accelMixBeta_def] at h
        have hcast : ((t - 1 : ℕ) : ℝ) + 3 = (t : ℝ) + 2 := by
          have : (t - 1 : ℕ) + 3 = t + 2 := by omega
          exact_mod_cast this
        rw [hcast] at h
        exact h.symm
      have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hid : ((8 / Real.sqrt 3) * (accelStepWeight (t - 1) ^ 3 / accelCumWeight t ^ 2) *
            max (M 0) (4 * L) / (6 * accelCumWeight t)) * R ^ 3 =
          ((4 / (3 * Real.sqrt 3)) * max (M 0) (4 * L) * R ^ 3) *
            (accelStepWeight (t - 1) / accelCumWeight t) ^ 3 := by
        field_simp [hBt_pos.ne', hsqrt3_pos.ne']; ring
      have hfrac_le : (3 : ℝ) / ((t : ℝ) + 2) ≤ (5 / 4) * (3 / ((t : ℝ) + 3)) := by
        have ht2_r : (2 : ℝ) ≤ t := by exact_mod_cast ht2_nat
        have hpos2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
        have hpos3 : (0 : ℝ) < (t : ℝ) + 3 := by positivity
        rw [show (5 / 4 : ℝ) * (3 / ((t : ℝ) + 3)) = 15 / (4 * ((t : ℝ) + 3)) by
            field_simp [hpos3.ne']; ring,
          div_le_div_iff₀ hpos2 (by positivity)]
        linarith only [ht2_r]
      have hcube_le : (accelStepWeight (t - 1) / accelCumWeight t) ^ 3 ≤
          ((5 / 4 : ℝ) ^ 3) * (3 / ((t : ℝ) + 3)) ^ 3 := by
        rw [hmix]
        exact (pow_le_pow_left₀ (by positivity) hfrac_le 3).trans_eq (by ring)
      have hconst := inv_three_sqrt_three_const_le_two
      have hprod_le : ((4 / (3 * Real.sqrt 3)) * max (M 0) (4 * L) * R ^ 3) *
            (accelStepWeight (t - 1) / accelCumWeight t) ^ 3 ≤
          ((4 / (3 * Real.sqrt 3)) * (5 / 4 : ℝ) ^ 3) *
            (max (M 0) (4 * L) * ((3 * R) / ((t : ℝ) + 3)) ^ 3) := by
        calc ((4 / (3 * Real.sqrt 3)) * max (M 0) (4 * L) * R ^ 3) *
              (accelStepWeight (t - 1) / accelCumWeight t) ^ 3
            ≤ ((4 / (3 * Real.sqrt 3)) * max (M 0) (4 * L) * R ^ 3) *
                (((5 / 4 : ℝ) ^ 3) * (3 / ((t : ℝ) + 3)) ^ 3) :=
              mul_le_mul_of_nonneg_left hcube_le (by positivity)
          _ = ((4 / (3 * Real.sqrt 3)) * (5 / 4 : ℝ) ^ 3) *
                (max (M 0) (4 * L) * ((3 * R) / ((t : ℝ) + 3)) ^ 3) := by ring
      have hfin_le : ((4 / (3 * Real.sqrt 3)) * (5 / 4 : ℝ) ^ 3) *
            (max (M 0) (4 * L) * ((3 * R) / ((t : ℝ) + 3)) ^ 3) ≤
          2 * max (M 0) (4 * L) * ((3 * R) / ((t : ℝ) + 3)) ^ 3 := by
        have hnn : 0 ≤ max (M 0) (4 * L) * ((3 * R) / ((t : ℝ) + 3)) ^ 3 := by positivity
        exact (mul_le_mul_of_nonneg_right hconst hnn).trans_eq (by ring)
      exact ((hdiv_step.trans_eq hid).trans hprod_le).trans hfin_le
  linarith only [hbase_div, hl1_term, hl2_term]

/-- Global accelerated convex convergence rate (`\label{thm:rate_acc_sketch}`, `ms.tex:442-453`,
`missingproofs.tex:1051-1077`), with exact `9 max(M₀, 2L)` cubic coefficient from `ms.tex:445` and
exact `1 / accelCumWeight t` remainder denominator. -/
theorem rate_acc_sketch {L R δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzHessian L f) (hf_conv : ConvexOn ℝ Set.univ f) (hN : 0 < N)
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {y₀ z₀ : Fin N → EuclideanSpace ℝ (Fin d)} {α₀ : EuclideanSpace ℝ (Fin N)} {k₀ : ℕ}
    {m : ℕ → ℕ} {y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin d)}
    {Y_tr Z_tr : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M lam₁ lam₂ : ℕ → ℝ} {t T : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (hM₀ : 0 < M 0)
    (hsub : HasBoundedSublevel f (x 0) xStar R)
    (hP₀ : ReqProjectorGrad f (dirMatrix y₀ z₀) (x 0))
    (hε₀ : ReqBoundedEpsilon (dirMatrix y₀ z₀) (errorVector y₀ z₀ (x 0)) δ)
    (hκ₀ : ReqBoundedCond (dirMatrix y₀ z₀) κ)
    (hD : ∀ i, 1 ≤ i → i < t → ∀ r ≤ m i,
      IsUnit ((dirMatrix (Y_tr i r) (Z_tr i r))ᵀ * dirMatrix (Y_tr i r) (Z_tr i r)))
    (hP : ∀ i, 1 ≤ i → i < t → ∀ r ≤ m i,
      ReqProjectorGrad f (dirMatrix (Y_tr i r) (Z_tr i r)) (y_tr i r))
    (hε : ∀ i, 1 ≤ i → i < t → ∀ r ≤ m i, ReqBoundedEpsilon (dirMatrix (Y_tr i r) (Z_tr i r))
      (errorVector (Y_tr i r) (Z_tr i r) (y_tr i r)) δ)
    (hκ : ∀ i, 1 ≤ i → i < t → ∀ r ≤ m i, ReqBoundedCond (dirMatrix (Y_tr i r) (Z_tr i r)) κ)
    (htraj : IsAccelTrajectory f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ T) :
    let C₄ := accelRateConst f Y_tr Z_tr y_tr m (M 0) L δ κ t
    let til₁ := accelTilLam1 f (dirMatrix y₀ z₀) (x 0) L δ κ (M 1)
    let til₂ := accelTilLam2 L (M 1)
    f (x t) - f xStar ≤
      C₄ * ((3 * R) / ((t : ℝ) + 3)) ^ 2 +
        9 * max (M 0) (2 * L) * ((3 * R) / ((t : ℝ) + 3)) ^ 3 +
        (til₁ * R ^ 2 / 2 + til₂ * R ^ 3 / 6) / accelCumWeight t := by
  intro C₄ til₁ til₂
  have hsharp := rate_acc_sketch_sharp hf hf_conv hN ht htT hM₀ hsub hP₀ hε₀ hκ₀
    hD hP hε hκ htraj
  dsimp only at hsharp
  have hL : 0 ≤ L := hf.nonneg
  have hR : 0 ≤ R := hsub.1
  have hδ : 0 ≤ δ := hε₀.1
  have hκ_nn : 0 ≤ κ := (condNumber_nonneg _).trans hκ₀.2
  have hS_nn : 0 ≤ accelSubspaceSup f Y_tr Z_tr y_tr m t :=
    accelSubspaceSup_nonneg f Y_tr Z_tr y_tr m t
  have hmax4 : max (M 0) (4 * L) ≤ 2 * max (M 0) (2 * L) :=
    max_le (by linarith only [hM₀, le_max_left (M 0) (2 * L)])
      (by linarith only [le_max_right (M 0) (2 * L)])
  have hq : (26 * κ * (δ * max (M 0) (4 * L) + accelSubspaceSup f Y_tr Z_tr y_tr m t)) *
        ((3 * R) / ((t : ℝ) + 3)) ^ 2 ≤ C₄ * ((3 * R) / ((t : ℝ) + 3)) ^ 2 := by
    have hcoeff :
        26 * κ * (δ * max (M 0) (4 * L) + accelSubspaceSup f Y_tr Z_tr y_tr m t) ≤ C₄ := by
      dsimp only [C₄]; rw [accelRateConst_def]
      have htail : 0 ≤ κ * (δ * max (M 0) (4 * L) + accelSubspaceSup f Y_tr Z_tr y_tr m t) := by
        positivity
      linarith only [htail]
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hc : 2 * max (M 0) (4 * L) * ((3 * R) / ((t : ℝ) + 3)) ^ 3 ≤
      9 * max (M 0) (2 * L) * ((3 * R) / ((t : ℝ) + 3)) ^ 3 := by
    have hcoeff : 2 * max (M 0) (4 * L) ≤ 9 * max (M 0) (2 * L) := by
      have h2L_nn : 0 ≤ max (M 0) (2 * L) := le_trans (by positivity) (le_max_right _ _)
      linarith only [hmax4, h2L_nn]
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  linarith only [hsharp, hq, hc]

end LambdaBoundsAndAcceleratedRates

section AccelNonVacuityWitness

/-- Initial iterate `x₀ = 100 • ![1, 0]` for the accelerated 2D joint non-vacuity witness. -/
def accelWitnessX₀ : EuclideanSpace ℝ (Fin 2) := (100 : ℝ) • witnessX₀

theorem accelWitnessX₀_def : accelWitnessX₀ = (100 : ℝ) • witnessX₀ := rfl

private def basis2Vec (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun k ↦ if k = i then (1 : ℝ) else 0

private lemma basis2Vec_apply (i k : Fin 2) : basis2Vec i k = if k = i then 1 else 0 := rfl

private lemma norm_basis2Vec (i : Fin 2) : ‖basis2Vec i‖ = 1 := by
  have hsq : ‖basis2Vec i‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, basis2Vec_apply, basis2Vec_apply]
    fin_cases i <;> norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private def accelWitnessDirPair (y : EuclideanSpace ℝ (Fin 2)) :
    (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
  (fun i ↦ y + (1 / 3 : ℝ) • basis2Vec i, fun _ ↦ y)

private lemma witnessObj_apply (x : EuclideanSpace ℝ (Fin 2)) : witnessObj x = ‖x‖ ^ 2 / 2 := rfl

private lemma gradient_witnessObj (x : EuclideanSpace ℝ (Fin 2)) : gradient witnessObj x = x :=
  TauCeti.gradient_half_norm_sq x

private lemma accelWitness_norm_x0_base : ‖witnessX₀‖ = 1 := by
  have h0 : witnessX₀ 0 = 1 := rfl
  have h1 : witnessX₀ 1 = 0 := rfl
  have hsq : ‖witnessX₀‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma accelWitness_norm_x0 : ‖accelWitnessX₀‖ = 100 := by
  rw [accelWitnessX₀_def, norm_smul, Real.norm_of_nonneg (by norm_num), accelWitness_norm_x0_base]
  norm_num

private lemma accelWitness_hf : TauCeti.HasLipschitzHessian 0 witnessObj :=
  TauCeti.hasLipschitzHessian_half_norm_sq

private lemma accelWitness_hconv : ConvexOn ℝ Set.univ witnessObj := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans_eq ?_) 2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by
    calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
        = a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
          rw [hab, mul_one, mul_one]
      _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
  change ‖a • x + b • y‖ ^ 2 / 2 ≤ a * (‖x‖ ^ 2 / 2) + b * (‖y‖ ^ 2 / 2)
  nlinarith only [hsq, hdiff, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]

private lemma accelWitness_hsub : HasBoundedSublevel witnessObj accelWitnessX₀ 0 100 := by
  refine ⟨by norm_num, fun x hx ↦ ?_⟩
  rw [witnessObj_apply, witnessObj_apply, accelWitness_norm_x0] at hx
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [sub_zero]; linarith only [hx])

private lemma accelWitness_dirMatrix_eq (y : EuclideanSpace ℝ (Fin 2)) :
    dirMatrix (accelWitnessDirPair y).1 (accelWitnessDirPair y).2 = 1 := by
  ext k i
  have hdiff : (accelWitnessDirPair y).1 i - (accelWitnessDirPair y).2 i =
      (1 / 3 : ℝ) • basis2Vec i := by
    dsimp [accelWitnessDirPair]; abel
  have hnorm : ‖(accelWitnessDirPair y).1 i - (accelWitnessDirPair y).2 i‖ = 1 / 3 := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), norm_basis2Vec, mul_one]
  rw [dirMatrix_apply, hnorm, congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) hdiff,
    PiLp.smul_apply, smul_eq_mul, basis2Vec_apply]
  fin_cases k <;> fin_cases i <;> norm_num

private lemma accelWitness_gradDiffMatrix_eq (y : EuclideanSpace ℝ (Fin 2)) :
    gradDiffMatrix witnessObj (accelWitnessDirPair y).1 (accelWitnessDirPair y).2 = 1 := by
  calc gradDiffMatrix witnessObj (accelWitnessDirPair y).1 (accelWitnessDirPair y).2
      = dirMatrix (accelWitnessDirPair y).1 (accelWitnessDirPair y).2 := by
        ext k i
        rw [gradDiffMatrix_apply, gradient_witnessObj, gradient_witnessObj, dirMatrix_apply]
    _ = 1 := accelWitness_dirMatrix_eq y

private lemma accelWitness_l2_norm_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change ‖(1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v‖ ≤ 1 * ‖v‖
    rw [toEuclideanLin_one_apply, one_mul]
  · have h1 := norm_toEuclideanLin_le (1 : Matrix (Fin 2) (Fin 2) ℝ) witnessX₀
    rw [toEuclideanLin_one_apply, accelWitness_norm_x0_base, mul_one] at h1
    exact h1

private lemma accelWitness_gramProj_eq (y : EuclideanSpace ℝ (Fin 2)) :
    gramProj (dirMatrix (accelWitnessDirPair y).1 (accelWitnessDirPair y).2) = 1 := by
  rw [accelWitness_dirMatrix_eq y, gramProj_def]
  simp

private lemma accelWitness_hP (y : EuclideanSpace ℝ (Fin 2)) :
    ReqProjectorGrad witnessObj (dirMatrix (accelWitnessDirPair y).1 (accelWitnessDirPair y).2)
      y := by
  rw [reqProjectorGrad_iff, accelWitness_gramProj_eq y, toEuclideanLin_one_apply]

private lemma accelWitness_norm_errorVector (y : EuclideanSpace ℝ (Fin 2)) :
    ‖errorVector (accelWitnessDirPair y).1 (accelWitnessDirPair y).2 y‖ = Real.sqrt 2 / 3 := by
  have hεi : ∀ i : Fin 2,
      errorVector (accelWitnessDirPair y).1 (accelWitnessDirPair y).2 y i = 1 / 3 := fun i ↦ by
    have hdiff : (accelWitnessDirPair y).1 i - (accelWitnessDirPair y).2 i =
        (1 / 3 : ℝ) • basis2Vec i := by
      dsimp [accelWitnessDirPair]; abel
    have hzy : (accelWitnessDirPair y).2 i - y = 0 := by
      dsimp [accelWitnessDirPair]; exact sub_self y
    rw [errorVector_apply, hdiff, hzy, norm_zero, mul_zero, add_zero, norm_smul,
      Real.norm_of_nonneg (by norm_num), norm_basis2Vec, mul_one]
  have hsq : ‖errorVector (accelWitnessDirPair y).1 (accelWitnessDirPair y).2 y‖ ^ 2 =
      (Real.sqrt 2 / 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hεi 0, hεi 1, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma accelWitness_hε (y : EuclideanSpace ℝ (Fin 2)) :
    ReqBoundedEpsilon (dirMatrix (accelWitnessDirPair y).1 (accelWitnessDirPair y).2)
      (errorVector (accelWitnessDirPair y).1 (accelWitnessDirPair y).2 y) (1 / 2) := by
  rw [reqBoundedEpsilon_iff, accelWitness_dirMatrix_eq y, accelWitness_l2_norm_one, mul_one,
    accelWitness_norm_errorVector]
  refine ⟨by norm_num, ?_⟩
  have h2 : Real.sqrt 2 ≤ 3 / 2 := (sq_le_sq₀ (by positivity) (by norm_num)).mp (by
    rw [Real.sq_sqrt (by norm_num)]; norm_num)
  linarith only [h2]

private lemma accelWitness_hκ (y : EuclideanSpace ℝ (Fin 2)) :
    ReqBoundedCond (dirMatrix (accelWitnessDirPair y).1 (accelWitnessDirPair y).2) 1 := by
  rw [reqBoundedCond_iff, accelWitness_dirMatrix_eq y]
  refine ⟨by simp, ?_⟩
  rw [condNumber_def, pseudoInvLeft_def]
  simp

private lemma subproblemMatrix_one_one_smul (c : ℝ) :
    subproblemMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (c • 1) = (1 + c / 2) • 1 := by
  rw [subproblemMatrix_def, Matrix.transpose_one, Matrix.mul_one,
    ← two_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), ← add_smul, smul_smul]
  congr 1; ring

private lemma accelWitness_type1_first_order {z s : EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (hmin : IsMinOn (type1Model witnessObj (dirMatrix (accelWitnessDirPair z).1
      (accelWitnessDirPair z).2) (gradDiffMatrix witnessObj (accelWitnessDirPair z).1
      (accelWitnessDirPair z).2) (errorVector (accelWitnessDirPair z).1
      (accelWitnessDirPair z).2 z) M z) Set.univ s) :
    z + (1 + M * (Real.sqrt 2 / 3) / 2 + (M / 2) * ‖s‖) • s = 0 := by
  have hfo := type1Model_first_order hmin
  have hD := accelWitness_dirMatrix_eq z
  have hG := accelWitness_gradDiffMatrix_eq z
  have hD_norm := accelWitness_l2_norm_one
  have hε_norm := accelWitness_norm_errorVector z
  have hmat : type1Matrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
      (errorVector (accelWitnessDirPair z).1 (accelWitnessDirPair z).2 z) M =
      (1 + M * (Real.sqrt 2 / 3) / 2) • 1 := by
    change subproblemMatrix 1 1 _ = _
    rw [hD_norm, hε_norm, mul_one]
    exact subproblemMatrix_one_one_smul (M * (Real.sqrt 2 / 3))
  rw [hD, hG, hmat, Matrix.transpose_one, Matrix.mul_one, gradient_witnessObj,
    toEuclideanLin_one_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
    add_assoc, ← add_smul] at hfo
  exact hfo

private lemma accelWitness_subroutine_first_order {z s : EuclideanSpace ℝ (Fin 2)} {M : ℝ}
    (hmin : IsMinOn (accelSubroutineModel witnessObj (dirMatrix (accelWitnessDirPair z).1
      (accelWitnessDirPair z).2) (gradDiffMatrix witnessObj (accelWitnessDirPair z).1
      (accelWitnessDirPair z).2) (errorVector (accelWitnessDirPair z).1
      (accelWitnessDirPair z).2 z) M z) Set.univ s) :
    z + (1 + M * (Real.sqrt 2 / 2) / 2 + (M / 2) * ‖s‖) • s = 0 := by
  have hfo := accelSubroutineModel_first_order hmin
  have hD := accelWitness_dirMatrix_eq z
  have hG := accelWitness_gradDiffMatrix_eq z
  have hP := accelWitness_gramProj_eq z
  have hD_norm := accelWitness_l2_norm_one
  have hε_norm := accelWitness_norm_errorVector z
  have hκ_eq : condNumber (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [condNumber_def, pseudoInvLeft_def]; simp
  have hγ : accelGamma (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
      (errorVector (accelWitnessDirPair z).1 (accelWitnessDirPair z).2 z) M =
      Real.sqrt 2 / 2 := by
    have hp1 : gramProj (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by rw [gramProj_def]; simp
    rw [accelGamma_def, hp1, hκ_eq, hD_norm, hε_norm, sub_self, zero_mul, norm_zero,
      mul_zero, zero_div, add_zero]
    ring
  have hmat : accelSubroutineMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
      (errorVector (accelWitnessDirPair z).1 (accelWitnessDirPair z).2 z) M =
      (1 + M * (Real.sqrt 2 / 2) / 2) • 1 := by
    rw [accelSubroutineMatrix_def, hγ, Matrix.transpose_one, Matrix.mul_one]
    exact subproblemMatrix_one_one_smul (M * (Real.sqrt 2 / 2))
  rw [hD, hG, hmat, Matrix.transpose_one, Matrix.mul_one, gradient_witnessObj,
    toEuclideanLin_one_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
    add_assoc, ← add_smul] at hfo
  exact hfo

private lemma accelWitness_norm_of_fo {z s : EuclideanSpace ℝ (Fin 2)} {a M : ℝ}
    (hz : z ≠ 0) (ha : 0 ≤ a) (hM : 0 < M)
    (hfo : z + (1 + M * a / 2 + (M / 2) * ‖s‖) • s = 0) :
    (1 + M * a / 2) * ‖s‖ + (M / 2) * ‖s‖ ^ 2 = ‖z‖ ∧
      ‖z + s‖ = ‖z‖ - ‖s‖ ∧ ‖s‖ < ‖z‖ := by
  have hc_pos : 0 < 1 + M * a / 2 + (M / 2) * ‖s‖ := by
    linarith only [mul_nonneg hM.le ha, mul_nonneg (div_nonneg hM.le zero_le_two) (norm_nonneg s)]
  have hz_eq : z = -((1 + M * a / 2 + (M / 2) * ‖s‖) • s) := eq_neg_of_add_eq_zero_left hfo
  have hnorm_eq : ‖z‖ = (1 + M * a / 2 + (M / 2) * ‖s‖) * ‖s‖ := by
    rw [hz_eq, norm_neg, norm_smul, Real.norm_of_nonneg hc_pos.le]
  have hsplit_eq : (1 + M * a / 2 + (M / 2) * ‖s‖) * ‖s‖ =
      (1 + M * a / 2) * ‖s‖ + (M / 2) * ‖s‖ ^ 2 := by ring
  have hquad : (1 + M * a / 2) * ‖s‖ + (M / 2) * ‖s‖ ^ 2 = ‖z‖ := by
    linarith only [hnorm_eq, hsplit_eq]
  have hzs_eq : z + s = (-(M * a / 2 + (M / 2) * ‖s‖)) • s := by
    rw [hz_eq]; module
  have hzs_nonpos : -(M * a / 2 + (M / 2) * ‖s‖) ≤ 0 := by
    linarith only [mul_nonneg hM.le ha, mul_nonneg (div_nonneg hM.le zero_le_two) (norm_nonneg s)]
  have hzs_norm : ‖z + s‖ = (M * a / 2 + (M / 2) * ‖s‖) * ‖s‖ := by
    rw [hzs_eq, norm_smul, Real.norm_of_nonpos hzs_nonpos]; ring
  have hdiff_eq : ‖z + s‖ = ‖z‖ - ‖s‖ := by linarith only [hquad, hzs_norm]
  have hlt : ‖s‖ < ‖z‖ := by
    rcases (norm_nonneg s).eq_or_lt with hs0 | hs_pos
    · rw [← hs0] at hquad
      exact False.elim (hz (norm_eq_zero.mp (by linarith only [hquad])))
    · have hgt : 0 < (M * a / 2) * ‖s‖ + (M / 2) * ‖s‖ ^ 2 := by
        have h1 : 0 ≤ (M * a / 2) * ‖s‖ := by positivity
        have h2 : 0 < (M / 2) * ‖s‖ ^ 2 := by positivity
        linarith only [h1, h2]
      linarith only [hquad, hgt]
  exact ⟨hquad, hdiff_eq, hlt⟩

private lemma accelWitness_step0_props
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {α₀ : EuclideanSpace ℝ (Fin 2)} {k₀ : ℕ}
    {m : ℕ → ℕ} {y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin 2)}
    {Y_tr Z_tr : ℕ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2)} {M lam₁ lam₂ : ℕ → ℝ}
    (hx0 : x 0 = accelWitnessX₀) (hM0 : M 0 = 1)
    (htraj : IsAccelTrajectory witnessObj x (accelWitnessDirPair accelWitnessX₀).1
      (accelWitnessDirPair accelWitnessX₀).2 α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ 2) :
    M 1 = 1 ∧ 87 < ‖x 1‖ ∧ ‖x 1‖ < 88 ∧ x 1 ≠ x 0 ∧
      witnessObj (x 1) < witnessObj (x 0) ∧
      ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ < 1 ∧ x 1 = s₁ • x 0 := by
  have hM0_pos : 0 < M 0 := by rw [hM0]; positivity
  have hκ₀ := accelWitness_hκ accelWitnessX₀
  have hstep0 := htraj.1
  have hk0_eq : k₀ = 1 := by
    by_contra hne
    have hk0_ge2 : 2 ≤ k₀ := by have := hstep0.1; omega
    have hM_lt := type1BacktrackStep_lt_two_mul_of_two_le accelWitness_hf hκ₀.1
      hM0_pos hk0_ge2 hstep0
    have hM1_pos : 0 < M 1 := htraj.pos_M hM0_pos 1 (by omega)
    linarith only [hM_lt, hM1_pos]
  have hM1_eq : M 1 = 1 := by rw [hstep0.2.1, hk0_eq, hM0]; norm_num
  have hmin0 : IsMinOn (type1Model witnessObj (dirMatrix (accelWitnessDirPair accelWitnessX₀).1
      (accelWitnessDirPair accelWitnessX₀).2) (gradDiffMatrix witnessObj
      (accelWitnessDirPair accelWitnessX₀).1 (accelWitnessDirPair accelWitnessX₀).2)
      (errorVector (accelWitnessDirPair accelWitnessX₀).1 (accelWitnessDirPair accelWitnessX₀).2
        accelWitnessX₀) (M 1) accelWitnessX₀) Set.univ α₀ := by
    have hm := hstep0.2.2.1.2.1
    rw [hx0] at hm
    exact hm
  have hα0_fo := accelWitness_type1_first_order hmin0
  rw [← hx0, hM1_eq] at hα0_fo
  have hx0_norm : ‖x 0‖ = 100 := by rw [hx0, accelWitness_norm_x0]
  have hx0_ne : x 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hx0_norm]; norm_num)
  have hx1_eq : x 1 = x 0 + (dirMatrix (accelWitnessDirPair accelWitnessX₀).1
      (accelWitnessDirPair accelWitnessX₀).2).toEuclideanLin α₀ := hstep0.2.2.1.1
  rw [accelWitness_dirMatrix_eq, toEuclideanLin_one_apply] at hx1_eq
  obtain ⟨hquad0, hx1_norm_diff, _⟩ := accelWitness_norm_of_fo hx0_ne
    (by positivity : 0 ≤ Real.sqrt 2 / 3) zero_lt_one hα0_fo
  rw [hx0_norm] at hquad0 hx1_norm_diff
  have hα0_lo : 12 < ‖α₀‖ := by
    by_contra hle
    have hle' : ‖α₀‖ ≤ 12 := not_lt.mp hle
    have hsq2_le : Real.sqrt 2 ≤ 3 / 2 := (sq_le_sq₀ (by positivity) (by norm_num)).mp (by
      rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hpow2 : ‖α₀‖ ^ 2 ≤ 144 := (pow_le_pow_left₀ (norm_nonneg _) hle' 2).trans_eq (by norm_num)
    have h1 : (1 + 1 * (Real.sqrt 2 / 3) / 2) * ‖α₀‖ ≤ (1 + (3 / 2 : ℝ) / 6) * 12 :=
      mul_le_mul (by linarith only [hsq2_le]) hle' (norm_nonneg _) (by norm_num)
    linarith only [hquad0, h1, hpow2]
  have hα0_hi : ‖α₀‖ < 13 := by
    by_contra hge
    have hge' : 13 ≤ ‖α₀‖ := not_lt.mp hge
    have hsq2_ge : 7 / 5 ≤ Real.sqrt 2 := (sq_le_sq₀ (by norm_num) (by positivity)).mp (by
      rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hpow2 : 169 ≤ ‖α₀‖ ^ 2 :=
      (by norm_num : (169 : ℝ) = 13 ^ 2) ▸ pow_le_pow_left₀ (by norm_num) hge' 2
    have h1 : (1 + 1 * ((7 / 5 : ℝ) / 3) / 2) * 13 ≤ (1 + 1 * (Real.sqrt 2 / 3) / 2) * ‖α₀‖ :=
      mul_le_mul (by linarith only [hsq2_ge]) hge' (by norm_num) (by positivity)
    linarith only [hquad0, h1, hpow2]
  have hx1_norm_lo : 87 < ‖x 1‖ := by
    rw [← hx1_eq] at hx1_norm_diff; linarith only [hx1_norm_diff, hα0_hi]
  have hx1_norm_hi : ‖x 1‖ < 88 := by
    rw [← hx1_eq] at hx1_norm_diff; linarith only [hx1_norm_diff, hα0_lo]
  have hx1_ne : x 1 ≠ x 0 := fun h ↦ by
    have := congrArg norm h
    linarith only [this, hx0_norm, hx1_norm_hi]
  have hdec0 : witnessObj (x 1) < witnessObj (x 0) := by
    rw [witnessObj_apply, witnessObj_apply]
    have hsq_lt : ‖x 1‖ ^ 2 < ‖x 0‖ ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (by linarith only [hx0_norm, hx1_norm_hi])
    linarith only [hsq_lt]
  have hc0 : 0 < 1 + 1 * (Real.sqrt 2 / 3) / 2 + (1 / 2 : ℝ) * ‖α₀‖ := by positivity
  have hsub_eq :
      x 1 = (1 - 1 / (1 + 1 * (Real.sqrt 2 / 3) / 2 + (1 / 2 : ℝ) * ‖α₀‖)) • x 0 := by
    have h0 : x 0 = -((1 + 1 * (Real.sqrt 2 / 3) / 2 + (1 / 2 : ℝ) * ‖α₀‖) • α₀) :=
      eq_neg_of_add_eq_zero_left hα0_fo
    have hα_s : α₀ = (-(1 / (1 + 1 * (Real.sqrt 2 / 3) / 2 + (1 / 2 : ℝ) * ‖α₀‖))) • x 0 := by
      rw [h0, smul_neg, smul_smul, neg_mul, one_div, inv_mul_cancel₀ hc0.ne', neg_one_smul,
        neg_neg]
    conv_lhs => rw [hx1_eq, hα_s]
    module
  have hs_pos : 0 < 1 - 1 / (1 + 1 * (Real.sqrt 2 / 3) / 2 + (1 / 2 : ℝ) * ‖α₀‖) := by
    rw [sub_pos, div_lt_one hc0]
    have : 0 < (Real.sqrt 2 / 3) / 2 + (1 / 2 : ℝ) * ‖α₀‖ := by positivity
    linarith only [this]
  have hs_lt1 : 1 - 1 / (1 + 1 * (Real.sqrt 2 / 3) / 2 + (1 / 2 : ℝ) * ‖α₀‖) < 1 := by
    linarith only [div_pos zero_lt_one hc0]
  exact ⟨hM1_eq, hx1_norm_lo, hx1_norm_hi, hx1_ne, hdec0, _, hs_pos, hs_lt1, hsub_eq⟩

private lemma accelWitness_trial_props
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {m₁ : ℕ}
    {y₁ : ℕ → EuclideanSpace ℝ (Fin 2)} {Y₁ Z₁ : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2)}
    {M₁ : ℝ} {v_tr : ℕ → EuclideanSpace ℝ (Fin 2)} {L1 L2 : ℕ → ℝ}
    {k_tr : ℕ → ℕ} {flag_tr : ℕ → AccelExitFlag}
    {M_tr : ℕ → ℝ} {α_tr x_tr : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hx0_norm : ‖x 0‖ = 100) (hM1 : M₁ = 1) (hx1_lo : 87 < ‖x 1‖) (hx1_hi : ‖x 1‖ < 88)
    {s₁ : ℝ} (hs1_pos : 0 < s₁) (hx1_smul : x 1 = s₁ • x 0)
    (hdir1 : ∀ r ≤ m₁,
      Y₁ r = (accelWitnessDirPair (y₁ r)).1 ∧ Z₁ r = (accelWitnessDirPair (y₁ r)).2)
    (htr : ∀ r ≤ m₁,
      v_tr r = accelMinimizer (x 0) (accelLinVec witnessObj x 1) (L1 r) (L2 r) ∧
      IsMinOn (accelPhi witnessObj x (L1 r) (L2 r) 1) Set.univ (v_tr r) ∧
      y₁ r = (1 - accelMixBeta 1) • x 1 + accelMixBeta 1 • v_tr r ∧
      AccelSubroutineStep witnessObj (Y₁ r) (Z₁ r) (y₁ r) (M₁ / 2)
        (k_tr r) (flag_tr r) (M_tr r) (α_tr r) (x_tr r)) :
    ∀ r ≤ m₁,
      96.75 < ‖y₁ r‖ ∧ ‖y₁ r‖ < 97 ∧
      1 / 2 ≤ M_tr r ∧ M_tr r < 1 ∧
      ‖x_tr r‖ = ‖y₁ r‖ - ‖α_tr r‖ ∧ 0 < ‖x_tr r‖ ∧
      12 < ‖α_tr r‖ := fun r hr ↦ by
  obtain ⟨hv_eq, _, hy_eq, hsub_r⟩ := htr r hr
  obtain ⟨hY_eq, hZ_eq⟩ := hdir1 r hr
  rw [hY_eq, hZ_eq] at hsub_r
  have hℓ₁ : accelLinVec witnessObj x 1 = 0 := accelLinVec_one witnessObj x
  have hv_x0 : v_tr r = x 0 := by rw [hv_eq, hℓ₁, accelMinimizer_of_ell_eq_zero]
  have hβ1 : accelMixBeta 1 = 3 / 4 := by rw [accelMixBeta_def]; norm_num
  have hy_comb : y₁ r = (1 / 4 : ℝ) • x 1 + (3 / 4 : ℝ) • x 0 := by
    rw [hy_eq, hβ1, hv_x0]; module
  have hs1_norm : ‖x 1‖ = s₁ * 100 := by
    rw [hx1_smul, norm_smul, Real.norm_of_nonneg hs1_pos.le, hx0_norm]
  have hy_smul : y₁ r = (s₁ / 4 + 3 / 4) • x 0 := by rw [hy_comb, hx1_smul]; module
  have hy_norm : ‖y₁ r‖ = (1 / 4 : ℝ) * ‖x 1‖ + (3 / 4 : ℝ) * 100 := by
    rw [hy_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hs1_pos]), hx0_norm, hs1_norm]
    ring
  have hy_lo : 96.75 < ‖y₁ r‖ := by linarith only [hy_norm, hx1_lo]
  have hy_hi : ‖y₁ r‖ < 97 := by linarith only [hy_norm, hx1_hi]
  have hy_ne : y₁ r ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hy_lo])
  have hMr_lo : 1 / 2 ≤ M_tr r := by
    rw [hsub_r.1, hM1]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k_tr r := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith only [hpow]
  have hMr_lt : M_tr r < 1 := by
    have hsb := accelSubroutineStep_bound accelWitness_hf (by norm_num : 0 < 2)
      (accelWitness_hκ (y₁ r)).1 (accelWitness_hP (y₁ r))
      (by rw [hM1]; norm_num) hsub_r
    have : max (2 * (M₁ / 2)) (4 * (0 : ℝ)) = 1 := by rw [hM1]; norm_num
    exact this ▸ hsb
  have hMr_pos : 0 < M_tr r := by linarith only [hMr_lo]
  have hmin_sub : IsMinOn (accelSubroutineModel witnessObj (dirMatrix (accelWitnessDirPair
      (y₁ r)).1 (accelWitnessDirPair (y₁ r)).2) (gradDiffMatrix witnessObj
      (accelWitnessDirPair (y₁ r)).1 (accelWitnessDirPair (y₁ r)).2)
      (errorVector (accelWitnessDirPair (y₁ r)).1 (accelWitnessDirPair (y₁ r)).2
        (y₁ r)) (M_tr r) (y₁ r)) Set.univ (α_tr r) := hsub_r.2.2.1
  have hsub_fo := accelWitness_subroutine_first_order hmin_sub
  obtain ⟨hquad_r, hxr_diff, hα_lt⟩ := accelWitness_norm_of_fo hy_ne
    (by positivity : 0 ≤ Real.sqrt 2 / 2) hMr_pos hsub_fo
  have hxr_eq : x_tr r = y₁ r + α_tr r := by
    have h1 := hsub_r.2.1
    rw [accelWitness_dirMatrix_eq, toEuclideanLin_one_apply] at h1
    exact h1
  have hxr_pos : 0 < ‖x_tr r‖ := by rw [hxr_eq, hxr_diff]; linarith only [hα_lt]
  have hα_gt12 : 12 < ‖α_tr r‖ := by
    by_contra hle
    have hle' : ‖α_tr r‖ ≤ 12 := not_lt.mp hle
    have hsq2_le : Real.sqrt 2 ≤ 3 / 2 := (sq_le_sq₀ (by positivity) (by norm_num)).mp (by
      rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hma_le : M_tr r * (Real.sqrt 2 / 2) / 2 ≤ 1 / 2 := by
      nlinarith only [hMr_lt, hMr_pos, hsq2_le]
    have hpow2 : ‖α_tr r‖ ^ 2 ≤ 144 :=
      (pow_le_pow_left₀ (norm_nonneg _) hle' 2).trans_eq (by norm_num)
    have h1 : (1 + M_tr r * (Real.sqrt 2 / 2) / 2) * ‖α_tr r‖ ≤ (3 / 2 : ℝ) * 12 :=
      mul_le_mul (by linarith only [hma_le]) hle' (norm_nonneg _) (by norm_num)
    have h2 : (M_tr r / 2) * ‖α_tr r‖ ^ 2 ≤ (1 / 2 : ℝ) * 144 :=
      mul_le_mul (by linarith only [hMr_lt]) hpow2 (sq_nonneg _) (by norm_num)
    linarith only [hquad_r, h1, h2, hy_lo]
  exact ⟨hy_lo, hy_hi, hMr_lo, hMr_lt, hxr_eq ▸ hxr_diff, hxr_pos, hα_gt12⟩

private lemma accelWitness_outer1_props
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {α₀ : EuclideanSpace ℝ (Fin 2)} {k₀ : ℕ}
    {m : ℕ → ℕ} {y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin 2)}
    {Y_tr Z_tr : ℕ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2)} {M lam₁ lam₂ : ℕ → ℝ}
    (hx0 : x 0 = accelWitnessX₀) (hM1 : M 1 = 1)
    (hx1_lo : 87 < ‖x 1‖) (hx1_hi : ‖x 1‖ < 88)
    {s₁ : ℝ} (hs1_pos : 0 < s₁) (hx1_smul : x 1 = s₁ • x 0)
    (hdir : ∀ i, 1 ≤ i → ∀ r ≤ m i,
      Y_tr i r = (accelWitnessDirPair (y_tr i r)).1 ∧
      Z_tr i r = (accelWitnessDirPair (y_tr i r)).2)
    (htraj : IsAccelTrajectory witnessObj x (accelWitnessDirPair accelWitnessX₀).1
      (accelWitnessDirPair accelWitnessX₀).2 α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ 2) :
    x 2 ≠ x 1 ∧ witnessObj (x 2) < witnessObj (x 1) ∧
      gradient witnessObj (x 2) ≠ 0 ∧ 0 < lam₂ 2 := by
  have hx0_norm : ‖x 0‖ = 100 := by rw [hx0, accelWitness_norm_x0]
  obtain ⟨v_tr, L1, L2, k_tr, flag_tr, M_tr, α_tr, x_tr, hL1_0, hL2_0, htr, hfail, hacc,
    _, _, hl2o, hxo⟩ := htraj.2.2.2 1 le_rfl (by norm_num : 1 < 2)
  have htr_props := accelWitness_trial_props hx0_norm hM1 hx1_lo hx1_hi hs1_pos hx1_smul
    (fun r hr ↦ hdir 1 le_rfl r hr) htr
  have hm1_pos : 1 ≤ m 1 := by
    by_contra hm0
    have hm_zero : m 1 = 0 := by omega
    have hacc0 : ∀ w, accelCumWeight 2 * witnessObj (x_tr 0) ≤
        accelPhiTrial witnessObj x 1 (x_tr 0) (L1 0) (L2 0) w := hm_zero ▸ hacc
    have hL10 : L1 0 = 0 := by rw [hL1_0, htraj.2.1]
    have hL20 : L2 0 = 0 := by rw [hL2_0, htraj.2.2.1]
    have hx_ne0 : x_tr 0 ≠ 0 := norm_ne_zero_iff.mp (htr_props 0 (Nat.zero_le _)).2.2.2.2.2.1.ne'
    have hgrad_ne0 : gradient witnessObj (x_tr 0) ≠ 0 := by
      rw [gradient_witnessObj]; exact hx_ne0
    let w : EuclideanSpace ℝ (Fin 2) :=
      -(((accelLinConst witnessObj x 1 + accelStepWeight 1 *
          (witnessObj (x_tr 0) - ⟪gradient witnessObj (x_tr 0), x_tr 0⟫_ℝ) -
          accelCumWeight 2 * witnessObj (x_tr 0) + 1) /
          ‖accelStepWeight 1 • gradient witnessObj (x_tr 0)‖ ^ 2) •
          (accelStepWeight 1 • gradient witnessObj (x_tr 0)))
    have hw := hacc0 w
    have hb1_ne : accelStepWeight 1 • gradient witnessObj (x_tr 0) ≠ 0 :=
      smul_ne_zero (accelStepWeight_pos 1).ne' hgrad_ne0
    have hn2 : ‖accelStepWeight 1 • gradient witnessObj (x_tr 0)‖ ^ 2 ≠ 0 :=
      (sq_pos_of_pos (norm_pos_iff.mpr hb1_ne)).ne'
    rw [accelPhiTrial_def, accelObj_apply, hL10, hL20, accelLinVec_one, zero_add] at hw
    simp only [zero_div, zero_mul, add_zero] at hw
    have hin : ⟪accelStepWeight 1 • gradient witnessObj (x_tr 0), w⟫_ℝ =
        -(accelLinConst witnessObj x 1 + accelStepWeight 1 *
          (witnessObj (x_tr 0) - ⟪gradient witnessObj (x_tr 0), x_tr 0⟫_ℝ) -
          accelCumWeight 2 * witnessObj (x_tr 0) + 1) := by
      dsimp only [w]
      rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hn2]
    linarith only [hw, hin]
  have hflag0 : flag_tr 0 = .largeStep := by
    by_contra hne
    have hfl : flag_tr 0 = .smallStep := by
      cases h : flag_tr 0 with
      | smallStep => rfl
      | largeStep => exact absurd h hne
    obtain ⟨_, _, _, hsub_0⟩ := htr 0 (Nat.zero_le _)
    have hsmall : IsAccelSmallStep witnessObj (dirMatrix (Y_tr 1 0) (Z_tr 1 0))
        (gradDiffMatrix witnessObj (Y_tr 1 0) (Z_tr 1 0))
        (errorVector (Y_tr 1 0) (Z_tr 1 0) (y_tr 1 0)) (M_tr 0) (y_tr 1 0) (α_tr 0) := by
      have ha := hsub_0.2.2.2.1; change (flag_tr 0).Accepts _ _ _ _ _ _ _ at ha
      rwa [hfl, AccelExitFlag.accepts_smallStep] at ha
    obtain ⟨hY0, hZ0⟩ := hdir 1 le_rfl 0 (Nat.zero_le _)
    have hstep_bd := ((isAccelSmallStep_iff).mp hsmall).2.2
    rw [hY0, hZ0, accelWitness_dirMatrix_eq, toEuclideanLin_one_apply] at hstep_bd
    have hκ_eq : condNumber (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [condNumber_def, pseudoInvLeft_def]; simp
    have hγ0 : accelGamma (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
        (errorVector (accelWitnessDirPair (y_tr 1 0)).1 (accelWitnessDirPair (y_tr 1 0)).2
          (y_tr 1 0)) (M_tr 0) = Real.sqrt 2 / 2 := by
      have hp1 : gramProj (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by rw [gramProj_def]; simp
      rw [accelGamma_def, hp1, hκ_eq, accelWitness_l2_norm_one, accelWitness_norm_errorVector,
        sub_self, zero_mul, norm_zero, mul_zero, zero_div, add_zero]
      ring
    rw [← accelWitness_dirMatrix_eq (y_tr 1 0), accelWitness_gradDiffMatrix_eq,
      accelWitness_dirMatrix_eq, hγ0] at hstep_bd
    have hsq2_le : Real.sqrt 2 ≤ 3 / 2 := (sq_le_sq₀ (by positivity) (by norm_num)).mp (by
      rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hsq3_ge : 17 / 10 ≤ Real.sqrt 3 := (sq_le_sq₀ (by norm_num) (by positivity)).mp (by
      rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hsqrt_gt : 0 < Real.sqrt 3 - 1 := by linarith only [hsq3_ge]
    have hup : 4 * (Real.sqrt 2 / 2) / (Real.sqrt 3 - 1) ≤ 5 := by
      rw [div_le_iff₀ hsqrt_gt]; linarith only [hsq2_le, hsq3_ge]
    linarith only [hstep_bd, hup, (htr_props 0 (Nat.zero_le _)).2.2.2.2.2.2]
  have hL2_1_pos : 0 < L2 1 := by
    have hm0 := (hfail 0 hm1_pos).2
    rw [hflag0] at hm0
    have hL20 : L2 0 = 0 := by rw [hL2_0, htraj.2.2.1]
    rw [hm0.2, ite_eq_left hL20, accelLam2Weight_def]
    have h3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hb1 : 0 < accelStepWeight 1 := accelStepWeight_pos 1
    have hB2 : 0 < accelCumWeight 2 := accelCumWeight_pos (by norm_num)
    have hM0_sub := accelSubroutineStep_pos_M (by rw [hM1]; norm_num)
      (htr 0 (Nat.zero_le _)).2.2.2
    positivity
  have hlam2_2_pos : 0 < lam₂ 2 := by
    have hmono_r : ∀ r ≤ m 1, 1 ≤ r → L2 1 ≤ L2 r := fun r hr hr1 ↦ by
      induction r, hr1 using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk1 ih =>
        have hk_lt : k < m 1 := hr
        have hlk := ih hk_lt.le
        have hmk := (hfail k hk_lt).2
        refine hlk.trans ?_
        cases hfl : flag_tr k <;> simp only [hfl] at hmk
        · rw [hmk.2]; split_ifs with h0
          · linarith only [hL2_1_pos, hlk, h0]
          · linarith only [hL2_1_pos, hlk]
        · rw [hmk.1]
    rw [show (2 : ℕ) = 1 + 1 from rfl, hl2o]
    exact lt_of_lt_of_le hL2_1_pos (hmono_r (m 1) le_rfl hm1_pos)
  have hx2_props := htr_props (m 1) le_rfl
  have hx2 : x 2 = x_tr (m 1) := hxo
  have hx2_norm_hi : ‖x 2‖ < 85 := by
    rw [hx2]
    linarith only [hx2_props.2.1, hx2_props.2.2.2.2.1, hx2_props.2.2.2.2.2.2]
  have hx2_norm_pos : 0 < ‖x 2‖ := by rw [hx2]; exact hx2_props.2.2.2.2.2.1
  have hx2_ne1 : x 2 ≠ x 1 := fun h ↦ by
    have := congrArg norm h
    linarith only [this, hx1_lo, hx2_norm_hi]
  have hdec1 : witnessObj (x 2) < witnessObj (x 1) := by
    rw [witnessObj_apply, witnessObj_apply]
    have hsq_lt : ‖x 2‖ ^ 2 < ‖x 1‖ ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (by linarith only [hx1_lo, hx2_norm_hi])
    linarith only [hsq_lt]
  have hg2_ne0 : gradient witnessObj (x 2) ≠ 0 := by
    rw [gradient_witnessObj]; exact norm_ne_zero_iff.mp hx2_norm_pos.ne'
  exact ⟨hx2_ne1, hdec1, hg2_ne0, hlam2_2_pos⟩

/-- Joint non-vacuity witness for the adaptive accelerated framework on `EuclideanSpace ℝ (Fin 2)`
(`witnessObj`, `x₀ = 100 • ![1, 0]`, `xStar = 0`, `R = 100`, `L = 0`, `M₀ = 1`, `δ = 1/2`, `κ = 1`):
constructs a genuine `IsAccelTrajectory` up to `T = 2` where every assumption holds jointly,
`x 1 ≠ x 0`, `x 2 ≠ x 1`, `f (x 2) < f (x 1) < f (x 0)`, `∇f (x 2) ≠ 0`, `0 < lam₂ 2`, and
the repaired `rate_acc_sketch` bound holds. -/
theorem accel_nonvacuity_witness :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2))
      (y₀ z₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (α₀ : EuclideanSpace ℝ (Fin 2)) (k₀ : ℕ)
      (m : ℕ → ℕ) (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin 2))
      (Y_tr Z_tr : ℕ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (M lam₁ lam₂ : ℕ → ℝ),
      TauCeti.HasLipschitzHessian 0 witnessObj ∧
      ConvexOn ℝ Set.univ witnessObj ∧
      HasBoundedSublevel witnessObj accelWitnessX₀ 0 100 ∧
      x 0 = accelWitnessX₀ ∧ M 0 = 1 ∧
      ReqProjectorGrad witnessObj (dirMatrix y₀ z₀) (x 0) ∧
      ReqBoundedEpsilon (dirMatrix y₀ z₀) (errorVector y₀ z₀ (x 0)) (1 / 2) ∧
      ReqBoundedCond (dirMatrix y₀ z₀) 1 ∧
      (∀ i, 1 ≤ i → i < 2 → ∀ r ≤ m i,
        ReqProjectorGrad witnessObj (dirMatrix (Y_tr i r) (Z_tr i r)) (y_tr i r) ∧
        ReqBoundedEpsilon (dirMatrix (Y_tr i r) (Z_tr i r))
          (errorVector (Y_tr i r) (Z_tr i r) (y_tr i r)) (1 / 2) ∧
        ReqBoundedCond (dirMatrix (Y_tr i r) (Z_tr i r)) 1) ∧
      IsAccelTrajectory witnessObj x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ 2 ∧
      x 1 ≠ x 0 ∧ x 2 ≠ x 1 ∧
      witnessObj (x 2) < witnessObj (x 1) ∧ witnessObj (x 1) < witnessObj (x 0) ∧
      gradient witnessObj (x 2) ≠ 0 ∧
      0 < lam₂ 2 ∧
      witnessObj (x 2) - witnessObj 0 ≤
        accelRateConst witnessObj Y_tr Z_tr y_tr m (M 0) 0 (1 / 2) 1 2 *
          ((3 * (100 : ℝ)) / ((2 : ℝ) + 3)) ^ 2 +
        9 * max (M 0) (2 * 0) * ((3 * (100 : ℝ)) / ((2 : ℝ) + 3)) ^ 3 +
        (accelTilLam1 witnessObj (dirMatrix y₀ z₀) (x 0) 0 (1 / 2) 1 (M 1) * (100 : ℝ) ^ 2 / 2 +
          accelTilLam2 0 (M 1) * (100 : ℝ) ^ 3 / 6) / accelCumWeight 2 := by
  obtain ⟨x, α₀, k₀, m, y_tr, Y_tr, Z_tr, M, lam₁, lam₂, hx0, hM0, hdir, htraj_all⟩ :=
    exists_isAccelTrajectory accelWitness_hf accelWitness_hconv (by norm_num : 0 < 2)
      accelWitnessDirPair accelWitness_hP accelWitness_hε accelWitness_hκ accelWitnessX₀
      (by norm_num : (0 : ℝ) < 1)
  have htraj := htraj_all 2
  have hP₀ : ReqProjectorGrad witnessObj
      (dirMatrix (accelWitnessDirPair accelWitnessX₀).1 (accelWitnessDirPair accelWitnessX₀).2)
      (x 0) := hx0 ▸ accelWitness_hP accelWitnessX₀
  have hε₀ : ReqBoundedEpsilon
      (dirMatrix (accelWitnessDirPair accelWitnessX₀).1 (accelWitnessDirPair accelWitnessX₀).2)
      (errorVector (accelWitnessDirPair accelWitnessX₀).1 (accelWitnessDirPair accelWitnessX₀).2
        (x 0)) (1 / 2) := hx0 ▸ accelWitness_hε accelWitnessX₀
  have hκ₀ : ReqBoundedCond
      (dirMatrix (accelWitnessDirPair accelWitnessX₀).1 (accelWitnessDirPair accelWitnessX₀).2)
      1 := accelWitness_hκ accelWitnessX₀
  have hreq_step : ∀ i, 1 ≤ i → i < 2 → ∀ r ≤ m i,
      ReqProjectorGrad witnessObj (dirMatrix (Y_tr i r) (Z_tr i r)) (y_tr i r) ∧
      ReqBoundedEpsilon (dirMatrix (Y_tr i r) (Z_tr i r))
        (errorVector (Y_tr i r) (Z_tr i r) (y_tr i r)) (1 / 2) ∧
      ReqBoundedCond (dirMatrix (Y_tr i r) (Z_tr i r)) 1 := fun i hi _ r hr ↦ by
    obtain ⟨hY, hZ⟩ := hdir i hi r hr
    rw [hY, hZ]
    exact ⟨accelWitness_hP (y_tr i r), accelWitness_hε (y_tr i r), accelWitness_hκ (y_tr i r)⟩
  obtain ⟨hM1_eq, hx1_lo, hx1_hi, hx1_ne, hdec0, s₁, hs1_pos, _, hx1_smul⟩ :=
    accelWitness_step0_props hx0 hM0 htraj
  obtain ⟨hx2_ne1, hdec1, hg2_ne0, hlam2_2_pos⟩ :=
    accelWitness_outer1_props hx0 hM1_eq hx1_lo hx1_hi hs1_pos hx1_smul hdir htraj
  have hM0_pos : 0 < M 0 := by rw [hM0]; positivity
  have hrate := rate_acc_sketch accelWitness_hf accelWitness_hconv (by norm_num : 0 < 2)
    (by norm_num : 1 ≤ 2) le_rfl hM0_pos (hx0 ▸ accelWitness_hsub) hP₀ hε₀ hκ₀
    (fun i hi hit r hr ↦ (hreq_step i hi hit r hr).2.2.1)
    (fun i hi hit r hr ↦ (hreq_step i hi hit r hr).1)
    (fun i hi hit r hr ↦ (hreq_step i hi hit r hr).2.1)
    (fun i hi hit r hr ↦ (hreq_step i hi hit r hr).2.2) htraj
  dsimp only at hrate
  rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] at hrate
  exact ⟨x, (accelWitnessDirPair accelWitnessX₀).1, (accelWitnessDirPair accelWitnessX₀).2,
    α₀, k₀, m, y_tr, Y_tr, Z_tr, M, lam₁, lam₂, accelWitness_hf, accelWitness_hconv,
    accelWitness_hsub, hx0, hM0, hP₀, hε₀, hκ₀, hreq_step, htraj, hx1_ne, hx2_ne1, hdec1,
    hdec0, hg2_ne0, hlam2_2_pos, hrate⟩

end AccelNonVacuityWitness

end Papers.arxiv_2305_19179
