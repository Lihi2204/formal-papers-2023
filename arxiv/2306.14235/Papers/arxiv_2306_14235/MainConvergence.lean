module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshit Goyal, Andrew Lamperski, "An
   algorithm for bilevel optimization with traffic equilibrium constraints: convergence rate
   analysis", arXiv:2306.14235v1, https://arxiv.org/abs/2306.14235v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14235.GradientErrorBounds

/-!
# Main Convergence Theorems for `arXiv:2306.14235`

Formalizes Section 5.4 (`lemma:Pre_ConvgRate`) and the main Section 3.1 convergence rate
theorems (`theorem:Unconstrained` and `theorem:Constrained`) under standard Lean axioms:

- Step-size bounds and uniform interval parameters `overlineBeta`, `overlineBetaUnif`,
  `bParamUnif`, `underlineBetaUnif`, and `tildeBParam`.
- **Lemma 11 (`lemma:Pre_ConvgRate`)** and **Remark 3**: `pre_convgRate` and
  `pre_convgRate_unconstrained`.
- **Theorem 1 (`theorem:Unconstrained`)**: `unconstrained_convergence_explicit` and
  `unconstrained_convergence`.
- **Theorem 2 (`theorem:Constrained`)**: `sum_Icc_one_infDist_normalCone_sq_le`,
  `constrained_convergence_explicit`, and `constrained_convergence`.
-/

public section

namespace Papers.arxiv_2306_14235

open Filter Set Topology
open scoped InnerProductSpace Matrix

section StepSizeConstants

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Horizon-dependent upper-level step-size bound `β̄(α_k, D)` from Lemma 11. -/
noncomputable def overlineBeta (P : ProblemData ι β α) (αk : ℝ) (D : ℕ) : ℝ :=
  min (nuMin ι β P.Ωg P.η * gammaConst P αk D / (3 * Real.sqrt 2 * P.C0Const))
    (7 / (48 * P.LFObjConst))

/-- Definitional unfolding of `overlineBeta`. -/
theorem overlineBeta_def (P : ProblemData ι β α) (αk : ℝ) (D : ℕ) :
    overlineBeta P αk D = min (nuMin ι β P.Ωg P.η * gammaConst P αk D /
      (3 * Real.sqrt 2 * P.C0Const)) (7 / (48 * P.LFObjConst)) := (rfl)

/-- Strict positivity of `overlineBeta P αk D` for `0 < α_k ≤ ᾱ` and `D^0 ≤ D`. -/
theorem overlineBeta_pos (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {D : ℕ} (hD : D0Nat P αk ≤ D) :
    0 < overlineBeta P αk D := by
  have hν : 0 < nuMin ι β P.Ωg P.η := nuMin_pos ι β
  have hγ := gammaConst_pos P hα_pos hα_le hD; have hC0 := P.C0Const_pos
  have hLF := P.LFObjConst_pos; rw [overlineBeta_def]
  exact lt_min (by positivity) (by positivity)

/-- Uniform upper-level step-size upper bound `β̄_unif` independent of `α_k` and `D`. -/
noncomputable def overlineBetaUnif (P : ProblemData ι β α) : ℝ :=
  min (nuMin ι β P.Ωg P.η * (4 / 9) / (3 * Real.sqrt 2 * P.C0Const))
    (7 / (48 * P.LFObjConst))

/-- Definitional unfolding of `overlineBetaUnif`. -/
theorem overlineBetaUnif_def (P : ProblemData ι β α) :
    overlineBetaUnif P = min (nuMin ι β P.Ωg P.η * (4 / 9) /
      (3 * Real.sqrt 2 * P.C0Const)) (7 / (48 * P.LFObjConst)) := (rfl)

/-- Strict positivity of `overlineBetaUnif`. -/
theorem overlineBetaUnif_pos (P : ProblemData ι β α) : 0 < overlineBetaUnif P := by
  have hν : 0 < nuMin ι β P.Ωg P.η := nuMin_pos ι β
  have hC0 := P.C0Const_pos; have hLF := P.LFObjConst_pos
  rw [overlineBetaUnif_def]; exact lt_min (by positivity) (by positivity)

/-- Comparison `overlineBetaUnif P ≤ overlineBeta P αk D` for `0 < α_k ≤ ᾱ` and `D^0 ≤ D`. -/
theorem overlineBetaUnif_le_overlineBeta (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ P.barAlpha) {D : ℕ} (hD : D0Nat P αk ≤ D) :
    overlineBetaUnif P ≤ overlineBeta P αk D := by
  have hγ := four_ninths_le_gammaConst P hα_pos hα_le hD
  have hν : 0 < nuMin ι β P.Ωg P.η := nuMin_pos ι β; have hC0 := P.C0Const_pos
  rw [overlineBetaUnif_def, overlineBeta_def]
  exact min_le_min
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hγ hν.le) (by positivity)) le_rfl

/-- Upper bound `overlineBetaUnif P ≤ 7 / (48 * P.LFObjConst)`. -/
theorem overlineBetaUnif_le_seven_div (P : ProblemData ι β α) :
    overlineBetaUnif P ≤ 7 / (48 * P.LFObjConst) :=
  overlineBetaUnif_def P ▸ min_le_right _ _

/-- Uniform interval parameter `b = max 3 (4 - 24 L_F β̄_unif) ∈ [3, 4)`. -/
noncomputable def bParamUnif (P : ProblemData ι β α) : ℝ :=
  max 3 (4 - 24 * P.LFObjConst * overlineBetaUnif P)

/-- Definitional unfolding of `bParamUnif`. -/
theorem bParamUnif_def (P : ProblemData ι β α) :
    bParamUnif P = max 3 (4 - 24 * P.LFObjConst * overlineBetaUnif P) := (rfl)

/-- Lower bound `3 ≤ bParamUnif P`. -/
theorem three_le_bParamUnif (P : ProblemData ι β α) : 3 ≤ bParamUnif P :=
  bParamUnif_def P ▸ le_max_left _ _

/-- Strict upper bound `bParamUnif P < 4`. -/
theorem bParamUnif_lt_four (P : ProblemData ι β α) : bParamUnif P < 4 := by
  have hmul : 0 < 24 * P.LFObjConst * overlineBetaUnif P :=
    mul_pos (mul_pos (by norm_num) P.LFObjConst_pos) (overlineBetaUnif_pos P)
  rw [bParamUnif_def]; exact max_lt (by norm_num) (by linarith)

/-- Uniform upper-level step-size lower bound `underlineβ = (4 - b) / (48 L_F)`. -/
noncomputable def underlineBetaUnif (P : ProblemData ι β α) : ℝ :=
  (4 - bParamUnif P) / (48 * P.LFObjConst)

/-- Definitional unfolding of `underlineBetaUnif`. -/
theorem underlineBetaUnif_def (P : ProblemData ι β α) :
    underlineBetaUnif P = (4 - bParamUnif P) / (48 * P.LFObjConst) := (rfl)

/-- Strict positivity of `underlineBetaUnif`. -/
theorem underlineBetaUnif_pos (P : ProblemData ι β α) : 0 < underlineBetaUnif P := by
  have hLF := P.LFObjConst_pos; rw [underlineBetaUnif_def]
  exact div_pos (sub_pos.mpr (bParamUnif_lt_four P)) (by positivity)

/-- Strict separation `underlineBetaUnif P < overlineBetaUnif P`. -/
theorem underlineBetaUnif_lt_overlineBetaUnif (P : ProblemData ι β α) :
    underlineBetaUnif P < overlineBetaUnif P := by
  have hpos := overlineBetaUnif_pos P; have hLF := P.LFObjConst_pos
  have hb_ge : 4 - 24 * P.LFObjConst * overlineBetaUnif P ≤ bParamUnif P :=
    bParamUnif_def P ▸ le_max_right _ _
  have hle : underlineBetaUnif P ≤ overlineBetaUnif P / 2 := by
    rw [underlineBetaUnif_def, div_le_iff₀ (by positivity : (0 : ℝ) < 48 * P.LFObjConst)]
    linarith [show (overlineBetaUnif P / 2) * (48 * P.LFObjConst) =
      24 * P.LFObjConst * overlineBetaUnif P by ring]
  linarith

/-- Symmetric upper bound `overlineBetaUnif P ≤ (4 + bParamUnif P) / (48 * P.LFObjConst)`. -/
theorem overlineBetaUnif_le_upper_bParam (P : ProblemData ι β α) :
    overlineBetaUnif P ≤ (4 + bParamUnif P) / (48 * P.LFObjConst) :=
  (overlineBetaUnif_le_seven_div P).trans (div_le_div_of_nonneg_right
    (by linarith [three_le_bParamUnif P]) (mul_pos (by norm_num) P.LFObjConst_pos).le)

/-- Constrained-convergence multiplier `b̃ = ((4 + b)^2 + 768) / (16 - b^2)`. -/
noncomputable def tildeBParam (P : ProblemData ι β α) : ℝ :=
  ((4 + bParamUnif P) ^ 2 + 768) / (16 - bParamUnif P ^ 2)

/-- Definitional unfolding of `tildeBParam`. -/
theorem tildeBParam_def (P : ProblemData ι β α) :
    tildeBParam P = ((4 + bParamUnif P) ^ 2 + 768) / (16 - bParamUnif P ^ 2) := (rfl)

/-- Strict positivity of `tildeBParam`. -/
theorem tildeBParam_pos (P : ProblemData ι β α) : 0 < tildeBParam P := by
  have hden : 0 < 16 - bParamUnif P ^ 2 := by
    nlinarith [three_le_bParamUnif P, bParamUnif_lt_four P]
  rw [tildeBParam_def]; exact div_pos (by positivity) hden

end StepSizeConstants

section AlgebraicHelpers

private lemma neg_inner_le_half_sum_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) : -⟪u, v⟫_ℝ ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  linarith [norm_add_sq_real u v, sq_nonneg ‖u + v‖]

private lemma norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h2 := pow_le_pow_left₀ (norm_nonneg (u + v)) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private lemma sum_range_sum_range_geom_eq (r : ℝ) (a : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∑ ℓ ∈ Finset.range k, r ^ (k - 1 - ℓ) * a ℓ =
      ∑ ℓ ∈ Finset.range K, (∑ m ∈ Finset.range (K - 1 - ℓ), r ^ m) * a ℓ := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      cases K with
      | zero => simp
      | succ K' =>
          rw [Finset.sum_range_succ (n := K' + 1)
            (fun ℓ ↦ (∑ m ∈ Finset.range (K' + 1 + 1 - 1 - ℓ), r ^ m) * a ℓ),
            show K' + 1 + 1 - 1 - (K' + 1) = 0 by omega, Finset.range_zero, Finset.sum_empty,
            zero_mul, add_zero, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
          have hℓ_le : ℓ ≤ K' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
          rw [show K' + 1 - 1 - ℓ = K' - ℓ by omega,
            show K' + 1 + 1 - 1 - ℓ = K' - ℓ + 1 by omega, Finset.sum_range_succ, add_mul]

private lemma sum_range_sum_range_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {a : ℕ → ℝ} (ha : ∀ ℓ, 0 ≤ a ℓ) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∑ ℓ ∈ Finset.range k, r ^ (k - 1 - ℓ) * a ℓ ≤
      (1 / (1 - r)) * ∑ ℓ ∈ Finset.range K, a ℓ := by
  rw [sum_range_sum_range_geom_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right ?_ (ha ℓ)
  rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 _)) (sub_pos.mpr hr1).le

private lemma quad_lower_bound_beta {L b β : ℝ} (hL : 0 < L)
    (hlo : (4 - b) / (48 * L) ≤ β) (hhi : β ≤ (4 + b) / (48 * L)) :
    (16 - b ^ 2) / (384 * L) ≤ β - 6 * L * β ^ 2 := by
  have hlo' : 4 - b ≤ β * (48 * L) := (div_le_iff₀ (by positivity : (0 : ℝ) < 48 * L)).mp hlo
  have hhi' : β * (48 * L) ≤ 4 + b := (le_div_iff₀ (by positivity : (0 : ℝ) < 48 * L)).mp hhi
  have hprod : 0 ≤ (b - (48 * L * β - 4)) * (b + (48 * L * β - 4)) / (384 * L) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith [hprod, show β - 6 * L * β ^ 2 - (16 - b ^ 2) / (384 * L) =
    (b - (48 * L * β - 4)) * (b + (48 * L * β - 4)) / (384 * L) by field_simp [hL.ne']; ring]

private lemma quad_upper_bound_beta {L b β : ℝ} (hL : 0 < L) (hb3 : 3 ≤ b) (hb4 : b < 4)
    (hlo : (4 - b) / (48 * L) ≤ β) (hhi : β ≤ (4 + b) / (48 * L)) :
    β + 2 * L * β ^ 2 ≤ (4 + b) * (28 + b) / (1152 * L) := by
  have hβ_nn : 0 ≤ β := le_trans (div_nonneg (by linarith) (by positivity)) hlo
  refine (add_le_add hhi (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hβ_nn hhi 2) (by positivity))).trans_eq ?_
  field_simp [hL.ne']; ring

private lemma six_sq_mul_sq_add_two_le {L b β : ℝ} (hL : 0 < L) (hb4 : b < 4)
    (hlo : (4 - b) / (48 * L) ≤ β) (hhi : β ≤ (4 + b) / (48 * L)) :
    6 * β ^ 2 * L ^ 2 + 2 ≤ (4 + b) ^ 2 / 384 + 2 := by
  have hβ_nn : 0 ≤ β := le_trans (div_nonneg (by linarith) (by positivity)) hlo
  refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hβ_nn hhi 2) (by norm_num)) (sq_nonneg _)) le_rfl).trans_eq ?_
  field_simp [hL.ne']; ring

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

private lemma errH_zero_nonneg (P : ProblemData ι β α) (D : ℕ) (aStep bStep : ℝ)
    (h0 : LowerSpace ι β) (hh0 : h0 ∈ interiorSimplexProd ι β P.Ωg P.η) (y0 : UpperSpace α) :
    0 ≤ errH P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 0 0 := by
  rw [errH_def, algoH_zero, algoH0_zero]
  exact klDivProd_nonneg (hStar_mem_simplexProd P _)
    (nuMinSimplexProd_subset_posSimplexProd (nuMin_pos ι β)
      (interiorSimplexProd_def ι β P.Ωg P.η ▸ hh0))

private lemma double_sum_gamma_tail_le (C1D e0 : ℝ) {γ C2D : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1) (hC2_nn : 0 ≤ C2D) (res : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (C1D * (1 + C2D) + C2D * (1 - γ / 4) ^ k * e0 +
        C2D * (γ / 4) * ∑ ℓ ∈ Finset.range k, (1 - γ / 4) ^ (k - 1 - ℓ) * (res ℓ) ^ 2) ≤
      (∑ k ∈ Finset.range K, (C1D * (1 + C2D) + C2D * (1 - γ / 4) ^ k * e0)) +
        C2D * ∑ k ∈ Finset.range K, (res k) ^ 2 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add le_rfl ?_
  have hgeom := sum_range_sum_range_geom_le (by linarith only [hγ_lt1] : 0 ≤ 1 - γ / 4)
    (by linarith only [hγ_pos] : 1 - γ / 4 < 1) (fun ℓ ↦ sq_nonneg (res ℓ)) K
  refine (mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ C2D * (γ / 4))).trans_eq ?_
  rw [show 1 - (1 - γ / 4) = γ / 4 by ring]; field_simp [hγ_pos.ne']

private lemma sum_tail_c2_half_le {γ C1D C2D e0 : ℝ} (hγ_lt1 : γ < 1) (hC1_nn : 0 ≤ C1D)
    (hC2_half : C2D ≤ 1 / 2) (he0_nn : 0 ≤ e0) (K : ℕ) :
    ∑ k ∈ Finset.range K, (C1D * (1 + C2D) + C2D * (1 - γ / 4) ^ k * e0) ≤
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range K, (3 * C1D + (1 - γ / 4) ^ k * e0) := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
  have hpow : 0 ≤ (1 - γ / 4) ^ k * e0 :=
    mul_nonneg (pow_nonneg (by linarith only [hγ_lt1]) k) he0_nn
  nlinarith [mul_le_mul_of_nonneg_left (show 1 + C2D ≤ 3 / 2 by linarith) hC1_nn,
    mul_le_mul_of_nonneg_right hC2_half hpow]

private lemma sum_errH_geom_le (P : ProblemData ι β α) {aStep bStep : ℝ}
    (ha_pos : 0 < aStep) (ha_le : aStep ≤ P.barAlpha) {D : ℕ} (hD : D0Nat P aStep ≤ D)
    {y0 : UpperSpace α} (hy0 : y0 ∈ P.C)
    {h0 : LowerSpace ι β} (hh0 : h0 ∈ interiorSimplexProd ι β P.Ωg P.η) (K : ℕ) :
    ∑ k ∈ Finset.range K, (3 * C1DConst P D aStep + (1 - gammaConst P aStep D / 4) ^ k *
        errH P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 0 0) ≤
      3 * (K : ℝ) * C1DConst P D aStep + klMaxBound ι β P.Ωg P.η *
        ((1 - (1 - gammaConst P aStep D / 4) ^ K) / (gammaConst P aStep D / 4)) := by
  have hγ_pos := gammaConst_pos P ha_pos ha_le hD; have hγ_lt1 := gammaConst_lt_one P ha_le D
  have hα1 : P.η * aStep ≤ 1 :=
    (eta_mul_le_half P (ha_le.trans P.barAlpha_le_lmi_bound)).trans (by norm_num)
  have he0_le := errH_zero_le_klMaxBound P D (fun _ ↦ aStep) (fun _ ↦ bStep) hy0 hh0
    (fun _ ↦ ha_pos.le) (fun _ ↦ hα1) 0
  have hgeom : ∑ k ∈ Finset.range K, (1 - gammaConst P aStep D / 4) ^ k =
      (1 - (1 - gammaConst P aStep D / 4) ^ K) / (gammaConst P aStep D / 4) := by
    rw [geom_sum_eq (by linarith only [hγ_pos]), ← neg_div_neg_eq, neg_sub, neg_sub]
    congr 1; ring
  refine (Finset.sum_le_sum fun k _ ↦ add_le_add le_rfl (mul_le_mul_of_nonneg_left he0_le
    (pow_nonneg (by linarith only [hγ_lt1]) k))).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_mul, hgeom]; ring

end AlgebraicHelpers

section Lemma11AndTheorems

variable {ι : Type*} {β : ι → Type*} {α : Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- **Lemma 11 (`lemma:Pre_ConvgRate`)**: pre-asymptotic average squared stationarity residual
bound for constant inner step size `0 < aStep ≤ ᾱ`, `D ≥ D^0`, and `0 < bStep ≤ β̄(aStep, D)`. -/
theorem pre_convgRate (P : ProblemData ι β α) {aStep bStep : ℝ} (ha_pos : 0 < aStep)
    (ha_le : aStep ≤ P.barAlpha) {D : ℕ} (hD : D0Nat P aStep ≤ D)
    (hb_pos : 0 < bStep) (hb_le : bStep ≤ overlineBeta P aStep D)
    {FInf : ℝ} (hFInf : ∀ y ∈ P.C, FInf ≤ FObj P y)
    {y0 : UpperSpace α} (hy0 : y0 ∈ P.C)
    {h0 : LowerSpace ι β} (hh0 : h0 ∈ interiorSimplexProd ι β P.Ωg P.η)
    {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ‖gradient (FObj P) (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k) +
          zNormal P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k‖ ^ 2 ≤
      (4 * (FObj P y0 - FInf) + (bStep + 2 * P.LFObjConst * bStep ^ 2) *
        ∑ k ∈ Finset.range K, (3 * C1DConst P D aStep +
          (1 - gammaConst P aStep D / 4) ^ k *
            errH P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 0 0)) /
        ((bStep - 6 * P.LFObjConst * bStep ^ 2) * (K : ℝ)) := by
  let αstep : ℕ → ℝ := fun _ ↦ aStep; let βstep : ℕ → ℝ := fun _ ↦ bStep
  let y : ℕ → UpperSpace α := fun k ↦ algoY P D αstep βstep h0 y0 k
  let z : ℕ → UpperSpace α := fun k ↦ zNormal P D αstep βstep h0 y0 k
  let ghat : ℕ → UpperSpace α := fun k ↦ algoGradHat P D αstep βstep h0 y0 k
  let g : ℕ → UpperSpace α := fun k ↦ gradient (FObj P) (y k)
  let LF : ℝ := P.LFObjConst; let γ : ℝ := gammaConst P aStep D
  let C1D : ℝ := C1DConst P D aStep; let C2D : ℝ := C2DConst P D aStep
  let e0 : ℝ := errH P D αstep βstep h0 y0 0 0
  have hLF_pos : 0 < LF := P.LFObjConst_pos
  have hγ_pos : 0 < γ := gammaConst_pos P ha_pos ha_le hD
  have hγ_lt1 : γ < 1 := gammaConst_lt_one P ha_le D
  have hC1_nn := C1DConst_nonneg P D ha_pos ha_le
  have hC2_pos := C2DConst_pos P D ha_pos ha_le
  have hC2_half := C2DConst_le_half P ha_pos ha_le hD
  have hb_gamma : bStep ≤ nuMin ι β P.Ωg P.η * γ / (3 * Real.sqrt 2 * P.C0Const) :=
    hb_le.trans (overlineBeta_def P aStep D ▸ min_le_left _ _)
  have hb_seven : bStep ≤ 7 / (48 * LF) :=
    hb_le.trans (overlineBeta_def P aStep D ▸ min_le_right _ _)
  have hstep_b_coeff : 0 ≤ bStep / 2 + LF * bStep ^ 2 := by positivity
  have hyC : ∀ k, y k ∈ P.C := fun k ↦ algoY_mem_C P D αstep βstep h0 hy0 k
  have hdescent (k : ℕ) : (bStep / 2 - LF * bStep ^ 2) * ‖g k + z k‖ ^ 2 ≤
      (FObj P (y k) - FObj P (y (k + 1))) +
        (bStep / 2 + LF * bStep ^ 2) * ‖ghat k - g k‖ ^ 2 := by
    have hsmooth : FObj P (y (k + 1)) ≤
        FObj P (y k) + ⟪g k, y (k + 1) - y k⟫_ℝ + (LF / 2) * ‖y (k + 1) - y k‖ ^ 2 :=
      FObj_sub_le_inner_add_half_LFObjConst P (hyC (k + 1)) (hyC k)
    have hcone := (Optimization.mem_normalCone_iff.mp
      (zNormal_mem_normalCone P D αstep βstep h0 y0 k hb_pos)).2 (y k) (hyC k)
    have hcone_ge : 0 ≤ ⟪z k, y (k + 1) - y k⟫_ℝ := by
      rw [show y (k + 1) - y k = -(y k - y (k + 1)) by abel, inner_neg_right]; linarith
    have hstep_eq := algoY_succ_sub_algoY P D αstep βstep h0 y0 k hb_pos.ne'
    have hinner_split : ⟪g k + z k, y (k + 1) - y k⟫_ℝ =
        -bStep * ‖g k + z k‖ ^ 2 + bStep * (-⟪g k + z k, ghat k - g k⟫_ℝ) := by
      rw [hstep_eq, real_inner_smul_right,
        show ghat k + z k = (g k + z k) + (ghat k - g k) by abel,
        inner_add_right, real_inner_self_eq_norm_sq]; ring
    have hcross := mul_le_mul_of_nonneg_left
      (neg_inner_le_half_sum_sq (g k + z k) (ghat k - g k)) hb_pos.le
    have hnorm_sq : (LF / 2) * ‖y (k + 1) - y k‖ ^ 2 ≤
        LF * bStep ^ 2 * ‖g k + z k‖ ^ 2 + LF * bStep ^ 2 * ‖ghat k - g k‖ ^ 2 := by
      rw [hstep_eq, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hb_pos.le, mul_pow,
        show ghat k + z k = (g k + z k) + (ghat k - g k) by abel]
      linarith [mul_le_mul_of_nonneg_left (norm_add_sq_le_two (g k + z k) (ghat k - g k))
        (by positivity : 0 ≤ (LF / 2) * bStep ^ 2)]
    rw [inner_add_left] at hinner_split
    linarith [hsmooth, hcone_ge, hinner_split, hcross, hnorm_sq]
  have hstep_l17 (k : ℕ) : (bStep / 2 - LF * bStep ^ 2) * ‖g k + z k‖ ^ 2 ≤
      (FObj P (y k) - FObj P (y (k + 1))) + (bStep / 2 + LF * bStep ^ 2) *
        (C1D * (1 + C2D) + C2D * (1 - γ / 4) ^ k * e0 +
          C2D * (γ / 4) * ∑ ℓ ∈ Finset.range k, (1 - γ / 4) ^ (k - 1 - ℓ) * ‖g ℓ + z ℓ‖ ^ 2) :=
    (hdescent k).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (norm_sq_algoGradHat_sub_gradient_const_le P ha_pos ha_le hD βstep
        (fun _ ↦ hb_pos) (fun _ ↦ hb_gamma) hy0 hh0 k) hstep_b_coeff))
  have hsum_all := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hstep_l17 k
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub' (fun k ↦ FObj P (y k)) K,
    ← Finset.mul_sum] at hsum_all
  have htele : FObj P (y 0) - FObj P (y K) ≤ FObj P y0 - FInf := by
    rw [show y 0 = y0 from algoY_zero _ _ _ _ _ _]; exact sub_le_sub_left (hFInf _ (hyC K)) _
  have hdouble :=
    double_sum_gamma_tail_le C1D e0 hγ_pos hγ_lt1 hC2_pos.le (fun ℓ ↦ ‖g ℓ + z ℓ‖) K
  have hcomb : ((1 - C2D) * (bStep / 2) - (1 + C2D) * LF * bStep ^ 2) *
        ∑ k ∈ Finset.range K, ‖g k + z k‖ ^ 2 ≤
      (FObj P y0 - FInf) + (bStep / 2 + LF * bStep ^ 2) *
        ∑ k ∈ Finset.range K, (C1D * (1 + C2D) + C2D * (1 - γ / 4) ^ k * e0) := by
    linarith [hsum_all.trans (add_le_add htele (mul_le_mul_of_nonneg_left hdouble hstep_b_coeff))]
  have he0_nn := errH_zero_nonneg P D aStep bStep h0 hh0 y0
  have hS_nn : 0 ≤ ∑ k ∈ Finset.range K, ‖g k + z k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlhs_le : (bStep / 4 - 3 / 2 * LF * bStep ^ 2) * ∑ k ∈ Finset.range K, ‖g k + z k‖ ^ 2 ≤
      ((1 - C2D) * (bStep / 2) - (1 + C2D) * LF * bStep ^ 2) *
        ∑ k ∈ Finset.range K, ‖g k + z k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (by nlinarith [hb_pos, hC2_half, mul_nonneg hLF_pos.le (sq_nonneg bStep)]) hS_nn
  have hrhs_le := sum_tail_c2_half_le hγ_lt1 hC1_nn hC2_half he0_nn K
  have h4 : (bStep - 6 * LF * bStep ^ 2) * ∑ k ∈ Finset.range K, ‖g k + z k‖ ^ 2 ≤
      4 * (FObj P y0 - FInf) + (bStep + 2 * LF * bStep ^ 2) *
        ∑ k ∈ Finset.range K, (3 * C1D + (1 - γ / 4) ^ k * e0) := by
    linarith [hlhs_le.trans hcomb, mul_le_mul_of_nonneg_left hrhs_le hstep_b_coeff]
  have hb_den_pos : 0 < bStep - 6 * LF * bStep ^ 2 := by
    have h1 : 6 * LF * bStep ≤ 7 / 8 :=
      (mul_le_mul_of_nonneg_left hb_seven (by positivity : 0 ≤ 6 * LF)).trans_eq
        (by field_simp [hLF_pos.ne']; ring)
    nlinarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hdiv := div_le_div_of_nonneg_right h4 (mul_pos hb_den_pos hK_pos).le
  dsimp only [y, z, g, αstep, βstep, LF, γ, C1D, e0] at hdiv hb_den_pos
  refine le_of_eq_of_le ?_ hdiv
  rw [one_div, inv_mul_eq_div, div_eq_div_iff hK_pos.ne' (mul_ne_zero hb_den_pos.ne' hK_pos.ne')]
  ring

/-- Unconstrained specialization of Lemma 11 when `P.C = Set.univ`, where `z^{k+1} = 0`. -/
theorem pre_convgRate_unconstrained (P : ProblemData ι β α) (hC : P.C = Set.univ)
    {aStep bStep : ℝ} (ha_pos : 0 < aStep) (ha_le : aStep ≤ P.barAlpha)
    {D : ℕ} (hD : D0Nat P aStep ≤ D) (hb_pos : 0 < bStep)
    (hb_le : bStep ≤ overlineBeta P aStep D)
    {FInf : ℝ} (hFInf : ∀ y ∈ P.C, FInf ≤ FObj P y) {y0 : UpperSpace α} (hy0 : y0 ∈ P.C)
    {h0 : LowerSpace ι β} (hh0 : h0 ∈ interiorSimplexProd ι β P.Ωg P.η) {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ‖gradient (FObj P) (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k)‖ ^ 2 ≤
      (4 * (FObj P y0 - FInf) + (bStep + 2 * P.LFObjConst * bStep ^ 2) *
        ∑ k ∈ Finset.range K, (3 * C1DConst P D aStep +
          (1 - gammaConst P aStep D / 4) ^ k *
            errH P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 0 0)) /
        ((bStep - 6 * P.LFObjConst * bStep ^ 2) * (K : ℝ)) := by
  have hsum_eq : ∑ k ∈ Finset.range K, ‖gradient (FObj P)
      (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k) +
      zNormal P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k‖ ^ 2 = ∑ k ∈ Finset.range K,
      ‖gradient (FObj P) (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k)‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [zNormal_eq_zero_of_C_eq_univ P D _ _ h0 y0 k hC hb_pos, add_zero]
  exact hsum_eq ▸ pre_convgRate P ha_pos ha_le hD hb_pos hb_le hFInf hy0 hh0 hK

/-- Explicit finite-horizon rate bound for **Theorem 1 (`theorem:Unconstrained`)**. -/
theorem unconstrained_convergence_explicit (P : ProblemData ι β α) (hC : P.C = Set.univ)
    {aStep bStep : ℝ} (ha_pos : 0 < aStep) (ha_le : aStep ≤ P.barAlpha)
    {D : ℕ} (hD : D0Nat P aStep ≤ D)
    (hb_lo : underlineBetaUnif P ≤ bStep) (hb_hi : bStep ≤ overlineBetaUnif P)
    {FInf : ℝ} (hFInf : ∀ y ∈ P.C, FInf ≤ FObj P y) {y0 : UpperSpace α} (hy0 : y0 ∈ P.C)
    {h0 : LowerSpace ι β} (hh0 : h0 ∈ interiorSimplexProd ι β P.Ωg P.η) {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ‖gradient (FObj P) (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k)‖ ^ 2 ≤
      (1536 * P.LFObjConst * (FObj P y0 - FInf) +
        (4 + bParamUnif P) * (28 + bParamUnif P) * klMaxBound ι β P.Ωg P.η *
          ((1 - (1 - gammaConst P aStep D / 4) ^ K) / (3 * gammaConst P aStep D / 4))) /
          ((16 - bParamUnif P ^ 2) * (K : ℝ)) +
        ((4 + bParamUnif P) * (28 + bParamUnif P) / (16 - bParamUnif P ^ 2)) *
          C1DConst P D aStep := by
  have hb_pos : 0 < bStep := lt_of_lt_of_le (underlineBetaUnif_pos P) hb_lo
  have hb_le := hb_hi.trans (overlineBetaUnif_le_overlineBeta P ha_pos ha_le hD)
  have hpre := pre_convgRate_unconstrained P hC ha_pos ha_le hD hb_pos hb_le hFInf hy0 hh0 hK
  let b := bParamUnif P; let LF := P.LFObjConst; let γ := gammaConst P aStep D
  let Dmax := klMaxBound ι β P.Ωg P.η; let C1D := C1DConst P D aStep
  have hb3 := three_le_bParamUnif P; have hb4 := bParamUnif_lt_four P
  have hLF_pos := P.LFObjConst_pos; have hγ_pos := gammaConst_pos P ha_pos ha_le hD
  have hγ_lt1 := gammaConst_lt_one P ha_le D
  have hDmax_pos := klMaxBound_pos ι β P.hΩg_pos P.hη_pos
  have hC1_nn := C1DConst_nonneg P D ha_pos ha_le
  have hb_lo' : (4 - b) / (48 * LF) ≤ bStep := by rwa [← underlineBetaUnif_def]
  have hb_hi' := hb_hi.trans (overlineBetaUnif_le_upper_bParam P)
  have hq_lo := quad_lower_bound_beta hLF_pos hb_lo' hb_hi'
  have hq_hi := quad_upper_bound_beta hLF_pos hb3 hb4 hb_lo' hb_hi'
  have hsum_le := sum_errH_geom_le P ha_pos ha_le hD hy0 hh0 K (bStep := bStep)
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K, (3 * C1D + (1 - γ / 4) ^ k *
      errH P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 0 0) :=
    Finset.sum_nonneg fun k _ ↦ add_nonneg (by positivity) (mul_nonneg
      (pow_nonneg (by linarith only [hγ_lt1]) k) (errH_zero_nonneg P D aStep bStep h0 hh0 y0))
  have hF_nn : 0 ≤ FObj P y0 - FInf := sub_nonneg.mpr (hFInf y0 hy0)
  have hnum_le : 4 * (FObj P y0 - FInf) + (bStep + 2 * LF * bStep ^ 2) *
        ∑ k ∈ Finset.range K, (3 * C1D + (1 - γ / 4) ^ k *
          errH P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 0 0) ≤
      4 * (FObj P y0 - FInf) + ((4 + b) * (28 + b) / (1152 * LF)) *
        (3 * (K : ℝ) * C1D + Dmax * ((1 - (1 - γ / 4) ^ K) / (γ / 4))) :=
    add_le_add le_rfl (mul_le_mul hq_hi hsum_le hsum_nn (by positivity))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h16b_pos : 0 < 16 - b ^ 2 := by nlinarith
  have hden_lo_pos : 0 < ((16 - b ^ 2) / (384 * LF)) * (K : ℝ) := by positivity
  dsimp only [b, LF, γ, Dmax, C1D] at hnum_le hq_lo hden_lo_pos h16b_pos
  refine hpre.trans ((div_le_div₀
    ((add_nonneg (by positivity) (mul_nonneg (by positivity) hsum_nn)).trans hnum_le)
    hnum_le hden_lo_pos (mul_le_mul_of_nonneg_right hq_lo hK_pos.le)).trans_eq ?_)
  field_simp [hLF_pos.ne', hK_pos.ne', h16b_pos.ne', hγ_pos.ne']; ring

/-- **Theorem 1 (`theorem:Unconstrained`)**: global `O(1/K) + O(λ^D)` convergence rate of
Algorithm 1 in the unconstrained case `P.C = Set.univ`. -/
theorem unconstrained_convergence (P : ProblemData ι β α) (hC : P.C = Set.univ) :
    ∃ barα underlineβ overlineβ : ℝ,
      0 < barα ∧ 0 < underlineβ ∧ underlineβ < overlineβ ∧
      ∀ {aStep bStep : ℝ}, 0 < aStep → aStep ≤ barα →
        underlineβ ≤ bStep → bStep ≤ overlineβ →
        ∃ (D0 : ℕ) (lam : ℝ), 0 < lam ∧ lam < 1 ∧
          ∀ {y0 : UpperSpace α} {h0 : LowerSpace ι β} {FInf : ℝ},
            y0 ∈ P.C → h0 ∈ interiorSimplexProd ι β P.Ωg P.η →
            (∀ y ∈ P.C, FInf ≤ FObj P y) →
            ∃ c1 c2 : ℝ, 0 ≤ c1 ∧ 0 ≤ c2 ∧
              ∀ {D K : ℕ}, D0 ≤ D → 0 < K →
                (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
                  ‖gradient (FObj P)
                    (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k)‖ ^ 2 ≤
                  c1 / (K : ℝ) + c2 * lam ^ D := by
  refine ⟨P.barAlpha, underlineBetaUnif P, overlineBetaUnif P,
    P.barAlpha_pos, underlineBetaUnif_pos P, underlineBetaUnif_lt_overlineBetaUnif P, ?_⟩
  intro aStep bStep ha_pos ha_le hb_lo hb_hi
  refine ⟨D0Nat P aStep, lambdaRate P aStep,
    lambdaRate_pos P (ha_le.trans P.barAlpha_le_lmi_bound), lambdaRate_lt_one P ha_pos, ?_⟩
  intro y0 h0 FInf hy0 hh0 hFInf
  let b := bParamUnif P; let Dmax := klMaxBound ι β P.Ωg P.η
  have hb3 := three_le_bParamUnif P; have hb4 := bParamUnif_lt_four P
  have h16b_pos : 0 < 16 - b ^ 2 := by nlinarith
  have hLF_pos := P.LFObjConst_pos; have hDmax_pos := klMaxBound_pos ι β P.hΩg_pos P.hη_pos
  have hF_nn : 0 ≤ FObj P y0 - FInf := sub_nonneg.mpr (hFInf y0 hy0)
  have hG1_pos := Gamma1Const_pos P ha_pos ha_le; have hΩf_nn := P.hΩf_nonneg
  refine ⟨(1536 * P.LFObjConst * (FObj P y0 - FInf) + 3 * (4 + b) * (28 + b) * Dmax) /
      (16 - b ^ 2), ((4 + b) * (28 + b) / (16 - b ^ 2)) * (3 * P.Ωf ^ 2 * Gamma1Const P aStep),
    by positivity, by positivity, ?_⟩
  intro D K hD hK
  have hexp :=
    unconstrained_convergence_explicit P hC ha_pos ha_le hD hb_lo hb_hi hFInf hy0 hh0 hK
  let γ := gammaConst P aStep D
  have hγ49 := four_ninths_le_gammaConst P ha_pos ha_le hD
  have hγ_lt1 := gammaConst_lt_one P ha_le D
  have hfrac_le : (1 - (1 - γ / 4) ^ K) / (3 * γ / 4) ≤ 3 :=
    (div_le_div₀ zero_le_one
      (by linarith [pow_nonneg (by linarith only [hγ_lt1] : 0 ≤ 1 - γ / 4) K])
      (by norm_num) (by linarith only [hγ49] : (1 / 3 : ℝ) ≤ 3 * γ / 4)).trans_eq
      (by norm_num)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hnum : 1536 * P.LFObjConst * (FObj P y0 - FInf) +
      (4 + b) * (28 + b) * Dmax * ((1 - (1 - γ / 4) ^ K) / (3 * γ / 4)) ≤
      1536 * P.LFObjConst * (FObj P y0 - FInf) + 3 * (4 + b) * (28 + b) * Dmax :=
    add_le_add le_rfl ((mul_le_mul_of_nonneg_left hfrac_le
      (by positivity : 0 ≤ (4 + b) * (28 + b) * Dmax)).trans_eq (by ring))
  have hfirst := (div_le_div_of_nonneg_right hnum (mul_pos h16b_pos hK_pos).le).trans_eq
    (div_div _ _ _).symm
  have hsecond : ((4 + b) * (28 + b) / (16 - b ^ 2)) * C1DConst P D aStep =
      (((4 + b) * (28 + b) / (16 - b ^ 2)) * (3 * P.Ωf ^ 2 * Gamma1Const P aStep)) *
        lambdaRate P aStep ^ D := by rw [C1DConst_def]; ring
  exact hexp.trans (add_le_add hfirst hsecond.le)

/-- Comparison between the squared normal-cone stationarity residual over `k ∈ 1..K` and the
shifted squared residuals `‖∇F(y^{k+1}) + z^{k+1}‖^2` over `k ∈ 0..K-1`. -/
theorem sum_Icc_one_infDist_normalCone_sq_le (P : ProblemData ι β α) (D : ℕ) (aStep : ℝ)
    {bStep : ℝ} (hb_pos : 0 < bStep) (h0 : LowerSpace ι β) (y0 : UpperSpace α) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K,
        Metric.infDist (-gradient (FObj P) (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k))
          (Optimization.normalCone P.C (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k)) ^ 2 ≤
      ∑ k ∈ Finset.range K,
        ‖gradient (FObj P) (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 (k + 1)) +
          zNormal P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k‖ ^ 2 := by
  let f : ℕ → ℝ := fun k ↦ Metric.infDist
    (-gradient (FObj P) (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k))
    (Optimization.normalCone P.C (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k)) ^ 2
  have hshift : ∑ k ∈ Finset.Icc 1 K, f k = ∑ k ∈ Finset.range K, f (k + 1) := by
    change ∑ k ∈ Finset.Ico 1 (K + 1), f k = _
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]
  rw [hshift]
  refine Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ Metric.infDist_nonneg ?_ 2
  refine (Metric.infDist_le_dist_of_mem (x := -gradient (FObj P)
    (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 (k + 1)))
    (zNormal_mem_normalCone P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k hb_pos)).trans_eq ?_
  rw [dist_eq_norm, show -gradient (FObj P) (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0
      (k + 1)) - zNormal P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k =
    -(gradient (FObj P) (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 (k + 1)) +
      zNormal P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k) by abel, norm_neg]

/-- Explicit finite-horizon rate bound for **Theorem 2 (`theorem:Constrained`)**. -/
theorem constrained_convergence_explicit (P : ProblemData ι β α)
    {aStep bStep : ℝ} (ha_pos : 0 < aStep) (ha_le : aStep ≤ P.barAlpha)
    {D : ℕ} (hD : D0Nat P aStep ≤ D)
    (hb_lo : underlineBetaUnif P ≤ bStep) (hb_hi : bStep ≤ overlineBetaUnif P)
    {FInf : ℝ} (hFInf : ∀ y ∈ P.C, FInf ≤ FObj P y) {y0 : UpperSpace α} (hy0 : y0 ∈ P.C)
    {h0 : LowerSpace ι β} (hh0 : h0 ∈ interiorSimplexProd ι β P.Ωg P.η) {K : ℕ} (hK : 0 < K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        Metric.infDist (-gradient (FObj P) (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k))
          (Optimization.normalCone P.C (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k)) ^ 2 ≤
      4 * tildeBParam P * P.LFObjConst * (FObj P y0 - FInf) / (K : ℝ) +
        ((4 + bParamUnif P) * ((4 + bParamUnif P) + tildeBParam P * (28 + bParamUnif P)) /
            1152) *
          (klMaxBound ι β P.Ωg P.η *
              ((1 - (1 - gammaConst P aStep D / 4) ^ K) /
                ((gammaConst P aStep D / 4) * (K : ℝ))) +
            3 * C1DConst P D aStep) := by
  have hb_pos : 0 < bStep := lt_of_lt_of_le (underlineBetaUnif_pos P) hb_lo
  have hb_le := hb_hi.trans (overlineBetaUnif_le_overlineBeta P ha_pos ha_le hD)
  let αstep : ℕ → ℝ := fun _ ↦ aStep; let βstep : ℕ → ℝ := fun _ ↦ bStep
  let y : ℕ → UpperSpace α := fun k ↦ algoY P D αstep βstep h0 y0 k
  let z : ℕ → UpperSpace α := fun k ↦ zNormal P D αstep βstep h0 y0 k
  let ghat : ℕ → UpperSpace α := fun k ↦ algoGradHat P D αstep βstep h0 y0 k
  let g : ℕ → UpperSpace α := fun k ↦ gradient (FObj P) (y k)
  let LF := P.LFObjConst; let γ := gammaConst P aStep D
  let C1D := C1DConst P D aStep; let C2D := C2DConst P D aStep
  let e0 := errH P D αstep βstep h0 y0 0 0; let b := bParamUnif P
  let tb := tildeBParam P; let Dmax := klMaxBound ι β P.Ωg P.η
  have hLF_pos : 0 < LF := P.LFObjConst_pos
  have hγ_pos : 0 < γ := gammaConst_pos P ha_pos ha_le hD
  have hγ_lt1 : γ < 1 := gammaConst_lt_one P ha_le D
  have hC1_nn := C1DConst_nonneg P D ha_pos ha_le
  have hC2_pos := C2DConst_pos P D ha_pos ha_le
  have hC2_half := C2DConst_le_half P ha_pos ha_le hD
  have hb_gamma : bStep ≤ nuMin ι β P.Ωg P.η * γ / (3 * Real.sqrt 2 * P.C0Const) :=
    hb_le.trans (overlineBeta_def P aStep D ▸ min_le_left _ _)
  have hb3 := three_le_bParamUnif P; have hb4 := bParamUnif_lt_four P
  have h16b_pos : 0 < 16 - b ^ 2 := by nlinarith
  have htb_pos := tildeBParam_pos P; have hDmax_pos := klMaxBound_pos ι β P.hΩg_pos P.hη_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hyC : ∀ k, y k ∈ P.C := fun k ↦ algoY_mem_C P D αstep βstep h0 hy0 k
  have hpt (k : ℕ) : ‖g (k + 1) + z k‖ ^ 2 ≤
      (4 * bStep ^ 2 * LF ^ 2 + 2) * ‖g k + z k‖ ^ 2 +
        4 * bStep ^ 2 * LF ^ 2 * ‖ghat k - g k‖ ^ 2 := by
    have hlip : ‖g (k + 1) - g k‖ ^ 2 ≤ LF ^ 2 * ‖y (k + 1) - y k‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _)
        (gradient_FObj_lipschitzOn_C P (hyC (k + 1)) (hyC k)) 2).trans_eq (mul_pow _ _ 2)
    have hstep_sq : ‖y (k + 1) - y k‖ ^ 2 ≤
        2 * bStep ^ 2 * (‖g k + z k‖ ^ 2 + ‖ghat k - g k‖ ^ 2) := by
      rw [algoY_succ_sub_algoY P D αstep βstep h0 y0 k hb_pos.ne', neg_smul, norm_neg, norm_smul,
        Real.norm_of_nonneg hb_pos.le, mul_pow,
        show ghat k + z k = (g k + z k) + (ghat k - g k) by abel]
      nlinarith [norm_add_sq_le_two (g k + z k) (ghat k - g k), sq_nonneg bStep]
    rw [show g (k + 1) + z k = (g (k + 1) - g k) + (g k + z k) by abel]
    nlinarith [norm_add_sq_le_two (g (k + 1) - g k) (g k + z k), sq_nonneg LF]
  have hpt_l17 (k : ℕ) : ‖g (k + 1) + z k‖ ^ 2 ≤
      (4 * bStep ^ 2 * LF ^ 2 + 2) * ‖g k + z k‖ ^ 2 + 4 * bStep ^ 2 * LF ^ 2 *
        (C1D * (1 + C2D) + C2D * (1 - γ / 4) ^ k * e0 +
          C2D * (γ / 4) * ∑ ℓ ∈ Finset.range k, (1 - γ / 4) ^ (k - 1 - ℓ) * ‖g ℓ + z ℓ‖ ^ 2) :=
    (hpt k).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (norm_sq_algoGradHat_sub_gradient_const_le P ha_pos ha_le hD βstep
        (fun _ ↦ hb_pos) (fun _ ↦ hb_gamma) hy0 hh0 k) (by positivity)))
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hpt_l17 k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hdouble :=
    double_sum_gamma_tail_le C1D e0 hγ_pos hγ_lt1 hC2_pos.le (fun ℓ ↦ ‖g ℓ + z ℓ‖) K
  have he0_nn := errH_zero_nonneg P D aStep bStep h0 hh0 y0
  have hS_nn : 0 ≤ ∑ k ∈ Finset.range K, ‖g k + z k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_c2 : ∑ k ∈ Finset.range K, ‖g (k + 1) + z k‖ ^ 2 ≤
      (6 * bStep ^ 2 * LF ^ 2 + 2) * ∑ k ∈ Finset.range K, ‖g k + z k‖ ^ 2 +
        (2 * bStep ^ 2 * LF ^ 2) * ∑ k ∈ Finset.range K, (3 * C1D + (1 - γ / 4) ^ k * e0) := by
    have hc_le : (4 * bStep ^ 2 * LF ^ 2 * (1 + C2D) + 2) *
          ∑ k ∈ Finset.range K, ‖g k + z k‖ ^ 2 ≤
        (6 * bStep ^ 2 * LF ^ 2 + 2) * ∑ k ∈ Finset.range K, ‖g k + z k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (bStep * LF)]) hS_nn
    linarith [hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdouble
      (by positivity : 0 ≤ 4 * bStep ^ 2 * LF ^ 2))), hc_le, mul_le_mul_of_nonneg_left
      (sum_tail_c2_half_le hγ_lt1 hC1_nn hC2_half he0_nn K)
      (by positivity : 0 ≤ 4 * bStep ^ 2 * LF ^ 2)]
  let T : ℝ := (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, (3 * C1D + (1 - γ / 4) ^ k * e0)
  have havg_c2 : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖g (k + 1) + z k‖ ^ 2 ≤
      (6 * bStep ^ 2 * LF ^ 2 + 2) * ((1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖g k + z k‖ ^ 2) +
        (2 * bStep ^ 2 * LF ^ 2) * T := by
    refine (mul_le_mul_of_nonneg_left hsum_c2 (one_div_nonneg.mpr hK_pos.le)).trans_eq ?_
    dsimp only [T]; ring
  have hb_lo' : (4 - b) / (48 * LF) ≤ bStep := by rwa [← underlineBetaUnif_def]
  have hb_hi' := hb_hi.trans (overlineBetaUnif_le_upper_bParam P)
  have hq_lo := quad_lower_bound_beta hLF_pos hb_lo' hb_hi'
  have hq_hi := quad_upper_bound_beta hLF_pos hb3 hb4 hb_lo' hb_hi'
  have hq_2 := six_sq_mul_sq_add_two_le hLF_pos hb4 hb_lo' hb_hi'
  have hq_b2 : bStep ^ 2 * LF ^ 2 ≤ (4 + b) ^ 2 / 2304 := by
    have hhi : bStep ≤ (4 + b) / (48 * LF) := hb_hi'
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb_pos.le hhi 2)
      (sq_nonneg LF)).trans_eq ?_
    field_simp [hLF_pos.ne']; ring
  have hT_nn : 0 ≤ T := mul_nonneg (one_div_nonneg.mpr hK_pos.le) (Finset.sum_nonneg fun k _ ↦
    add_nonneg (by positivity) (mul_nonneg (pow_nonneg (by linarith only [hγ_lt1]) k) he0_nn))
  have hF_nn : 0 ≤ FObj P y0 - FInf := sub_nonneg.mpr (hFInf y0 hy0)
  have hpre_rw : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖g k + z k‖ ^ 2 ≤
      (4 * (FObj P y0 - FInf) / (K : ℝ) + (bStep + 2 * LF * bStep ^ 2) * T) /
        (bStep - 6 * LF * bStep ^ 2) := by
    refine (pre_convgRate P ha_pos ha_le hD hb_pos hb_le hFInf hy0 hh0 hK).trans_eq ?_
    dsimp only [T, αstep, βstep, y, z, g, LF, γ, C1D, e0]
    generalize ∑ k ∈ Finset.range K, (3 * C1DConst P D aStep +
      (1 - gammaConst P aStep D / 4) ^ k *
        errH P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 0 0) = S
    field_simp [hK_pos.ne']
  have hpre_unif : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖g k + z k‖ ^ 2 ≤
      (4 * (FObj P y0 - FInf) / (K : ℝ) + ((4 + b) * (28 + b) / (1152 * LF)) * T) /
        ((16 - b ^ 2) / (384 * LF)) :=
    hpre_rw.trans (div_le_div₀ (add_nonneg (by positivity) (mul_nonneg (by positivity) hT_nn))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hq_hi hT_nn)) (by positivity) hq_lo)
  have hS_mul_le := mul_le_mul hq_2 hpre_unif
    (mul_nonneg (one_div_nonneg.mpr hK_pos.le) hS_nn) (by positivity)
  have hcoeff_tb : ((4 + b) ^ 2 / 384 + 2) / ((16 - b ^ 2) / (384 * LF)) = tb * LF := by
    rw [show tb = ((4 + b) ^ 2 + 768) / (16 - b ^ 2) from tildeBParam_def P]
    field_simp [h16b_pos.ne', hLF_pos.ne']; ring
  have hT_le : T ≤ Dmax * ((1 - (1 - γ / 4) ^ K) / ((γ / 4) * (K : ℝ))) + 3 * C1D := by
    refine (mul_le_mul_of_nonneg_left (sum_errH_geom_le P ha_pos ha_le hD hy0 hh0 K
      (bStep := bStep)) (one_div_nonneg.mpr hK_pos.le)).trans_eq ?_
    dsimp only [Dmax, γ, C1D]; dsimp only [γ] at hγ_pos; field_simp [hK_pos.ne', hγ_pos.ne']; ring
  have hstep_comb : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖g (k + 1) + z k‖ ^ 2 ≤
      4 * tb * LF * (FObj P y0 - FInf) / (K : ℝ) +
        ((4 + b) * ((4 + b) + tb * (28 + b)) / 1152) * T := by
    have hid : ((4 + b) ^ 2 / 384 + 2) *
          ((4 * (FObj P y0 - FInf) / (K : ℝ) + ((4 + b) * (28 + b) / (1152 * LF)) * T) /
            ((16 - b ^ 2) / (384 * LF))) + (2 * ((4 + b) ^ 2 / 2304)) * T =
        4 * tb * LF * (FObj P y0 - FInf) / (K : ℝ) +
          ((4 + b) * ((4 + b) + tb * (28 + b)) / 1152) * T := by
      rw [show ∀ x y z : ℝ, x * (y / z) = (x / z) * y from fun _ _ _ ↦ by ring, hcoeff_tb]
      field_simp [hLF_pos.ne', hK_pos.ne']; ring
    linarith [havg_c2, hS_mul_le, hid, mul_le_mul_of_nonneg_right
      (by linarith only [hq_b2] : 2 * bStep ^ 2 * LF ^ 2 ≤ 2 * ((4 + b) ^ 2 / 2304)) hT_nn]
  exact (mul_le_mul_of_nonneg_left (sum_Icc_one_infDist_normalCone_sq_le P D aStep hb_pos
    h0 y0 K) (one_div_nonneg.mpr hK_pos.le)).trans (hstep_comb.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hT_le (by positivity))))

/-- **Theorem 2 (`theorem:Constrained`)**: global `O(1/K) + O(λ^D)` convergence rate of
Algorithm 1 in the general closed convex constrained case. -/
theorem constrained_convergence (P : ProblemData ι β α) :
    ∃ barα underlineβ overlineβ : ℝ,
      0 < barα ∧ 0 < underlineβ ∧ underlineβ < overlineβ ∧
      ∀ {aStep bStep : ℝ}, 0 < aStep → aStep ≤ barα →
        underlineβ ≤ bStep → bStep ≤ overlineβ →
        ∃ (D0 : ℕ) (lam : ℝ), 0 < lam ∧ lam < 1 ∧
          ∀ {y0 : UpperSpace α} {h0 : LowerSpace ι β} {FInf : ℝ},
            y0 ∈ P.C → h0 ∈ interiorSimplexProd ι β P.Ωg P.η →
            (∀ y ∈ P.C, FInf ≤ FObj P y) →
            ∃ c1 c2 : ℝ, 0 ≤ c1 ∧ 0 ≤ c2 ∧
              ∀ {D K : ℕ}, D0 ≤ D → 0 < K →
                (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
                  Metric.infDist (-gradient (FObj P)
                    (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k))
                    (Optimization.normalCone P.C
                      (algoY P D (fun _ ↦ aStep) (fun _ ↦ bStep) h0 y0 k)) ^ 2 ≤
                  c1 / (K : ℝ) + c2 * lam ^ D := by
  refine ⟨P.barAlpha, underlineBetaUnif P, overlineBetaUnif P,
    P.barAlpha_pos, underlineBetaUnif_pos P, underlineBetaUnif_lt_overlineBetaUnif P, ?_⟩
  intro aStep bStep ha_pos ha_le hb_lo hb_hi
  refine ⟨D0Nat P aStep, lambdaRate P aStep,
    lambdaRate_pos P (ha_le.trans P.barAlpha_le_lmi_bound), lambdaRate_lt_one P ha_pos, ?_⟩
  intro y0 h0 FInf hy0 hh0 hFInf
  let b := bParamUnif P; let tb := tildeBParam P; let Dmax := klMaxBound ι β P.Ωg P.η
  have hb3 := three_le_bParamUnif P; have hb4 := bParamUnif_lt_four P
  have htb_pos := tildeBParam_pos P; have hLF_pos := P.LFObjConst_pos
  have hDmax_pos := klMaxBound_pos ι β P.hΩg_pos P.hη_pos
  have hF_nn : 0 ≤ FObj P y0 - FInf := sub_nonneg.mpr (hFInf y0 hy0)
  have hG1_pos := Gamma1Const_pos P ha_pos ha_le; have hΩf_nn := P.hΩf_nonneg
  let M : ℝ := (4 + b) * ((4 + b) + tb * (28 + b)) / 1152
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨4 * tb * P.LFObjConst * (FObj P y0 - FInf) + M * (9 * Dmax),
    M * (9 * P.Ωf ^ 2 * Gamma1Const P aStep), by positivity, by positivity, ?_⟩
  intro D K hD hK
  have hexp := constrained_convergence_explicit P ha_pos ha_le hD hb_lo hb_hi hFInf hy0 hh0 hK
  let γ := gammaConst P aStep D
  have hγ49 := four_ninths_le_gammaConst P ha_pos ha_le hD
  have hγ_lt1 := gammaConst_lt_one P ha_le D
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hfrac_le : (1 - (1 - γ / 4) ^ K) / ((γ / 4) * (K : ℝ)) ≤ 9 / (K : ℝ) :=
    (div_le_div₀ zero_le_one
      (by linarith [pow_nonneg (by linarith only [hγ_lt1] : 0 ≤ 1 - γ / 4) K])
      (by positivity)
      (by nlinarith only [hγ49, hK_pos] : (1 / 9 : ℝ) * K ≤ (γ / 4) * K)).trans_eq (by ring)
  have h1 : Dmax * ((1 - (1 - γ / 4) ^ K) / ((γ / 4) * (K : ℝ))) ≤ 9 * Dmax / (K : ℝ) :=
    (mul_le_mul_of_nonneg_left hfrac_le hDmax_pos.le).trans_eq (by ring)
  have hbound : M * (Dmax * ((1 - (1 - γ / 4) ^ K) / ((γ / 4) * (K : ℝ))) +
        3 * C1DConst P D aStep) ≤
      M * (9 * Dmax) / (K : ℝ) + M * (9 * P.Ωf ^ 2 * Gamma1Const P aStep) *
        lambdaRate P aStep ^ D := by
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) hM_nn).trans_eq ?_
    rw [C1DConst_def]; ring
  exact hexp.trans ((add_le_add le_rfl hbound).trans_eq (by ring))

end Lemma11AndTheorems

end Papers.arxiv_2306_14235
