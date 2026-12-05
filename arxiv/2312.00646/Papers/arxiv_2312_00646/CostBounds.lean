module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Behrendt, Matthew Longmire, Zachary
   I. Bell, Matthew Hale, "Distributed Asynchronous Discrete-Time Feedback Optimization",
   arXiv:2312.00646, https://arxiv.org/abs/2312.00646. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_00646/README.md.
-/

public import Papers.arxiv_2312_00646.CostConstants
public import Papers.arxiv_2312_00646.CostBoundsHelpers

/-!
# Cost Suboptimality Bounds: Lemmas 10 and 11

Sharp and printed forms of Lemma 10 and Lemma 11 for `arXiv:2312.00646v1`, built on the
constants, polynomial identities,
and anchor-descent lemma of `CostConstants` and the helper bounds of `CostBoundsHelpers`.

## Main declarations

- `Papers.arxiv_2312_00646.alphaMetric_add_B_le_sharp`,
  `Papers.arxiv_2312_00646.lemma10_together`: sharp and printed Lemma 10 suboptimality bounds.
- `Papers.arxiv_2312_00646.lemma11_more_bound_QR`,
  `Papers.arxiv_2312_00646.lemma11_more_bound`,
  `Papers.arxiv_2312_00646.lemma11_more_bound_scaled`: Lemma 11 stepsize-factored suboptimality
  bounds.

## Source correspondence

- `Lemmas/Lemma10.tex`, `Lemmas/Lemma11.tex`,
  `5-Convergence.tex` (`\eqref{eq:bigone_f}`, `\eqref{eq:bigone_g}`), `arXiv:2312.00646v1`.
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

/-! ### Lemma 10 and Lemma 11 -/

section MainBounds

/-- Sharp form of **Lemma 10** (`\label{lem:together}`, `Lemmas/Lemma10.tex:1-19`) without the
redundant $A_1, A_2$, and $N M_\ell$ contributions in the second window. -/
theorem alphaMetric_add_B_le_sharp
    {N : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}
    {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {sched : AsyncSchedule N} {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    {ℓ k : ℕ} (hℓ : ℓ ≤ T) (hepoch : ∀ t ∈ Finset.Ico k (k + B), epochOf t = ℓ)
    (hγ0 : 0 < γ ℓ) (hγ1 : γ ℓ < 1)
    (hγ_step : γ ℓ < 2 / ((3 * (N : ℝ) + 1) * (B : ℝ) * P.Lx ℓ +
      (3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) * ‖P.C‖ ^ 2 * P.Ly ℓ)) :
    let M := MConst (P.KConst ℓ) (γ ℓ)
    let A3 := A3Const N B (P.KConst ℓ) (P.Lt ℓ) (P.errBoundLam p ℓ) M (γ ℓ)
    let A4s := A4Const N B (P.KConst ℓ) (P.Lt ℓ) (P.errBoundLam p ℓ) M (γ ℓ) - (N : ℝ) * M
    let A5 := A5Const N B (P.Lx ℓ) (P.Ly ℓ) ‖P.C‖
    let A6 := A6Const B (totalOutputDim mBlock) ‖P.C‖
    alphaMetric P epochOf γ sched x₀ ℓ (k + B) ≤
      (A3 + A6 * A4s + 1) * betaMetric P epochOf γ sched x₀ B (k + B) +
        (A4s + A5 + A6 * A4s) * betaMetric P epochOf γ sched x₀ B k := by
  intro M A3 A4s A5 A6
  have hPA := (isPartiallyAsynchronous_def sched B).mp hAsync
  choose ki hki_mem _ hki_const hki_upd using
    fun i : Fin N ↦ exists_first_comp_tick P epochOf γ hAsync x₀ i k
  have hki_const' : ∀ i : Fin N,
      trueX P epochOf γ sched x₀ (ki i) i = trueX P epochOf γ sched x₀ k i :=
    fun i ↦ hki_const i (ki i) (Finset.mem_Ico.mp (hki_mem i)).1 le_rfl
  have hki_upd' : ∀ i : Fin N,
      trueX P epochOf γ sched x₀ (ki i + 1) i =
        P.localUpdateMap ℓ (γ ℓ) i (onboardX P epochOf γ sched x₀ i (ki i))
          (onboardY P epochOf γ sched x₀ i (ki i)) := fun i ↦ by
    have he := hepoch (ki i) (hki_mem i)
    simpa [he] using hki_upd i
  have hdesc := obj_k_add_B_sub_anchor_le hConv hC hAsync hx₀ hℓ hepoch hγ0 hγ_step hki_mem
  have hconv := anchor_xStar_convex_bound hConv hC hx₀ hℓ hγ0 hγ1 hki_const' hki_upd'
  have hproj := local_proj_residual_ki_bound hConv hC hx₀ hℓ hγ0 hγ1 hki_mem hki_const' hki_upd'
  have hZ := delay_Z_sq_le hC hAsync (epochOf := epochOf) (γ := γ) (x₀ := x₀) hki_mem
  dsimp only at hdesc hconv hproj hZ
  set x := trueX P epochOf γ sched x₀ k
  set y := trueY P epochOf γ sched x₀ k
  set a : InputSpace nBlock :=
    WithLp.toLp 2 fun i : Fin N ↦ trueX P epochOf γ sched x₀ (ki i + 1) i
  set Z_sq : ℝ := ∑ i : Fin N,
    ‖jointPair x y - jointPair (onboardX P epochOf γ sched x₀ i (ki i))
      (onboardY P epochOf γ sched x₀ i (ki i))‖ ^ 2
  set z := P.Lt ℓ * Real.sqrt Z_sq
  set v := ‖P.centralUpdateMap ℓ (γ ℓ) x y - x‖
  set S_p := betaMetric P epochOf γ sched x₀ B (k + B)
  set S_m := betaMetric P epochOf γ sched x₀ B k
  set Q0 : ℝ := (N : ℝ) * ((3 / 2) * P.KConst ℓ ^ 2 + 5 / 2) * (P.errBoundLam p ℓ / γ ℓ) ^ 2
  have hp : 0 < p := ((P.hasConvexObjectives_def T p).mp hConv).1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (P.hasPolyhedralConstraints_def.mp hC).1
  have hK_pos := P.KConst_pos hConv hC hℓ
  have hγK : γ ℓ * P.KConst ℓ < 1 / 2 := by
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hPA.1
    have hLx := P.Lx_pos hConv hC hℓ; have hLy := P.Ly_pos hConv hC hℓ
    have h4K : 4 * P.KConst ℓ ≤ (3 * (N : ℝ) + 1) * (B : ℝ) * P.Lx ℓ +
        (3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) * ‖P.C‖ ^ 2 * P.Ly ℓ := by
      rw [P.KConst_def]
      have h1 : 0 ≤ ((3 * (N : ℝ) + 1) * (B : ℝ) - 4) * P.Lx ℓ :=
        mul_nonneg (by nlinarith only [hN1, hB1]) hLx.le
      have h2 : 0 ≤ ((3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) - 4) * ‖P.C‖ ^ 2 * P.Ly ℓ :=
        mul_nonneg (mul_nonneg (by nlinarith only [hN1, hB1]) (sq_nonneg ‖P.C‖)) hLy.le
      linarith only [h1, h2]
    have hden_pos : 0 < (3 * (N : ℝ) + 1) * (B : ℝ) * P.Lx ℓ +
        (3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) * ‖P.C‖ ^ 2 * P.Ly ℓ := by positivity
    have hstep' := (lt_div_iff₀ hden_pos).mp hγ_step
    nlinarith only [h4K, hγ0, hstep']
  have hsos := quad_form_sos_bound (v := v) (z := z) hγ0 hγ1 hK_pos hγK hp
    (P.p_le_KConst hConv hC hℓ) (P.errBoundLam_def p ℓ) (norm_nonneg _)
    (mul_nonneg (P.Lt_pos hConv hC hℓ).le (Real.sqrt_nonneg _))
  have hQ0_lb : (5 / 2) * (P.errBoundLam p ℓ / γ ℓ) ^ 2 ≤ Q0 := by
    dsimp only [Q0]
    have hK2 : (5 / 2 : ℝ) ≤ (3 / 2) * P.KConst ℓ ^ 2 + 5 / 2 := by
      nlinarith only [sq_nonneg (P.KConst ℓ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hN1, hK2]) (sq_nonneg _)
  have h1g : 0 < 1 - γ ℓ := sub_pos.mpr hγ1
  have hz_sq : z ^ 2 = P.Lt ℓ ^ 2 * Z_sq := by
    dsimp only [z]
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hanchor_bound : P.obj ℓ a (P.C a) - P.obj ℓ (P.xStar ℓ) (P.yStar ℓ) ≤
      Q0 * v ^ 2 + (3 / 5) * Q0 * (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * z ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hQ0_lb (sq_nonneg v)
    have hcz : 0 ≤ (3 / 5) * (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * z ^ 2 := by positivity
    have h2 : (3 / 5) * ((5 / 2) * (P.errBoundLam p ℓ / γ ℓ) ^ 2) *
        (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * z ^ 2 ≤
        (3 / 5) * Q0 * (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * z ^ 2 := by
      calc (3 / 5) * ((5 / 2) * (P.errBoundLam p ℓ / γ ℓ) ^ 2) *
              (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * z ^ 2
          = ((5 / 2) * (P.errBoundLam p ℓ / γ ℓ) ^ 2) *
              ((3 / 5) * (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * z ^ 2) := by ring
        _ ≤ Q0 * ((3 / 5) * (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * z ^ 2) :=
            mul_le_mul_of_nonneg_right hQ0_lb hcz
        _ = (3 / 5) * Q0 * (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * z ^ 2 := by ring
    linarith only [hconv, hsos, h1, h2]
  have hv_bound : Q0 * v ^ 2 ≤
      (Q0 / (1 - γ ℓ)) * S_p + Q0 * (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * z ^ 2 := by
    have hQ0_nn : 0 ≤ Q0 := by dsimp [Q0]; positivity
    have hproj' : v ^ 2 ≤ (1 / (1 - γ ℓ)) * S_p + (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * z ^ 2 := by
      refine le_of_mul_le_mul_left ?_ h1g
      rw [hz_sq]
      calc (1 - γ ℓ) * v ^ 2 ≤ S_p + γ ℓ * (1 + γ ℓ) * P.Lt ℓ ^ 2 * Z_sq := hproj
        _ = (1 - γ ℓ) * ((1 / (1 - γ ℓ)) * S_p +
              (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * (P.Lt ℓ ^ 2 * Z_sq)) := by
            field_simp [h1g.ne']
    calc Q0 * v ^ 2 ≤ Q0 * ((1 / (1 - γ ℓ)) * S_p + (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * z ^ 2) :=
          mul_le_mul_of_nonneg_left hproj' hQ0_nn
      _ = (Q0 / (1 - γ ℓ)) * S_p + Q0 * (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * z ^ 2 := by ring
  have hE_abs := EAt_le_one_fifth_Q0_coeff hConv hC hPA.1 hℓ hγ0 hγ1
  have hS_p_nn : 0 ≤ S_p := betaMetric_nonneg _ _ _ _ _ _ _
  have hS_m_nn : 0 ≤ S_m := betaMetric_nonneg _ _ _ _ _ _ _
  have hA6_nn : 0 ≤ A6 := by dsimp only [A6]; rw [A6Const_def]; positivity
  have hQ0_nn : 0 ≤ Q0 := by dsimp [Q0]; positivity
  set T_z : ℝ := Q0 * (2 * γ ℓ * (1 + γ ℓ) * P.Lt ℓ ^ 2 * (B : ℝ) * (N : ℝ) / (1 - γ ℓ))
  have hT_z_nn : 0 ≤ T_z := by dsimp only [T_z]; positivity
  have hz_bound : (8 / 5) * Q0 * (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * z ^ 2 ≤
      (4 / 5) * T_z * (1 + A6) * (S_m + S_p) := by
    have hcoef : 0 ≤ (8 / 5) * Q0 * (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * P.Lt ℓ ^ 2 := by positivity
    rw [hz_sq]
    calc (8 / 5) * Q0 * (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * (P.Lt ℓ ^ 2 * Z_sq)
        = ((8 / 5) * Q0 * (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * P.Lt ℓ ^ 2) * Z_sq := by ring
      _ ≤ ((8 / 5) * Q0 * (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * P.Lt ℓ ^ 2) *
            ((N : ℝ) * (B : ℝ) * (1 + A6) * (S_m + S_p)) := mul_le_mul_of_nonneg_left hZ hcoef
      _ = (4 / 5) * T_z * (1 + A6) * (S_m + S_p) := by dsimp only [T_z]; ring
  have h_drop : P.EAt B ℓ * S_p ≤ (1 / 5) * T_z * (1 + A6) * (S_m + S_p) := by
    have hE_abs' : P.EAt B ℓ ≤ (1 / 5) * T_z :=
      hE_abs.trans_eq (by dsimp only [T_z, Q0]; ring)
    have h1 : P.EAt B ℓ * S_p ≤ ((1 / 5) * T_z) * S_p :=
      mul_le_mul_of_nonneg_right hE_abs' hS_p_nn
    have h2 : S_p ≤ (1 + A6) * (S_m + S_p) :=
      (le_add_of_nonneg_left hS_m_nn).trans
        (le_mul_of_one_le_left (add_nonneg hS_m_nn hS_p_nn) (by linarith only [hA6_nn]))
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)
  have hE_eq : P.EAt B ℓ = A5 := by dsimp only [A5]; rw [P.EAt_def, EConst_def, A5Const_def]
  have hA3_eq : A3 = (N : ℝ) * M + Q0 / (1 - γ ℓ) + T_z := by
    dsimp only [A3, Q0, T_z]; rw [A3Const_def, div_pow]; ring
  have hA4s_eq : A4s = T_z := by dsimp only [A4s, Q0, T_z]; rw [A4Const_def, div_pow]; ring
  have hM_nn : 0 ≤ (N : ℝ) * M := by dsimp only [M]; rw [MConst_def]; positivity
  have halpha_eq : alphaMetric P epochOf γ sched x₀ ℓ (k + B) =
      (P.obj ℓ (trueX P epochOf γ sched x₀ (k + B)) (trueY P epochOf γ sched x₀ (k + B)) -
        P.obj ℓ a (P.C a)) + (P.obj ℓ a (P.C a) - P.obj ℓ (P.xStar ℓ) (P.yStar ℓ)) := by
    rw [alphaMetric_def]; ring
  have hcomb : alphaMetric P epochOf γ sched x₀ ℓ (k + B) ≤
      (Q0 / (1 - γ ℓ) + T_z * (1 + A6)) * S_p + (A5 + T_z * (1 + A6)) * S_m := by
    rw [halpha_eq]
    have hline : Q0 * v ^ 2 + (3 / 5) * Q0 * (γ ℓ * (1 + γ ℓ) / (1 - γ ℓ)) * z ^ 2 ≤
        (Q0 / (1 - γ ℓ)) * S_p + (4 / 5) * T_z * (1 + A6) * (S_m + S_p) := by
      linarith only [hv_bound, hz_bound]
    have hrest :
        (Q0 / (1 - γ ℓ)) * S_p + (4 / 5) * T_z * (1 + A6) * (S_m + S_p) +
            (1 / 5) * T_z * (1 + A6) * (S_m + S_p) + P.EAt B ℓ * S_m =
          (Q0 / (1 - γ ℓ) + T_z * (1 + A6)) * S_p + (A5 + T_z * (1 + A6)) * S_m := by
      rw [hE_eq]; ring
    linarith only [hdesc, hanchor_bound, hline, h_drop, hrest]
  have hgrow : (Q0 / (1 - γ ℓ) + T_z * (1 + A6)) * S_p + (A5 + T_z * (1 + A6)) * S_m ≤
      (A3 + A6 * A4s + 1) * S_p + (A4s + A5 + A6 * A4s) * S_m := by
    rw [hA3_eq, hA4s_eq]
    have hTz_exp : T_z * (1 + A6) = T_z + A6 * T_z := by ring
    have hp1 : Q0 / (1 - γ ℓ) + T_z * (1 + A6) ≤
        ((N : ℝ) * M + Q0 / (1 - γ ℓ) + T_z) + A6 * T_z + 1 := by
      linarith only [hM_nn, hTz_exp]
    have hm1 : A5 + T_z * (1 + A6) ≤ T_z + A5 + A6 * T_z := le_of_eq (by ring)
    exact add_le_add (mul_le_mul_of_nonneg_right hp1 hS_p_nn)
      (mul_le_mul_of_nonneg_right hm1 hS_m_nn)
  exact hcomb.trans hgrow

/-- **Lemma 10** (`\label{lem:together}`, `Lemmas/Lemma10.tex:1-19`): block-window suboptimality
bound in terms of $A_1, \dots, A_6$. -/
theorem lemma10_together
    {N : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}
    {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {sched : AsyncSchedule N} {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    {ℓ k : ℕ} (hℓ : ℓ ≤ T) (hepoch : ∀ t ∈ Finset.Ico k (k + B), epochOf t = ℓ)
    (hγ0 : 0 < γ ℓ) (hγ1 : γ ℓ < 1)
    (hγ_step : γ ℓ < 2 / ((3 * (N : ℝ) + 1) * (B : ℝ) * P.Lx ℓ +
      (3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) * ‖P.C‖ ^ 2 * P.Ly ℓ)) :
    let M := MConst (P.KConst ℓ) (γ ℓ)
    let A1 := A1Const N (P.Lx ℓ) (P.Lt ℓ) M (γ ℓ)
    let A2 := A2Const N (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖ M (γ ℓ)
    let A3 := A3Const N B (P.KConst ℓ) (P.Lt ℓ) (P.errBoundLam p ℓ) M (γ ℓ)
    let A4 := A4Const N B (P.KConst ℓ) (P.Lt ℓ) (P.errBoundLam p ℓ) M (γ ℓ)
    let A5 := A5Const N B (P.Lx ℓ) (P.Ly ℓ) ‖P.C‖
    let A6 := A6Const B (totalOutputDim mBlock) ‖P.C‖
    alphaMetric P epochOf γ sched x₀ ℓ (k + B) ≤
      (A1 + A3 + A6 * (A2 + A4) + 1) * betaMetric P epochOf γ sched x₀ B (k + B) +
        (A1 + A4 + A5 + A6 * (A2 + A4)) * betaMetric P epochOf γ sched x₀ B k := by
  intro M A1 A2 A3 A4 A5 A6
  have hsharp := alphaMetric_add_B_le_sharp hConv hC hAsync hx₀ hℓ hepoch hγ0 hγ1 hγ_step
  dsimp only at hsharp
  have hM_nn : 0 ≤ M := by dsimp only [M]; rw [MConst_def]; positivity
  have hA1_nn : 0 ≤ A1 := by dsimp only [A1]; rw [A1Const_def]; positivity
  have hA2_nn : 0 ≤ A2 := by dsimp only [A2]; rw [A2Const_def]; positivity
  have hA6_nn : 0 ≤ A6 := by dsimp only [A6]; rw [A6Const_def]; positivity
  have hNM_nn : 0 ≤ (N : ℝ) * M := by positivity
  have hc1 : A3 + A6 * (A4 - (N : ℝ) * M) + 1 ≤ A1 + A3 + A6 * (A2 + A4) + 1 := by nlinarith
  have hc2 : (A4 - (N : ℝ) * M) + A5 + A6 * (A4 - (N : ℝ) * M) ≤
      A1 + A4 + A5 + A6 * (A2 + A4) := by nlinarith
  exact hsharp.trans (add_le_add
    (mul_le_mul_of_nonneg_right hc1 (betaMetric_nonneg _ _ _ _ _ _ _))
    (mul_le_mul_of_nonneg_right hc2 (betaMetric_nonneg _ _ _ _ _ _ _)))

private lemma inv_one_sub_le_one_add_two_mul {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ_half : γ < 1 / 2) :
    1 / (1 - γ) ≤ 1 + 2 * γ := by
  have h1g : 0 < 1 - γ := by linarith
  rw [div_le_iff₀ h1g]; nlinarith

private lemma A3_le_two_thirds_Z3_div_sq {N B : ℕ} {Lx Ly Lt Cnorm lam γ : ℝ}
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (hγ0 : 0 < γ) (hγ_half : γ < 1 / 2) :
    let K := Lx + Ly * Cnorm ^ 2
    A3Const N B K Lt lam (MConst K γ) γ ≤ (2 / 3) * Z3Const N B Lx Ly Lt Cnorm lam / γ ^ 2 := by
  intro K
  have h1g : 0 < 1 - γ := by linarith
  have hinv := inv_one_sub_le_one_add_two_mul hγ0.le hγ_half
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hM : MConst K γ ≤ (3 / 2 * K ^ 2 + 3 * K + 4) / γ ^ 2 := by
    rw [MConst_def, le_div_iff₀ (sq_pos_of_pos hγ0)]
    have hdiff : (3 / 2 * K ^ 2 + 3 * K + 4) -
        ((3 / 2) * (K + 1 / γ) ^ 2 + 5 / 2) * γ ^ 2 =
        (3 / 2) * K ^ 2 * (1 - γ ^ 2) + 3 * K * (1 - γ) + 5 / 2 * (1 - γ ^ 2) := by
      field_simp [hγ0.ne']; ring
    have hg1 : 0 ≤ 1 - γ ^ 2 := by nlinarith
    have : 0 ≤ (3 / 2) * K ^ 2 * (1 - γ ^ 2) + 3 * K * (1 - γ) + 5 / 2 * (1 - γ ^ 2) := by
      positivity
    linarith
  have hfac : (1 + 2 * γ * (1 + γ) * Lt ^ 2 * (B : ℝ) * (N : ℝ)) / (1 - γ) ≤
      2 + 3 * Lt ^ 2 * (B : ℝ) * (N : ℝ) := by
    have h2 : 1 / (1 - γ) ≤ 2 := hinv.trans (by linarith)
    have h2g : 2 * γ * (1 + γ) / (1 - γ) ≤ 3 := by rw [div_le_iff₀ h1g]; nlinarith
    have hterm2 : 2 * γ * (1 + γ) * Lt ^ 2 * (B : ℝ) * (N : ℝ) / (1 - γ) ≤
        3 * Lt ^ 2 * (B : ℝ) * (N : ℝ) := by
      calc 2 * γ * (1 + γ) * Lt ^ 2 * (B : ℝ) * (N : ℝ) / (1 - γ)
          = (2 * γ * (1 + γ) / (1 - γ)) * (Lt ^ 2 * (B : ℝ) * (N : ℝ)) := by ring
        _ ≤ 3 * (Lt ^ 2 * (B : ℝ) * (N : ℝ)) := mul_le_mul_of_nonneg_right h2g (by positivity)
        _ = 3 * Lt ^ 2 * (B : ℝ) * (N : ℝ) := by ring
    rw [add_div]; linarith
  have hA3_bound : A3Const N B K Lt lam (MConst K γ) γ ≤
      (N : ℝ) * ((3 / 2 * K ^ 2 + 3 * K + 4) / γ ^ 2 +
        ((3 / 2) * K ^ 2 + 5 / 2) * (lam ^ 2 / γ ^ 2) * (2 + 3 * Lt ^ 2 * (B : ℝ) * (N : ℝ))) := by
    rw [A3Const_def]
    have hmul : (N : ℝ) * ((3 / 2) * K ^ 2 + 5 / 2) * (lam ^ 2 / γ ^ 2) *
          ((1 + 2 * γ * (1 + γ) * Lt ^ 2 * (B : ℝ) * (N : ℝ)) / (1 - γ)) ≤
        (N : ℝ) * ((3 / 2) * K ^ 2 + 5 / 2) * (lam ^ 2 / γ ^ 2) *
          (2 + 3 * Lt ^ 2 * (B : ℝ) * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hfac (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (α := ℝ) N)]
  have hZ3_diff : (2 / 3) * Z3Const N B Lx Ly Lt Cnorm lam / γ ^ 2 -
      (N : ℝ) * ((3 / 2 * K ^ 2 + 3 * K + 4) / γ ^ 2 +
        ((3 / 2) * K ^ 2 + 5 / 2) * (lam ^ 2 / γ ^ 2) * (2 + 3 * Lt ^ 2 * (B : ℝ) * (N : ℝ))) =
      ((N : ℝ) / γ ^ 2) * (15 / 2 * (B : ℝ) * Lt ^ 2 * (N : ℝ) * K ^ 2 * lam ^ 2 +
        12 * (B : ℝ) * Lt ^ 2 * (N : ℝ) * K ^ 2 + 24 * (B : ℝ) * Lt ^ 2 * (N : ℝ) * K +
        25 / 2 * (B : ℝ) * Lt ^ 2 * (N : ℝ) * lam ^ 2 + 32 * (B : ℝ) * Lt ^ 2 * (N : ℝ) +
        3 / 2 * K ^ 2 + 3 * K + 4) := by
    rw [Z3Const_def]; dsimp only [K]; ring
  have hdiff_nn : 0 ≤ (2 / 3) * Z3Const N B Lx Ly Lt Cnorm lam / γ ^ 2 -
      (N : ℝ) * ((3 / 2 * K ^ 2 + 3 * K + 4) / γ ^ 2 +
        ((3 / 2) * K ^ 2 + 5 / 2) * (lam ^ 2 / γ ^ 2) *
          (2 + 3 * Lt ^ 2 * (B : ℝ) * (N : ℝ))) := by rw [hZ3_diff]; positivity
  linarith

private lemma A4_sharp_le_half_Z4_div {N B : ℕ} {Lx Ly Lt Cnorm lam M γ : ℝ}
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (hγ0 : 0 < γ) (hγ_half : γ < 1 / 2) :
    let K := Lx + Ly * Cnorm ^ 2
    A4Const N B K Lt lam M γ - (N : ℝ) * M ≤ (1 / 2) * Z4Const N B Lx Ly Lt Cnorm lam / γ := by
  intro K
  have h1g : 0 < 1 - γ := by linarith
  have h2g : 2 * (1 + γ) / (1 - γ) ≤ 6 := by rw [div_le_iff₀ h1g]; linarith
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hA4s : A4Const N B K Lt lam M γ - (N : ℝ) * M ≤
      ((N : ℝ) ^ 2 * Lt ^ 2 * (B : ℝ) / γ) * (6 * ((3 / 2) * K ^ 2 + 5 / 2) * lam ^ 2) := by
    rw [A4Const_def]
    calc (N : ℝ) * M + (N : ℝ) * ((3 / 2) * K ^ 2 + 5 / 2) * (lam ^ 2 / γ ^ 2) *
            ((2 * γ * (1 + γ) * Lt ^ 2 * (B : ℝ) * (N : ℝ)) / (1 - γ)) - (N : ℝ) * M
        = ((N : ℝ) ^ 2 * Lt ^ 2 * (B : ℝ) * ((3 / 2) * K ^ 2 + 5 / 2) * (lam ^ 2 / γ)) *
            (2 * (1 + γ) / (1 - γ)) := by field_simp [hγ0.ne']; ring
      _ ≤ ((N : ℝ) ^ 2 * Lt ^ 2 * (B : ℝ) * ((3 / 2) * K ^ 2 + 5 / 2) * (lam ^ 2 / γ)) * 6 :=
          mul_le_mul_of_nonneg_left h2g (by positivity)
      _ = ((N : ℝ) ^ 2 * Lt ^ 2 * (B : ℝ) / γ) * (6 * ((3 / 2) * K ^ 2 + 5 / 2) * lam ^ 2) := by
          ring
  have hZ4_diff : (1 / 2) * Z4Const N B Lx Ly Lt Cnorm lam / γ -
      ((N : ℝ) ^ 2 * Lt ^ 2 * (B : ℝ) / γ) * (6 * ((3 / 2) * K ^ 2 + 5 / 2) * lam ^ 2) =
      ((N : ℝ) ^ 2 * Lt ^ 2 * (B : ℝ) / γ) * (9 * K ^ 2 + 18 * K + 24) := by
    rw [Z4Const_def]; dsimp only [K]; ring
  have hdiff_nn : 0 ≤ (1 / 2) * Z4Const N B Lx Ly Lt Cnorm lam / γ -
      ((N : ℝ) ^ 2 * Lt ^ 2 * (B : ℝ) / γ) * (6 * ((3 / 2) * K ^ 2 + 5 / 2) * lam ^ 2) := by
    rw [hZ4_diff]; positivity
  linarith

private lemma lemma11_more_bound_QR_scaled
    {N : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}
    {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {sched : AsyncSchedule N} {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    {ℓ k : ℕ} (hℓ : ℓ ≤ T) (hepoch : ∀ t ∈ Finset.Ico k (k + B), epochOf t = ℓ)
    (hγ0 : 0 < γ ℓ) (hγ_half : γ ℓ < 1 / 2)
    (hγ_step : γ ℓ < 2 / ((3 * (N : ℝ) + 1) * (B : ℝ) * P.Lx ℓ +
      (3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) * ‖P.C‖ ^ 2 * P.Ly ℓ)) :
    let m := totalOutputDim mBlock
    let Q := QConst N B m (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖ (P.errBoundLam p ℓ)
    let R := RConst N B m (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖ (P.errBoundLam p ℓ)
    alphaMetric P epochOf γ sched x₀ ℓ (k + B) ≤
      ((2 / 3) * Q / γ ℓ ^ 2) * betaMetric P epochOf γ sched x₀ B (k + B) +
        ((1 / 2) * R / γ ℓ) * betaMetric P epochOf γ sched x₀ B k := by
  intro m Q R
  have hγ1 : γ ℓ < 1 := by linarith
  have hsharp := alphaMetric_add_B_le_sharp hConv hC hAsync hx₀ hℓ hepoch hγ0 hγ1 hγ_step
  dsimp only at hsharp
  have hLx := (P.Lx_pos hConv hC hℓ).le
  have hLy := (P.Ly_pos hConv hC hℓ).le
  have hA3 := A3_le_two_thirds_Z3_div_sq (N := N) (B := B) (Lt := P.Lt ℓ) (Cnorm := ‖P.C‖)
    (lam := P.errBoundLam p ℓ) hLx hLy hγ0 hγ_half
  have hA4 := A4_sharp_le_half_Z4_div (N := N) (B := B) (Lt := P.Lt ℓ) (Cnorm := ‖P.C‖)
    (lam := P.errBoundLam p ℓ) (M := MConst (P.KConst ℓ) (γ ℓ)) hLx hLy hγ0 hγ_half
  rw [← P.KConst_def ℓ] at hA3 hA4
  dsimp only at hA3 hA4
  let Z1 := Z1Const N (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖
  let Z2 := Z2Const N (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖
  let Z3 := Z3Const N B (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖ (P.errBoundLam p ℓ)
  let Z4 := Z4Const N B (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖ (P.errBoundLam p ℓ)
  let A5 := A5Const N B (P.Lx ℓ) (P.Ly ℓ) ‖P.C‖
  let A6 := A6Const B m ‖P.C‖
  have hZ1_nn : 0 ≤ Z1 := by dsimp only [Z1]; rw [Z1Const_def]; positivity
  have hZ2_nn : 0 ≤ Z2 := by dsimp only [Z2]; rw [Z2Const_def]; positivity
  have hZ4_nn : 0 ≤ Z4 := by dsimp only [Z4]; rw [Z4Const_def]; positivity
  have hA5_nn : 0 ≤ A5 := by dsimp only [A5]; rw [A5Const_def]; positivity
  have hA6_nn : 0 ≤ A6 := by dsimp only [A6]; rw [A6Const_def]; positivity
  have hinv1 : 1 ≤ (1 / 2) / γ ℓ := by rw [le_div_iff₀ hγ0]; linarith
  have hinv2 : 1 ≤ (2 / 3) / γ ℓ ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hγ0)]; nlinarith
  have hZ4_le : (1 / 2) * Z4 / γ ℓ ≤ (2 / 3) * Z4 / γ ℓ ^ 2 := by
    rw [div_le_div_iff₀ hγ0 (sq_pos_of_pos hγ0)]
    have hγc : (1 / 2) * γ ℓ ^ 2 ≤ (2 / 3) * γ ℓ := by nlinarith
    have := mul_le_mul_of_nonneg_left hγc hZ4_nn
    linarith
  have hc1 : A3Const N B (P.KConst ℓ) (P.Lt ℓ) (P.errBoundLam p ℓ) (MConst (P.KConst ℓ) (γ ℓ))
        (γ ℓ) + A6 * (A4Const N B (P.KConst ℓ) (P.Lt ℓ) (P.errBoundLam p ℓ)
        (MConst (P.KConst ℓ) (γ ℓ)) (γ ℓ) - (N : ℝ) * MConst (P.KConst ℓ) (γ ℓ)) + 1 ≤
      (2 / 3) * Q / γ ℓ ^ 2 := by
    have hQ : (2 / 3) * Q / γ ℓ ^ 2 = (2 / 3) * Z1 / γ ℓ ^ 2 + (2 / 3) * Z3 / γ ℓ ^ 2 +
        A6 * ((2 / 3) * Z2 / γ ℓ ^ 2 + (2 / 3) * Z4 / γ ℓ ^ 2) + (2 / 3) / γ ℓ ^ 2 := by
      dsimp only [Q, Z1, Z2, Z3, Z4, A6]; rw [QConst_def]; ring
    rw [hQ]
    have h1 : 0 ≤ (2 / 3) * Z1 / γ ℓ ^ 2 := by positivity
    have hZ2_div : 0 ≤ (2 / 3) * Z2 / γ ℓ ^ 2 := by positivity
    have h2 : A6 * (A4Const N B (P.KConst ℓ) (P.Lt ℓ) (P.errBoundLam p ℓ)
        (MConst (P.KConst ℓ) (γ ℓ)) (γ ℓ) - (N : ℝ) * MConst (P.KConst ℓ) (γ ℓ)) ≤
        A6 * ((2 / 3) * Z2 / γ ℓ ^ 2 + (2 / 3) * Z4 / γ ℓ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hA6_nn
    linarith
  have hc2 : (A4Const N B (P.KConst ℓ) (P.Lt ℓ) (P.errBoundLam p ℓ)
        (MConst (P.KConst ℓ) (γ ℓ)) (γ ℓ) - (N : ℝ) * MConst (P.KConst ℓ) (γ ℓ)) +
        A5 + A6 * (A4Const N B (P.KConst ℓ) (P.Lt ℓ) (P.errBoundLam p ℓ)
        (MConst (P.KConst ℓ) (γ ℓ)) (γ ℓ) - (N : ℝ) * MConst (P.KConst ℓ) (γ ℓ)) ≤
      (1 / 2) * R / γ ℓ := by
    have hR : (1 / 2) * R / γ ℓ = (1 / 2) * Z1 / γ ℓ + (1 / 2) * Z4 / γ ℓ +
        (1 / 2) * A5 / γ ℓ + A6 * ((1 / 2) * Z2 / γ ℓ + (1 / 2) * Z4 / γ ℓ) := by
      dsimp only [R, Z1, Z2, Z4, A5, A6]; rw [RConst_def]; ring
    rw [hR]
    have h1 : 0 ≤ (1 / 2) * Z1 / γ ℓ := by positivity
    have hZ2_div : 0 ≤ (1 / 2) * Z2 / γ ℓ := by positivity
    have h2 : A5 ≤ (1 / 2) * A5 / γ ℓ := by
      calc A5 = A5 * 1 := (mul_one A5).symm
        _ ≤ A5 * ((1 / 2) / γ ℓ) := mul_le_mul_of_nonneg_left hinv1 hA5_nn
        _ = (1 / 2) * A5 / γ ℓ := by ring
    have h3 : A6 * (A4Const N B (P.KConst ℓ) (P.Lt ℓ) (P.errBoundLam p ℓ)
        (MConst (P.KConst ℓ) (γ ℓ)) (γ ℓ) - (N : ℝ) * MConst (P.KConst ℓ) (γ ℓ)) ≤
        A6 * ((1 / 2) * Z2 / γ ℓ + (1 / 2) * Z4 / γ ℓ) :=
      mul_le_mul_of_nonneg_left (by linarith) hA6_nn
    linarith
  exact hsharp.trans (add_le_add
    (mul_le_mul_of_nonneg_right hc1 (betaMetric_nonneg _ _ _ _ _ _ _))
    (mul_le_mul_of_nonneg_right hc2 (betaMetric_nonneg _ _ _ _ _ _ _)))

/-- **Lemma 11** in $(Q_\ell, R_\ell)$ form (`\label{lem:moreBound}`, `Lemmas/Lemma11.tex:4-10`). -/
theorem lemma11_more_bound_QR
    {N : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}
    {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {sched : AsyncSchedule N} {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    {ℓ k : ℕ} (hℓ : ℓ ≤ T) (hepoch : ∀ t ∈ Finset.Ico k (k + B), epochOf t = ℓ)
    (hγ0 : 0 < γ ℓ) (hγ_half : γ ℓ < 1 / 2)
    (hγ_step : γ ℓ < 2 / ((3 * (N : ℝ) + 1) * (B : ℝ) * P.Lx ℓ +
      (3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) * ‖P.C‖ ^ 2 * P.Ly ℓ)) :
    let m := totalOutputDim mBlock
    let Q := QConst N B m (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖ (P.errBoundLam p ℓ)
    let R := RConst N B m (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖ (P.errBoundLam p ℓ)
    alphaMetric P epochOf γ sched x₀ ℓ (k + B) ≤
      (Q / γ ℓ ^ 2) * betaMetric P epochOf γ sched x₀ B (k + B) +
        (R / γ ℓ) * betaMetric P epochOf γ sched x₀ B k := by
  intro m Q R
  have hsc := lemma11_more_bound_QR_scaled hConv hC hAsync hx₀ hℓ hepoch hγ0 hγ_half hγ_step
  dsimp only at hsc
  have hLx := (P.Lx_pos hConv hC hℓ).le
  have hLy := (P.Ly_pos hConv hC hℓ).le
  have hQ_nn : 0 ≤ Q := by
    dsimp only [Q]
    rw [QConst_def, Z1Const_def, Z2Const_def, Z3Const_def, Z4Const_def, A6Const_def]
    positivity
  have hR_nn : 0 ≤ R := by
    dsimp only [R]
    rw [RConst_def, Z1Const_def, Z2Const_def, Z4Const_def, A5Const_def, A6Const_def]
    positivity
  have hc1 : (2 / 3) * Q / γ ℓ ^ 2 ≤ Q / γ ℓ ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg (γ ℓ))
  have hc2 : (1 / 2) * R / γ ℓ ≤ R / γ ℓ :=
    div_le_div_of_nonneg_right (by linarith) hγ0.le
  exact hsc.trans (add_le_add
    (mul_le_mul_of_nonneg_right hc1 (betaMetric_nonneg _ _ _ _ _ _ _))
    (mul_le_mul_of_nonneg_right hc2 (betaMetric_nonneg _ _ _ _ _ _ _)))

/-- **Lemma 11** (`\label{lem:moreBound}`, `Lemmas/Lemma11.tex:1-51`) in problem-specialized
$(F_\ell, G_\ell)$ form. -/
theorem lemma11_more_bound
    {N : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}
    {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {sched : AsyncSchedule N} {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    {ℓ k : ℕ} (hℓ : ℓ ≤ T) (hepoch : ∀ t ∈ Finset.Ico k (k + B), epochOf t = ℓ)
    (hγ0 : 0 < γ ℓ) (hγ_half : γ ℓ < 1 / 2)
    (hγ_step : γ ℓ < 2 / ((3 * (N : ℝ) + 1) * (B : ℝ) * P.Lx ℓ +
      (3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) * ‖P.C‖ ^ 2 * P.Ly ℓ)) :
    alphaMetric P epochOf γ sched x₀ ℓ (k + B) ≤
      (P.FAt p B ℓ / γ ℓ ^ 2) * betaMetric P epochOf γ sched x₀ B (k + B) +
        (P.GAt p B ℓ / γ ℓ) * betaMetric P epochOf γ sched x₀ B k := by
  have hQR := lemma11_more_bound_QR hConv hC hAsync hx₀ hℓ hepoch hγ0 hγ_half hγ_step
  dsimp only at hQR
  rwa [QConst_eq_FConst, RConst_eq_GConst, ← P.FAt_def p B ℓ, ← P.GAt_def p B ℓ] at hQR

/-- Sharper scaled form of **Lemma 11** in problem-specialized $(F_\ell, G_\ell)$ form, preserving
the explicit $2 / 3$ and $1 / 2$ polynomial factors under $\gamma_\ell < 1 / 2$. -/
theorem lemma11_more_bound_scaled
    {N : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}
    {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {sched : AsyncSchedule N} {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    {ℓ k : ℕ} (hℓ : ℓ ≤ T) (hepoch : ∀ t ∈ Finset.Ico k (k + B), epochOf t = ℓ)
    (hγ0 : 0 < γ ℓ) (hγ_half : γ ℓ < 1 / 2)
    (hγ_step : γ ℓ < 2 / ((3 * (N : ℝ) + 1) * (B : ℝ) * P.Lx ℓ +
      (3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) * ‖P.C‖ ^ 2 * P.Ly ℓ)) :
    alphaMetric P epochOf γ sched x₀ ℓ (k + B) ≤
      ((2 / 3) * P.FAt p B ℓ / γ ℓ ^ 2) * betaMetric P epochOf γ sched x₀ B (k + B) +
        ((1 / 2) * P.GAt p B ℓ / γ ℓ) * betaMetric P epochOf γ sched x₀ B k := by
  have hQR := lemma11_more_bound_QR_scaled hConv hC hAsync hx₀ hℓ hepoch hγ0 hγ_half hγ_step
  dsimp only at hQR
  rwa [QConst_eq_FConst, RConst_eq_GConst, ← P.FAt_def p B ℓ, ← P.GAt_def p B ℓ] at hQR

end MainBounds

end Papers.arxiv_2312_00646
