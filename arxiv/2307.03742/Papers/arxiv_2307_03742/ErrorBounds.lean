module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitoriano Ruas, "Fine error bounds for
   approximate asymmetric saddle point problems", arXiv:2307.03742,
   https://arxiv.org/abs/2307.03742. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03742.WeakCoercivity

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Global and Componentwise Error Bounds for Approximate Asymmetric Saddle-Point Problems

This module formalizes Sections 4 and 5 of Vitoriano Ruas, *Fine error bounds for approximate
asymmetric saddle point problems* (`arXiv:2307.03742`):

1. **Global quasi-optimal error bound**: well-posedness of the discrete asymmetric saddle-point
   problem on finite-dimensional subspaces `P × U ≤ P_tilde × U_tilde` and
   `Q × V ≤ Q_tilde × V_tilde` (`existsUnique_discrete_asymmetricSaddle`), the Kato–Xu–Zikatanov
   Hilbert projection norm identity `‖I - Π‖ ≤ ‖Π‖` (`norm_id_sub_proj_le_norm_proj`), and the
   global best-approximation distance bound `‖w_tilde - w‖ ≤ γ⁻¹ * ‖c_tilde‖ * infDist w_tilde W`
   (`global_asymmetricSaddle_error_bound`).
2. **Symmetric specialization**: algebraic identity `gammaConst ‖a‖ α β β = symmetricGammaConst`
   and strict comparison `symmetricGammaConst < α * β ^ 2 / (‖a‖ ^ 2 + β ^ 2)`.
3. **Subspace gap and componentwise error bounds**: the subspace gap `subspaceGap W₁ W₂`
   (vanishing when `W₁ ≤ W₂`), together with refined separate error bounds for the primal
   variable `p` (`primal_asymmetricSaddle_error_bound`, decoupling from the multiplier error
   when `S.map Q.subtype ≤ S_tilde`) and the multiplier `u`
   (`multiplier_asymmetricSaddle_error_bound`).

## Main declarations

- `Papers.«arxiv-2307.03742».embedW`
- `Papers.«arxiv-2307.03742».embedZ`
- `Papers.«arxiv-2307.03742».existsUnique_discrete_asymmetricSaddle`
- `Papers.«arxiv-2307.03742».norm_id_sub_proj_le_norm_proj`
- `Papers.«arxiv-2307.03742».global_asymmetricSaddle_error_bound`
- `Papers.«arxiv-2307.03742».symmetricLambdaConst`
- `Papers.«arxiv-2307.03742».symmetricGammaConst`
- `Papers.«arxiv-2307.03742».symmetricGammaBar`
- `Papers.«arxiv-2307.03742».gammaConst_eq_symmetricGammaConst`
- `Papers.«arxiv-2307.03742».symmetricGammaConst_lt_symmetricGammaBar`
- `Papers.«arxiv-2307.03742».subspaceGap`
- `Papers.«arxiv-2307.03742».subspaceGap_eq_zero_of_le`
- `Papers.«arxiv-2307.03742».primal_asymmetricSaddle_error_bound`
- `Papers.«arxiv-2307.03742».primal_asymmetricSaddle_error_bound_of_ker_le`
- `Papers.«arxiv-2307.03742».multiplier_asymmetricSaddle_error_bound`

## Source correspondence

- `main.tex` (`arXiv:2307.03742`):
  - `\label{approx}` (`main.tex:304-306`): `existsUnique_discrete_asymmetricSaddle`
  - `\label{distance}` (`main.tex:312-314`): `norm_id_sub_proj_le_norm_proj`,
    `global_asymmetricSaddle_error_bound`
  - `\label{symmetric}`, `\label{gammaup}` (`main.tex:324-335`): `symmetricLambdaConst`,
    `symmetricGammaConst`, `symmetricGammaBar`, `gammaConst_eq_symmetricGammaConst`,
    `symmetricGammaConst_lt_symmetricGammaBar`
  - `\label{angle}` (`main.tex:342-345`): `subspaceGap`, `subspaceGap_nonneg`,
    `subspaceGap_le_one`, `subspaceGap_eq_zero_of_le`
  - `\label{errorprimal}` (`main.tex:351-355`): `primal_asymmetricSaddle_error_bound`,
    `primal_asymmetricSaddle_error_bound_of_ker_le`
  - `\label{errormultipli}` (`main.tex:358-360`): `multiplier_asymmetricSaddle_error_bound`
-/

public section

noncomputable section

open Module
open scoped InnerProductSpace

namespace Papers.arxiv_2307_03742

section HilbertProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Kato–Xu–Zikatanov Hilbert Projection Norm Bound.** For a continuous idempotent linear
operator `P_op : H →L[ℝ] H` on a real Hilbert space with nontrivial range, the complementary
projection `I - P_op` satisfies `‖x - P_op x‖ ≤ ‖P_op‖ * ‖x‖` for every `x : H`. -/
theorem norm_id_sub_proj_le_norm_proj (P_op : H →L[ℝ] H) (hidem : P_op.comp P_op = P_op)
    (hnt : Nontrivial P_op.range) (x : H) :
    ‖x - P_op x‖ ≤ ‖P_op‖ * ‖x‖ := by
  have hidem_apply (y : H) : P_op (P_op y) = P_op y := congr($hidem y)
  have hmem_iff (y : H) : y ∈ P_op.range ↔ P_op y = y :=
    ⟨by rintro ⟨w, rfl⟩; exact hidem_apply w, fun h ↦ ⟨y, h⟩⟩
  have hclosed : IsClosed (P_op.range : Set H) := by
    have heq :
        (P_op.range : Set H) = ((ContinuousLinearMap.id ℝ H - P_op).ker : Set H) := by
      ext y
      change y ∈ P_op.range ↔ (ContinuousLinearMap.id ℝ H - P_op) y = 0
      rw [hmem_iff, sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
      exact eq_comm
    rw [heq]
    exact (ContinuousLinearMap.id ℝ H - P_op).isClosed_ker
  have : CompleteSpace P_op.range := hclosed.completeSpace_coe
  have hnorm_ge_one : 1 ≤ ‖P_op‖ := by
    obtain ⟨e, he⟩ := exists_ne (0 : P_op.range)
    have he_ne : (e : H) ≠ 0 := Subtype.coe_ne_coe.mpr he
    have he_pos : 0 < ‖(e : H)‖ := norm_pos_iff.mpr he_ne
    have hle : ‖(e : H)‖ ≤ ‖P_op‖ * ‖(e : H)‖ := by
      calc ‖(e : H)‖ = ‖P_op e.1‖ := by rw [(hmem_iff e.1).mp e.2]
        _ ≤ ‖P_op‖ * ‖(e : H)‖ := P_op.le_opNorm e.1
    exact le_of_mul_le_mul_right (by simpa using hle) he_pos
  set z : H := x - P_op x
  have hPz : P_op z = 0 := by
    simp [z, hidem_apply]
  set v : H := -P_op.range.starProjection z
  have hv_mem : v ∈ P_op.range := P_op.range.neg_mem (P_op.range.starProjection_apply_mem z)
  have hPv : P_op v = v := (hmem_iff v).mp hv_mem
  set u : H := z + v
  have hu_orth : u ∈ P_op.rangeᗮ := by
    have hsub := P_op.range.sub_starProjection_mem_orthogonal z
    have heq : z - P_op.range.starProjection z = u := by
      simp [u, v, sub_eq_add_neg]
    rwa [heq] at hsub
  have hPu : P_op u = v := by
    simp [u, hPz, hPv]
  have huv_inner : ⟪u, v⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hv_mem hu_orth
  have hz_sq : ‖z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have hzu : z = u - v := by simp [u]
    rw [hzu, norm_sub_sq_real, huv_inner]
    ring
  have hx_ge_u : ‖u‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hxu_mem : x - u ∈ P_op.range := by
      have hxu_eq : x - u = P_op x - v := by simp [u, z]; abel
      rw [hxu_eq]
      exact P_op.range.sub_mem ⟨x, rfl⟩ hv_mem
    have hinner_xu : ⟪x - u, u⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hxu_mem hu_orth
    have hx_decomp : x = (x - u) + u := by abel
    have hx_sq : ‖x‖ ^ 2 = ‖x - u‖ ^ 2 + ‖u‖ ^ 2 := by
      nth_rw 1 [hx_decomp]
      rw [norm_add_sq_real, hinner_xu]
      ring
    linarith [sq_nonneg ‖x - u‖]
  rcases eq_or_ne u 0 with hu0 | hu_ne
  · have hv0 : v = 0 := by rw [← hPu, hu0, map_zero]
    have hz0 : z = 0 := by
      rw [show z = u - v by simp [u], hu0, hv0, sub_self]
    rw [hz0, norm_zero]
    exact mul_nonneg (norm_nonneg P_op) (norm_nonneg x)
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    set u_hat : H := ‖u‖⁻¹ • u
    have hu_hat_norm : ‖u_hat‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
    have hu_hat_orth : u_hat ∈ P_op.rangeᗮ := P_op.rangeᗮ.smul_mem _ hu_orth
    set v' : H := P_op u_hat
    have hv'_eq : v' = ‖u‖⁻¹ • v := by
      simp [v', u_hat, hPu]
    have hv'_mem : v' ∈ P_op.range := ⟨u_hat, rfl⟩
    have hPv' : P_op v' = v' := (hmem_iff v').mp hv'_mem
    have hz_factor : ‖z‖ ^ 2 = (1 + ‖v'‖ ^ 2) * ‖u‖ ^ 2 := by
      rw [hv'_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), mul_pow, inv_pow,
        hz_sq]
      field_simp [hu_pos.ne']
    have hfactor_le : 1 + ‖v'‖ ^ 2 ≤ ‖P_op‖ ^ 2 := by
      rcases eq_or_ne v' 0 with hv'0 | hv'_ne
      · rw [hv'0, norm_zero, sq, mul_zero, add_zero]
        nlinarith [sq_nonneg (‖P_op‖ - 1)]
      · have hv'_pos : 0 < ‖v'‖ := norm_pos_iff.mpr hv'_ne
        set v_hat : H := ‖v'‖⁻¹ • v'
        have hv_hat_norm : ‖v_hat‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv'_pos),
            inv_mul_cancel₀ hv'_pos.ne']
        have hv_hat_mem : v_hat ∈ P_op.range := P_op.range.smul_mem _ hv'_mem
        have hPv_hat : P_op v_hat = v_hat := (hmem_iff v_hat).mp hv_hat_mem
        have huv_hat_inner : ⟪u_hat, v_hat⟫_ℝ = 0 :=
          Submodule.inner_left_of_mem_orthogonal hv_hat_mem hu_hat_orth
        set s : ℝ := Real.sqrt (‖v'‖ ^ 2 + 1)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
        have hs_sq : s ^ 2 = ‖v'‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
        set w : H := (‖v'‖ / s) • u_hat + (1 / s) • v_hat
        have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
          have h1 : ‖(‖v'‖ / s) • u_hat‖ = ‖v'‖ / s := by
            rw [norm_smul, hu_hat_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h2 : ‖(1 / s) • v_hat‖ = 1 / s := by
            rw [norm_smul, hv_hat_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
          rw [norm_add_sq_real, inner_smul_left, inner_smul_right, huv_hat_inner, mul_zero,
            mul_zero, mul_zero, add_zero, h1, h2]
          have h3 : (‖v'‖ / s) ^ 2 + (1 / s) ^ 2 = (‖v'‖ ^ 2 + 1) / s ^ 2 := by ring
          rw [h3, hs_sq, div_self (by positivity)]
        have hPw : P_op w = s • v_hat := by
          have hv'_as_hat : v' = ‖v'‖ • v_hat := by
            simp [v_hat, smul_smul, mul_inv_cancel₀ hv'_pos.ne']
          have hadd : P_op w = (‖v'‖ / s) • P_op u_hat + (1 / s) • P_op v_hat := by
            simp only [w, map_add, map_smul]
          rw [hadd, hPv_hat]
          change (‖v'‖ / s) • v' + (1 / s) • v_hat = s • v_hat
          have hadd_smul : (‖v'‖ / s) • (‖v'‖ • v_hat) + (1 / s) • v_hat =
              ((‖v'‖ / s) * ‖v'‖ + 1 / s) • v_hat := by
            rw [smul_smul, ← add_smul]
          have hcoeff : (‖v'‖ / s) * ‖v'‖ + 1 / s = s := by
            have : (‖v'‖ / s) * ‖v'‖ + 1 / s = (‖v'‖ ^ 2 + 1) / s := by ring
            rw [this, ← hs_sq, sq, mul_div_cancel_right₀ _ hs_pos.ne']
          calc (‖v'‖ / s) • v' + (1 / s) • v_hat
              = (‖v'‖ / s) • (‖v'‖ • v_hat) + (1 / s) • v_hat := by
                conv_lhs => arg 1; arg 2; rw [hv'_as_hat]
            _ = ((‖v'‖ / s) * ‖v'‖ + 1 / s) • v_hat := hadd_smul
            _ = s • v_hat := by rw [hcoeff]
        have hPw_sq : ‖P_op w‖ ^ 2 = 1 + ‖v'‖ ^ 2 := by
          rw [hPw, norm_smul, hv_hat_norm, mul_one, Real.norm_eq_abs, abs_of_pos hs_pos, hs_sq]
          ring
        have hPw_le : ‖P_op w‖ ^ 2 ≤ ‖P_op‖ ^ 2 := by
          have h1 : ‖P_op w‖ ≤ ‖P_op‖ * ‖w‖ := P_op.le_opNorm w
          have h2 : ‖P_op w‖ ^ 2 ≤ (‖P_op‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          rwa [mul_pow, hw_norm_sq, mul_one] at h2
        linarith
    have hz_le_sq : ‖z‖ ^ 2 ≤ (‖P_op‖ * ‖x‖) ^ 2 := by
      rw [hz_factor, mul_pow]
      calc (1 + ‖v'‖ ^ 2) * ‖u‖ ^ 2 ≤ ‖P_op‖ ^ 2 * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hfactor_le (sq_nonneg _)
        _ ≤ ‖P_op‖ ^ 2 * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hx_ge_u (sq_nonneg _)
    nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg P_op) (norm_nonneg x),
      sq_nonneg (‖P_op‖ * ‖x‖ - ‖z‖)]

end HilbertProjection

section GlobalErrorBound

variable {P_tilde Q_tilde U_tilde V_tilde : Type*}
  [NormedAddCommGroup P_tilde] [InnerProductSpace ℝ P_tilde] [CompleteSpace P_tilde]
  [NormedAddCommGroup Q_tilde] [InnerProductSpace ℝ Q_tilde] [CompleteSpace Q_tilde]
  [NormedAddCommGroup U_tilde] [InnerProductSpace ℝ U_tilde] [CompleteSpace U_tilde]
  [NormedAddCommGroup V_tilde] [InnerProductSpace ℝ V_tilde] [CompleteSpace V_tilde]

omit [CompleteSpace P_tilde] [CompleteSpace U_tilde] in
/-- Canonical isometric embedding of `WithLp 2 (P × U)` into `WithLp 2 (P_tilde × U_tilde)` for
submodules `P ≤ P_tilde` and `U ≤ U_tilde`. -/
def embedW (P : Submodule ℝ P_tilde) (U : Submodule ℝ U_tilde) :
    WithLp 2 (P × U) →ₗᵢ[ℝ] WithLp 2 (P_tilde × U_tilde) :=
  LinearIsometry.withLpProdMap 2 P.subtypeₗᵢ U.subtypeₗᵢ

omit [CompleteSpace P_tilde] [CompleteSpace U_tilde] in
/-- Definitional unfolding of `embedW`. -/
lemma embedW_def (P : Submodule ℝ P_tilde) (U : Submodule ℝ U_tilde) :
    embedW P U = LinearIsometry.withLpProdMap 2 P.subtypeₗᵢ U.subtypeₗᵢ := by rfl

omit [CompleteSpace Q_tilde] [CompleteSpace V_tilde] in
/-- Canonical isometric embedding of `WithLp 2 (Q × V)` into `WithLp 2 (Q_tilde × V_tilde)` for
submodules `Q ≤ Q_tilde` and `V ≤ V_tilde`. -/
def embedZ (Q : Submodule ℝ Q_tilde) (V : Submodule ℝ V_tilde) :
    WithLp 2 (Q × V) →ₗᵢ[ℝ] WithLp 2 (Q_tilde × V_tilde) :=
  LinearIsometry.withLpProdMap 2 Q.subtypeₗᵢ V.subtypeₗᵢ

omit [CompleteSpace Q_tilde] [CompleteSpace V_tilde] in
/-- Definitional unfolding of `embedZ`. -/
lemma embedZ_def (Q : Submodule ℝ Q_tilde) (V : Submodule ℝ V_tilde) :
    embedZ Q V = LinearIsometry.withLpProdMap 2 Q.subtypeₗᵢ V.subtypeₗᵢ := by rfl

omit [CompleteSpace P_tilde] [CompleteSpace U_tilde] in
/-- Evaluation of `embedW`. -/
@[simp]
lemma embedW_apply (P : Submodule ℝ P_tilde) (U : Submodule ℝ U_tilde)
    (w : WithLp 2 (P × U)) :
    embedW P U w = WithLp.toLp 2 ((w.fst : P_tilde), (w.snd : U_tilde)) := by
  simp [embedW_def]

omit [CompleteSpace Q_tilde] [CompleteSpace V_tilde] in
/-- Evaluation of `embedZ`. -/
@[simp]
lemma embedZ_apply (Q : Submodule ℝ Q_tilde) (V : Submodule ℝ V_tilde)
    (z : WithLp 2 (Q × V)) :
    embedZ Q V z = WithLp.toLp 2 ((z.fst : Q_tilde), (z.snd : V_tilde)) := by
  simp [embedZ_def]

omit [CompleteSpace P_tilde] [CompleteSpace Q_tilde] [CompleteSpace U_tilde]
  [CompleteSpace V_tilde] in
/-- **Existence and Uniqueness of the Discrete Asymmetric Saddle-Point Approximation.**
Under the finite-dimensionality, dimension-matching, and three subsystem inf–sup conditions on
`P × U` and `Q × V`, for every continuous linear functional
`F : StrongDual ℝ (WithLp 2 (Q_tilde × V_tilde))` there exists a unique discrete solution
`w : WithLp 2 (P × U)`. -/
theorem existsUnique_discrete_asymmetricSaddle
    (P : Submodule ℝ P_tilde) [FiniteDimensional ℝ P]
    (Q : Submodule ℝ Q_tilde) [FiniteDimensional ℝ Q]
    (U : Submodule ℝ U_tilde) [FiniteDimensional ℝ U]
    (V : Submodule ℝ V_tilde) [FiniteDimensional ℝ V]
    (hPQ : finrank ℝ P = finrank ℝ Q) (hUV : finrank ℝ U = finrank ℝ V)
    (a_tilde : P_tilde →L[ℝ] Q_tilde →L[ℝ] ℝ)
    (b_tilde : U_tilde →L[ℝ] Q_tilde →L[ℝ] ℝ)
    (d_tilde : P_tilde →L[ℝ] V_tilde →L[ℝ] ℝ)
    {α β δ : ℝ}
    (ha : ((a_tilde.bilinearComp P.subtypeL Q.subtypeL).bilinearComp
      (opD (d_tilde.bilinearComp P.subtypeL V.subtypeL)).ker.subtypeL
      (opB (b_tilde.bilinearComp U.subtypeL Q.subtypeL)).ker.subtypeL).SatisfiesInfSupWith α)
    (hb : (b_tilde.bilinearComp U.subtypeL Q.subtypeL).SatisfiesInfSupWith β)
    (hd : (d_tilde.bilinearComp P.subtypeL V.subtypeL).flip.SatisfiesInfSupWith δ)
    (F : StrongDual ℝ (WithLp 2 (Q_tilde × V_tilde))) :
    ∃! w : WithLp 2 (P × U), ∀ z : WithLp 2 (Q × V),
      asymmetricSaddleForm
        (a_tilde.bilinearComp P.subtypeL Q.subtypeL)
        (b_tilde.bilinearComp U.subtypeL Q.subtypeL)
        (d_tilde.bilinearComp P.subtypeL V.subtypeL) w z =
        F (embedZ Q V z) := by
  let a := a_tilde.bilinearComp P.subtypeL Q.subtypeL
  let b := b_tilde.bilinearComp U.subtypeL Q.subtypeL
  let d := d_tilde.bilinearComp P.subtypeL V.subtypeL
  have hcoerc := asymmetricSaddleForm_satisfiesInfSupWith a b d ha hb hd
  have hdim_sum : finrank ℝ (WithLp 2 (P × U)) = finrank ℝ (WithLp 2 (Q × V)) := by
    have h1 : finrank ℝ (WithLp 2 (P × U)) = finrank ℝ P + finrank ℝ U := by
      rw [(WithLp.linearEquiv 2 ℝ (P × U)).finrank_eq, Module.finrank_prod]
    have h2 : finrank ℝ (WithLp 2 (Q × V)) = finrank ℝ Q + finrank ℝ V := by
      rw [(WithLp.linearEquiv 2 ℝ (Q × V)).finrank_eq, Module.finrank_prod]
    linarith [hPQ, hUV]
  have hnd : (asymmetricSaddleForm a b d).IsAdjointNondegenerate :=
    (asymmetricSaddleForm a b d).isAdjointNondegenerate_of_finrank_eq hcoerc hdim_sum
  let F_h : StrongDual ℝ (WithLp 2 (Q × V)) :=
    F.comp (embedZ Q V).toContinuousLinearMap
  exact (asymmetricSaddleForm a b d).existsUnique_of_satisfiesInfSupWith hcoerc hnd F_h

omit [CompleteSpace Q_tilde] [CompleteSpace V_tilde] in
/-- **Global Quasi-Optimal Error Bound for Asymmetric Saddle-Point Problems.** When `P × U` is
nontrivial and satisfies the discrete dimension and three inf–sup conditions, the conforming
approximation `w : WithLp 2 (P × U)` of `w_tilde : WithLp 2 (P_tilde × U_tilde)` satisfies
`‖w_tilde - embedW P U w‖ ≤ γ⁻¹ * ‖c_tilde‖ * Metric.infDist w_tilde (Set.range (embedW P U))`. -/
theorem global_asymmetricSaddle_error_bound
    (P : Submodule ℝ P_tilde) [FiniteDimensional ℝ P]
    (Q : Submodule ℝ Q_tilde) [FiniteDimensional ℝ Q]
    (U : Submodule ℝ U_tilde) [FiniteDimensional ℝ U]
    (V : Submodule ℝ V_tilde) [FiniteDimensional ℝ V]
    [Nontrivial (WithLp 2 (P × U))]
    (hPQ : finrank ℝ P = finrank ℝ Q) (hUV : finrank ℝ U = finrank ℝ V)
    (a_tilde : P_tilde →L[ℝ] Q_tilde →L[ℝ] ℝ)
    (b_tilde : U_tilde →L[ℝ] Q_tilde →L[ℝ] ℝ)
    (d_tilde : P_tilde →L[ℝ] V_tilde →L[ℝ] ℝ)
    {α β δ : ℝ}
    (ha : ((a_tilde.bilinearComp P.subtypeL Q.subtypeL).bilinearComp
      (opD (d_tilde.bilinearComp P.subtypeL V.subtypeL)).ker.subtypeL
      (opB (b_tilde.bilinearComp U.subtypeL Q.subtypeL)).ker.subtypeL).SatisfiesInfSupWith α)
    (hb : (b_tilde.bilinearComp U.subtypeL Q.subtypeL).SatisfiesInfSupWith β)
    (hd : (d_tilde.bilinearComp P.subtypeL V.subtypeL).flip.SatisfiesInfSupWith δ)
    (w_tilde : WithLp 2 (P_tilde × U_tilde)) (w : WithLp 2 (P × U))
    (hgal : ∀ z : WithLp 2 (Q × V),
      asymmetricSaddleForm
        (a_tilde.bilinearComp P.subtypeL Q.subtypeL)
        (b_tilde.bilinearComp U.subtypeL Q.subtypeL)
        (d_tilde.bilinearComp P.subtypeL V.subtypeL) w z =
        asymmetricSaddleForm a_tilde b_tilde d_tilde w_tilde (embedZ Q V z)) :
    ‖w_tilde - embedW P U w‖ ≤
      (gammaConst ‖a_tilde.bilinearComp P.subtypeL Q.subtypeL‖ α β δ)⁻¹ *
        ‖asymmetricSaddleForm a_tilde b_tilde d_tilde‖ *
        Metric.infDist w_tilde (Set.range (embedW P U)) := by
  let a := a_tilde.bilinearComp P.subtypeL Q.subtypeL
  let b := b_tilde.bilinearComp U.subtypeL Q.subtypeL
  let d := d_tilde.bilinearComp P.subtypeL V.subtypeL
  let c_h := asymmetricSaddleForm a b d
  let c_tilde := asymmetricSaddleForm a_tilde b_tilde d_tilde
  set γ := gammaConst ‖a‖ α β δ
  have hcoerc : c_h.SatisfiesInfSupWith γ :=
    asymmetricSaddleForm_satisfiesInfSupWith a b d ha hb hd
  have hdim_sum : finrank ℝ (WithLp 2 (P × U)) = finrank ℝ (WithLp 2 (Q × V)) := by
    have h1 : finrank ℝ (WithLp 2 (P × U)) = finrank ℝ P + finrank ℝ U := by
      rw [(WithLp.linearEquiv 2 ℝ (P × U)).finrank_eq, Module.finrank_prod]
    have h2 : finrank ℝ (WithLp 2 (Q × V)) = finrank ℝ Q + finrank ℝ V := by
      rw [(WithLp.linearEquiv 2 ℝ (Q × V)).finrank_eq, Module.finrank_prod]
    linarith [hPQ, hUV]
  have hnd : c_h.IsAdjointNondegenerate :=
    c_h.isAdjointNondegenerate_of_finrank_eq hcoerc hdim_sum
  let eqv := c_h.necasBabuskaEquiv hcoerc hnd
  let restrictZ : WithLp 2 (P_tilde × U_tilde) →L[ℝ] StrongDual ℝ (WithLp 2 (Q × V)) :=
    c_tilde.bilinearComp (ContinuousLinearMap.id ℝ (WithLp 2 (P_tilde × U_tilde)))
      (embedZ Q V).toContinuousLinearMap
  let P_op : WithLp 2 (P_tilde × U_tilde) →L[ℝ] WithLp 2 (P_tilde × U_tilde) :=
    (embedW P U).toContinuousLinearMap.comp (eqv.symm.toContinuousLinearMap.comp restrictZ)
  have hP_op_apply (x : WithLp 2 (P_tilde × U_tilde)) :
      P_op x = embedW P U (eqv.symm (restrictZ x)) := rfl
  have hP_range : P_op.range = LinearMap.range (embedW P U).toLinearMap := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨eqv.symm (restrictZ x), rfl⟩
    · rintro _ ⟨y, rfl⟩
      refine ⟨embedW P U y, ?_⟩
      change P_op (embedW P U y) = embedW P U y
      rw [hP_op_apply]
      congr 1
      symm
      refine c_h.eq_necasBabuskaEquiv_symm hcoerc hnd fun z ↦ ?_
      change c_h y z = c_tilde (embedW P U y) (embedZ Q V z)
      simp [c_h, c_tilde, a, b, d]
  have hidem : P_op.comp P_op = P_op := by
    ext x
    have hmem : P_op x ∈ LinearMap.range (embedW P U).toLinearMap := hP_range ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hmem
    have hy' : embedW P U y = P_op x := hy
    have h2 : P_op (embedW P U y) = embedW P U y := by
      rw [hP_op_apply]
      congr 1
      symm
      refine c_h.eq_necasBabuskaEquiv_symm hcoerc hnd fun z ↦ ?_
      change c_h y z = c_tilde (embedW P U y) (embedZ Q V z)
      simp [c_h, c_tilde, a, b, d]
    rw [ContinuousLinearMap.comp_apply, ← hy', h2]
  have hw_eq : P_op w_tilde = embedW P U w := by
    rw [hP_op_apply]
    congr 1
    symm
    refine c_h.eq_necasBabuskaEquiv_symm hcoerc hnd fun z ↦ ?_
    exact hgal z
  have hP_norm : ‖P_op‖ ≤ γ⁻¹ * ‖c_tilde‖ := by
    refine P_op.opNorm_le_bound (mul_nonneg (inv_nonneg.mpr hcoerc.pos.le) (norm_nonneg c_tilde))
      fun x ↦ ?_
    have hnorm_emb : ‖P_op x‖ = ‖eqv.symm (restrictZ x)‖ := (embedW P U).norm_map _
    have h1 := c_h.norm_necasBabuskaEquiv_symm_apply_le hcoerc hnd (restrictZ x)
    have h2 : ‖restrictZ x‖ ≤ ‖c_tilde‖ * ‖x‖ := by
      refine (restrictZ x).opNorm_le_bound (mul_nonneg (norm_nonneg c_tilde) (norm_nonneg x))
        fun z ↦ ?_
      change ‖c_tilde x (embedZ Q V z)‖ ≤ ‖c_tilde‖ * ‖x‖ * ‖z‖
      calc ‖c_tilde x (embedZ Q V z)‖ ≤ ‖c_tilde‖ * ‖x‖ * ‖embedZ Q V z‖ :=
            c_tilde.le_opNorm₂ x (embedZ Q V z)
        _ = ‖c_tilde‖ * ‖x‖ * ‖z‖ := by rw [(embedZ Q V).norm_map z]
    rw [hnorm_emb]
    calc ‖eqv.symm (restrictZ x)‖ ≤ ‖restrictZ x‖ / γ := h1
      _ = γ⁻¹ * ‖restrictZ x‖ := div_eq_inv_mul _ _
      _ ≤ γ⁻¹ * (‖c_tilde‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hcoerc.pos.le)
      _ = γ⁻¹ * ‖c_tilde‖ * ‖x‖ := by ring
  have hnt_range : Nontrivial P_op.range := by
    rw [hP_range]
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : WithLp 2 (P × U))
    refine ⟨⟨embedW P U w₀, ⟨w₀, rfl⟩⟩, 0, fun h ↦ hw₀ ((embedW P U).injective ?_)⟩
    simpa using congrArg Subtype.val h
  have hC_pos : 0 < γ⁻¹ * ‖c_tilde‖ := by
    have hpos_c : 0 < ‖c_tilde‖ := by
      obtain ⟨w₀, hw₀⟩ := exists_ne (0 : WithLp 2 (P × U))
      have hpos_w₀ : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
      have hch_pos : 0 < ‖c_h w₀‖ :=
        lt_of_lt_of_le (mul_pos hcoerc.pos hpos_w₀) (hcoerc.mul_norm_le w₀)
      have hle_ct : ‖c_h w₀‖ ≤ ‖c_tilde‖ * ‖w₀‖ := by
        refine (c_h w₀).opNorm_le_bound (mul_nonneg (norm_nonneg c_tilde) (norm_nonneg w₀))
          fun z ↦ ?_
        have hch_eq : c_h w₀ z = c_tilde (embedW P U w₀) (embedZ Q V z) := by
          simp [c_h, c_tilde, a, b, d]
        rw [hch_eq]
        calc ‖c_tilde (embedW P U w₀) (embedZ Q V z)‖
            ≤ ‖c_tilde‖ * ‖embedW P U w₀‖ * ‖embedZ Q V z‖ := c_tilde.le_opNorm₂ _ _
          _ = ‖c_tilde‖ * ‖w₀‖ * ‖z‖ := by
              rw [(embedW P U).norm_map, (embedZ Q V).norm_map]
      nlinarith
    exact mul_pos (inv_pos.mpr hcoerc.pos) hpos_c
  rw [← div_le_iff₀' hC_pos]
  refine (Metric.le_infDist ⟨embedW P U 0, Set.mem_range.mpr ⟨0, rfl⟩⟩).mpr ?_
  rintro _ ⟨r, rfl⟩
  rw [dist_eq_norm, div_le_iff₀' hC_pos]
  have hdecomp :
      w_tilde - embedW P U w = (w_tilde - embedW P U r) - P_op (w_tilde - embedW P U r) := by
    have hPr : P_op (embedW P U r) = embedW P U r := by
      rw [hP_op_apply]
      congr 1
      symm
      refine c_h.eq_necasBabuskaEquiv_symm hcoerc hnd fun z ↦ ?_
      change c_h r z = c_tilde (embedW P U r) (embedZ Q V z)
      simp [c_h, c_tilde, a, b, d]
    rw [map_sub, hPr, hw_eq]
    abel
  rw [hdecomp]
  calc ‖(w_tilde - embedW P U r) - P_op (w_tilde - embedW P U r)‖
      ≤ ‖P_op‖ * ‖w_tilde - embedW P U r‖ :=
        norm_id_sub_proj_le_norm_proj P_op hidem hnt_range _
    _ ≤ (γ⁻¹ * ‖c_tilde‖) * ‖w_tilde - embedW P U r‖ :=
        mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)

end GlobalErrorBound

section SymmetricSpecialization

/-- Auxiliary parameter `λ = √((‖a‖ + β) ^ 2 + α ^ 2)` in the symmetric specialization. -/
def symmetricLambdaConst (normA α β : ℝ) : ℝ :=
  Real.sqrt ((normA + β) ^ 2 + α ^ 2)

/-- Definitional unfolding of `symmetricLambdaConst`. -/
lemma symmetricLambdaConst_def (normA α β : ℝ) :
    symmetricLambdaConst normA α β = Real.sqrt ((normA + β) ^ 2 + α ^ 2) := by rfl

/-- Symmetric weak-coercivity constant
`γ = α * β ^ 2 / √((α * β + λ * ‖a‖) ^ 2 + λ ^ 2 * β ^ 2)`. -/
def symmetricGammaConst (normA α β : ℝ) : ℝ :=
  let lam := symmetricLambdaConst normA α β
  α * β ^ 2 / Real.sqrt ((α * β + lam * normA) ^ 2 + lam ^ 2 * β ^ 2)

/-- Definitional unfolding of `symmetricGammaConst`. -/
lemma symmetricGammaConst_def (normA α β : ℝ) :
    symmetricGammaConst normA α β =
      let lam := symmetricLambdaConst normA α β
      α * β ^ 2 / Real.sqrt ((α * β + lam * normA) ^ 2 + lam ^ 2 * β ^ 2) := by rfl

/-- Classical simplified symmetric bound `γ̄ = α * β ^ 2 / (‖a‖ ^ 2 + β ^ 2)`. -/
def symmetricGammaBar (normA α β : ℝ) : ℝ :=
  α * β ^ 2 / (normA ^ 2 + β ^ 2)

/-- Definitional unfolding of `symmetricGammaBar`. -/
lemma symmetricGammaBar_def (normA α β : ℝ) :
    symmetricGammaBar normA α β = α * β ^ 2 / (normA ^ 2 + β ^ 2) := by rfl

/-- When `δ = β`, `gammaConst normA α β β` simplifies to `symmetricGammaConst normA α β`. -/
theorem gammaConst_eq_symmetricGammaConst {normA α β : ℝ} (hA : 0 ≤ normA) (hα : 0 < α)
    (hβ : 0 < β) :
    gammaConst normA α β β = symmetricGammaConst normA α β := by
  set lam := symmetricLambdaConst normA α β
  have hlam_pos : 0 < lam := by
    rw [show lam = symmetricLambdaConst normA α β from rfl, symmetricLambdaConst_def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hlam_sq : lam ^ 2 = (normA + β) ^ 2 + α ^ 2 := by
    rw [show lam = symmetricLambdaConst normA α β from rfl, symmetricLambdaConst_def]
    exact Real.sq_sqrt (by positivity)
  have hν_eq : nuConst normA α β = α * β / lam := nuConst_def normA α β
  rw [gammaConst_def, hν_eq, symmetricGammaConst_def]
  change β * (α * β / lam) / Real.sqrt ((α * β / lam + normA) ^ 2 + β ^ 2) =
    α * β ^ 2 / Real.sqrt ((α * β + lam * normA) ^ 2 + lam ^ 2 * β ^ 2)
  have hden_eq :
      lam * Real.sqrt ((α * β / lam + normA) ^ 2 + β ^ 2) =
        Real.sqrt ((α * β + lam * normA) ^ 2 + lam ^ 2 * β ^ 2) := by
    have hmul : lam ^ 2 * ((α * β / lam + normA) ^ 2 + β ^ 2) =
        (α * β + lam * normA) ^ 2 + lam ^ 2 * β ^ 2 := by
      field_simp [hlam_pos.ne']
    rw [show lam * Real.sqrt ((α * β / lam + normA) ^ 2 + β ^ 2) =
        Real.sqrt (lam ^ 2) * Real.sqrt ((α * β / lam + normA) ^ 2 + β ^ 2) by
      rw [Real.sqrt_sq hlam_pos.le]]
    rw [← Real.sqrt_mul (sq_nonneg lam)]
    exact congrArg Real.sqrt hmul
  rw [← hden_eq]
  field_simp [hlam_pos.ne']

/-- Strict inequality `symmetricGammaConst normA α β < symmetricGammaBar normA α β` for
`0 ≤ normA`, `0 < α`, and `0 < β`. -/
theorem symmetricGammaConst_lt_symmetricGammaBar {normA α β : ℝ} (hA : 0 ≤ normA) (hα : 0 < α)
    (hβ : 0 < β) :
    symmetricGammaConst normA α β < symmetricGammaBar normA α β := by
  set lam := symmetricLambdaConst normA α β
  have hlam_pos : 0 < lam := by
    rw [show lam = symmetricLambdaConst normA α β from rfl, symmetricLambdaConst_def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hlam_sq : lam ^ 2 = (normA + β) ^ 2 + α ^ 2 := by
    rw [show lam = symmetricLambdaConst normA α β from rfl, symmetricLambdaConst_def]
    exact Real.sq_sqrt (by positivity)
  have hlam_gt : normA ^ 2 + β ^ 2 < lam ^ 2 := by
    nlinarith [sq_pos_of_pos hα, mul_nonneg hA hβ.le]
  have hden_sq :
      (normA ^ 2 + β ^ 2) ^ 2 < (α * β + lam * normA) ^ 2 + lam ^ 2 * β ^ 2 := by
    have h1 : 0 < α * β := mul_pos hα hβ
    have h2 : 0 ≤ lam * normA := mul_nonneg hlam_pos.le hA
    have h3 : (lam * normA) ^ 2 < (α * β + lam * normA) ^ 2 := by nlinarith
    have h4 : lam ^ 2 * (normA ^ 2 + β ^ 2) = (lam * normA) ^ 2 + lam ^ 2 * β ^ 2 := by ring
    have h5 : (normA ^ 2 + β ^ 2) ^ 2 < lam ^ 2 * (normA ^ 2 + β ^ 2) := by
      rw [sq]
      exact mul_lt_mul_of_pos_right hlam_gt (by positivity)
    linarith
  have hden_lt :
      normA ^ 2 + β ^ 2 < Real.sqrt ((α * β + lam * normA) ^ 2 + lam ^ 2 * β ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ normA ^ 2 + β ^ 2)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hden_sq
  rw [symmetricGammaConst_def, symmetricGammaBar_def]
  exact div_lt_div_of_pos_left (mul_pos hα (sq_pos_of_pos hβ)) (by positivity) hden_lt

end SymmetricSpecialization

section SubspaceGap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The subspace gap (sine of the angle)
`Γ(W₁, W₂) = sup_{w₁ ∈ W₁, ‖w₁‖ = 1} inf_{w₂ ∈ W₂} ‖w₁ - w₂‖`. -/
def subspaceGap (W₁ W₂ : Submodule ℝ E) : ℝ :=
  sSup ((fun w₁ : {w₁ : W₁ // ‖(w₁ : E)‖ = 1} ↦
    Metric.infDist (w₁ : E) (W₂ : Set E)) '' Set.univ)

/-- Definitional unfolding of `subspaceGap`. -/
lemma subspaceGap_def (W₁ W₂ : Submodule ℝ E) :
    subspaceGap W₁ W₂ =
      sSup ((fun w₁ : {w₁ : W₁ // ‖(w₁ : E)‖ = 1} ↦
        Metric.infDist (w₁ : E) (W₂ : Set E)) '' Set.univ) := by rfl

private lemma bddAbove_subspaceGap_set (W₁ W₂ : Submodule ℝ E) :
    BddAbove ((fun w₁ : {w₁ : W₁ // ‖(w₁ : E)‖ = 1} ↦
      Metric.infDist (w₁ : E) (W₂ : Set E)) '' Set.univ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨w₁, -, rfl⟩
  calc Metric.infDist (w₁ : E) (W₂ : Set E) ≤ dist (w₁ : E) (0 : E) :=
        Metric.infDist_le_dist_of_mem W₂.zero_mem
    _ = ‖(w₁ : E)‖ := dist_zero_right _
    _ = 1 := w₁.2

/-- Nonnegativity of `subspaceGap`. -/
theorem subspaceGap_nonneg (W₁ W₂ : Submodule ℝ E) : 0 ≤ subspaceGap W₁ W₂ := by
  rw [subspaceGap_def]
  by_cases hne : ((fun w₁ : {w₁ : W₁ // ‖(w₁ : E)‖ = 1} ↦
      Metric.infDist (w₁ : E) (W₂ : Set E)) '' Set.univ).Nonempty
  · obtain ⟨_, ⟨w₁, -, rfl⟩⟩ := hne
    exact le_trans Metric.infDist_nonneg
      (le_csSup (bddAbove_subspaceGap_set W₁ W₂) ⟨w₁, Set.mem_univ _, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Upper bound `subspaceGap W₁ W₂ ≤ 1`. -/
theorem subspaceGap_le_one (W₁ W₂ : Submodule ℝ E) : subspaceGap W₁ W₂ ≤ 1 := by
  rw [subspaceGap_def]
  by_cases hne : ((fun w₁ : {w₁ : W₁ // ‖(w₁ : E)‖ = 1} ↦
      Metric.infDist (w₁ : E) (W₂ : Set E)) '' Set.univ).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨w₁, -, rfl⟩
    calc Metric.infDist (w₁ : E) (W₂ : Set E) ≤ dist (w₁ : E) (0 : E) :=
          Metric.infDist_le_dist_of_mem W₂.zero_mem
      _ = ‖(w₁ : E)‖ := dist_zero_right _
      _ = 1 := w₁.2
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- If `W₁ ≤ W₂`, then `subspaceGap W₁ W₂ = 0`. -/
theorem subspaceGap_eq_zero_of_le {W₁ W₂ : Submodule ℝ E} (hle : W₁ ≤ W₂) :
    subspaceGap W₁ W₂ = 0 := by
  refine le_antisymm ?_ (subspaceGap_nonneg W₁ W₂)
  rw [subspaceGap_def]
  by_cases hne : ((fun w₁ : {w₁ : W₁ // ‖(w₁ : E)‖ = 1} ↦
      Metric.infDist (w₁ : E) (W₂ : Set E)) '' Set.univ).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨w₁, -, rfl⟩
    have hmem : (w₁ : E) ∈ (W₂ : Set E) := hle w₁.1.2
    dsimp only
    rw [Metric.infDist_zero_of_mem hmem]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Pointwise distance bound `Metric.infDist w₁ W₂ ≤ subspaceGap W₁ W₂ * ‖w₁‖` for `w₁ ∈ W₁`. -/
theorem infDist_le_subspaceGap_mul_norm {W₁ W₂ : Submodule ℝ E} {w₁ : E} (hw₁ : w₁ ∈ W₁) :
    Metric.infDist w₁ (W₂ : Set E) ≤ subspaceGap W₁ W₂ * ‖w₁‖ := by
  rcases eq_or_ne w₁ 0 with rfl | hne
  · rw [Metric.infDist_zero_of_mem W₂.zero_mem, norm_zero, mul_zero]
  · have hpos : 0 < ‖w₁‖ := norm_pos_iff.mpr hne
    let u : {u : W₁ // ‖(u : E)‖ = 1} :=
      ⟨⟨‖w₁‖⁻¹ • w₁, W₁.smul_mem _ hw₁⟩, by
        change ‖‖w₁‖⁻¹ • w₁‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
    have hu_le : Metric.infDist (u : E) (W₂ : Set E) ≤ subspaceGap W₁ W₂ :=
      le_csSup (bddAbove_subspaceGap_set W₁ W₂) ⟨u, Set.mem_univ _, rfl⟩
    have hscale :
        Metric.infDist w₁ (W₂ : Set E) ≤ ‖w₁‖ * Metric.infDist (u : E) (W₂ : Set E) := by
      rw [← div_le_iff₀' hpos]
      refine (Metric.le_infDist ⟨0, W₂.zero_mem⟩).mpr fun w₂ hw₂ ↦ ?_
      rw [div_le_iff₀' hpos]
      have hdist_mem : Metric.infDist w₁ (W₂ : Set E) ≤ dist w₁ (‖w₁‖ • w₂) :=
        Metric.infDist_le_dist_of_mem (W₂.smul_mem ‖w₁‖ hw₂)
      have hdist : dist w₁ (‖w₁‖ • w₂) = ‖w₁‖ * dist (u : E) w₂ := by
        rw [dist_eq_norm, dist_eq_norm]
        have heq : w₁ - ‖w₁‖ • w₂ = ‖w₁‖ • ((u : E) - w₂) := by
          change w₁ - ‖w₁‖ • w₂ = ‖w₁‖ • (‖w₁‖⁻¹ • w₁ - w₂)
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      linarith [hdist_mem, hdist]
    calc Metric.infDist w₁ (W₂ : Set E)
        ≤ ‖w₁‖ * Metric.infDist (u : E) (W₂ : Set E) := hscale
      _ ≤ ‖w₁‖ * subspaceGap W₁ W₂ := mul_le_mul_of_nonneg_left hu_le hpos.le
      _ = subspaceGap W₁ W₂ * ‖w₁‖ := mul_comm _ _

end SubspaceGap

section ComponentwiseErrorBounds

variable {P_tilde Q_tilde U_tilde V_tilde : Type*}
  [NormedAddCommGroup P_tilde] [InnerProductSpace ℝ P_tilde]
  [NormedAddCommGroup Q_tilde] [InnerProductSpace ℝ Q_tilde]
  [NormedAddCommGroup U_tilde] [InnerProductSpace ℝ U_tilde] [CompleteSpace U_tilde]
  [NormedAddCommGroup V_tilde] [InnerProductSpace ℝ V_tilde]

/-- **Componentwise Primal Error Bound for Asymmetric Saddle-Point Problems.**
In the conforming setting where `(p_tilde, u_tilde)` solves the continuous problem and
`(p, u) : P × U` solves the discrete problem, the primal error `‖p_tilde - p‖` is bounded by
`(1 + ‖a_tilde‖ / α) * (1 + ‖d_tilde‖ / δ) * infDist p_tilde P +`
`(‖b_tilde‖ / α) * Γ(S, S_tilde) * infDist u_tilde U`,
where `S = ker (opB b_h)` and `S_tilde = ker (opB b_tilde)`. -/
theorem primal_asymmetricSaddle_error_bound
    (P : Submodule ℝ P_tilde) [FiniteDimensional ℝ P]
    (Q : Submodule ℝ Q_tilde)
    (U : Submodule ℝ U_tilde) [FiniteDimensional ℝ U]
    (V : Submodule ℝ V_tilde) [FiniteDimensional ℝ V]
    (a_tilde : P_tilde →L[ℝ] Q_tilde →L[ℝ] ℝ)
    (b_tilde : U_tilde →L[ℝ] Q_tilde →L[ℝ] ℝ)
    (d_tilde : P_tilde →L[ℝ] V_tilde →L[ℝ] ℝ)
    {α δ : ℝ}
    (ha : ((a_tilde.bilinearComp P.subtypeL Q.subtypeL).bilinearComp
      (opD (d_tilde.bilinearComp P.subtypeL V.subtypeL)).ker.subtypeL
      (opB (b_tilde.bilinearComp U.subtypeL Q.subtypeL)).ker.subtypeL).SatisfiesInfSupWith α)
    (hd : (d_tilde.bilinearComp P.subtypeL V.subtypeL).flip.SatisfiesInfSupWith δ)
    (p_tilde : P_tilde) (u_tilde : U_tilde) (p : P) (u : U)
    (hgal_q : ∀ q : Q,
      a_tilde (p_tilde - (p : P_tilde)) (q : Q_tilde) +
        b_tilde (u_tilde - (u : U_tilde)) (q : Q_tilde) = 0)
    (hgal_v : ∀ v : V, d_tilde (p_tilde - (p : P_tilde)) (v : V_tilde) = 0) :
    ‖p_tilde - (p : P_tilde)‖ ≤
      (1 + ‖a_tilde‖ / α) * (1 + ‖d_tilde‖ / δ) * Metric.infDist p_tilde (P : Set P_tilde) +
        (‖b_tilde‖ / α) *
          subspaceGap
            ((opB (b_tilde.bilinearComp U.subtypeL Q.subtypeL)).ker.map Q.subtype)
            (opB b_tilde).ker *
          Metric.infDist u_tilde (U : Set U_tilde) := by
  let a := a_tilde.bilinearComp P.subtypeL Q.subtypeL
  let b := b_tilde.bilinearComp U.subtypeL Q.subtypeL
  let d := d_tilde.bilinearComp P.subtypeL V.subtypeL
  let R : Submodule ℝ P := (opD d).ker
  let S : Submodule ℝ Q := (opB b).ker
  let S_tilde : Submodule ℝ Q_tilde := (opB b_tilde).ker
  have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  have : CompleteSpace Rᗮ := FiniteDimensional.completeSpace ℝ Rᗮ
  have hDm_infSup : ∀ m : Rᗮ, δ * ‖m‖ ≤ ‖opD d m.1‖ := by
    intro m
    have hadj_bound : ∀ v : V, δ * ‖v‖ ≤ ‖(opD d).adjoint v‖ := fun v ↦ by
      rw [norm_adjoint_opD_apply]
      exact hd.mul_norm_le v
    have hm_orth : (m : P) ∈ (opD d).adjoint.adjoint.kerᗮ := by
      rw [ContinuousLinearMap.adjoint_adjoint]
      exact m.2
    have h := adjoint_infSup_on_ker_adjoint_orth (opD d).adjoint hadj_bound hm_orth
    rw [ContinuousLinearMap.adjoint_adjoint] at h
    exact h
  let d_orth : Rᗮ →L[ℝ] V →L[ℝ] ℝ := d.bilinearComp Rᗮ.subtypeL (ContinuousLinearMap.id ℝ V)
  have hd_orth_infSup : d_orth.SatisfiesInfSupWith δ := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨hd.pos, fun m ↦ ?_⟩
    have hnorm : ‖d_orth m‖ = ‖opD d m.1‖ := by
      have heq : opD d m.1 = (InnerProductSpace.toDual ℝ V).symm (d_orth m) := by
        refine ext_inner_left ℝ fun v ↦ ?_
        rw [real_inner_comm, inner_opD_eq]
        rw [real_inner_comm]
        exact (InnerProductSpace.toDual_symm_apply (y := d_orth m) (x := v)).symm
      rw [heq, (InnerProductSpace.toDual ℝ V).symm.norm_map]
    rw [hnorm]
    exact hDm_infSup m
  have hd_orth_nd : d_orth.IsAdjointNondegenerate := by
    rw [ContinuousLinearMap.isAdjointNondegenerate_iff]
    intro v hv
    have hv_zero : δ * ‖v‖ ≤ 0 := by
      have h1 := hd.mul_norm_le v
      have hflip : d.flip v = 0 := by
        ext p₀
        have hp_decomp : R.starProjection p₀ + Rᗮ.starProjection p₀ = p₀ := by
          rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
        have hr_zero : d (R.starProjection p₀) v = 0 := by
          rw [← inner_opD_eq]
          have hker : opD d (R.starProjection p₀) = 0 :=
            LinearMap.mem_ker.mp (R.starProjection_apply_mem p₀)
          rw [hker, inner_zero_left]
        have hm_zero : d (Rᗮ.starProjection p₀) v = 0 :=
          hv ⟨Rᗮ.starProjection p₀, Rᗮ.starProjection_apply_mem p₀⟩
        change d p₀ v = 0
        rw [← hp_decomp, map_add, add_apply, hr_zero, hm_zero, add_zero]
      have h2 : ‖d.flip v‖ = 0 := by rw [hflip, norm_zero]
      change δ * ‖v‖ ≤ ‖d.flip v‖ at h1
      rwa [h2] at h1
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hv_zero hd.pos) (norm_nonneg v))
  let eqv_d := d_orth.necasBabuskaEquiv hd_orth_infSup hd_orth_nd
  have hpointwise (r₀ : P) (y : U) :
      ‖p_tilde - (p : P_tilde)‖ ≤
        (1 + ‖a_tilde‖ / α) * (1 + ‖d_tilde‖ / δ) * ‖p_tilde - (r₀ : P_tilde)‖ +
          (‖b_tilde‖ / α) * subspaceGap (S.map Q.subtype) S_tilde * ‖u_tilde - (y : U_tilde)‖ := by
    let ℓ_r0 : StrongDual ℝ V :=
      d_tilde.bilinearComp (ContinuousLinearMap.id ℝ P_tilde) V.subtypeL (p_tilde - (r₀ : P_tilde))
    let m₀ : Rᗮ := eqv_d.symm ℓ_r0
    have hm₀_norm : ‖m₀‖ ≤ (‖d_tilde‖ / δ) * ‖p_tilde - (r₀ : P_tilde)‖ := by
      have h1 := d_orth.norm_necasBabuskaEquiv_symm_apply_le hd_orth_infSup hd_orth_nd ℓ_r0
      have hℓ : ‖ℓ_r0‖ ≤ ‖d_tilde‖ * ‖p_tilde - (r₀ : P_tilde)‖ := by
        refine ℓ_r0.opNorm_le_bound (mul_nonneg (norm_nonneg d_tilde) (norm_nonneg _)) fun v ↦ ?_
        change ‖d_tilde (p_tilde - (r₀ : P_tilde)) (v : V_tilde)‖ ≤
          ‖d_tilde‖ * ‖p_tilde - (r₀ : P_tilde)‖ * ‖v‖
        calc ‖d_tilde (p_tilde - (r₀ : P_tilde)) (v : V_tilde)‖
            ≤ ‖d_tilde‖ * ‖p_tilde - (r₀ : P_tilde)‖ * ‖(v : V_tilde)‖ := d_tilde.le_opNorm₂ _ _
          _ = ‖d_tilde‖ * ‖p_tilde - (r₀ : P_tilde)‖ * ‖v‖ := rfl
      calc ‖m₀‖ ≤ ‖ℓ_r0‖ / δ := h1
        _ ≤ (‖d_tilde‖ * ‖p_tilde - (r₀ : P_tilde)‖) / δ :=
            div_le_div_of_nonneg_right hℓ hd.pos.le
        _ = (‖d_tilde‖ / δ) * ‖p_tilde - (r₀ : P_tilde)‖ := (div_mul_eq_mul_div _ _ _).symm
    let w_h : P := r₀ + (m₀ : P)
    have hwh_err : ‖p_tilde - (w_h : P_tilde)‖ ≤
        (1 + ‖d_tilde‖ / δ) * ‖p_tilde - (r₀ : P_tilde)‖ := by
      have heq : p_tilde - (w_h : P_tilde) = (p_tilde - (r₀ : P_tilde)) - (m₀ : P_tilde) := by
        simp [w_h]; abel
      rw [heq]
      calc ‖(p_tilde - (r₀ : P_tilde)) - (m₀ : P_tilde)‖
          ≤ ‖p_tilde - (r₀ : P_tilde)‖ + ‖(m₀ : P_tilde)‖ := norm_sub_le _ _
        _ = ‖p_tilde - (r₀ : P_tilde)‖ + ‖m₀‖ := rfl
        _ ≤ ‖p_tilde - (r₀ : P_tilde)‖ + (‖d_tilde‖ / δ) * ‖p_tilde - (r₀ : P_tilde)‖ := by gcongr
        _ = (1 + ‖d_tilde‖ / δ) * ‖p_tilde - (r₀ : P_tilde)‖ := by ring
    have hp_wh_ker : p - w_h ∈ R := by
      change opD d (p - w_h) = 0
      refine ext_inner_right ℝ fun v ↦ ?_
      have hm₀_eq : d m₀.1 v = d_tilde (p_tilde - (r₀ : P_tilde)) (v : V_tilde) :=
        d_orth.apply_necasBabuskaEquiv_symm hd_orth_infSup hd_orth_nd ℓ_r0 v
      have hp_eq : d p v = d_tilde p_tilde (v : V_tilde) := by
        have h1 := hgal_v v
        have h2 : d_tilde (p_tilde - (p : P_tilde)) (v : V_tilde) =
            d_tilde p_tilde (v : V_tilde) - d p v := by
          rw [map_sub, sub_apply]
          rfl
        linarith
      have hwh_eq : d w_h v = d_tilde p_tilde (v : V_tilde) := by
        have hsub : d_tilde (p_tilde - (r₀ : P_tilde)) (v : V_tilde) =
            d_tilde p_tilde (v : V_tilde) - d r₀ v := by
          rw [map_sub, sub_apply]
          rfl
        simp only [w_h, map_add, add_apply, hm₀_eq, hsub]
        ring
      rw [inner_opD_eq, inner_zero_left, map_sub, sub_apply, hp_eq, hwh_eq, sub_self]
    let eR : R := ⟨p - w_h, hp_wh_ker⟩
    let a_RS := a.bilinearComp R.subtypeL S.subtypeL
    have ha_eR : α * ‖eR‖ ≤ ‖a_RS eR‖ := ha.mul_norm_le eR
    have ha_eR_bound : ‖a_RS eR‖ ≤
        ‖a_tilde‖ * ‖p_tilde - (w_h : P_tilde)‖ +
          ‖b_tilde‖ * subspaceGap (S.map Q.subtype) S_tilde * ‖u_tilde - (y : U_tilde)‖ := by
      refine (a_RS eR).opNorm_le_bound (by
        have h1 : 0 ≤ ‖a_tilde‖ * ‖p_tilde - (w_h : P_tilde)‖ := by positivity
        have h2 : 0 ≤ ‖b_tilde‖ * subspaceGap (S.map Q.subtype) S_tilde *
            ‖u_tilde - (y : U_tilde)‖ :=
          mul_nonneg (mul_nonneg (norm_nonneg _) (subspaceGap_nonneg _ _)) (norm_nonneg _)
        linarith) fun s ↦ ?_
      have hs_mem_map : (s.1 : Q_tilde) ∈ S.map Q.subtype := ⟨s.1, s.2, rfl⟩
      have hs_gal : a_tilde ((p : P_tilde) - (w_h : P_tilde)) (s.1 : Q_tilde) =
          a_tilde (p_tilde - (w_h : P_tilde)) (s.1 : Q_tilde) +
            b_tilde (u_tilde - (y : U_tilde)) (s.1 : Q_tilde) := by
        have hq := hgal_q s.1
        have hby : b_tilde ((u : U_tilde) - (y : U_tilde)) (s.1 : Q_tilde) = 0 := by
          have hb0 : b (u - y) s.1 = 0 := by
            rw [← inner_opB_eq]
            have hker : opB b s.1 = 0 := s.2
            rw [hker, inner_zero_right]
          simpa [b, map_sub, sub_apply] using hb0
        have hb_split : b_tilde (u_tilde - (u : U_tilde)) (s.1 : Q_tilde) =
            b_tilde (u_tilde - (y : U_tilde)) (s.1 : Q_tilde) -
              b_tilde ((u : U_tilde) - (y : U_tilde)) (s.1 : Q_tilde) := by
          have : u_tilde - (u : U_tilde) =
              (u_tilde - (y : U_tilde)) - ((u : U_tilde) - (y : U_tilde)) := by
            abel
          rw [this, map_sub, sub_apply]
        have ha_split : a_tilde ((p : P_tilde) - (w_h : P_tilde)) (s.1 : Q_tilde) =
            a_tilde (p_tilde - (w_h : P_tilde)) (s.1 : Q_tilde) -
              a_tilde (p_tilde - (p : P_tilde)) (s.1 : Q_tilde) := by
          have : (p : P_tilde) - (w_h : P_tilde) =
              (p_tilde - (w_h : P_tilde)) - (p_tilde - (p : P_tilde)) := by abel
          rw [this, map_sub, sub_apply]
        linarith
      have hterm1 : ‖a_tilde (p_tilde - (w_h : P_tilde)) (s.1 : Q_tilde)‖ ≤
          ‖a_tilde‖ * ‖p_tilde - (w_h : P_tilde)‖ * ‖s‖ := by
        calc ‖a_tilde (p_tilde - (w_h : P_tilde)) (s.1 : Q_tilde)‖
            ≤ ‖a_tilde‖ * ‖p_tilde - (w_h : P_tilde)‖ * ‖(s.1 : Q_tilde)‖ :=
              a_tilde.le_opNorm₂ _ _
          _ = ‖a_tilde‖ * ‖p_tilde - (w_h : P_tilde)‖ * ‖s‖ := rfl
      have hterm2 : ‖b_tilde (u_tilde - (y : U_tilde)) (s.1 : Q_tilde)‖ ≤
          ‖b_tilde‖ * subspaceGap (S.map Q.subtype) S_tilde * ‖u_tilde - (y : U_tilde)‖ * ‖s‖ := by
        have hstep (s_tilde : Q_tilde) (hs_tilde : s_tilde ∈ S_tilde) :
            ‖b_tilde (u_tilde - (y : U_tilde)) (s.1 : Q_tilde)‖ ≤
              ‖b_tilde‖ * ‖u_tilde - (y : U_tilde)‖ * dist (s.1 : Q_tilde) s_tilde := by
          have hb_zero : b_tilde (u_tilde - (y : U_tilde)) s_tilde = 0 := by
            rw [← inner_opB_eq]
            have hker : opB b_tilde s_tilde = 0 := hs_tilde
            rw [hker, inner_zero_right]
          have heq : b_tilde (u_tilde - (y : U_tilde)) (s.1 : Q_tilde) =
              b_tilde (u_tilde - (y : U_tilde)) ((s.1 : Q_tilde) - s_tilde) := by
            rw [(b_tilde (u_tilde - (y : U_tilde))).map_sub, hb_zero, sub_zero]
          rw [heq, dist_eq_norm]
          exact b_tilde.le_opNorm₂ _ _
        have hinf_le : ‖b_tilde (u_tilde - (y : U_tilde)) (s.1 : Q_tilde)‖ ≤
            ‖b_tilde‖ * ‖u_tilde - (y : U_tilde)‖ *
              Metric.infDist (s.1 : Q_tilde) (S_tilde : Set Q_tilde) := by
          by_cases hcoeff0 : ‖b_tilde‖ * ‖u_tilde - (y : U_tilde)‖ = 0
          · have h0 := hstep 0 S_tilde.zero_mem
            rw [hcoeff0, zero_mul] at h0 ⊢
            exact h0
          · have hcoeff_pos : 0 < ‖b_tilde‖ * ‖u_tilde - (y : U_tilde)‖ :=
              lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hcoeff0)
            rw [← div_le_iff₀' hcoeff_pos]
            refine (Metric.le_infDist ⟨0, S_tilde.zero_mem⟩).mpr fun s_tilde hs_tilde ↦ ?_
            rw [div_le_iff₀' hcoeff_pos]
            exact hstep s_tilde hs_tilde
        have hgap := infDist_le_subspaceGap_mul_norm (W₂ := S_tilde) hs_mem_map
        calc ‖b_tilde (u_tilde - (y : U_tilde)) (s.1 : Q_tilde)‖
            ≤ ‖b_tilde‖ * ‖u_tilde - (y : U_tilde)‖ *
                Metric.infDist (s.1 : Q_tilde) (S_tilde : Set Q_tilde) := hinf_le
          _ ≤ ‖b_tilde‖ * ‖u_tilde - (y : U_tilde)‖ *
                (subspaceGap (S.map Q.subtype) S_tilde * ‖(s.1 : Q_tilde)‖) :=
              mul_le_mul_of_nonneg_left hgap (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = ‖b_tilde‖ * subspaceGap (S.map Q.subtype) S_tilde *
                ‖u_tilde - (y : U_tilde)‖ * ‖s‖ := by
              change ‖b_tilde‖ * ‖u_tilde - (y : U_tilde)‖ *
                (subspaceGap (S.map Q.subtype) S_tilde * ‖s‖) = _
              ring
      change ‖a_tilde ((p : P_tilde) - (w_h : P_tilde)) (s.1 : Q_tilde)‖ ≤ _
      rw [hs_gal]
      calc ‖a_tilde (p_tilde - (w_h : P_tilde)) (s.1 : Q_tilde) +
              b_tilde (u_tilde - (y : U_tilde)) (s.1 : Q_tilde)‖
          ≤ ‖a_tilde (p_tilde - (w_h : P_tilde)) (s.1 : Q_tilde)‖ +
              ‖b_tilde (u_tilde - (y : U_tilde)) (s.1 : Q_tilde)‖ := norm_add_le _ _
        _ ≤ ‖a_tilde‖ * ‖p_tilde - (w_h : P_tilde)‖ * ‖s‖ +
              ‖b_tilde‖ * subspaceGap (S.map Q.subtype) S_tilde *
                ‖u_tilde - (y : U_tilde)‖ * ‖s‖ := add_le_add hterm1 hterm2
        _ = (‖a_tilde‖ * ‖p_tilde - (w_h : P_tilde)‖ +
              ‖b_tilde‖ * subspaceGap (S.map Q.subtype) S_tilde *
                ‖u_tilde - (y : U_tilde)‖) * ‖s‖ := by ring
    have heR_le : ‖eR‖ ≤
        (‖a_tilde‖ / α) * ‖p_tilde - (w_h : P_tilde)‖ +
          (‖b_tilde‖ / α) * subspaceGap (S.map Q.subtype) S_tilde * ‖u_tilde - (y : U_tilde)‖ := by
      have hdiv : ‖eR‖ ≤ ‖a_RS eR‖ / α := (le_div_iff₀ ha.pos).mpr (by rwa [mul_comm])
      calc ‖eR‖ ≤ ‖a_RS eR‖ / α := hdiv
        _ ≤ (‖a_tilde‖ * ‖p_tilde - (w_h : P_tilde)‖ +
              ‖b_tilde‖ * subspaceGap (S.map Q.subtype) S_tilde *
                ‖u_tilde - (y : U_tilde)‖) / α :=
            div_le_div_of_nonneg_right ha_eR_bound ha.pos.le
        _ = (‖a_tilde‖ / α) * ‖p_tilde - (w_h : P_tilde)‖ +
              (‖b_tilde‖ / α) * subspaceGap (S.map Q.subtype) S_tilde *
                ‖u_tilde - (y : U_tilde)‖ := by ring
    have htri : ‖p_tilde - (p : P_tilde)‖ ≤ ‖p_tilde - (w_h : P_tilde)‖ + ‖eR‖ := by
      have heq : p_tilde - (p : P_tilde) = (p_tilde - (w_h : P_tilde)) - (eR.1 : P_tilde) := by
        simp [eR]
      rw [heq]
      exact norm_sub_le _ _
    calc ‖p_tilde - (p : P_tilde)‖
        ≤ ‖p_tilde - (w_h : P_tilde)‖ + ‖eR‖ := htri
      _ ≤ (1 + ‖a_tilde‖ / α) * ‖p_tilde - (w_h : P_tilde)‖ +
            (‖b_tilde‖ / α) * subspaceGap (S.map Q.subtype) S_tilde *
              ‖u_tilde - (y : U_tilde)‖ := by linarith
      _ ≤ (1 + ‖a_tilde‖ / α) * ((1 + ‖d_tilde‖ / δ) * ‖p_tilde - (r₀ : P_tilde)‖) +
            (‖b_tilde‖ / α) * subspaceGap (S.map Q.subtype) S_tilde *
              ‖u_tilde - (y : U_tilde)‖ := by
          have hc : 0 ≤ 1 + ‖a_tilde‖ / α :=
            add_nonneg zero_le_one (div_nonneg (norm_nonneg _) ha.pos.le)
          gcongr
      _ = (1 + ‖a_tilde‖ / α) * (1 + ‖d_tilde‖ / δ) * ‖p_tilde - (r₀ : P_tilde)‖ +
            (‖b_tilde‖ / α) * subspaceGap (S.map Q.subtype) S_tilde *
              ‖u_tilde - (y : U_tilde)‖ := by ring
  set C₁ : ℝ := (1 + ‖a_tilde‖ / α) * (1 + ‖d_tilde‖ / δ)
  set C₂ : ℝ := (‖b_tilde‖ / α) * subspaceGap (S.map Q.subtype) S_tilde
  have hC₁_pos : 0 < C₁ := by
    have h1 : 0 < 1 + ‖a_tilde‖ / α := by
      have : 0 ≤ ‖a_tilde‖ / α := div_nonneg (norm_nonneg _) ha.pos.le
      linarith
    have h2 : 0 < 1 + ‖d_tilde‖ / δ := by
      have : 0 ≤ ‖d_tilde‖ / δ := div_nonneg (norm_nonneg _) hd.pos.le
      linarith
    exact mul_pos h1 h2
  have hC₂_nn : 0 ≤ C₂ :=
    mul_nonneg (div_nonneg (norm_nonneg _) ha.pos.le) (subspaceGap_nonneg _ _)
  have hstep_r (y : U) :
      ‖p_tilde - (p : P_tilde)‖ - C₂ * ‖u_tilde - (y : U_tilde)‖ ≤
        C₁ * Metric.infDist p_tilde (P : Set P_tilde) := by
    rw [← div_le_iff₀' hC₁_pos]
    refine (Metric.le_infDist ⟨0, P.zero_mem⟩).mpr fun r₀ hr₀ ↦ ?_
    rw [dist_eq_norm, div_le_iff₀' hC₁_pos]
    have hpt := hpointwise ⟨r₀, hr₀⟩ y
    linarith
  by_cases hC₂0 : C₂ = 0
  · have h := hstep_r 0
    rw [hC₂0, zero_mul, sub_zero] at h
    simpa [C₁, C₂, hC₂0] using h
  · have hC₂_pos : 0 < C₂ := lt_of_le_of_ne hC₂_nn (Ne.symm hC₂0)
    have hstep_y :
        (‖p_tilde - (p : P_tilde)‖ - C₁ * Metric.infDist p_tilde (P : Set P_tilde)) / C₂ ≤
          Metric.infDist u_tilde (U : Set U_tilde) := by
      refine (Metric.le_infDist ⟨0, U.zero_mem⟩).mpr fun y hy ↦ ?_
      rw [dist_eq_norm, div_le_iff₀' hC₂_pos]
      have h := hstep_r ⟨y, hy⟩
      linarith
    rw [div_le_iff₀' hC₂_pos] at hstep_y
    linarith

/-- **Kernel-Conforming Primal Decoupling.** When `S.map Q.subtype ≤ (opB b_tilde).ker`,
the primal approximation error `‖p_tilde - p‖` is completely independent of the multiplier
approximation space `U`. -/
theorem primal_asymmetricSaddle_error_bound_of_ker_le
    (P : Submodule ℝ P_tilde) [FiniteDimensional ℝ P]
    (Q : Submodule ℝ Q_tilde)
    (U : Submodule ℝ U_tilde) [FiniteDimensional ℝ U]
    (V : Submodule ℝ V_tilde) [FiniteDimensional ℝ V]
    (a_tilde : P_tilde →L[ℝ] Q_tilde →L[ℝ] ℝ)
    (b_tilde : U_tilde →L[ℝ] Q_tilde →L[ℝ] ℝ)
    (d_tilde : P_tilde →L[ℝ] V_tilde →L[ℝ] ℝ)
    {α δ : ℝ}
    (ha : ((a_tilde.bilinearComp P.subtypeL Q.subtypeL).bilinearComp
      (opD (d_tilde.bilinearComp P.subtypeL V.subtypeL)).ker.subtypeL
      (opB (b_tilde.bilinearComp U.subtypeL Q.subtypeL)).ker.subtypeL).SatisfiesInfSupWith α)
    (hd : (d_tilde.bilinearComp P.subtypeL V.subtypeL).flip.SatisfiesInfSupWith δ)
    (hker_le : (opB (b_tilde.bilinearComp U.subtypeL Q.subtypeL)).ker.map Q.subtype ≤
      (opB b_tilde).ker)
    (p_tilde : P_tilde) (u_tilde : U_tilde) (p : P) (u : U)
    (hgal_q : ∀ q : Q,
      a_tilde (p_tilde - (p : P_tilde)) (q : Q_tilde) +
        b_tilde (u_tilde - (u : U_tilde)) (q : Q_tilde) = 0)
    (hgal_v : ∀ v : V, d_tilde (p_tilde - (p : P_tilde)) (v : V_tilde) = 0) :
    ‖p_tilde - (p : P_tilde)‖ ≤
      (1 + ‖a_tilde‖ / α) * (1 + ‖d_tilde‖ / δ) * Metric.infDist p_tilde (P : Set P_tilde) := by
  have h := primal_asymmetricSaddle_error_bound P Q U V a_tilde b_tilde d_tilde ha hd
    p_tilde u_tilde p u hgal_q hgal_v
  rw [subspaceGap_eq_zero_of_le hker_le, mul_zero, zero_mul, add_zero] at h
  exact h

/-- **Componentwise Multiplier Error Bound for Asymmetric Saddle-Point Problems.**
The multiplier approximation error `‖u_tilde - u‖` is bounded explicitly in terms of both the
primal best-approximation error `infDist p_tilde P` and the multiplier best-approximation error
`infDist u_tilde U`. -/
theorem multiplier_asymmetricSaddle_error_bound
    (P : Submodule ℝ P_tilde) [FiniteDimensional ℝ P]
    (Q : Submodule ℝ Q_tilde)
    (U : Submodule ℝ U_tilde) [FiniteDimensional ℝ U]
    (V : Submodule ℝ V_tilde) [FiniteDimensional ℝ V]
    (a_tilde : P_tilde →L[ℝ] Q_tilde →L[ℝ] ℝ)
    (b_tilde : U_tilde →L[ℝ] Q_tilde →L[ℝ] ℝ)
    (d_tilde : P_tilde →L[ℝ] V_tilde →L[ℝ] ℝ)
    {α β δ : ℝ}
    (ha : ((a_tilde.bilinearComp P.subtypeL Q.subtypeL).bilinearComp
      (opD (d_tilde.bilinearComp P.subtypeL V.subtypeL)).ker.subtypeL
      (opB (b_tilde.bilinearComp U.subtypeL Q.subtypeL)).ker.subtypeL).SatisfiesInfSupWith α)
    (hb : (b_tilde.bilinearComp U.subtypeL Q.subtypeL).SatisfiesInfSupWith β)
    (hd : (d_tilde.bilinearComp P.subtypeL V.subtypeL).flip.SatisfiesInfSupWith δ)
    (p_tilde : P_tilde) (u_tilde : U_tilde) (p : P) (u : U)
    (hgal_q : ∀ q : Q,
      a_tilde (p_tilde - (p : P_tilde)) (q : Q_tilde) +
        b_tilde (u_tilde - (u : U_tilde)) (q : Q_tilde) = 0)
    (hgal_v : ∀ v : V, d_tilde (p_tilde - (p : P_tilde)) (v : V_tilde) = 0) :
    ‖u_tilde - (u : U_tilde)‖ ≤
      (‖a_tilde‖ / β) * (1 + ‖a_tilde‖ / α) * (1 + ‖d_tilde‖ / δ) *
        Metric.infDist p_tilde (P : Set P_tilde) +
      (1 + (‖b_tilde‖ / β) *
        (1 + (‖a_tilde‖ / α) *
          subspaceGap
            ((opB (b_tilde.bilinearComp U.subtypeL Q.subtypeL)).ker.map Q.subtype)
            (opB b_tilde).ker)) *
        Metric.infDist u_tilde (U : Set U_tilde) := by
  let b := b_tilde.bilinearComp U.subtypeL Q.subtypeL
  have hpointwise (y : U) :
      ‖u_tilde - (u : U_tilde)‖ ≤
        (‖a_tilde‖ / β) * ‖p_tilde - (p : P_tilde)‖ +
          (1 + ‖b_tilde‖ / β) * ‖u_tilde - (y : U_tilde)‖ := by
    have hbu_le : ‖b (u - y)‖ ≤
        ‖a_tilde‖ * ‖p_tilde - (p : P_tilde)‖ + ‖b_tilde‖ * ‖u_tilde - (y : U_tilde)‖ := by
      refine (b (u - y)).opNorm_le_bound (by positivity) fun q ↦ ?_
      have hq := hgal_q q
      have hdecomp : b (u - y) q =
          a_tilde (p_tilde - (p : P_tilde)) (q : Q_tilde) +
            b_tilde (u_tilde - (y : U_tilde)) (q : Q_tilde) := by
        have hsub : ((u : U_tilde) - (y : U_tilde)) =
            (u_tilde - (y : U_tilde)) - (u_tilde - (u : U_tilde)) := by abel
        change b_tilde ((u : U_tilde) - (y : U_tilde)) (q : Q_tilde) = _
        rw [hsub, map_sub, sub_apply]
        linarith
      rw [hdecomp]
      calc ‖a_tilde (p_tilde - (p : P_tilde)) (q : Q_tilde) +
              b_tilde (u_tilde - (y : U_tilde)) (q : Q_tilde)‖
          ≤ ‖a_tilde (p_tilde - (p : P_tilde)) (q : Q_tilde)‖ +
              ‖b_tilde (u_tilde - (y : U_tilde)) (q : Q_tilde)‖ := norm_add_le _ _
        _ ≤ ‖a_tilde‖ * ‖p_tilde - (p : P_tilde)‖ * ‖(q : Q_tilde)‖ +
              ‖b_tilde‖ * ‖u_tilde - (y : U_tilde)‖ * ‖(q : Q_tilde)‖ :=
            add_le_add (a_tilde.le_opNorm₂ _ _) (b_tilde.le_opNorm₂ _ _)
        _ = (‖a_tilde‖ * ‖p_tilde - (p : P_tilde)‖ +
              ‖b_tilde‖ * ‖u_tilde - (y : U_tilde)‖) * ‖q‖ := by
            change (‖a_tilde‖ * ‖p_tilde - (p : P_tilde)‖ * ‖q‖ +
              ‖b_tilde‖ * ‖u_tilde - (y : U_tilde)‖ * ‖q‖) = _
            ring
    have huy_le : ‖u - y‖ ≤
        (‖a_tilde‖ / β) * ‖p_tilde - (p : P_tilde)‖ +
          (‖b_tilde‖ / β) * ‖u_tilde - (y : U_tilde)‖ := by
      have h1 : ‖u - y‖ ≤ ‖b (u - y)‖ / β :=
        (le_div_iff₀ hb.pos).mpr (by rw [mul_comm]; exact hb.mul_norm_le (u - y))
      calc ‖u - y‖ ≤ ‖b (u - y)‖ / β := h1
        _ ≤ (‖a_tilde‖ * ‖p_tilde - (p : P_tilde)‖ +
              ‖b_tilde‖ * ‖u_tilde - (y : U_tilde)‖) / β :=
            div_le_div_of_nonneg_right hbu_le hb.pos.le
        _ = (‖a_tilde‖ / β) * ‖p_tilde - (p : P_tilde)‖ +
              (‖b_tilde‖ / β) * ‖u_tilde - (y : U_tilde)‖ := by ring
    have htri : ‖u_tilde - (u : U_tilde)‖ ≤ ‖u_tilde - (y : U_tilde)‖ + ‖u - y‖ := by
      have heq : u_tilde - (u : U_tilde) = (u_tilde - (y : U_tilde)) - ((u - y : U) : U_tilde) := by
        simp
      rw [heq]
      exact norm_sub_le _ _
    linarith
  set K₁ : ℝ := (‖a_tilde‖ / β) * ‖p_tilde - (p : P_tilde)‖
  set K₂ : ℝ := 1 + ‖b_tilde‖ / β
  have hK₂_pos : 0 < K₂ := by
    have : 0 ≤ ‖b_tilde‖ / β := div_nonneg (norm_nonneg _) hb.pos.le
    linarith
  have hinf_u :
      ‖u_tilde - (u : U_tilde)‖ ≤ K₁ + K₂ * Metric.infDist u_tilde (U : Set U_tilde) := by
    have hdiv :
        (‖u_tilde - (u : U_tilde)‖ - K₁) / K₂ ≤ Metric.infDist u_tilde (U : Set U_tilde) := by
      refine (Metric.le_infDist ⟨0, U.zero_mem⟩).mpr fun y hy ↦ ?_
      rw [dist_eq_norm, div_le_iff₀' hK₂_pos]
      have h := hpointwise ⟨y, hy⟩
      linarith
    rw [div_le_iff₀' hK₂_pos] at hdiv
    linarith
  have hp_bound := primal_asymmetricSaddle_error_bound P Q U V a_tilde b_tilde d_tilde ha hd
    p_tilde u_tilde p u hgal_q hgal_v
  have hcoeff_a : 0 ≤ ‖a_tilde‖ / β := div_nonneg (norm_nonneg _) hb.pos.le
  calc ‖u_tilde - (u : U_tilde)‖
      ≤ (‖a_tilde‖ / β) * ‖p_tilde - (p : P_tilde)‖ +
          (1 + ‖b_tilde‖ / β) * Metric.infDist u_tilde (U : Set U_tilde) := hinf_u
    _ ≤ (‖a_tilde‖ / β) *
          ((1 + ‖a_tilde‖ / α) * (1 + ‖d_tilde‖ / δ) * Metric.infDist p_tilde (P : Set P_tilde) +
            (‖b_tilde‖ / α) *
              subspaceGap
                ((opB (b_tilde.bilinearComp U.subtypeL Q.subtypeL)).ker.map Q.subtype)
                (opB b_tilde).ker *
              Metric.infDist u_tilde (U : Set U_tilde)) +
          (1 + ‖b_tilde‖ / β) * Metric.infDist u_tilde (U : Set U_tilde) := by gcongr
    _ = (‖a_tilde‖ / β) * (1 + ‖a_tilde‖ / α) * (1 + ‖d_tilde‖ / δ) *
          Metric.infDist p_tilde (P : Set P_tilde) +
        (1 + (‖b_tilde‖ / β) *
          (1 + (‖a_tilde‖ / α) *
            subspaceGap
              ((opB (b_tilde.bilinearComp U.subtypeL Q.subtypeL)).ker.map Q.subtype)
              (opB b_tilde).ker)) *
          Metric.infDist u_tilde (U : Set U_tilde) := by ring

end ComponentwiseErrorBounds

section ErrataCounterexamples

/-- Counterexample showing `subspaceGap W₁ W₂` need not vanish when `W₂ ≤ W₁`: on `ℝ` with
`W₁ = ⊤` and `W₂ = ⊥`, we have `W₂ ≤ W₁` yet `subspaceGap W₁ W₂ = 1`. -/
theorem exists_subspaceGap_ne_zero_of_superset :
    (⊥ : Submodule ℝ ℝ) ≤ (⊤ : Submodule ℝ ℝ) ∧
      subspaceGap (⊤ : Submodule ℝ ℝ) (⊥ : Submodule ℝ ℝ) = 1 := by
  refine ⟨bot_le, le_antisymm (subspaceGap_le_one _ _) ?_⟩
  let u₁ : {w₁ : (⊤ : Submodule ℝ ℝ) // ‖(w₁ : ℝ)‖ = 1} := ⟨⟨1, trivial⟩, by simp⟩
  have hle : Metric.infDist (1 : ℝ) ((⊥ : Submodule ℝ ℝ) : Set ℝ) ≤
      subspaceGap (⊤ : Submodule ℝ ℝ) (⊥ : Submodule ℝ ℝ) :=
    le_csSup (bddAbove_subspaceGap_set (⊤ : Submodule ℝ ℝ) (⊥ : Submodule ℝ ℝ))
      ⟨u₁, Set.mem_univ _, rfl⟩
  have hdist : Metric.infDist (1 : ℝ) ((⊥ : Submodule ℝ ℝ) : Set ℝ) = 1 := by
    rw [Submodule.bot_coe, Metric.infDist_singleton, dist_zero_right, Real.norm_eq_abs, abs_one]
  linarith

/-- Counterexample to the uncorrected primal error bound `\label{errorprimal}` when `U = ⊥`:
on `P_tilde = Q_tilde = U_tilde = V_tilde = ℝ` with `P = ⊤`, `Q = ⊤`, `U = ⊥`, `V = ⊥`,
`a_tilde = b_tilde = mul ℝ ℝ`, `d_tilde = 0`, `α = β = δ = 1`, `(p_tilde, u_tilde) = (0, 1)`, and
`(p, u) = (1, 0)`, all dimension, inf–sup, and Galerkin conditions hold with `R = R_tilde = ⊤`,
yet `‖p_tilde - p‖ = 1 > 0` while the uncorrected bound evaluates to `0`. -/
theorem exists_not_uncorrected_primal_error_bound :
    let P : Submodule ℝ ℝ := ⊤
    let Q : Submodule ℝ ℝ := ⊤
    let U : Submodule ℝ ℝ := ⊥
    let V : Submodule ℝ ℝ := ⊥
    let a_tilde : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    let b_tilde : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    let d_tilde : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := 0
    let p_tilde : ℝ := 0
    let u_tilde : ℝ := 1
    let p : P := ⟨1, trivial⟩
    let u : U := ⟨0, rfl⟩
    finrank ℝ P = finrank ℝ Q ∧
      finrank ℝ U = finrank ℝ V ∧
      ((a_tilde.bilinearComp P.subtypeL Q.subtypeL).bilinearComp
        (opD (d_tilde.bilinearComp P.subtypeL V.subtypeL)).ker.subtypeL
        (opB (b_tilde.bilinearComp U.subtypeL Q.subtypeL)).ker.subtypeL).SatisfiesInfSupWith 1 ∧
      (b_tilde.bilinearComp U.subtypeL Q.subtypeL).SatisfiesInfSupWith 1 ∧
      (d_tilde.bilinearComp P.subtypeL V.subtypeL).flip.SatisfiesInfSupWith 1 ∧
      (∀ q : Q, a_tilde (p_tilde - (p : ℝ)) (q : ℝ) + b_tilde (u_tilde - (u : ℝ)) (q : ℝ) = 0) ∧
      (∀ v : V, d_tilde (p_tilde - (p : ℝ)) (v : ℝ) = 0) ∧
      ((‖a_tilde‖ * ‖d_tilde‖) / (1 * 1) * Metric.infDist p_tilde (P : Set ℝ) +
        (‖b_tilde‖ / 1) *
          subspaceGap
            ((opD (d_tilde.bilinearComp P.subtypeL V.subtypeL)).ker.map P.subtype)
            (opD d_tilde).ker *
          Metric.infDist u_tilde (U : Set ℝ) <
        ‖p_tilde - (p : ℝ)‖) := by
  intro P Q U V a_tilde b_tilde d_tilde p_tilde u_tilde p u
  have h1 : opD (d_tilde.bilinearComp P.subtypeL V.subtypeL) = 0 := by
    refine ContinuousLinearMap.ext fun p₀ ↦ ?_
    refine ext_inner_right ℝ fun v₀ ↦ ?_
    rw [inner_opD_eq]
    change d_tilde (p₀ : ℝ) (v₀ : ℝ) = ⟪(0 : V), v₀⟫_ℝ
    simp [d_tilde]
  have h2 : opD d_tilde = 0 := by
    refine ContinuousLinearMap.ext fun p₀ ↦ ?_
    refine ext_inner_right ℝ fun v₀ ↦ ?_
    rw [inner_opD_eq]
    change d_tilde p₀ v₀ = ⟪(0 : ℝ), v₀⟫_ℝ
    simp [d_tilde]
  have h3 : opB (b_tilde.bilinearComp U.subtypeL Q.subtypeL) = 0 := by
    refine ContinuousLinearMap.ext fun q₀ ↦ ?_
    refine ext_inner_left ℝ fun u₀ ↦ ?_
    rw [inner_opB_eq]
    change b_tilde (u₀ : ℝ) (q₀ : ℝ) = ⟪u₀, (0 : U)⟫_ℝ
    have hu0 : (u₀ : ℝ) = 0 := u₀.2
    simp [b_tilde, hu0]
  have hker_D_sub : (opD (d_tilde.bilinearComp P.subtypeL V.subtypeL)).ker = ⊤ := by
    rw [h1]
    exact LinearMap.ker_zero
  have hker_B_sub : (opB (b_tilde.bilinearComp U.subtypeL Q.subtypeL)).ker = ⊤ := by
    rw [h3]
    exact LinearMap.ker_zero
  refine ⟨rfl, rfl, ?_, ?_, ?_, fun q ↦ ?_, fun v ↦ by simp [d_tilde], ?_⟩
  · rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun r ↦ ?_⟩
    let s : (opB (b_tilde.bilinearComp U.subtypeL Q.subtypeL)).ker :=
      ⟨⟨1, trivial⟩, hker_B_sub ▸ Submodule.mem_top⟩
    have hs_norm : ‖s‖ = 1 := by simp [s]
    have hle := (((a_tilde.bilinearComp P.subtypeL Q.subtypeL).bilinearComp
      (opD (d_tilde.bilinearComp P.subtypeL V.subtypeL)).ker.subtypeL
      (opB (b_tilde.bilinearComp U.subtypeL Q.subtypeL)).ker.subtypeL) r).le_opNorm s
    rw [hs_norm, mul_one] at hle
    have hval :
        ‖(((a_tilde.bilinearComp P.subtypeL Q.subtypeL).bilinearComp
          (opD (d_tilde.bilinearComp P.subtypeL V.subtypeL)).ker.subtypeL
          (opB (b_tilde.bilinearComp U.subtypeL Q.subtypeL)).ker.subtypeL) r) s‖ = ‖r‖ := by
      change ‖a_tilde (r.1 : ℝ) (s.1 : ℝ)‖ = ‖r‖
      simp [a_tilde, s]
    rw [hval] at hle
    simpa [one_mul] using hle
  · rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun u₀ ↦ ?_⟩
    have hu0 : u₀ = 0 := Subtype.ext u₀.2
    rw [hu0, norm_zero, mul_zero]
    exact norm_nonneg _
  · rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun v₀ ↦ ?_⟩
    have hv0 : v₀ = 0 := Subtype.ext v₀.2
    rw [hv0, norm_zero, mul_zero]
    exact norm_nonneg _
  · simp [a_tilde, b_tilde, p_tilde, u_tilde, p, u]
  · have hP_univ : (P : Set ℝ) = Set.univ := rfl
    have hinf_p : Metric.infDist p_tilde (P : Set ℝ) = 0 := by
      rw [hP_univ]
      exact Metric.infDist_zero_of_mem (Set.mem_univ p_tilde)
    have hker_eq :
        (opD (d_tilde.bilinearComp P.subtypeL V.subtypeL)).ker.map P.subtype =
          (opD d_tilde).ker := by
      ext x
      simp [h1, h2, P]
    have hgap :
        subspaceGap
          ((opD (d_tilde.bilinearComp P.subtypeL V.subtypeL)).ker.map P.subtype)
          (opD d_tilde).ker = 0 := by
      rw [hker_eq]
      exact subspaceGap_eq_zero_of_le le_rfl
    have hnorm : ‖p_tilde - (p : ℝ)‖ = 1 := by
      simp [p_tilde, p]
    rw [hinf_p, hgap, hnorm]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2307_03742

end
