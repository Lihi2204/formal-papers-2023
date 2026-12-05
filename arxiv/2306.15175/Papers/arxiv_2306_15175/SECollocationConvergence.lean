module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Ryota Hara, Shun'ichi
   Goto, "Error analyses of Sinc-collocation methods for exponential decay initial value
   problems", arXiv:2306.15175, https://arxiv.org/abs/2306.15175, DOI:
   https://doi.org/10.1587/nolta.15.630. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15175.SENystromConvergence
public import Papers.arxiv_2306_15175.CollocationError
public import Papers.arxiv_2306_15175.SEConvergence
public import Papers.arxiv_2306_15175.SEStripBounds

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# SE-Sinc-Collocation Method Convergence and Erratum Analysis

Formalization of Section 4.1 (`\label{thm:SE-Sinc-collocation}`) and Section 6.1 of Okayama,
Hara, and Goto (`arXiv:2306.15175`, DOI `10.1587/nolta.15.630`) inside
`namespace Papers.«arxiv-2306.15175»` under standard Lean axioms.

## Main declarations

* `norm_sub_seSincCollocationLimit_le`: terminal-value error bound `‖p^(ψ) - 0‖ ≤ E_nys`.
* `thm_seSinc_collocation`, `thm_seSinc_collocation_of_ode`, `thm_seSinc_collocation_max_sSup`:
  repaired convergence theorem (`\label{thm:SE-Sinc-collocation}`) adding `β ≤ 1`.
* `thm_seSinc_collocation_min_one`: unrestricted `β > 0` corollary via `β' := min β 1`.
* `thm_seSinc_collocation_literal_disproof`, `not_seSinc_collocation_literal`: standard-axiom
  refutation of `\label{thm:SE-Sinc-collocation}` without `β ≤ 1` (Erratum #6).
* `seSincCollocation_witness`: coupled `m = 1` non-vacuity witness.

## Source correspondence & errata

* `sinc-coll-initval.tex`: Sections 4.1 (`\label{sec:SE-SCM}`)
  and 6.1 (`\label{lem:hoelder-SE}`, `\label{thm:SE-Sinc-collocation}`).
* Erratum: `\label{thm:SE-Sinc-collocation}` (lines 859–887) omits `β ≤ 1` from
  `\label{lem:hoelder-SE}` (line 1597). With `β = 2`, `M = n`, `N = ⌈n / 2⌉`, the residual at
  `t = ψ((k + 1) h)` (`n = 2 k`) decays only as `exp(-(1/2) * √(π n))`, refuting the claimed
  `O(√n log(n + 1) exp(-√(π n)))` rate; adding `β ≤ 1` or `β' := min β 1` restores it.
-/

public section

open Complex Real Set Filter Topology MeasureTheory Finset Matrix
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_2306_15175

private lemma seTruncM_eq (α β : ℝ) (n : ℕ) :
    seTruncM α β n = if min α β = α then n else Nat.ceil ((β / α) * (n : ℝ)) := rfl

private lemma seTruncN_eq (α β : ℝ) (n : ℕ) :
    seTruncN α β n = if min α β = α then Nat.ceil ((α / β) * (n : ℝ)) else n := rfl

private lemma seSincNystromSystemMatrix_eq {m : ℕ} (K : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (M N : ℕ) (h : ℝ) :
    seSincNystromSystemMatrix K M N h = 1 - Matrix.of fun p q ↦
      (h : ℂ) * nystromIndefMatrix M N p.2 q.2 *
        (seTransformDeriv (((q.2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
        K (seTransform (((q.2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1 q.1 := rfl

private lemma ofReal_mem_seDomain' {d t : ℝ} (hd0 : 0 < d) (ht : 0 < t) :
    (t : ℂ) ∈ seDomain d :=
  ⟨(seInv t : ℂ), by rw [mem_stripDomain_iff, Complex.ofReal_im, abs_zero]; exact hd0,
    by rw [seTransformC_ofReal, seTransform_seInv ht]⟩

private lemma seStep_pos' {d μ : ℝ} (hd : 0 < d) (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    0 < seStep d μ n := by
  rw [seStep_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos Real.pi_pos hd) (mul_pos hμ (Nat.cast_pos.mpr hn)))

/-! ### 1. Terminal-Value Limit Lemma -/

/-- Terminal-value error bound for the SE-Sinc-collocation limit `seSincCollocationLimit`:
if `y_i(t)` decays exponentially as `t → ∞` (`β > 0`) and the SE-Sinc-Nyström approximation
tracks `y_i(t)` within `E_nys` for all `t > 0`, then `‖p_i^(ψ) - 0‖ ≤ E_nys`. -/
theorem norm_sub_seSincCollocationLimit_le {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) {h : ℝ} (hh : 0 < h)
    (y : Fin m → ℂ → ℂ) {E_nys H β : ℝ} (hβ : 0 < β) (i : Fin m)
    (hnys : ∀ t : ℝ, 0 < t →
      ‖y i (t : ℂ) - seSincNystromApprox r K g yNodes M N h t i‖ ≤ E_nys)
    (hy_exp : ∀ t : ℝ, 0 < t → ‖y i (t : ℂ)‖ ≤ H * ‖Complex.exp (-(t : ℂ))‖ ^ β) :
    ‖seSincCollocationLimit r K g yNodes M N h i - 0‖ ≤ E_nys := by
  have hy_lim : Tendsto (fun t : ℝ ↦ y i (t : ℂ)) atTop (𝓝 0) := by
    have h_neg : Tendsto (fun t : ℝ ↦ -β * t) atTop atBot := by
      simpa only [Function.comp_def, id_eq, neg_mul] using
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hβ)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using (Real.tendsto_exp_atBot.comp h_neg).const_mul H)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    refine (hy_exp t ht).trans_eq ?_
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 2; ring
  refine le_of_tendsto
    (((tendsto_seSincNystromApprox_atTop r K g yNodes M N hh i).sub hy_lim).norm) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [norm_sub_rev]; exact hnys t ht

/-! ### 2. Repaired SE-Sinc-Collocation Theorem (`β ≤ 1`) -/

/-- **SE-Sinc-collocation convergence theorem** (`\label{thm:SE-Sinc-collocation}`, Case 1
sharp repair adding `β ≤ 1` from `\label{lem:hoelder-SE}`): under the hypotheses of
`thm_seSinc_Nystrom` together with `β ≤ 1` and Hölder boundary decay toward `r` at `0` and
`0` at `∞` on `seDomain d`, `seSincCollocationApprox` converges at rate
`O((C + CHat * ‖A⁻¹‖) * √n * log(n + 1) * exp(-√(π d min(α, β) n)))`. -/
theorem thm_seSinc_collocation {m : ℕ} {d α β M_K c_y c_g H : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g) (hH : 0 < H)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ}
    {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (seDomain d))
    (hK_bound : ∀ z ∈ seDomain d, ∀ i j : Fin m, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (seDomain d))
    (hy_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (seDomain d))
    (hg_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_eq : ∀ i : Fin m, ∀ t : ℝ, 0 < t →
      y i (t : ℂ) = r i +
        ∫ s in (0 : ℝ)..t, ((∑ k : Fin m, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i))
    (hy_r : ∀ z ∈ seDomain d, ∀ i : Fin m, ‖y i z - r i‖ ≤ H * ‖z / (1 + z)‖ ^ α)
    (hy_exp : ∀ z ∈ seDomain d, ∀ i : Fin m, ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let M := seTruncM α β n; let N := seTruncN α β n; let h := seStep d (min α β) n
      let A := seSincNystromSystemMatrix K M N h; IsUnit A.det → ∀ yNodes,
        A *ᵥ seNystromVec M yNodes = seNystromRhs r g M N h → ∀ i (t : ℝ), 0 < t →
          ‖y i (t : ℂ) - seSincCollocationApprox r K g yNodes M N h t i‖ ≤ (C + CHat * ‖A⁻¹‖) *
            Real.sqrt n * Real.log (↑n + 1) *
            Real.exp (-Real.sqrt (Real.pi * d * min α β * n)) := by
  obtain ⟨C_n, hC_n_pos, CHat_n, hCHat_n_pos, hnys⟩ :=
    thm_seSinc_Nystrom hd0 hd hα0 hα1 hβ0 hMK hcy hcg hK_diff hK_bound hy_diff hy_bound
      hg_diff hg_bound hy_eq
  choose C_b hC_b_pos hC_b_bd using fun i : Fin m ↦
    thm_seSinc_boundary_hoelder hd0 hd hH hα0 hα1 hβ0 hβ1 (hy_diff i)
      (fun z hz ↦ hy_r z hz i) (fun z hz ↦ by rw [sub_zero]; exact hy_exp z hz i)
  let C_bd : ℝ := 1 + ∑ i : Fin m, C_b i
  have hC_bd_pos : 0 < C_bd := by
    have hnn : 0 ≤ ∑ i : Fin m, C_b i := Finset.sum_nonneg fun i _ ↦ (hC_b_pos i).le
    dsimp [C_bd]; linarith
  have hC_b_le : ∀ i : Fin m, C_b i ≤ C_bd := fun i ↦ by
    have h1 := Finset.single_le_sum (f := C_b) (fun k _ ↦ (hC_b_pos k).le) (Finset.mem_univ i)
    dsimp [C_bd]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ_pos : 0 < Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  let K_st : ℝ :=
    (Real.pi + 6 + 4 * Real.eulerMascheroniConstant) / (Real.pi * Real.log 2) + 4 / Real.pi
  have hK_st_pos : 0 < K_st := by dsimp [K_st]; positivity
  refine ⟨C_bd / Real.log 2 + K_st * C_n, by positivity, K_st * CHat_n, by positivity, ?_⟩
  intro n hn M N h A hA yNodes hsys i t ht
  have hh_pos : 0 < h := seStep_pos' hd0 (lt_min hα0 hβ0) hn
  let S : ℝ := Real.sqrt (n : ℝ) * Real.exp (-Real.sqrt (Real.pi * d * min α β * (n : ℝ)))
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  let E_nys : ℝ := (C_n + CHat_n * ‖A⁻¹‖) * S
  have hE_nys_nn : 0 ≤ E_nys := by dsimp [E_nys]; positivity
  have hnys_pt : ∀ s : ℝ, 0 < s →
      ‖y i (s : ℂ) - seSincNystromApprox r K g yNodes M N h s i‖ ≤ E_nys := by
    have hnys_n := hnys n hn; dsimp only at hnys_n
    exact fun s hs ↦ (hnys_n hA yNodes hsys i s hs).trans_eq (by dsimp [E_nys, S]; ring)
  have hp_bd : ‖seSincCollocationLimit r K g yNodes M N h i - 0‖ ≤ E_nys :=
    norm_sub_seSincCollocationLimit_le r K g yNodes M N hh_pos y hβ0 i hnys_pt
      (fun s hs ↦ hy_exp (s : ℂ) (ofReal_mem_seDomain' hd0 hs) i)
  have hyNodes_bd : ∀ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      ‖yNodes j i - y i (seTransform ((j : ℝ) * h))‖ ≤ E_nys := fun j hj ↦ by
    have hcol := (seNystrom_system_iff_collocation r K g yNodes M N hh_pos).mp hsys i j hj
    rw [hcol, norm_sub_rev]
    exact hnys_pt (seTransform ((j : ℝ) * h)) (seTransform_pos _)
  have hdecomp := seSincCollocation_error_decomp hn hα0 hβ0 hd0 rfl rfl rfl
    y 0 r K g yNodes i hyNodes_bd hp_bd ht
  have hfirst : ‖y i (t : ℂ) - seSincBoundaryApprox (y i) 0 (r i) M N h t‖ ≤ C_bd * S :=
    ((hC_b_bd i n hn t ht).trans_eq (by dsimp [S]; ring)).trans
      (mul_le_mul_of_nonneg_right (hC_b_le i) hS_nn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_div : 1 ≤ Real.log ((n : ℝ) + 1) / Real.log 2 :=
    (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) (by linarith))
  have h1_le : C_bd * S ≤ (C_bd / Real.log 2) * Real.log ((n : ℝ) + 1) * S :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC_bd_pos.le hlog_div)
      hS_nn).trans_eq (by ring)
  have hst_le : 1 + (6 + 4 * Real.eulerMascheroniConstant + 4 * Real.log ((n : ℝ) + 1)) /
      Real.pi ≤ K_st * Real.log ((n : ℝ) + 1) := by
    have hc_nn : 0 ≤ (Real.pi + 6 + 4 * Real.eulerMascheroniConstant) / Real.pi := by positivity
    calc 1 + (6 + 4 * Real.eulerMascheroniConstant + 4 * Real.log ((n : ℝ) + 1)) / Real.pi
        = (Real.pi + 6 + 4 * Real.eulerMascheroniConstant) / Real.pi * 1 +
            (4 / Real.pi) * Real.log ((n : ℝ) + 1) := by field_simp [Real.pi_ne_zero]; ring
      _ ≤ (Real.pi + 6 + 4 * Real.eulerMascheroniConstant) / Real.pi *
            (Real.log ((n : ℝ) + 1) / Real.log 2) +
            (4 / Real.pi) * Real.log ((n : ℝ) + 1) := by gcongr
      _ = K_st * Real.log ((n : ℝ) + 1) := by dsimp [K_st]; ring
  exact (hdecomp.trans (add_le_add hfirst (mul_le_mul_of_nonneg_right hst_le hE_nys_nn))).trans
    ((add_le_add h1_le le_rfl).trans_eq (by dsimp [E_nys, S]; ring))

/-- ODE-hypothesis form of `thm_seSinc_collocation` (`\label{thm:SE-Sinc-collocation}`). -/
theorem thm_seSinc_collocation_of_ode {m : ℕ} {d α β M_K c_y c_g H : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g) (hH : 0 < H)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ}
    {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (seDomain d))
    (hK_bound : ∀ z ∈ seDomain d, ∀ i j : Fin m, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (seDomain d))
    (hy_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (seDomain d))
    (hg_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_cont : ∀ i : Fin m, ContinuousOn (fun t : ℝ ↦ y i (t : ℂ)) (Set.Ici 0))
    (hy_init : ∀ i : Fin m, y i 0 = r i)
    (hy_deriv : ∀ i : Fin m, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ ↦ y i (s : ℂ))
        ((∑ k : Fin m, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i) t)
    (hy_r : ∀ z ∈ seDomain d, ∀ i : Fin m, ‖y i z - r i‖ ≤ H * ‖z / (1 + z)‖ ^ α)
    (hy_exp : ∀ z ∈ seDomain d, ∀ i : Fin m, ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let M := seTruncM α β n; let N := seTruncN α β n; let h := seStep d (min α β) n
      let A := seSincNystromSystemMatrix K M N h; IsUnit A.det → ∀ yNodes,
        A *ᵥ seNystromVec M yNodes = seNystromRhs r g M N h → ∀ i (t : ℝ), 0 < t →
          ‖y i (t : ℂ) - seSincCollocationApprox r K g yNodes M N h t i‖ ≤ (C + CHat * ‖A⁻¹‖) *
            Real.sqrt n * Real.log (↑n + 1) * Real.exp (-Real.sqrt (Real.pi * d * min α β * n)) :=
  thm_seSinc_collocation hd0 hd hα0 hα1 hβ0 hβ1 hMK hcy hcg hH hK_diff hK_bound hy_diff
    hy_bound hg_diff hg_bound (volterra_eq_of_ode_se hd0 hα0 hα1 hβ0 hMK hcy hcg hK_diff hK_bound
      hy_diff hy_bound hg_diff hg_bound hy_cont hy_init hy_deriv) hy_r hy_exp

/-- Uniform supremum form of `thm_seSinc_collocation` (`\label{thm:SE-Sinc-collocation}`)
over `i : Fin m` and `t ∈ (0, ∞)`. -/
theorem thm_seSinc_collocation_max_sSup {m : ℕ} (hm : 0 < m) {d α β M_K c_y c_g H : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g) (hH : 0 < H)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ}
    {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (seDomain d))
    (hK_bound : ∀ z ∈ seDomain d, ∀ i j : Fin m, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (seDomain d))
    (hy_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (seDomain d))
    (hg_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_eq : ∀ i : Fin m, ∀ t : ℝ, 0 < t →
      y i (t : ℂ) = r i +
        ∫ s in (0 : ℝ)..t, ((∑ k : Fin m, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i))
    (hy_r : ∀ z ∈ seDomain d, ∀ i : Fin m, ‖y i z - r i‖ ≤ H * ‖z / (1 + z)‖ ^ α)
    (hy_exp : ∀ z ∈ seDomain d, ∀ i : Fin m, ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let M := seTruncM α β n; let N := seTruncN α β n; let h := seStep d (min α β) n
      let A := seSincNystromSystemMatrix K M N h; IsUnit A.det → ∀ yNodes,
        A *ᵥ seNystromVec M yNodes = seNystromRhs r g M N h →
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
            (fun i ↦ sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
              ‖y i (t.1 : ℂ) - seSincCollocationApprox r K g yNodes M N h t.1 i‖)) ≤
            (C + CHat * ‖A⁻¹‖) * Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1) *
              Real.exp (-Real.sqrt (Real.pi * d * min α β * (n : ℝ))) := by
  obtain ⟨C, hC_pos, CHat, hCHat_pos, hpt⟩ := thm_seSinc_collocation hd0 hd hα0 hα1 hβ0 hβ1
    hMK hcy hcg hH hK_diff hK_bound hy_diff hy_bound hg_diff hg_bound hy_eq hy_r hy_exp
  refine ⟨C, hC_pos, CHat, hCHat_pos, ?_⟩
  intro n hn M N h A hA yNodes hsys
  have hpt_n := hpt n hn; dsimp only at hpt_n
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  exact Finset.sup'_le _ _ fun i _ ↦ csSup_le (Set.range_nonempty _)
    (Set.forall_mem_range.mpr fun t ↦ hpt_n hA yNodes hsys i t.1 t.2)

/-! ### 3. Unrestricted `β > 0` Corollary via `β' := min β 1` -/

/-- Unrestricted `β > 0` repair of `\label{thm:SE-Sinc-collocation}`: for arbitrary `β > 0`
(including `β > 1`), setting `β' := min β 1` in the truncation indices `seTruncM`, `seTruncN`
recovers the full `O((C + CHat * ‖A⁻¹‖) * √n * log(n + 1) * exp(-√(π d min(α, β) n)))`
convergence rate. -/
theorem thm_seSinc_collocation_min_one {m : ℕ} {d α β M_K c_y c_g H : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g) (hH : 0 < H)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ}
    {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (seDomain d))
    (hK_bound : ∀ z ∈ seDomain d, ∀ i j : Fin m, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (seDomain d))
    (hy_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (seDomain d))
    (hg_bound : ∀ z ∈ seDomain d, ∀ i : Fin m,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_eq : ∀ i : Fin m, ∀ t : ℝ, 0 < t →
      y i (t : ℂ) = r i +
        ∫ s in (0 : ℝ)..t, ((∑ k : Fin m, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i))
    (hy_r : ∀ z ∈ seDomain d, ∀ i : Fin m, ‖y i z - r i‖ ≤ H * ‖z / (1 + z)‖ ^ α)
    (hy_exp : ∀ z ∈ seDomain d, ∀ i : Fin m, ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let β' := min β 1; let M := seTruncM α β' n; let N := seTruncN α β' n
      let h := seStep d (min α β) n; let A := seSincNystromSystemMatrix K M N h
      IsUnit A.det → ∀ yNodes, A *ᵥ seNystromVec M yNodes = seNystromRhs r g M N h →
        ∀ i (t : ℝ), 0 < t →
          ‖y i (t : ℂ) - seSincCollocationApprox r K g yNodes M N h t i‖ ≤
            (C + CHat * ‖A⁻¹‖) * Real.sqrt n * Real.log (↑n + 1) *
              Real.exp (-Real.sqrt (Real.pi * d * min α β * n)) := by
  let β' : ℝ := min β 1
  have hβ'_le : β' ≤ β := min_le_left β 1
  have hmin_eq : min α β' = min α β := by
    dsimp [β']; rw [min_comm β 1, ← min_assoc, min_eq_left hα1]
  have hcos_pos : 0 < Real.cos (d / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_lt1 : Real.cos (d / 2) < 1 := by
    simpa [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  let K_exp : ℝ := (1 / Real.cos (d / 2)) ^ (β - β')
  have hK_exp_pos : 0 < K_exp := by dsimp [K_exp]; positivity
  have h1_le_Kexp : 1 ≤ K_exp :=
    Real.one_le_rpow (one_lt_one_div hcos_pos hcos_lt1).le (sub_nonneg.mpr hβ'_le)
  have hexp_shift : ∀ z ∈ seDomain d,
      ‖Complex.exp (-z)‖ ^ β ≤ K_exp * ‖Complex.exp (-z)‖ ^ β' := fun z hz ↦ by
    have hpos : 0 < ‖Complex.exp (-z)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    rw [show ‖Complex.exp (-z)‖ ^ β = ‖Complex.exp (-z)‖ ^ β' * ‖Complex.exp (-z)‖ ^ (β - β')
      by rw [← Real.rpow_add hpos, add_sub_cancel], mul_comm K_exp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le
      (norm_exp_neg_le_of_mem_seDomain hd0 hd hz) (sub_nonneg.mpr hβ'_le)) (by positivity)
  obtain ⟨C, hC_pos, CHat, hCHat_pos, hmain⟩ := thm_seSinc_collocation hd0 hd hα0 hα1
    (lt_min hβ0 zero_lt_one) (min_le_right β 1) hMK (mul_pos hcy hK_exp_pos)
    (mul_pos hcg hK_exp_pos) (mul_pos hH hK_exp_pos) hK_diff hK_bound hy_diff
    (fun z hz i ↦ (hy_bound z hz i).trans
      ((mul_le_mul_of_nonneg_left (hexp_shift z hz) (by positivity)).trans_eq (by ring)))
    hg_diff (fun z hz i ↦ (hg_bound z hz i).trans
      ((mul_le_mul_of_nonneg_left (hexp_shift z hz) (by positivity)).trans_eq (by ring)))
    hy_eq (fun z hz i ↦ (hy_r z hz i).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hH.le h1_le_Kexp) (by positivity)))
    (fun z hz i ↦ (hy_exp z hz i).trans
      ((mul_le_mul_of_nonneg_left (hexp_shift z hz) hH.le).trans_eq (by ring)))
  refine ⟨C, hC_pos, CHat, hCHat_pos, ?_⟩
  intro n hn β'' M' N' h A hA yNodes hsys i t ht
  have hmain' := hmain n hn; dsimp only at hmain'; rw [hmin_eq] at hmain'
  exact hmain' hA yNodes hsys i t ht

/-! ### 4. Erratum #6: Literal `β > 1` Counterexample and Disproof -/

private lemma sincBasis_int_mul_eq_zero' {j k : ℤ} {h : ℝ} (hh : 0 < h) (hkj : j ≠ k) :
    sincBasis j h ((k : ℝ) * h) = 0 := by
  rw [sincBasis_def]
  have harg : Real.pi * ((k : ℝ) * h - (j : ℝ) * h) / h = ((k - j : ℤ) : ℝ) * Real.pi := by
    push_cast; field_simp [hh.ne']
  have hne : ((k - j : ℤ) : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (by exact_mod_cast sub_ne_zero.mpr (Ne.symm hkj)) Real.pi_ne_zero
  rw [harg, Real.sinc_of_ne_zero hne, Real.sin_int_mul_pi, zero_div]

private lemma seSincCollocationApprox_beyond_N {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) {M N : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin m) :
    let t : ℝ := seTransform (((N : ℝ) + 1) * h)
    seSincCollocationApprox r K g yNodes M N h t i =
      boundaryInterp (seSincCollocationLimit r K g yNodes M N h i) (r i) (t : ℂ) := by
  intro t; rw [seSincCollocationApprox_def]
  have hinv : seInv t = (((N : ℤ) + 1 : ℤ) : ℝ) * h := by
    dsimp [t]; rw [seInv_seTransform]; push_cast; ring
  dsimp only
  rw [Finset.sum_eq_zero fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [hinv, sincBasis_int_mul_eq_zero' hh (by omega), Complex.ofReal_zero, mul_zero], add_zero]

private lemma one_lt_pi' : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]

private noncomputable def machidaConst1 : ℝ :=
  ((1 + Real.log (1 + tildeCD 1)) / Real.log (1 + tildeCD 1)) * tildeCD 1

private lemma machidaConst1_eq : machidaConst1 =
    ((1 + Real.log (1 + tildeCD 1)) / Real.log (1 + tildeCD 1)) * tildeCD 1 := rfl

private lemma machidaConst1_pos : 0 < machidaConst1 := by
  have hcos_pos : 0 < Real.cos (1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [one_lt_pi']⟩
  have hcos_lt1 : Real.cos (1 / 2) < 1 := by
    simpa [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [one_lt_pi']) (by norm_num)
  have htilde_gt2 : 2 < tildeCD 1 := by
    rw [tildeCD_def]; linarith [one_lt_one_div hcos_pos hcos_lt1]
  have hlog_pos : 0 < Real.log (1 + tildeCD 1) := Real.log_pos (by linarith)
  dsimp [machidaConst1]; positivity

private lemma exp_neg_two_mul_eq (z : ℂ) :
    Complex.exp (-2 * z) = Complex.exp (-z) * Complex.exp (-z) := by
  rw [← Complex.exp_add]; congr 1; ring

private lemma norm_exp_neg_two_mul (z : ℂ) :
    ‖Complex.exp (-2 * z)‖ = ‖Complex.exp (-z)‖ ^ (2 : ℝ) := by
  rw [exp_neg_two_mul_eq, norm_mul, ← sq, Real.rpow_two]

private lemma literal_disproof_asymptotic_contradiction {C_tot : ℝ} (hC_tot : 0 < C_tot) :
    let k : ℕ := Nat.ceil ((384 * C_tot * Real.exp 2) ^ 2) + 1
    let n : ℕ := 2 * k
    let h : ℝ := Real.sqrt (Real.pi / (n : ℝ))
    let t : ℝ := seTransform (((k : ℝ) + 1) * h)
    ¬ (‖Complex.exp (-2 * (t : ℂ)) - Complex.exp (-(t : ℂ))‖ ≤
        C_tot * Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1) *
          Real.exp (-Real.sqrt (Real.pi * (n : ℝ)))) := by
  intro k n h t hle
  have hn_pos : 1 ≤ n := by omega
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hh_le2 : h ≤ 2 := (Real.sqrt_le_sqrt
    ((div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (by exact_mod_cast hn_pos : (1 : ℝ) ≤ n)).trans
      (by rw [div_one]; exact Real.pi_lt_four.le))).trans_eq hsqrt4
  let e : ℝ := Real.exp (-t)
  have he_pos : 0 < e := Real.exp_pos _
  have he_eq : e = (1 + Real.exp (((k : ℝ) + 1) * h))⁻¹ := by
    dsimp [e, t]; rw [seTransform_def, Real.exp_neg, Real.exp_log (by positivity)]
  have hexp_ge1 : 1 ≤ Real.exp (((k : ℝ) + 1) * h) := Real.one_le_exp (by positivity)
  have he_le_half : e ≤ 1 / 2 := by
    rw [he_eq]; exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith)).trans_eq (by norm_num)
  have he_ge : (1 / 2) * Real.exp (-((k : ℝ) + 1) * h) ≤ e := by
    rw [he_eq, show (1 / 2) * Real.exp (-((k : ℝ) + 1) * h) =
        (2 * Real.exp (((k : ℝ) + 1) * h))⁻¹ by rw [one_div, mul_inv, ← Real.exp_neg, neg_mul]]
    exact inv_anti₀ (by positivity) (by linarith)
  have hdiff_lb : (1 / 4) * Real.exp (-((k : ℝ) + 1) * h) ≤
      ‖Complex.exp (-2 * (t : ℂ)) - Complex.exp (-(t : ℂ))‖ := by
    have heq_c : Complex.exp (-2 * (t : ℂ)) - Complex.exp (-(t : ℂ)) =
        ((e ^ 2 - e : ℝ) : ℂ) := by
      have hexp_c : Complex.exp (-(t : ℂ)) = (e : ℂ) := by
        dsimp [e]; rw [← Complex.ofReal_neg, Complex.ofReal_exp]
      rw [exp_neg_two_mul_eq, hexp_c]; push_cast; ring
    rw [heq_c, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by nlinarith [he_pos, he_le_half] : e ^ 2 - e ≤ 0)]
    nlinarith
  let X : ℝ := Real.sqrt (Real.pi * (n : ℝ))
  let u : ℝ := X / 2
  have hu_pos : 0 < u := by dsimp [u, X]; positivity
  have hn_eq : (n : ℝ) = 2 * (k : ℝ) := by dsimp [n]; push_cast; ring
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hkh_eq : (k : ℝ) * h = u := by
    calc (k : ℝ) * h = Real.sqrt ((k : ℝ) ^ 2) * Real.sqrt (Real.pi / (2 * (k : ℝ))) := by
          dsimp [h]; rw [Real.sqrt_sq (by positivity), hn_eq]
      _ = Real.sqrt (Real.pi * (2 * (k : ℝ)) / 4) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hk_ne]; ring
      _ = u := by dsimp [u, X]; rw [hn_eq, Real.sqrt_div (by positivity), hsqrt4]
  have hlhs_exp : (1 / 4) * Real.exp (-2) * Real.exp (-u) ≤
      (1 / 4) * Real.exp (-((k : ℝ) + 1) * h) := by
    rw [show -((k : ℝ) + 1) * h = -h + -u by rw [← hkh_eq]; ring, Real.exp_add]
    nlinarith [Real.exp_le_exp.mpr (by linarith : -2 ≤ -h), Real.exp_pos (-u)]
  have hu_sq : u ^ 2 = Real.pi * (n : ℝ) / 4 := by
    dsimp [u, X]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  have hn_le_2u2 : (n : ℝ) ≤ 2 * u ^ 2 := by
    rw [hu_sq]; nlinarith [Real.pi_gt_three, show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have hsqrt_le_2u : Real.sqrt (n : ℝ) ≤ 2 * u :=
    (Real.sqrt_le_sqrt (by nlinarith : (n : ℝ) ≤ (2 * u) ^ 2)).trans_eq
      (Real.sqrt_sq (by positivity))
  have hpoly_le : Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1) ≤ 4 * u ^ 3 := by
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))
    exact (mul_le_mul hsqrt_le_2u hlog_le hlog_nn (by positivity)).trans
      ((mul_le_mul_of_nonneg_left hn_le_2u2 (by positivity)).trans_eq (by ring))
  have htaylor : u ^ 4 / 24 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    have hnn : 0 ≤ 0 + u ^ 0 / ↑1 + u ^ 1 / ↑1 + u ^ 2 / ↑2 + u ^ 3 / ↑6 := by positivity
    norm_num at hsum hnn ⊢; linarith
  have hexp_u_le : u ^ 3 * Real.exp (-u) ≤ 24 / u := by
    rw [Real.exp_neg, le_div_iff₀ hu_pos]
    have h1 := mul_le_mul_of_nonneg_right htaylor (inv_nonneg.mpr (Real.exp_pos u).le)
    rw [mul_inv_cancel₀ (Real.exp_pos u).ne'] at h1; nlinarith
  have hrhs_bound : C_tot * Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1) * Real.exp (-X) ≤
      C_tot * (96 / u) * Real.exp (-u) := by
    have hexp_split : Real.exp (-X) = Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; dsimp [u]; ring
    calc C_tot * Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1) * Real.exp (-X)
        = C_tot * (Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1)) *
            (Real.exp (-u) * Real.exp (-u)) := by rw [hexp_split]; ring
      _ ≤ C_tot * (4 * u ^ 3) * (Real.exp (-u) * Real.exp (-u)) := by gcongr
      _ = C_tot * (4 * (u ^ 3 * Real.exp (-u))) * Real.exp (-u) := by ring
      _ ≤ C_tot * (4 * (24 / u)) * Real.exp (-u) := by gcongr
      _ = C_tot * (96 / u) * Real.exp (-u) := by ring
  have hcancel : (1 / 4) * Real.exp (-2) ≤ C_tot * (96 / u) := le_of_mul_le_mul_right
    (hlhs_exp.trans (hdiff_lb.trans (hle.trans hrhs_bound))) (Real.exp_pos _)
  have hu_le : u ≤ 384 * C_tot * Real.exp 2 := by
    have hexp2_mul : Real.exp 2 * Real.exp (-2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 := mul_le_mul_of_nonneg_right hcancel hu_pos.le
    rw [mul_assoc C_tot, div_mul_cancel₀ _ hu_pos.ne'] at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos 2).le]
  have hu_gt : 384 * C_tot * Real.exp 2 < u := by
    have hk_gt : (384 * C_tot * Real.exp 2) ^ 2 < (k : ℝ) := by
      have hceil := Nat.le_ceil ((384 * C_tot * Real.exp 2) ^ 2); dsimp [k]; push_cast; linarith
    have hu_sq_gt : (384 * C_tot * Real.exp 2) ^ 2 < u ^ 2 :=
      hk_gt.trans_le (by
        rw [hu_sq, hn_eq]; nlinarith [Real.pi_gt_three, show (0 : ℝ) ≤ (k : ℝ) by positivity])
    nlinarith [hu_pos]
  linarith

/-- **Erratum #6 disproof** (`\label{thm:SE-Sinc-collocation}` without `β ≤ 1`):
with `m = 1`, `d = 1`, `α = 1`, `β = 2`, `K = 0`, `r = fun _ ↦ 1`,
`g(z) = -2 e^{-2z}`, and `y(z) = e^{-2z}`, EVERY hypothesis of `thm:SE-Sinc-Nystroem`
(including the ODE and Volterra integral equation) and `\label{thm:SE-Sinc-collocation}` holds
with explicit positive constants `M_K, c_y, c_g, H > 0` and invertible system matrix `A = 1`
for all `n ≥ 1`, yet the literal `O((C + CHat * ‖A⁻¹‖) * √n * log(n + 1) * exp(-√(π n)))`
convergence claim using `M = seTruncM 1 2 n` and `N = seTruncN 1 2 n` is FALSE. -/
theorem thm_seSinc_collocation_literal_disproof :
    let K : ℂ → Matrix (Fin 1) (Fin 1) ℂ := 0
    let y : Fin 1 → ℂ → ℂ := fun _ z ↦ Complex.exp (-2 * z)
    let g : ℂ → Fin 1 → ℂ := fun z _ ↦ -2 * Complex.exp (-2 * z)
    let r : Fin 1 → ℂ := fun _ ↦ 1
    ((∃ M_K > 0, ∃ c_y > 0, ∃ c_g > 0, ∃ H > 0,
      (∀ i j : Fin 1, DifferentiableOn ℂ (fun z ↦ K z i j) (seDomain 1)) ∧
      (∀ z ∈ seDomain 1, ∀ i j : Fin 1, ‖K z i j‖ ≤ M_K) ∧
      (∀ i : Fin 1, DifferentiableOn ℂ (y i) (seDomain 1)) ∧
      (∀ z ∈ seDomain 1, ∀ i : Fin 1,
        ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ ((1 : ℝ) - 1) * ‖Complex.exp (-z)‖ ^ (2 : ℝ)) ∧
      (∀ i : Fin 1, DifferentiableOn ℂ (fun z ↦ g z i) (seDomain 1)) ∧
      (∀ z ∈ seDomain 1, ∀ i : Fin 1,
        ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ ((1 : ℝ) - 1) * ‖Complex.exp (-z)‖ ^ (2 : ℝ)) ∧
      (∀ i : Fin 1, ContinuousOn (fun t : ℝ ↦ y i (t : ℂ)) (Set.Ici 0)) ∧
      (∀ i : Fin 1, y i 0 = r i) ∧
      (∀ i : Fin 1, ∀ t : ℝ, 0 < t →
        HasDerivAt (fun s : ℝ ↦ y i (s : ℂ))
          ((∑ k : Fin 1, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i) t) ∧
      (∀ i : Fin 1, ∀ t : ℝ, 0 < t → y i (t : ℂ) = r i +
        ∫ s in (0 : ℝ)..t, ((∑ k : Fin 1, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i)) ∧
      (∀ z ∈ seDomain 1, ∀ i : Fin 1, ‖y i z - r i‖ ≤ H * ‖z / (1 + z)‖ ^ (1 : ℝ)) ∧
      (∀ z ∈ seDomain 1, ∀ i : Fin 1, ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ (2 : ℝ))) ∧
     (∀ n : ℕ, 1 ≤ n →
       IsUnit (seSincNystromSystemMatrix K (seTruncM (1 : ℝ) 2 n)
         (seTruncN (1 : ℝ) 2 n) (seStep 1 (min (1 : ℝ) 2) n)).det)) ∧
    ¬ ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let M := seTruncM (1 : ℝ) 2 n; let N := seTruncN (1 : ℝ) 2 n
      let h := seStep 1 (min (1 : ℝ) 2) n; let A := seSincNystromSystemMatrix K M N h
      IsUnit A.det → ∀ yNodes : ℤ → Fin 1 → ℂ,
        A *ᵥ seNystromVec M yNodes = seNystromRhs r g M N h →
          ∀ i : Fin 1, ∀ t : ℝ, 0 < t →
            ‖y i (t : ℂ) - seSincCollocationApprox r K g yNodes M N h t i‖ ≤
              (C + CHat * ‖A⁻¹‖) * Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1) *
                Real.exp (-Real.sqrt (Real.pi * 1 * min (1 : ℝ) 2 * (n : ℝ))) := by
  intro K y g r
  let H : ℝ := max 1 (machidaConst1 * tildeCD 1)
  have hH_ge1 : 1 ≤ H := le_max_left 1 _
  have hK_diff : ∀ i j : Fin 1, DifferentiableOn ℂ (fun z ↦ K z i j) (seDomain 1) :=
    fun _ _ ↦ differentiableOn_const 0
  have hK_bound : ∀ z ∈ seDomain 1, ∀ i j : Fin 1, ‖K z i j‖ ≤ (1 : ℝ) :=
    fun _ _ _ _ ↦ by simp [K]
  have hy_diff : ∀ i : Fin 1, DifferentiableOn ℂ (y i) (seDomain 1) := fun _ ↦
    (Complex.differentiable_exp.comp (differentiable_id.const_mul (-2))).differentiableOn
  have hy_bound : ∀ z ∈ seDomain 1, ∀ i : Fin 1,
      ‖y i z‖ ≤ 1 * ‖z / (1 + z)‖ ^ ((1 : ℝ) - 1) * ‖Complex.exp (-z)‖ ^ (2 : ℝ) :=
    fun z _ _ ↦ by dsimp [y]; rw [norm_exp_neg_two_mul]; simp
  have hg_diff : ∀ i : Fin 1, DifferentiableOn ℂ (fun z ↦ g z i) (seDomain 1) := fun _ ↦
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul (-2))).const_mul
      _).differentiableOn
  have hg_bound : ∀ z ∈ seDomain 1, ∀ i : Fin 1,
      ‖g z i‖ ≤ 2 * ‖z / (1 + z)‖ ^ ((1 : ℝ) - 1) * ‖Complex.exp (-z)‖ ^ (2 : ℝ) :=
    fun z _ _ ↦ by
      dsimp [g]; rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_exp_neg_two_mul]
      simp
  have hy_cont : ∀ i : Fin 1, ContinuousOn (fun t : ℝ ↦ y i (t : ℂ)) (Set.Ici 0) := fun _ ↦
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hy_init : ∀ i : Fin 1, y i 0 = r i := fun _ ↦ by dsimp [y, r]; simp
  have hy_deriv : ∀ i : Fin 1, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ ↦ y i (s : ℂ))
        ((∑ k : Fin 1, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i) t := fun i t _ ↦ by
    have hrhs : (∑ k : Fin 1, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i =
        -2 * Complex.exp (-2 * (t : ℂ)) := by rw [Fin.sum_univ_one]; dsimp [K, g]; simp
    exact hrhs ▸ (((Complex.hasDerivAt_exp (-2 * (t : ℂ))).comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).const_mul (-2))).comp_ofReal).congr_deriv (by ring)
  have hy_eq : ∀ i : Fin 1, ∀ t : ℝ, 0 < t → y i (t : ℂ) = r i +
      ∫ s in (0 : ℝ)..t, ((∑ k : Fin 1, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i) :=
    volterra_eq_of_ode_se zero_lt_one zero_lt_one le_rfl (by norm_num) zero_lt_one zero_lt_one
      (by norm_num) hK_diff hK_bound hy_diff hy_bound hg_diff hg_bound hy_cont hy_init hy_deriv
  have hy_r : ∀ z ∈ seDomain 1, ∀ i : Fin 1, ‖y i z - r i‖ ≤ H * ‖z / (1 + z)‖ ^ (1 : ℝ) :=
    fun z hz _ ↦ by
      have h1 : ‖1 - Complex.exp (-z)‖ ≤ machidaConst1 * ‖z / (1 + z)‖ :=
        norm_one_sub_exp_neg_le_of_mem_seDomain_machida zero_lt_one one_lt_pi' hz
      have h2 : ‖1 + Complex.exp (-z)‖ ≤ tildeCD 1 := by
        rw [tildeCD_def]; exact (norm_add_le 1 _).trans
          (by rw [norm_one]; linarith [norm_exp_neg_le_of_mem_seDomain zero_lt_one one_lt_pi' hz])
      have h3 : ‖y 0 z - r 0‖ ≤ (machidaConst1 * tildeCD 1) * ‖z / (1 + z)‖ := by
        rw [show y 0 z - r 0 = -(1 - Complex.exp (-z)) * (1 + Complex.exp (-z)) by
          dsimp [y, r]; rw [exp_neg_two_mul_eq]; ring, norm_mul, norm_neg]
        exact (mul_le_mul h1 h2 (norm_nonneg _)
          (mul_nonneg machidaConst1_pos.le (norm_nonneg _))).trans_eq (by ring)
      rw [Real.rpow_one]
      exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _))
  have hy_exp : ∀ z ∈ seDomain 1, ∀ i : Fin 1, ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ (2 : ℝ) :=
    fun z _ _ ↦ by
      dsimp [y]; rw [norm_exp_neg_two_mul]; exact le_mul_of_one_le_left (by positivity) hH_ge1
  have hA_eq : ∀ M N : ℕ, ∀ h : ℝ, seSincNystromSystemMatrix K M N h = 1 := fun M N h ↦ by
    rw [seSincNystromSystemMatrix_eq]; ext p q; simp [K]
  refine ⟨⟨⟨1, zero_lt_one, 1, zero_lt_one, 2, by norm_num, H, lt_of_lt_of_le zero_lt_one hH_ge1,
    hK_diff, hK_bound, hy_diff, hy_bound, hg_diff, hg_bound,
    hy_cont, hy_init, hy_deriv, hy_eq, hy_r, hy_exp⟩,
    fun n _ ↦ by rw [hA_eq, Matrix.det_one]; exact isUnit_one⟩, ?_⟩
  rintro ⟨C, hC_pos, CHat, hCHat_pos, hclaim⟩
  obtain ⟨C_n, hC_n_pos, CHat_n, hCHat_n_pos, hnys⟩ := thm_seSinc_Nystrom zero_lt_one one_lt_pi'
    zero_lt_one le_rfl (by norm_num) zero_lt_one zero_lt_one (by norm_num)
    hK_diff hK_bound hy_diff hy_bound hg_diff hg_bound hy_eq
  let C_tot : ℝ := C + CHat + C_n + CHat_n
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  let k : ℕ := Nat.ceil ((384 * C_tot * Real.exp 2) ^ 2) + 1
  let n : ℕ := 2 * k
  have hn_pos : 1 ≤ n := by omega
  have hmin12 : min (1 : ℝ) 2 = 1 := by norm_num
  let M : ℕ := seTruncM (1 : ℝ) 2 n; let N : ℕ := seTruncN (1 : ℝ) 2 n
  let h : ℝ := seStep 1 (min (1 : ℝ) 2) n; let A := seSincNystromSystemMatrix K M N h
  have hN_eq : N = k := by
    dsimp [N, n]; rw [seTruncN_eq, ite_eq_left_iff.mpr (by intro h'; exact absurd hmin12 h'),
      show (1 : ℝ) / 2 * ((2 * k : ℕ) : ℝ) = (k : ℝ) by push_cast; ring, Nat.ceil_natCast]
  have hA1 : A = 1 := hA_eq M N h
  have hA_det : IsUnit A.det := by rw [hA1, Matrix.det_one]; exact isUnit_one
  have hA_inv : ‖A⁻¹‖ ≤ 1 := by rw [hA1, inv_one, norm_one]
  have hh_pos : 0 < h := seStep_pos' zero_lt_one (by norm_num) hn_pos
  let yNodes := seNystromSol r K g M N h
  have hsys : A *ᵥ seNystromVec M yNodes = seNystromRhs r g M N h :=
    seNystrom_sol_spec r K g M N h hA_det
  let t : ℝ := seTransform (((N : ℝ) + 1) * h)
  let pPsi : ℂ := seSincCollocationLimit r K g yNodes M N h 0
  have hcol_bd := (hclaim n hn_pos); dsimp only at hcol_bd
  have hcol_pt := hcol_bd hA_det yNodes hsys 0 t (seTransform_pos _)
  have hp_bd : ‖pPsi‖ ≤ (C_n + CHat_n) * Real.sqrt (n : ℝ) *
      Real.exp (-Real.sqrt (Real.pi * (n : ℝ))) := by
    have hnys_n := hnys n hn_pos; dsimp only at hnys_n
    have hp0 := norm_sub_seSincCollocationLimit_le r K g yNodes M N hh_pos y
      (β := 2) (by norm_num) 0 (fun s hs ↦ hnys_n hA_det yNodes hsys 0 s hs) (fun s _ ↦ by
        dsimp [y]; rw [norm_exp_neg_two_mul]; exact le_mul_of_one_le_left (by positivity) le_rfl)
    rw [sub_zero] at hp0
    have hfac : C_n + CHat_n * ‖A⁻¹‖ ≤ C_n + CHat_n :=
      add_le_add le_rfl (mul_le_of_le_one_right hCHat_n_pos.le hA_inv)
    simpa only [hmin12, mul_one] using (hp0.trans (by gcongr) : ‖pPsi‖ ≤
      (C_n + CHat_n) * Real.sqrt (n : ℝ) *
        Real.exp (-Real.sqrt (Real.pi * 1 * min (1 : ℝ) 2 * (n : ℝ))))
  have hcol_rhs : ‖y 0 (t : ℂ) - seSincCollocationApprox r K g yNodes M N h t 0‖ ≤
      (C + CHat) * Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1) *
        Real.exp (-Real.sqrt (Real.pi * (n : ℝ))) := by
    have hfac : C + CHat * ‖A⁻¹‖ ≤ C + CHat :=
      add_le_add le_rfl (mul_le_of_le_one_right hCHat_pos.le hA_inv)
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))
    have hcol1 : ‖y 0 (t : ℂ) - seSincCollocationApprox r K g yNodes M N h t 0‖ ≤
        (C + CHat) * Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1) *
          Real.exp (-Real.sqrt (Real.pi * 1 * min (1 : ℝ) 2 * (n : ℝ))) :=
      hcol_pt.trans (by gcongr)
    simpa only [hmin12, mul_one] using hcol1
  have happrox_eq : seSincCollocationApprox r K g yNodes M N h t 0 =
      Complex.exp (-(t : ℂ)) + pPsi * (1 - Complex.exp (-(t : ℂ))) := by
    rw [seSincCollocationApprox_beyond_N r K g yNodes hh_pos 0, boundaryInterp_def,
      Complex.exp_neg]
    field_simp [Complex.exp_ne_zero (t : ℂ)]; ring
  have hone_sub_le : ‖1 - Complex.exp (-(t : ℂ))‖ ≤ 1 := by
    have hle1 : Real.exp (-t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (seTransform_pos _).le)
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith [Real.exp_pos (-t)]
  have hrev_tri : ‖Complex.exp (-2 * (t : ℂ)) - Complex.exp (-(t : ℂ))‖ ≤
      ‖y 0 (t : ℂ) - seSincCollocationApprox r K g yNodes M N h t 0‖ + ‖pPsi‖ := by
    have h1 := norm_sub_norm_le (Complex.exp (-2 * (t : ℂ)) - Complex.exp (-(t : ℂ)))
      (pPsi * (1 - Complex.exp (-(t : ℂ))))
    rw [show Complex.exp (-2 * (t : ℂ)) - Complex.exp (-(t : ℂ)) -
        pPsi * (1 - Complex.exp (-(t : ℂ))) =
        y 0 (t : ℂ) - seSincCollocationApprox r K g yNodes M N h t 0 by
      rw [happrox_eq]; dsimp [y]; ring] at h1
    have h2 : ‖pPsi * (1 - Complex.exp (-(t : ℂ)))‖ ≤ ‖pPsi‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hone_sub_le
    linarith
  have hlog_ge1 : 1 ≤ Real.log ((n : ℝ) + 1) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    exact (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hcomb : ‖Complex.exp (-2 * (t : ℂ)) - Complex.exp (-(t : ℂ))‖ ≤
      C_tot * Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1) *
        Real.exp (-Real.sqrt (Real.pi * (n : ℝ))) := by
    have hp_le : ‖pPsi‖ ≤ (C_n + CHat_n) * Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1) *
        Real.exp (-Real.sqrt (Real.pi * (n : ℝ))) := hp_bd.trans (by
      have hmul := le_mul_of_one_le_right (Real.sqrt_nonneg (n : ℝ)) hlog_ge1
      nlinarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ C_n + CHat_n),
        Real.exp_pos (-Real.sqrt (Real.pi * (n : ℝ)))])
    exact (hrev_tri.trans (add_le_add hcol_rhs hp_le)).trans_eq (by dsimp [C_tot]; ring)
  have ht_eq : t = seTransform (((k : ℝ) + 1) * Real.sqrt (Real.pi / (n : ℝ))) := by
    dsimp [t, h]; rw [hN_eq, seStep_def, hmin12, one_mul, mul_one]
  exact absurd (ht_eq ▸ hcomb) (literal_disproof_asymptotic_contradiction hC_tot_pos)

/-- Negation of the literal universally quantified statement of `\label{thm:SE-Sinc-collocation}`
when the assumption `β ≤ 1` is omitted. -/
theorem not_seSinc_collocation_literal :
    ¬ (∀ {m : ℕ} {d α β M_K c_y c_g H : ℝ},
      0 < d → d < Real.pi → 0 < α → α ≤ 1 → 0 < β → 0 < M_K → 0 < c_y → 0 < c_g → 0 < H →
      ∀ {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ}
        {r : Fin m → ℂ},
      (∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (seDomain d)) →
      (∀ z ∈ seDomain d, ∀ i j : Fin m, ‖K z i j‖ ≤ M_K) →
      (∀ i : Fin m, DifferentiableOn ℂ (y i) (seDomain d)) →
      (∀ z ∈ seDomain d, ∀ i : Fin m,
        ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) →
      (∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (seDomain d)) →
      (∀ z ∈ seDomain d, ∀ i : Fin m,
        ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) →
      (∀ i : Fin m, ∀ t : ℝ, 0 < t → y i (t : ℂ) = r i +
        ∫ s in (0 : ℝ)..t, ((∑ k : Fin m, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i)) →
      (∀ z ∈ seDomain d, ∀ i : Fin m, ‖y i z - r i‖ ≤ H * ‖z / (1 + z)‖ ^ α) →
      (∀ z ∈ seDomain d, ∀ i : Fin m, ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ β) →
      ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
        let M := seTruncM α β n; let N := seTruncN α β n
        let h := seStep d (min α β) n; let A := seSincNystromSystemMatrix K M N h
        IsUnit A.det → ∀ yNodes : ℤ → Fin m → ℂ,
          A *ᵥ seNystromVec M yNodes = seNystromRhs r g M N h →
            ∀ i : Fin m, ∀ t : ℝ, 0 < t →
              ‖y i (t : ℂ) - seSincCollocationApprox r K g yNodes M N h t i‖ ≤
                (C + CHat * ‖A⁻¹‖) * Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1) *
                  Real.exp (-Real.sqrt (Real.pi * d * min α β * (n : ℝ)))) := by
  intro hall
  obtain ⟨⟨⟨M_K, hMK, c_y, hcy, c_g, hcg, H, hH, hKd, hKb, hyd, hyb, hgd, hgb, _, _, _,
    hyeq, hyr, hyexp⟩, _⟩, hnot⟩ := thm_seSinc_collocation_literal_disproof
  exact hnot (@hall 1 1 1 2 M_K c_y c_g H zero_lt_one one_lt_pi' zero_lt_one le_rfl (by norm_num)
    hMK hcy hcg hH 0 (fun _ z ↦ Complex.exp (-2 * z)) (fun z _ ↦ -2 * Complex.exp (-2 * z))
    (fun _ ↦ 1) hKd hKb hyd hyb hgd hgb hyeq hyr hyexp)

/-! ### 5. Standing-Hypothesis Non-Vacuity Witness -/

/-- Coupled `m = 1` non-vacuity witness for `thm_seSinc_collocation_of_ode`: `y(t) = e^{-t}`
solves `y'(t) = -(1/20) e^{-t} y(t) + ((1/20) e^{-2t} - e^{-t})`, `y(0) = 1` on `[0, ∞)` with
all `seDomain 1` analyticity and Hölder decay assumptions (`α = 1`, `β = 1`, `d = 1`),
`IsUnit A.det` holds for all `n ≥ 1`, and `seSincCollocationApprox` converges at rate
`O((C + CHat * ‖A⁻¹‖) * √n * log(n + 1) * exp(-√(π n)))`. -/
theorem seSincCollocation_witness :
    let K : ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun z _ _ ↦ -(1 / 20 : ℂ) * Complex.exp (-z)
    let g : ℂ → Fin 1 → ℂ := fun z _ ↦ (1 / 20 : ℂ) * Complex.exp (-2 * z) - Complex.exp (-z)
    let r : Fin 1 → ℂ := fun _ ↦ 1
    (∀ n : ℕ, 1 ≤ n → IsUnit (seSincNystromSystemMatrix K n n (seStep 1 1 n)).det) ∧
      ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
        let A := seSincNystromSystemMatrix K n n (seStep 1 1 n)
        ∀ yNodes : ℤ → Fin 1 → ℂ,
          A *ᵥ seNystromVec n yNodes = seNystromRhs r g n n (seStep 1 1 n) →
            ∀ t : ℝ, 0 < t →
              ‖Complex.exp (-(t : ℂ)) -
                  seSincCollocationApprox r K g yNodes n n (seStep 1 1 n) t 0‖ ≤
                (C + CHat * ‖A⁻¹‖) * Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1) *
                  Real.exp (-Real.sqrt (Real.pi * (n : ℝ))) := by
  intro K g r
  refine ⟨seSincNystrom_witness.1, ?_⟩
  let y : Fin 1 → ℂ → ℂ := fun _ z ↦ Complex.exp (-z)
  let M_K : ℝ := (1 / 20 : ℝ) * (1 / Real.cos (1 / 2))
  let c_g : ℝ := (1 / 20 : ℝ) * (1 / Real.cos (1 / 2)) + 1
  let H : ℝ := max 1 machidaConst1
  have hH_ge1 : 1 ≤ H := le_max_left 1 _
  have hcos_pos : 0 < Real.cos (1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [one_lt_pi']⟩
  have hK_bound : ∀ z ∈ seDomain 1, ∀ i j : Fin 1, ‖K z i j‖ ≤ M_K := fun z hz _ _ ↦ by
    dsimp [K, M_K]; rw [norm_mul, norm_neg, show ‖(1 / 20 : ℂ)‖ = 1 / 20 by norm_num]
    exact mul_le_mul_of_nonneg_left
      (norm_exp_neg_le_of_mem_seDomain zero_lt_one one_lt_pi' hz) (by norm_num)
  have hg_bound : ∀ z ∈ seDomain 1, ∀ i : Fin 1,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ ((1 : ℝ) - 1) * ‖Complex.exp (-z)‖ ^ (1 : ℝ) :=
    fun z hz _ ↦ by
      have hsub : g z 0 = ((1 / 20 : ℂ) * Complex.exp (-z) - 1) * Complex.exp (-z) := by
        dsimp [g]; rw [exp_neg_two_mul_eq]; ring
      have h1 : ‖(1 / 20 : ℂ) * Complex.exp (-z) - 1‖ ≤ c_g := (norm_sub_le _ _).trans (by
        rw [norm_mul, show ‖(1 / 20 : ℂ)‖ = 1 / 20 by norm_num, norm_one]
        dsimp [c_g]; linarith [norm_exp_neg_le_of_mem_seDomain zero_lt_one one_lt_pi' hz])
      rw [hsub, norm_mul, sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hy_deriv : ∀ i : Fin 1, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ ↦ y i (s : ℂ))
        ((∑ k : Fin 1, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i) t := fun i t _ ↦ by
    have hrhs : (∑ k : Fin 1, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i =
        -Complex.exp (-(t : ℂ)) := by
      rw [Fin.sum_univ_one]; dsimp [K, y, g]; rw [exp_neg_two_mul_eq]; ring
    exact hrhs ▸ (((Complex.hasDerivAt_exp (-(t : ℂ))).comp (t : ℂ)
      (hasDerivAt_neg (t : ℂ))).comp_ofReal).congr_deriv (by ring)
  have hy_r : ∀ z ∈ seDomain 1, ∀ i : Fin 1, ‖y i z - r i‖ ≤ H * ‖z / (1 + z)‖ ^ (1 : ℝ) :=
    fun z hz _ ↦ by
      dsimp [y, r]; rw [norm_sub_rev, Real.rpow_one]
      have h1 := norm_one_sub_exp_neg_le_of_mem_seDomain_machida zero_lt_one one_lt_pi' hz
      rw [← machidaConst1_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _))
  obtain ⟨C, hC_pos, CHat, hCHat_pos, hmain⟩ := thm_seSinc_collocation_of_ode
    zero_lt_one one_lt_pi' zero_lt_one le_rfl zero_lt_one le_rfl (by dsimp [M_K]; positivity)
    zero_lt_one (by dsimp [c_g]; positivity) (lt_of_lt_of_le zero_lt_one hH_ge1)
    (fun _ _ ↦ ((Complex.differentiable_exp.comp differentiable_id.neg).const_mul
      _).differentiableOn)
    hK_bound
    (fun _ ↦ (Complex.differentiable_exp.comp differentiable_id.neg).differentiableOn)
    (fun _ _ _ ↦ by dsimp [y]; simp)
    (fun _ ↦ (((Complex.differentiable_exp.comp (differentiable_id.const_mul (-2))).const_mul
      _).sub (Complex.differentiable_exp.comp differentiable_id.neg)).differentiableOn)
    hg_bound
    (fun _ ↦ (Complex.continuous_exp.comp Complex.continuous_ofReal.neg).continuousOn)
    (fun _ ↦ by dsimp [y, r]; simp) hy_deriv hy_r (fun z _ _ ↦ by
      dsimp [y]; rw [Real.rpow_one]; exact le_mul_of_one_le_left (norm_nonneg _) hH_ge1)
  refine ⟨C, hC_pos, CHat, hCHat_pos, ?_⟩
  intro n hn A yNodes hsys t ht
  have hM1 : seTruncM (1 : ℝ) 1 n = n := by
    rw [seTruncM_eq]; exact ite_eq_left_iff.mpr fun hne ↦ absurd (min_self (1 : ℝ)) hne
  have hN1 : seTruncN (1 : ℝ) 1 n = n := by
    rw [seTruncN_eq]
    exact ite_eq_right_iff.mpr fun _ ↦ by rw [div_one, one_mul, Nat.ceil_natCast]
  have hpt := hmain n hn; dsimp only at hpt; rw [hM1, hN1, min_self] at hpt
  have hres := hpt (seSincNystrom_witness.1 n hn) yNodes hsys 0 t ht
  rw [mul_one, mul_one] at hres; exact hres

end Papers.arxiv_2306_15175
