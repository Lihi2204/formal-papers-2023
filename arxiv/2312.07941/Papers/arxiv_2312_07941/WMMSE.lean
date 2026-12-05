module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Zhang, Mingjie Shao, Qiang Li, Ju Liu,
   "An efficient algorithm for multiuser sum-rate maximization of large-scale active RIS-aided
   MIMO system", arXiv:2312.07941 (v1), https://arxiv.org/abs/2312.07941. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_07941/README.md.
-/

public import Papers.arxiv_2312_07941.SystemModel

/-!
# Section 3.1 & 3.2: WMMSE Reformulation (Fact 1) and Closed-Form `(u, ρ)` Updates

This module formalizes Section 3.1 ("Reformulation of the Objective Function", Fact 1,
Equation (4)) and the closed-form updates for the auxiliary variables `(u, ρ)` in Section 3.2
(Equation (5), lines 183–198) of Qian Zhang, Mingjie Shao, Qiang Li, and Ju Liu, *"An efficient
algorithm for multiuser sum-rate maximization of large-scale active RIS-aided MIMO system"*
(`arXiv:2312.07941v1`).

## Main declarations

* `Papers.arxiv_2312_07941.wmmseAuxF`, `Papers.arxiv_2312_07941.posOrthant`,
  `Papers.arxiv_2312_07941.wmmseObjective`: Auxiliary MSE function `F_k(w, ϕ, u_k)`, positive
  orthant `ℝ_{++}^K`, and WMMSE surrogate objective `g(w, ϕ, u, ρ)` (Fact 1, Equation (4)).
* `Papers.arxiv_2312_07941.optimalU`, `Papers.arxiv_2312_07941.optimalRho`: Closed-form
  minimizers `u_k^{ℓ+1}` and `ρ_k^{ℓ+1}` for the `u` and `ρ` subproblems in Equation (5)
  (lines 195–196).
* `Papers.arxiv_2312_07941.isMinOn_wmmseObjective_u`,
  `Papers.arxiv_2312_07941.wmmseObjective_u_eq_min_iff`,
  `Papers.arxiv_2312_07941.isMinOn_wmmseObjective_rho`,
  `Papers.arxiv_2312_07941.wmmseObjective_rho_eq_min_iff`: Global optimality and uniqueness of
  the closed-form `u^{ℓ+1}` and `ρ^{ℓ+1}` updates.
* `Papers.arxiv_2312_07941.fact_wmmse_profile_eq`,
  `Papers.arxiv_2312_07941.fact_wmmse_isLeast_aux`,
  `Papers.arxiv_2312_07941.fact_wmmse_argmin_iff`,
  `Papers.arxiv_2312_07941.fact_wmmse_global_min_iff`: Complete proof of Fact 1.
-/

@[expose] public section

namespace Papers.arxiv_2312_07941

open Matrix Complex
open scoped BigOperators Matrix

/-- The auxiliary MSE function `F_k(w, ϕ, u_k)` for user `k` in Fact 1 (lines 168–169):
`F_k(w, ϕ, u_k) = |u_k|² (∑_{i=1}^K |h_k^H w_i|² + ‖f_k^H Φ‖₂² σ_v² + σ_k²)
  - 2 Re(u_k^* h_k^H w_k) + 1`. -/
noncomputable def wmmseAuxF {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) (u_k : ℂ) : ℝ :=
  ‖u_k‖ ^ 2 * totalReceivedPower hbar f G σv σ w ϕ k -
    2 * (star u_k * (star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w k)).re + 1

theorem wmmseAuxF_def {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) (u_k : ℂ) :
    wmmseAuxF hbar f G σv σ w ϕ k u_k =
      ‖u_k‖ ^ 2 * totalReceivedPower hbar f G σv σ w ϕ k -
        2 * (star u_k * (star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w k)).re + 1 := rfl

/-- The strictly positive orthant `ℝ_{++}^K = {ρ : Fin K → ℝ | ∀ k, 0 < ρ k}` for the weight vector
`ρ` in Fact 1 (line 164). -/
def posOrthant (K : ℕ) : Set (Fin K → ℝ) :=
  {ρ | ∀ k : Fin K, 0 < ρ k}

@[simp, grind =]
theorem mem_posOrthant_iff {K : ℕ} {ρ : Fin K → ℝ} :
    ρ ∈ posOrthant K ↔ ∀ k : Fin K, 0 < ρ k := Iff.rfl

/-- The reformulated WMMSE objective function
`g(w, ϕ, u, ρ) = ∑_{k=1}^K (ρ_k F_k(w, ϕ, u_k) - log(ρ_k))` (Fact 1, Equation (4), line 167). -/
noncomputable def wmmseObjective {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (u : Fin K → ℂ) (ρ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, (ρ k * wmmseAuxF hbar f G σv σ w ϕ k (u k) - Real.log (ρ k))

theorem wmmseObjective_def {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (u : Fin K → ℂ) (ρ : Fin K → ℝ) :
    wmmseObjective hbar f G σv σ w ϕ u ρ =
      ∑ k : Fin K, (ρ k * wmmseAuxF hbar f G σv σ w ϕ k (u k) - Real.log (ρ k)) := rfl

/-- The closed-form optimal receiver scalar `u_k^{ℓ+1}` (Section 3.2, line 195):
`u_k^{ℓ+1} = (h_k^H w_k) / (∑_{i=1}^K |h_k^H w_i|² + ‖f_k^H Φ‖₂² σ_v² + σ_k²)`. -/
noncomputable def optimalU {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) : ℂ :=
  (star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w k) /
    (totalReceivedPower hbar f G σv σ w ϕ k : ℂ)

theorem optimalU_def {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) :
    optimalU hbar f G σv σ w ϕ k =
      (star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w k) /
        (totalReceivedPower hbar f G σv σ w ϕ k : ℂ) := rfl

/-- The closed-form optimal weight `ρ_k^{ℓ+1} = (1 - (u_k^{ℓ+1})^* h_k^H w_k)⁻¹`
(Section 3.2, line 196). -/
noncomputable def optimalRho {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) : ℝ :=
  (1 - (star (optimalU hbar f G σv σ w ϕ k) *
    (star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w k)).re)⁻¹

theorem optimalRho_def {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) :
    optimalRho hbar f G σv σ w ϕ k =
      (1 - (star (optimalU hbar f G σv σ w ϕ k) *
        (star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w k)).re)⁻¹ := rfl

/-- The product `(u_k^{ℓ+1})^* h_k^H w_k` equals `|h_k^H w_k|² / D_k` as a complex number. -/
theorem star_optimalU_mul_inner {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) :
    star (optimalU hbar f G σv σ w ϕ k) *
        (star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w k) =
      ((signalPower (hbar k) (f k) G (w k) ϕ /
        totalReceivedPower hbar f G σv σ w ϕ k : ℝ) : ℂ) := by
  rw [optimalU_def, signalPower_def]
  set s : ℂ := star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w k
  set D : ℝ := totalReceivedPower hbar f G σv σ w ϕ k
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
    Complex.conj_mul', Complex.ofReal_div, Complex.ofReal_pow]

@[grind =]
theorem star_optimalU_mul_inner_re {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) :
    (star (optimalU hbar f G σv σ w ϕ k) *
        (star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w k)).re =
      signalPower (hbar k) (f k) G (w k) ϕ /
        totalReceivedPower hbar f G σv σ w ϕ k := by
  rw [star_optimalU_mul_inner, Complex.ofReal_re]

@[grind =]
theorem star_optimalU_mul_inner_im {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) :
    (star (optimalU hbar f G σv σ w ϕ k) *
        (star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w k)).im = 0 := by
  rw [star_optimalU_mul_inner, Complex.ofReal_im]

/-- In complex form as well, `(1 - (u_k^{ℓ+1})^* h_k^H w_k)⁻¹ = (optimalRho ... k : ℂ)`. -/
theorem inv_one_sub_star_optimalU_mul_inner {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) :
    (1 - star (optimalU hbar f G σv σ w ϕ k) *
        (star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w k))⁻¹ =
      (optimalRho hbar f G σv σ w ϕ k : ℂ) := by
  rw [optimalRho_def, star_optimalU_mul_inner, Complex.ofReal_re,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv]

/-- Exact completion of the square for `F_k(w, ϕ, u_k)` around `optimalU`:
`F_k(w, ϕ, u_k) - F_k(w, ϕ, u_k^⋆) = D_k ‖u_k - u_k^⋆‖²`. -/
theorem wmmseAuxF_sub_optimalU {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) (hσ : σ k ≠ 0) (u_k : ℂ) :
    wmmseAuxF hbar f G σv σ w ϕ k u_k -
        wmmseAuxF hbar f G σv σ w ϕ k (optimalU hbar f G σv σ w ϕ k) =
      totalReceivedPower hbar f G σv σ w ϕ k *
        ‖u_k - optimalU hbar f G σv σ w ϕ k‖ ^ 2 := by
  have hD_pos : 0 < totalReceivedPower hbar f G σv σ w ϕ k :=
    totalReceivedPower_pos hbar f G σv σ w ϕ k hσ
  have hD_ne : totalReceivedPower hbar f G σv σ w ϕ k ≠ 0 := hD_pos.ne'
  set s : ℂ := star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w k
  set D : ℝ := totalReceivedPower hbar f G σv σ w ϕ k
  set u_star : ℂ := optimalU hbar f G σv σ w ϕ k
  have hu_star : u_star = s / (D : ℂ) := rfl
  have h_norm_ustar : ‖u_star‖ ^ 2 * D = ‖s‖ ^ 2 / D := by
    rw [hu_star, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD_pos, div_pow]
    field_simp [hD_ne]
  have h_re_ustar : (star u_star * s).re = ‖s‖ ^ 2 / D := by
    simpa [signalPower_def, s, D, u_star] using
      star_optimalU_mul_inner_re hbar f G σv σ w ϕ k
  have h_re_u : (star u_k * u_star).re * D = (star u_k * s).re := by
    rw [hu_star, mul_div_assoc', Complex.div_ofReal_re, div_mul_cancel₀ _ hD_ne]
  rw [wmmseAuxF_def, wmmseAuxF_def, norm_sub_sq_complex]
  calc
    (‖u_k‖ ^ 2 * D - 2 * (star u_k * s).re + 1) -
        (‖u_star‖ ^ 2 * D - 2 * (star u_star * s).re + 1)
      = ‖u_k‖ ^ 2 * D - 2 * ((star u_k * u_star).re * D) + ‖u_star‖ ^ 2 * D := by
        linarith [h_norm_ustar, h_re_ustar, h_re_u]
    _ = D * (‖u_k‖ ^ 2 - 2 * (star u_k * u_star).re + ‖u_star‖ ^ 2) := by ring

/-- At the optimal receiver weight `u_k^{ℓ+1}`,
`F_k(w, ϕ, u_k^{ℓ+1}) = 1 - Re((u_k^{ℓ+1})^* h_k^H w_k) = (1 + SINR_k)⁻¹`. -/
theorem wmmseAuxF_optimalU_eq_one_sub {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) (hσ : σ k ≠ 0) :
    wmmseAuxF hbar f G σv σ w ϕ k (optimalU hbar f G σv σ w ϕ k) =
      1 - (star (optimalU hbar f G σv σ w ϕ k) *
        (star (effectiveChannel (hbar k) (f k) G ϕ) ⬝ᵥ w k)).re := by
  have hD_pos : 0 < totalReceivedPower hbar f G σv σ w ϕ k :=
    totalReceivedPower_pos hbar f G σv σ w ϕ k hσ
  have hD_ne : totalReceivedPower hbar f G σv σ w ϕ k ≠ 0 := hD_pos.ne'
  rw [wmmseAuxF_def, star_optimalU_mul_inner_re, optimalU_def, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD_pos, div_pow, signalPower_def]
  field_simp [hD_ne]
  ring

theorem wmmseAuxF_optimalU_eq_inv_one_add_sinr {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) (hσ : σ k ≠ 0) :
    wmmseAuxF hbar f G σv σ w ϕ k (optimalU hbar f G σv σ w ϕ k) =
      (1 + sinr hbar f G σv σ w ϕ k)⁻¹ := by
  have hD_pos : 0 < totalReceivedPower hbar f G σv σ w ϕ k :=
    totalReceivedPower_pos hbar f G σv σ w ϕ k hσ
  rw [wmmseAuxF_optimalU_eq_one_sub hbar f G σv σ w ϕ k hσ,
    star_optimalU_mul_inner_re, one_add_sinr_eq_div hbar f G σv σ w ϕ k hσ, inv_div]
  rw [sub_div' hD_pos.ne', totalReceivedPower_eq_signalPower_add_interferencePlusNoise]
  ring

theorem wmmseAuxF_pos {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) (hσ : σ k ≠ 0) (u_k : ℂ) :
    0 < wmmseAuxF hbar f G σv σ w ϕ k u_k := by
  have hsub := wmmseAuxF_sub_optimalU hbar f G σv σ w ϕ k hσ u_k
  have hmin : 0 < wmmseAuxF hbar f G σv σ w ϕ k (optimalU hbar f G σv σ w ϕ k) := by
    rw [wmmseAuxF_optimalU_eq_inv_one_add_sinr hbar f G σv σ w ϕ k hσ]
    exact inv_pos.mpr (one_add_sinr_pos hbar f G σv σ w ϕ k)
  have hD : 0 ≤ totalReceivedPower hbar f G σv σ w ϕ k *
      ‖u_k - optimalU hbar f G σv σ w ϕ k‖ ^ 2 :=
    mul_nonneg (totalReceivedPower_nonneg hbar f G σv σ w ϕ k) (sq_nonneg _)
  linarith

/-- The optimal weight `optimalRho` equals `(F_k(w, ϕ, u_k^{ℓ+1}))⁻¹ = 1 + SINR_k > 0`. -/
theorem optimalRho_eq_inv_wmmseAuxF {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) (hσ : σ k ≠ 0) :
    optimalRho hbar f G σv σ w ϕ k =
      (wmmseAuxF hbar f G σv σ w ϕ k (optimalU hbar f G σv σ w ϕ k))⁻¹ := by
  rw [optimalRho_def, wmmseAuxF_optimalU_eq_one_sub hbar f G σv σ w ϕ k hσ]

@[simp, grind =]
theorem optimalRho_eq_one_add_sinr {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) (hσ : σ k ≠ 0) :
    optimalRho hbar f G σv σ w ϕ k = 1 + sinr hbar f G σv σ w ϕ k := by
  rw [optimalRho_eq_inv_wmmseAuxF hbar f G σv σ w ϕ k hσ,
    wmmseAuxF_optimalU_eq_inv_one_add_sinr hbar f G σv σ w ϕ k hσ, inv_inv]

theorem optimalRho_pos {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (k : Fin K) (hσ : σ k ≠ 0) :
    0 < optimalRho hbar f G σv σ w ϕ k := by
  rw [optimalRho_eq_one_add_sinr hbar f G σv σ w ϕ k hσ]
  exact one_add_sinr_pos hbar f G σv σ w ϕ k

theorem optimalRho_mem_posOrthant {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (hσ : ∀ k, σ k ≠ 0) :
    optimalRho hbar f G σv σ w ϕ ∈ posOrthant K :=
  fun k => optimalRho_pos hbar f G σv σ w ϕ k (hσ k)

/-- Global optimality of the closed-form `u^{ℓ+1}` update (Equation (5), line 185 & line 195):
for any `ρ ∈ ℝ_{++}^K`, `optimalU` minimizes `u ↦ g(w, ϕ, u, ρ)` over `ℂ^K`. -/
theorem isMinOn_wmmseObjective_u {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (ρ : Fin K → ℝ)
    (hσ : ∀ k, σ k ≠ 0) (hρ : ρ ∈ posOrthant K) :
    IsMinOn (fun u => wmmseObjective hbar f G σv σ w ϕ u ρ) Set.univ
      (optimalU hbar f G σv σ w ϕ) := by
  intro u _
  simp only [wmmseObjective_def]
  refine Finset.sum_le_sum fun k _ => ?_
  have hsub := wmmseAuxF_sub_optimalU hbar f G σv σ w ϕ k (hσ k) (u k)
  have hF_le : wmmseAuxF hbar f G σv σ w ϕ k (optimalU hbar f G σv σ w ϕ k) ≤
      wmmseAuxF hbar f G σv σ w ϕ k (u k) := by
    have hD : 0 ≤ totalReceivedPower hbar f G σv σ w ϕ k *
        ‖u k - optimalU hbar f G σv σ w ϕ k‖ ^ 2 :=
      mul_nonneg (totalReceivedPower_nonneg hbar f G σv σ w ϕ k) (sq_nonneg _)
    linarith
  have hρk : 0 ≤ ρ k := (hρ k).le
  linarith [mul_le_mul_of_nonneg_left hF_le hρk]

/-- Strict uniqueness of the `u^{ℓ+1}` minimizer (Equation (5), line 185 & line 195). -/
theorem wmmseObjective_u_eq_min_iff {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (ρ : Fin K → ℝ) (u : Fin K → ℂ)
    (hσ : ∀ k, σ k ≠ 0) (hρ : ρ ∈ posOrthant K) :
    wmmseObjective hbar f G σv σ w ϕ u ρ =
      wmmseObjective hbar f G σv σ w ϕ (optimalU hbar f G σv σ w ϕ) ρ ↔
      u = optimalU hbar f G σv σ w ϕ := by
  constructor
  · intro heq
    have hdiff : ∑ k : Fin K, ρ k * totalReceivedPower hbar f G σv σ w ϕ k *
        ‖u k - optimalU hbar f G σv σ w ϕ k‖ ^ 2 = 0 := by
      have h1 : wmmseObjective hbar f G σv σ w ϕ u ρ -
          wmmseObjective hbar f G σv σ w ϕ (optimalU hbar f G σv σ w ϕ) ρ = 0 :=
        sub_eq_zero.mpr heq
      rw [wmmseObjective_def, wmmseObjective_def, ← Finset.sum_sub_distrib] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub := wmmseAuxF_sub_optimalU hbar f G σv σ w ϕ k (hσ k) (u k)
      linarith [congrArg (ρ k * ·) hsub]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_nonneg (mul_nonneg (hρ k).le (totalReceivedPower_nonneg hbar f G σv σ w ϕ k))
        (sq_nonneg _))).mp hdiff
    ext k
    have hk := hall k (Finset.mem_univ k)
    have hρk : (ρ k) ≠ 0 := (hρ k).ne'
    have hDk : totalReceivedPower hbar f G σv σ w ϕ k ≠ 0 :=
      (totalReceivedPower_pos hbar f G σv σ w ϕ k (hσ k)).ne'
    have hnorm : ‖u k - optimalU hbar f G σv σ w ϕ k‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp hk with hρD | hn
      · exfalso
        exact mul_ne_zero hρk hDk hρD
      · exact hn
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  · rintro rfl
    rfl

/-- Elementary scalar inequality `1 - log(F⁻¹) ≤ ρ F - log(ρ)` for all `ρ > 0` and `F > 0`,
with equality iff `ρ = F⁻¹`. -/
private theorem one_add_log_le_mul_sub_log {ρ F : ℝ} (hρ : 0 < ρ) (hF : 0 < F) :
    F⁻¹ * F - Real.log F⁻¹ ≤ ρ * F - Real.log ρ := by
  have hρF : 0 < ρ * F := mul_pos hρ hF
  have hlog := Real.log_le_sub_one_of_pos hρF
  rw [Real.log_mul hρ.ne' hF.ne'] at hlog
  rw [inv_mul_cancel₀ hF.ne', Real.log_inv]
  linarith

private theorem one_add_log_eq_mul_sub_log_iff {ρ F : ℝ} (hρ : 0 < ρ) (hF : 0 < F) :
    ρ * F - Real.log ρ = F⁻¹ * F - Real.log F⁻¹ ↔ ρ = F⁻¹ := by
  constructor
  · intro heq
    have hρF : 0 < ρ * F := mul_pos hρ hF
    have hlog_eq : Real.log (ρ * F) = ρ * F - 1 := by
      rw [Real.log_mul hρ.ne' hF.ne']
      rw [inv_mul_cancel₀ hF.ne', Real.log_inv] at heq
      linarith
    have h1 : ρ * F = 1 := by
      by_contra hne
      exact (Real.log_lt_sub_one_of_pos hρF hne).ne hlog_eq
    exact eq_inv_of_mul_eq_one_left h1
  · rintro rfl
    rfl

/-- Global optimality of the closed-form `ρ^{ℓ+1}` update (Equation (5), line 186 & line 196):
at `u^{ℓ+1} = optimalU`, `optimalRho` minimizes `ρ ↦ g(w, ϕ, u^{ℓ+1}, ρ)` over `ℝ_{++}^K`. -/
theorem isMinOn_wmmseObjective_rho {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (hσ : ∀ k, σ k ≠ 0) :
    IsMinOn (fun ρ => wmmseObjective hbar f G σv σ w ϕ (optimalU hbar f G σv σ w ϕ) ρ)
      (posOrthant K) (optimalRho hbar f G σv σ w ϕ) := by
  intro ρ hρ
  simp only [wmmseObjective_def]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [optimalRho_eq_inv_wmmseAuxF hbar f G σv σ w ϕ k (hσ k)]
  exact one_add_log_le_mul_sub_log (hρ k)
    (wmmseAuxF_pos hbar f G σv σ w ϕ k (hσ k) (optimalU hbar f G σv σ w ϕ k))

/-- Strict uniqueness of the `ρ^{ℓ+1}` minimizer over `ℝ_{++}^K` (Equation (5), line 186 &
line 196). -/
theorem wmmseObjective_rho_eq_min_iff {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (ρ : Fin K → ℝ)
    (hσ : ∀ k, σ k ≠ 0) (hρ : ρ ∈ posOrthant K) :
    wmmseObjective hbar f G σv σ w ϕ (optimalU hbar f G σv σ w ϕ) ρ =
      wmmseObjective hbar f G σv σ w ϕ (optimalU hbar f G σv σ w ϕ)
        (optimalRho hbar f G σv σ w ϕ) ↔
      ρ = optimalRho hbar f G σv σ w ϕ := by
  constructor
  · intro heq
    have hdiff : ∑ k : Fin K, ((ρ k *
          wmmseAuxF hbar f G σv σ w ϕ k (optimalU hbar f G σv σ w ϕ k) - Real.log (ρ k)) -
        (optimalRho hbar f G σv σ w ϕ k *
          wmmseAuxF hbar f G σv σ w ϕ k (optimalU hbar f G σv σ w ϕ k) -
          Real.log (optimalRho hbar f G σv σ w ϕ k))) = 0 := by
      rw [Finset.sum_sub_distrib, ← wmmseObjective_def, ← wmmseObjective_def, sub_eq_zero]
      exact heq
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
      rw [sub_nonneg, optimalRho_eq_inv_wmmseAuxF hbar f G σv σ w ϕ k (hσ k)]
      exact one_add_log_le_mul_sub_log (hρ k)
        (wmmseAuxF_pos hbar f G σv σ w ϕ k (hσ k) (optimalU hbar f G σv σ w ϕ k)))).mp hdiff
    ext k
    have hk := sub_eq_zero.mp (hall k (Finset.mem_univ k))
    rw [optimalRho_eq_inv_wmmseAuxF hbar f G σv σ w ϕ k (hσ k)] at hk ⊢
    exact (one_add_log_eq_mul_sub_log_iff (hρ k)
      (wmmseAuxF_pos hbar f G σv σ w ϕ k (hσ k) (optimalU hbar f G σv σ w ϕ k))).mp hk
  · rintro rfl
    rfl

/-- Joint optimality of `(optimalU, optimalRho)` for `(u, ρ) ↦ g(w, ϕ, u, ρ)` over
`ℂ^K × ℝ_{++}^K`. -/
theorem wmmseObjective_optimalU_optimalRho_le {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (u : Fin K → ℂ) (ρ : Fin K → ℝ)
    (hσ : ∀ k, σ k ≠ 0) (hρ : ρ ∈ posOrthant K) :
    wmmseObjective hbar f G σv σ w ϕ (optimalU hbar f G σv σ w ϕ)
        (optimalRho hbar f G σv σ w ϕ) ≤
      wmmseObjective hbar f G σv σ w ϕ u ρ := by
  calc
    wmmseObjective hbar f G σv σ w ϕ (optimalU hbar f G σv σ w ϕ)
        (optimalRho hbar f G σv σ w ϕ)
      ≤ wmmseObjective hbar f G σv σ w ϕ (optimalU hbar f G σv σ w ϕ) ρ :=
        isMinOn_wmmseObjective_rho hbar f G σv σ w ϕ hσ hρ
    _ ≤ wmmseObjective hbar f G σv σ w ϕ u ρ :=
        isMinOn_wmmseObjective_u hbar f G σv σ w ϕ ρ hσ hρ (Set.mem_univ u)

/-- **Fact 1 (Profile identity)**:
Evaluating `g(w, ϕ, u, ρ)` at the closed-form optimal auxiliary variables
`(u^⋆(w, ϕ), ρ^⋆(w, ϕ))` yields the exact affine relation
`g(w, ϕ, u^⋆, ρ^⋆) = K + ln(2) f(w, ϕ)`. -/
theorem fact_wmmse_profile_eq {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (hσ : ∀ k, σ k ≠ 0) :
    wmmseObjective hbar f G σv σ w ϕ (optimalU hbar f G σv σ w ϕ)
        (optimalRho hbar f G σv σ w ϕ) =
      (K : ℝ) + Real.log 2 * negSumRateObjective hbar f G σv σ w ϕ := by
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [wmmseObjective_def, negSumRateObjective_def]
  calc
    ∑ k : Fin K, (optimalRho hbar f G σv σ w ϕ k *
        wmmseAuxF hbar f G σv σ w ϕ k (optimalU hbar f G σv σ w ϕ k) -
        Real.log (optimalRho hbar f G σv σ w ϕ k))
      = ∑ k : Fin K, (1 - Real.log 2 * userRate hbar f G σv σ w ϕ k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hF_pos := wmmseAuxF_pos hbar f G σv σ w ϕ k (hσ k)
          (optimalU hbar f G σv σ w ϕ k)
        rw [optimalRho_eq_inv_wmmseAuxF hbar f G σv σ w ϕ k (hσ k),
          inv_mul_cancel₀ hF_pos.ne']
        rw [← optimalRho_eq_inv_wmmseAuxF hbar f G σv σ w ϕ k (hσ k),
          optimalRho_eq_one_add_sinr hbar f G σv σ w ϕ k (hσ k), userRate_def,
          Real.logb, mul_div_cancel₀ _ hlog2]
    _ = (∑ _k : Fin K, (1 : ℝ)) - Real.log 2 * ∑ k : Fin K, userRate hbar f G σv σ w ϕ k := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = (K : ℝ) + Real.log 2 * (- ∑ k : Fin K, userRate hbar f G σv σ w ϕ k) := by
        simp [mul_neg, sub_eq_add_neg]

/-- **Fact 1 (Exact partial minimization over `(u, ρ)`)**:
For any `(w, ϕ)`, `K + ln(2) f(w, ϕ)` is the exact achieved minimum (`IsLeast`) of
`g(w, ϕ, u, ρ)` over `u ∈ ℂ^K` and `ρ ∈ ℝ_{++}^K`. -/
theorem fact_wmmse_isLeast_aux {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv : ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (ϕ : Fin N → ℂ) (hσ : ∀ k, σ k ≠ 0) :
    IsLeast
      {val : ℝ | ∃ (u : Fin K → ℂ) (ρ : Fin K → ℝ), ρ ∈ posOrthant K ∧
        val = wmmseObjective hbar f G σv σ w ϕ u ρ}
      ((K : ℝ) + Real.log 2 * negSumRateObjective hbar f G σv σ w ϕ) := by
  refine ⟨⟨optimalU hbar f G σv σ w ϕ, optimalRho hbar f G σv σ w ϕ,
    optimalRho_mem_posOrthant hbar f G σv σ w ϕ hσ,
    (fact_wmmse_profile_eq hbar f G σv σ w ϕ hσ).symm⟩, ?_⟩
  rintro _ ⟨u, ρ, hρ, rfl⟩
  rw [← fact_wmmse_profile_eq hbar f G σv σ w ϕ hσ]
  exact wmmseObjective_optimalU_optimalRho_le hbar f G σv σ w ϕ u ρ hσ hρ

/-- **Fact 1 (Equivalence of minimizers between Problems (2) and (4))**:
For any pair `(w^⋆, ϕ^⋆)`, `(w^⋆, ϕ^⋆)` minimizes the negative sum-rate objective `f(w, ϕ)` of
Problem (2) over `feasibleSet` if and only if
`((w^⋆, ϕ^⋆), (optimalU w^⋆ ϕ^⋆, optimalRho w^⋆ ϕ^⋆))` minimizes the WMMSE objective
`g(w, ϕ, u, ρ)` of Problem (4) over `feasibleSet × (ℂ^K × ℝ_{++}^K)`. -/
theorem fact_wmmse_argmin_iff {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv PB PA : ℝ)
    (σ : Fin K → ℝ) (η : Fin N → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (w_star : Fin K → Fin M → ℂ) (ϕ_star : Fin N → ℂ) :
    (∀ w ϕ, (w, ϕ) ∈ feasibleSet G σv PB PA η →
      negSumRateObjective hbar f G σv σ w_star ϕ_star ≤
        negSumRateObjective hbar f G σv σ w ϕ) ↔
    (∀ w ϕ u ρ, (w, ϕ) ∈ feasibleSet G σv PB PA η → ρ ∈ posOrthant K →
      wmmseObjective hbar f G σv σ w_star ϕ_star
        (optimalU hbar f G σv σ w_star ϕ_star)
        (optimalRho hbar f G σv σ w_star ϕ_star) ≤
        wmmseObjective hbar f G σv σ w ϕ u ρ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro hmin w ϕ u ρ hfeas hρ
    have hf_le := hmin w ϕ hfeas
    calc
      wmmseObjective hbar f G σv σ w_star ϕ_star
          (optimalU hbar f G σv σ w_star ϕ_star)
          (optimalRho hbar f G σv σ w_star ϕ_star)
        = (K : ℝ) + Real.log 2 * negSumRateObjective hbar f G σv σ w_star ϕ_star :=
          fact_wmmse_profile_eq hbar f G σv σ w_star ϕ_star hσ
      _ ≤ (K : ℝ) + Real.log 2 * negSumRateObjective hbar f G σv σ w ϕ := by
          linarith [mul_le_mul_of_nonneg_left hf_le hlog2_pos.le]
      _ = wmmseObjective hbar f G σv σ w ϕ
          (optimalU hbar f G σv σ w ϕ) (optimalRho hbar f G σv σ w ϕ) :=
          (fact_wmmse_profile_eq hbar f G σv σ w ϕ hσ).symm
      _ ≤ wmmseObjective hbar f G σv σ w ϕ u ρ :=
          wmmseObjective_optimalU_optimalRho_le hbar f G σv σ w ϕ u ρ hσ hρ
  · intro hmin w ϕ hfeas
    have hg_le := hmin w ϕ (optimalU hbar f G σv σ w ϕ) (optimalRho hbar f G σv σ w ϕ)
      hfeas (optimalRho_mem_posOrthant hbar f G σv σ w ϕ hσ)
    rw [fact_wmmse_profile_eq hbar f G σv σ w_star ϕ_star hσ,
      fact_wmmse_profile_eq hbar f G σv σ w ϕ hσ] at hg_le
    have hmul : Real.log 2 * negSumRateObjective hbar f G σv σ w_star ϕ_star ≤
        Real.log 2 * negSumRateObjective hbar f G σv σ w ϕ := by linarith
    exact le_of_mul_le_mul_left hmul hlog2_pos

/-- **Fact 1 (Full global-minimizer characterization)**:
For any feasible `(w^⋆, ϕ^⋆) ∈ feasibleSet` and auxiliary variables `u^⋆ ∈ ℂ^K`, `ρ^⋆ ∈ ℝ_{++}^K`,
`(w^⋆, ϕ^⋆, u^⋆, ρ^⋆)` is a global minimizer of the WMMSE problem (4) if and only if
`(w^⋆, ϕ^⋆)` is a global minimizer of the sum-rate problem (2) and
`u^⋆ = optimalU w^⋆ ϕ^⋆`, `ρ^⋆ = optimalRho w^⋆ ϕ^⋆`. -/
theorem fact_wmmse_global_min_iff {M N K : ℕ} (hbar : Fin K → Fin M → ℂ)
    (f : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (σv PB PA : ℝ)
    (σ : Fin K → ℝ) (η : Fin N → ℝ) (hσ : ∀ k, σ k ≠ 0)
    {w_star : Fin K → Fin M → ℂ} {ϕ_star : Fin N → ℂ}
    {u_star : Fin K → ℂ} {ρ_star : Fin K → ℝ}
    (hfeas_star : (w_star, ϕ_star) ∈ feasibleSet G σv PB PA η)
    (hρ_star : ρ_star ∈ posOrthant K) :
    (∀ w ϕ u ρ, (w, ϕ) ∈ feasibleSet G σv PB PA η → ρ ∈ posOrthant K →
      wmmseObjective hbar f G σv σ w_star ϕ_star u_star ρ_star ≤
        wmmseObjective hbar f G σv σ w ϕ u ρ) ↔
    ((∀ w ϕ, (w, ϕ) ∈ feasibleSet G σv PB PA η →
      negSumRateObjective hbar f G σv σ w_star ϕ_star ≤
        negSumRateObjective hbar f G σv σ w ϕ) ∧
      u_star = optimalU hbar f G σv σ w_star ϕ_star ∧
      ρ_star = optimalRho hbar f G σv σ w_star ϕ_star) := by
  constructor
  · intro hmin
    have hopt_le : wmmseObjective hbar f G σv σ w_star ϕ_star
        (optimalU hbar f G σv σ w_star ϕ_star) (optimalRho hbar f G σv σ w_star ϕ_star) ≤
        wmmseObjective hbar f G σv σ w_star ϕ_star u_star ρ_star :=
      wmmseObjective_optimalU_optimalRho_le hbar f G σv σ w_star ϕ_star u_star ρ_star hσ hρ_star
    have hle_opt : wmmseObjective hbar f G σv σ w_star ϕ_star u_star ρ_star ≤
        wmmseObjective hbar f G σv σ w_star ϕ_star
          (optimalU hbar f G σv σ w_star ϕ_star) (optimalRho hbar f G σv σ w_star ϕ_star) :=
      hmin w_star ϕ_star (optimalU hbar f G σv σ w_star ϕ_star)
        (optimalRho hbar f G σv σ w_star ϕ_star) hfeas_star
        (optimalRho_mem_posOrthant hbar f G σv σ w_star ϕ_star hσ)
    have hmid_u : wmmseObjective hbar f G σv σ w_star ϕ_star
        (optimalU hbar f G σv σ w_star ϕ_star) ρ_star ≤
        wmmseObjective hbar f G σv σ w_star ϕ_star u_star ρ_star :=
      isMinOn_wmmseObjective_u hbar f G σv σ w_star ϕ_star ρ_star hσ hρ_star (Set.mem_univ u_star)
    have hmid_rho : wmmseObjective hbar f G σv σ w_star ϕ_star
        (optimalU hbar f G σv σ w_star ϕ_star) (optimalRho hbar f G σv σ w_star ϕ_star) ≤
        wmmseObjective hbar f G σv σ w_star ϕ_star
          (optimalU hbar f G σv σ w_star ϕ_star) ρ_star :=
      isMinOn_wmmseObjective_rho hbar f G σv σ w_star ϕ_star hσ hρ_star
    have hu_eq : u_star = optimalU hbar f G σv σ w_star ϕ_star :=
      (wmmseObjective_u_eq_min_iff hbar f G σv σ w_star ϕ_star ρ_star u_star hσ hρ_star).mp
        (by linarith)
    have hρ_eq : ρ_star = optimalRho hbar f G σv σ w_star ϕ_star :=
      (wmmseObjective_rho_eq_min_iff hbar f G σv σ w_star ϕ_star ρ_star hσ hρ_star).mp
        (by linarith)
    refine ⟨(fact_wmmse_argmin_iff hbar f G σv PB PA σ η hσ w_star ϕ_star).mpr ?_, hu_eq, hρ_eq⟩
    intro w ϕ u ρ hfeas hρ
    rw [← hu_eq, ← hρ_eq]
    exact hmin w ϕ u ρ hfeas hρ
  · rintro ⟨hmin_f, rfl, rfl⟩
    exact (fact_wmmse_argmin_iff hbar f G σv PB PA σ η hσ w_star ϕ_star).mp hmin_f

end Papers.arxiv_2312_07941
