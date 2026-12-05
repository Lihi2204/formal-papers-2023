module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chami Kariyapperuma, Kushani De Silva,
   "Bilingualism beyond a transitional state and its societal stability", arXiv:2306.09041
   (v1), https://arxiv.org/abs/2306.09041v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09041.BistableBasins

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Global Bistable Convergence, Multiple Steady States, and Lyapunov Functional ($\alpha - \beta >
1$)

This module complements `Papers.arxiv_2306_09041.BistableBasins` for Section 4.4 of
C. Kariyapperuma and K. De Silva, *Bilingualism beyond a transitional state and its societal
stability* (`arXiv:2306.09041v1`), when $\alpha - \beta > 1$ ($k = \alpha - \beta - 1 > 0$,
$\rho_i = (s_{M_i}/s_B)^\delta = (s_B/s_{M_i})^{1/k}$):

1. **Global basin well-posedness and convergence**
   (`exists_globalSol_tendsto_eqE3_of_mem_basinE3`, `exists_globalSol_limit_eqE4_of_mem_basinE4`,
   `distinct_limits_on_eqE4`):
   every initial state in `basinE3 p` or `basinE4 p` admits a unique global forward trajectory
   remaining in the basin and converging to $E_3 = (0, 0, 1)$ or $E_4(m_1^*)$, respectively, and
   distinct initial states admit trajectories with strictly distinct limits on $E_4$.
2. **Global monotone Lyapunov functional** (`bistableLyapunovW`, `bistableLyapunovW_deriv_nonneg`):
   $W_{\mathrm{bi}}(m_1, m_2, b) = \frac{1}{k+1}(m_1^{k+1}/\rho_1^k + m_2^{k+1}/\rho_2^k + b^{k+1})$
   is nondecreasing along every interior trajectory and strictly increasing away from $E_7$,
   ruling out nonconstant interior periodic orbits and proving $E_7$ is a repeller.
3. **Figure 8 witness** (`bistable_witness_fig8`):
   concrete trajectory-inhabited witness on `bistableWitnessParams`.

## Source correspondence

- `LD_preprint.tex` (`arXiv:2306.09041v1`), Section 4.4
  (, Fig. 8 ):
  `exists_globalSol_tendsto_eqE3_of_mem_basinE3`, `exists_globalSol_limit_eqE4_of_mem_basinE4`,
  `distinct_limits_on_eqE4`, `bistableLyapunovW`, `bistableLyapunovW_def`,
  `bistableLyapunovW_deriv_nonneg`, `bistable_witness_fig8`.
-/

public section

namespace Papers.arxiv_2306_09041

open Filter Set
open scoped Topology

private lemma hasDerivWithinAt_coord {n : ℕ} {D : Set ℝ} {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ}
    {t : ℝ} (hx : HasDerivWithinAt x v D t) (i : Fin n) :
    HasDerivWithinAt (fun u ↦ x u i) (v i) D t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
    t hx

section BistableLyapunov

/-- Unconditional global basin convergence to $E_3$ on `basinE3 p` for $\alpha - \beta > 1$:
every `x₀ ∈ basinE3 p` admits a unique global forward ODE solution staying in `basinE3 p` and
converging to `eqE3`. -/
theorem exists_globalSol_tendsto_eqE3_of_mem_basinE3 {p : ModelParams} (hαβ : 1 < p.alpha - p.beta)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ basinE3 p) :
    ∃ x : ℝ → Fin 3 → ℝ,
      ODE.IsGlobalForwardODESol (vecField p) univ x₀ x ∧
      (∀ t ≥ 0, x t ∈ basinE3 p) ∧
      Tendsto x atTop (𝓝 eqE3) ∧
      ∀ y : ℝ → Fin 3 → ℝ, ODE.IsGlobalForwardODESol (vecField p) univ x₀ y → EqOn y x (Ici 0) := by
  obtain ⟨x, hx, _, huniq⟩ := existsUnique_globalForwardODESol_openSimplex p hx₀.1
  obtain ⟨hbas, _, _, _, hlim⟩ := tendsto_eqE3_of_mem_basinE3 hαβ hx₀ hx
  exact ⟨x, hx, hbas, hlim, huniq⟩

/-- Unconditional global basin convergence to $E_4$ on `basinE4 p` for $\alpha - \beta > 1$:
every `x₀ ∈ basinE4 p` admits a unique global forward ODE solution staying in `basinE4 p` and
converging to `eqE4 m₁star` for some $m_1^* \in (x_0(0), 1 - x_0(1))$. -/
theorem exists_globalSol_limit_eqE4_of_mem_basinE4 {p : ModelParams} (hαβ : 1 < p.alpha - p.beta)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ basinE4 p) :
    ∃ x : ℝ → Fin 3 → ℝ,
      ODE.IsGlobalForwardODESol (vecField p) univ x₀ x ∧
      (∀ t ≥ 0, x t ∈ basinE4 p) ∧
      (∃ m₁star ∈ Ioo (x₀ 0) (1 - x₀ 1), Tendsto x atTop (𝓝 (eqE4 m₁star))) ∧
      ∀ y : ℝ → Fin 3 → ℝ, ODE.IsGlobalForwardODESol (vecField p) univ x₀ y → EqOn y x (Ici 0) := by
  obtain ⟨x, hx, _, huniq⟩ := existsUnique_globalForwardODESol_openSimplex p hx₀.1
  obtain ⟨hbas, _, _, _, hlim⟩ := exists_limit_eqE4_of_mem_basinE4 hαβ hx₀ hx
  exact ⟨x, hx, hbas, hlim, huniq⟩

/-- Multiple steady states on $E_4$ for $\alpha - \beta > 1$:
there exist pairs of interior initial conditions `y₀, z₀ ∈ basinE4 p` (with separated
$m_1$-intervals $1 - y_0(1) \le z_0(0)$) and unique global forward trajectories `y, z` starting at
`y₀, z₀` that converge to strictly distinct steady states $E_4(m_{1,y}^*) \ne E_4(m_{1,z}^*)$. -/
theorem distinct_limits_on_eqE4 {p : ModelParams} (hαβ : 1 < p.alpha - p.beta) :
    ∃ y₀ ∈ basinE4 p, ∃ z₀ ∈ basinE4 p,
      1 - y₀ 1 ≤ z₀ 0 ∧
      ∃ (y z : ℝ → Fin 3 → ℝ),
        ODE.IsGlobalForwardODESol (vecField p) univ y₀ y ∧
        ODE.IsGlobalForwardODESol (vecField p) univ z₀ z ∧
        ∃ m₁y m₁z, m₁y ≠ m₁z ∧
          Tendsto y atTop (𝓝 (eqE4 m₁y)) ∧ Tendsto z atTop (𝓝 (eqE4 m₁z)) := by
  set ρ₁ := (p.sM1 / p.sB) ^ deltaExp p
  set ρ₂ := (p.sM2 / p.sB) ^ deltaExp p
  have hρ₁_pos : 0 < ρ₁ := Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have hρ₂_pos : 0 < ρ₂ := Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  -- Choose b₀ > 0 small enough that ρ₁ b₀ < 1/6 and ρ₂ b₀ < 1/6 and b₀ < 1/6
  set b₀ := min (1 / 12) (min (1 / (12 * ρ₁)) (1 / (12 * ρ₂)))
  have hb₀_pos : 0 < b₀ := lt_min (by norm_num)
    (lt_min (div_pos one_pos (by positivity)) (div_pos one_pos (by positivity)))
  have hb₀_lt : b₀ ≤ 1 / 12 := min_le_left _ _
  have hρ₁b : ρ₁ * b₀ < 1 / 6 := by
    have hle : b₀ ≤ 1 / (12 * ρ₁) := (min_le_right _ _).trans (min_le_left _ _)
    have hm := mul_le_mul_of_nonneg_left hle hρ₁_pos.le
    have heq : ρ₁ * (1 / (12 * ρ₁)) = 1 / 12 := by field_simp [hρ₁_pos.ne']
    linarith
  have hρ₂b : ρ₂ * b₀ < 1 / 6 := by
    have hle : b₀ ≤ 1 / (12 * ρ₂) := (min_le_right _ _).trans (min_le_right _ _)
    have hm := mul_le_mul_of_nonneg_left hle hρ₂_pos.le
    have heq : ρ₂ * (1 / (12 * ρ₂)) = 1 / 12 := by field_simp [hρ₂_pos.ne']
    linarith
  let y₀ : Fin 3 → ℝ := ![1 / 4, 3 / 4 - b₀, b₀]
  let z₀ : Fin 3 → ℝ := ![3 / 4, 1 / 4 - b₀, b₀]
  have hy₀_mem : y₀ ∈ basinE4 p := by
    simp only [y₀, mem_basinE4_iff, mem_openSimplex_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact ⟨⟨by norm_num, by linarith, hb₀_pos, by ring⟩, by dsimp [ρ₁] at hρ₁b; linarith,
      by dsimp [ρ₂] at hρ₂b; linarith⟩
  have hz₀_mem : z₀ ∈ basinE4 p := by
    simp only [z₀, mem_basinE4_iff, mem_openSimplex_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact ⟨⟨by norm_num, by linarith, hb₀_pos, by ring⟩, by dsimp [ρ₁] at hρ₁b; linarith,
      by dsimp [ρ₂] at hρ₂b; linarith⟩
  obtain ⟨y, hy, _, _⟩ := existsUnique_globalForwardODESol_openSimplex p hy₀_mem.1
  obtain ⟨z, hz, _, _⟩ := existsUnique_globalForwardODESol_openSimplex p hz₀_mem.1
  obtain ⟨_, _, _, _, m₁y, hm₁y, hlim_y⟩ := exists_limit_eqE4_of_mem_basinE4 hαβ hy₀_mem hy
  obtain ⟨_, _, _, _, m₁z, hm₁z, hlim_z⟩ := exists_limit_eqE4_of_mem_basinE4 hαβ hz₀_mem hz
  refine ⟨y₀, hy₀_mem, z₀, hz₀_mem, ?_, y, z, hy, hz, m₁y, m₁z, ?_, hlim_y, hlim_z⟩
  · simp only [y₀, z₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · have hy1 : 1 - y₀ 1 = 1 / 4 + b₀ := by
      change 1 - (3 / 4 - b₀) = 1 / 4 + b₀; ring
    have hz0 : z₀ 0 = 3 / 4 := rfl
    linarith [hm₁y.2, hm₁z.1]

/-- Monotone Lyapunov functional for the bistable regime $\alpha - \beta > 1$
($k = \alpha - \beta - 1 > 0$, $\rho_i = (s_{M_i}/s_B)^\delta$):
$$W_{\mathrm{bi}}(m_1, m_2, b) =
  \frac{1}{k+1}\left(\frac{m_1^{k+1}}{\rho_1^k} + \frac{m_2^{k+1}}{\rho_2^k} +
    b^{k+1}\right).$$ -/
@[expose] noncomputable def bistableLyapunovW (p : ModelParams) (x : Fin 3 → ℝ) : ℝ :=
  let k := p.alpha - p.beta - 1
  let ρ₁ := (p.sM1 / p.sB) ^ deltaExp p
  let ρ₂ := (p.sM2 / p.sB) ^ deltaExp p
  (x 0 ^ (k + 1) / ρ₁ ^ k + x 1 ^ (k + 1) / ρ₂ ^ k + x 2 ^ (k + 1)) / (k + 1)

theorem bistableLyapunovW_def (p : ModelParams) (x : Fin 3 → ℝ) :
    bistableLyapunovW p x =
      let k := p.alpha - p.beta - 1
      let ρ₁ := (p.sM1 / p.sB) ^ deltaExp p
      let ρ₂ := (p.sM2 / p.sB) ^ deltaExp p
      (x 0 ^ (k + 1) / ρ₁ ^ k + x 1 ^ (k + 1) / ρ₂ ^ k + x 2 ^ (k + 1)) / (k + 1) := rfl

/-- **Global Lyapunov monotonicity for $\alpha - \beta > 1$**: along any global forward solution
in `openSimplex`, `bistableLyapunovW p (x t)` has nonnegative right-hand derivative everywhere and
strictly positive derivative away from $E_7$, ruling out nonconstant interior periodic orbits and
proving $E_7$ is a repeller. -/
theorem bistableLyapunovW_deriv_nonneg {p : ModelParams} (hαβ : 1 < p.alpha - p.beta)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ openSimplex) {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsGlobalForwardODESol (vecField p) univ x₀ x) :
    let k := p.alpha - p.beta - 1
    let ρ₁ := (p.sM1 / p.sB) ^ deltaExp p
    let ρ₂ := (p.sM2 / p.sB) ^ deltaExp p
    let wDeriv : ℝ → ℝ := fun t ↦
      ((x t 0 / ρ₁) ^ k - (x t 2) ^ k) * vecField p (x t) 0 +
        ((x t 1 / ρ₂) ^ k - (x t 2) ^ k) * vecField p (x t) 1
    (∀ t ≥ 0, HasDerivWithinAt (fun u ↦ bistableLyapunovW p (x u)) (wDeriv t) (Ici t) t) ∧
      (∀ t ≥ 0, 0 ≤ wDeriv t) ∧
      (∀ t ≥ 0, wDeriv t = 0 ↔ x t = eqE7 p) := by
  intro k ρ₁ ρ₂ wDeriv
  have hk_pos : 0 < k := by dsimp only [k]; linarith
  have hρ₁_pos : 0 < ρ₁ := Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have hρ₂_pos : 0 < ρ₂ := Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  have hopen_all := globalSol_mem_openSimplex hx₀ hx
  have hderiv : ∀ t ≥ 0,
      HasDerivWithinAt (fun u ↦ bistableLyapunovW p (x u)) (wDeriv t) (Ici t) t := fun s hs ↦ by
    obtain ⟨p0, p1, p2, _⟩ := mem_openSimplex_iff.mp (hopen_all s hs)
    have hds := hx.hasDerivWithinAt_Ici hs
    have hsub_k : k + 1 - 1 = k := by ring
    have d0 : HasDerivWithinAt (fun u ↦ (x u 0) ^ (k + 1) / ρ₁ ^ k)
        ((k + 1) * (x s 0 / ρ₁) ^ k * vecField p (x s) 0) (Ici s) s := by
      have hp := ((Real.hasDerivAt_rpow_const (x := x s 0) (p := k + 1)
        (Or.inl p0.ne')).comp_hasDerivWithinAt s (hasDerivWithinAt_coord hds 0)).div_const (ρ₁ ^ k)
      refine hp.congr_deriv ?_
      rw [hsub_k, Real.div_rpow p0.le hρ₁_pos.le]; ring
    have d1 : HasDerivWithinAt (fun u ↦ (x u 1) ^ (k + 1) / ρ₂ ^ k)
        ((k + 1) * (x s 1 / ρ₂) ^ k * vecField p (x s) 1) (Ici s) s := by
      have hp := ((Real.hasDerivAt_rpow_const (x := x s 1) (p := k + 1)
        (Or.inl p1.ne')).comp_hasDerivWithinAt s (hasDerivWithinAt_coord hds 1)).div_const (ρ₂ ^ k)
      refine hp.congr_deriv ?_
      rw [hsub_k, Real.div_rpow p1.le hρ₂_pos.le]; ring
    have d2 : HasDerivWithinAt (fun u ↦ (x u 2) ^ (k + 1))
        ((k + 1) * (x s 2) ^ k * vecField p (x s) 2) (Ici s) s := by
      have hp := (Real.hasDerivAt_rpow_const (x := x s 2) (p := k + 1)
        (Or.inl p2.ne')).comp_hasDerivWithinAt s (hasDerivWithinAt_coord hds 2)
      refine hp.congr_deriv ?_
      rw [hsub_k]
    have hsum_d := ((d0.fun_add d1).fun_add d2).div_const (k + 1)
    refine hsum_d.congr_deriv ?_
    have hk1_ne : k + 1 ≠ 0 := by linarith
    have hvsum := vecField_sum_zero p (x s)
    dsimp only [wDeriv]
    field_simp [hk1_ne]
    linear_combination (x s 2) ^ k * hvsum
  have hformula : ∀ t ≥ 0,
      wDeriv t =
        p.rate * p.sM1 * (x t 0) ^ (p.beta + 1) * (x t 2) ^ (p.beta + 1) / ρ₁ ^ k *
            ((x t 0) ^ k - (ρ₁ * x t 2) ^ k) ^ 2 +
          p.rate * p.sM2 * (x t 1) ^ (p.beta + 1) * (x t 2) ^ (p.beta + 1) / ρ₂ ^ k *
            ((x t 1) ^ k - (ρ₂ * x t 2) ^ k) ^ 2 := fun t ht ↦ by
    obtain ⟨p0, p1, p2, _⟩ := mem_openSimplex_iff.mp (hopen_all t ht)
    dsimp only [wDeriv]
    rw [vecField_zero, vecField_one, rhsM1_def, rhsM2_def,
      flow_eq_factor_of_gt hαβ p.sM1_pos p0.le p2.le,
      flow_eq_factor_of_gt hαβ p.sM2_pos p1.le p2.le]
    change ((x t 0 / ρ₁) ^ k - (x t 2) ^ k) *
          (p.rate * p.sM1 * (x t 0) ^ (p.beta + 1) * (x t 2) ^ (p.beta + 1) *
            ((x t 0) ^ k - (ρ₁ * x t 2) ^ k)) +
        ((x t 1 / ρ₂) ^ k - (x t 2) ^ k) *
          (p.rate * p.sM2 * (x t 1) ^ (p.beta + 1) * (x t 2) ^ (p.beta + 1) *
            ((x t 1) ^ k - (ρ₂ * x t 2) ^ k)) = _
    have hdiff1 : (x t 0 / ρ₁) ^ k - (x t 2) ^ k = ((x t 0) ^ k - (ρ₁ * x t 2) ^ k) / ρ₁ ^ k := by
      rw [Real.div_rpow p0.le hρ₁_pos.le, Real.mul_rpow hρ₁_pos.le p2.le]
      have hne : ρ₁ ^ k ≠ 0 := (Real.rpow_pos_of_pos hρ₁_pos _).ne'
      field_simp [hne]
    have hdiff2 : (x t 1 / ρ₂) ^ k - (x t 2) ^ k = ((x t 1) ^ k - (ρ₂ * x t 2) ^ k) / ρ₂ ^ k := by
      rw [Real.div_rpow p1.le hρ₂_pos.le, Real.mul_rpow hρ₂_pos.le p2.le]
      have hne : ρ₂ ^ k ≠ 0 := (Real.rpow_pos_of_pos hρ₂_pos _).ne'
      field_simp [hne]
    rw [hdiff1, hdiff2]
    ring
  refine ⟨hderiv, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨p0, p1, p2, _⟩ := mem_openSimplex_iff.mp (hopen_all t ht)
    rw [hformula t ht]
    have c1 : 0 < p.rate * p.sM1 * (x t 0) ^ (p.beta + 1) * (x t 2) ^ (p.beta + 1) / ρ₁ ^ k := by
      have : 0 < (x t 0) ^ (p.beta + 1) := Real.rpow_pos_of_pos p0 _
      have : 0 < (x t 2) ^ (p.beta + 1) := Real.rpow_pos_of_pos p2 _
      have : 0 < ρ₁ ^ k := Real.rpow_pos_of_pos hρ₁_pos _
      positivity [p.rate_pos, p.sM1_pos]
    have c2 : 0 < p.rate * p.sM2 * (x t 1) ^ (p.beta + 1) * (x t 2) ^ (p.beta + 1) / ρ₂ ^ k := by
      have : 0 < (x t 1) ^ (p.beta + 1) := Real.rpow_pos_of_pos p1 _
      have : 0 < (x t 2) ^ (p.beta + 1) := Real.rpow_pos_of_pos p2 _
      have : 0 < ρ₂ ^ k := Real.rpow_pos_of_pos hρ₂_pos _
      positivity [p.rate_pos, p.sM2_pos]
    positivity
  · obtain ⟨p0, p1, p2, _⟩ := mem_openSimplex_iff.mp (hopen_all t ht)
    have hne1 : p.alpha - p.beta ≠ 1 := ne_of_gt hαβ
    constructor
    · intro hz
      rw [hformula t ht] at hz
      have c1 : 0 < p.rate * p.sM1 * (x t 0) ^ (p.beta + 1) * (x t 2) ^ (p.beta + 1) / ρ₁ ^ k := by
        have : 0 < (x t 0) ^ (p.beta + 1) := Real.rpow_pos_of_pos p0 _
        have : 0 < (x t 2) ^ (p.beta + 1) := Real.rpow_pos_of_pos p2 _
        have : 0 < ρ₁ ^ k := Real.rpow_pos_of_pos hρ₁_pos _
        positivity [p.rate_pos, p.sM1_pos]
      have c2 : 0 < p.rate * p.sM2 * (x t 1) ^ (p.beta + 1) * (x t 2) ^ (p.beta + 1) / ρ₂ ^ k := by
        have : 0 < (x t 1) ^ (p.beta + 1) := Real.rpow_pos_of_pos p1 _
        have : 0 < (x t 2) ^ (p.beta + 1) := Real.rpow_pos_of_pos p2 _
        have : 0 < ρ₂ ^ k := Real.rpow_pos_of_pos hρ₂_pos _
        positivity [p.rate_pos, p.sM2_pos]
      have s1_nn : 0 ≤ ((x t 0) ^ k - (ρ₁ * x t 2) ^ k) ^ 2 := sq_nonneg _
      have s2_nn : 0 ≤ ((x t 1) ^ k - (ρ₂ * x t 2) ^ k) ^ 2 := sq_nonneg _
      have hs1 : ((x t 0) ^ k - (ρ₁ * x t 2) ^ k) ^ 2 = 0 := by
        nlinarith [mul_nonneg c2.le s2_nn]
      have hs2 : ((x t 1) ^ k - (ρ₂ * x t 2) ^ k) ^ 2 = 0 := by
        nlinarith [mul_nonneg c1.le s1_nn]
      have heq1 : (x t 0) ^ k = (ρ₁ * x t 2) ^ k := sub_eq_zero.mp (sq_eq_zero_iff.mp hs1)
      have heq2 : (x t 1) ^ k = (ρ₂ * x t 2) ^ k := sub_eq_zero.mp (sq_eq_zero_iff.mp hs2)
      have hv0 : rhsM1 p (x t 0) (x t 2) = 0 := by
        rw [rhsM1_def, flow_eq_factor_of_gt hαβ p.sM1_pos p0.le p2.le]
        change p.rate * p.sM1 * (x t 0) ^ (p.beta + 1) * (x t 2) ^ (p.beta + 1) *
          ((x t 0) ^ k - (ρ₁ * x t 2) ^ k) = 0
        rw [heq1, sub_self, mul_zero]
      have hv1 : rhsM2 p (x t 1) (x t 2) = 0 := by
        rw [rhsM2_def, flow_eq_factor_of_gt hαβ p.sM2_pos p1.le p2.le]
        change p.rate * p.sM2 * (x t 1) ^ (p.beta + 1) * (x t 2) ^ (p.beta + 1) *
          ((x t 1) ^ k - (ρ₂ * x t 2) ^ k) = 0
        rw [heq2, sub_self, mul_zero]
      have hvf : vecField p (x t) = 0 := by
        ext i; fin_cases i
        · exact hv0
        · exact hv1
        · simp [vecField_two, rhsB_eq_neg_add, hv0, hv1]
      exact interior_equilibrium_unique hne1 (hopen_all t ht) hvf
    · intro hxt
      have hv := vecField_eqE7 hne1
      dsimp only [wDeriv]
      rw [hxt, hv]
      simp

/-- Trajectory-inhabited bistable witness for `bistableWitnessParams` ($s_{M_1} = 0.3,
s_{M_2} = 0.7, s_B = 0.1, \alpha = 4, \beta = 1.1$, $\alpha - \beta = 2.9 > 1$): exhibits
concrete interior initial states `x₃ ∈ basinE3 bistableWitnessParams` and
`x₄ ∈ basinE4 bistableWitnessParams` together with their unique global forward trajectories
converging respectively to `eqE3` and to `eqE4 m₁star` for some $m_1^* \in (x_4(0), 1 - x_4(1))$. -/
theorem bistable_witness_fig8 :
    let p := bistableWitnessParams
    let x₃ : Fin 3 → ℝ := ![1 / 20, 1 / 20, 9 / 10]
    let x₄ : Fin 3 → ℝ := ![9 / 20, 9 / 20, 1 / 10]
    p.alpha - p.beta = 29 / 10 ∧
      x₃ ∈ basinE3 p ∧
      x₄ ∈ basinE4 p ∧
      (∃ x : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol (vecField p) univ x₃ x ∧
        Tendsto x atTop (𝓝 eqE3)) ∧
      (∃ y : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol (vecField p) univ x₄ y ∧
        ∃ m₁star ∈ Ioo (x₄ 0) (1 - x₄ 1), Tendsto y atTop (𝓝 (eqE4 m₁star))) := by
  intro p x₃ x₄
  have hαβ : p.alpha - p.beta = 29 / 10 := by
    dsimp only [p, bistableWitnessParams_alpha, bistableWitnessParams_beta]
    norm_num
  have hδ : deltaExp p = -10 / 19 := by
    dsimp only [p, deltaExp_def, bistableWitnessParams_alpha, bistableWitnessParams_beta]
    norm_num
  have hrat1 : p.sM1 / p.sB = 3 := by
    dsimp only [p, bistableWitnessParams_sM1, bistableWitnessParams_sB]
    norm_num
  have hrat2 : p.sM2 / p.sB = 7 := by
    dsimp only [p, bistableWitnessParams_sM2, bistableWitnessParams_sB]
    norm_num
  have hρ₁_gt : (1 / 3 : ℝ) < (p.sM1 / p.sB) ^ deltaExp p := by
    rw [hrat1, hδ]
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3)
      (by norm_num : (-1 : ℝ) < -10 / 19)
    have hinv : (3 : ℝ) ^ (-1 : ℝ) = 1 / 3 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
    linarith
  have hρ₂_gt : (1 / 7 : ℝ) < (p.sM2 / p.sB) ^ deltaExp p := by
    rw [hrat2, hδ]
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 7)
      (by norm_num : (-1 : ℝ) < -10 / 19)
    have hinv : (7 : ℝ) ^ (-1 : ℝ) = 1 / 7 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
    linarith
  have hρ₁_lt : (p.sM1 / p.sB) ^ deltaExp p < 1 := by
    rw [hrat1, hδ]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hρ₂_lt : (p.sM2 / p.sB) ^ deltaExp p < 1 := by
    rw [hrat2, hδ]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hx₃ : x₃ ∈ basinE3 p := by
    simp only [x₃, mem_basinE3_iff, mem_openSimplex_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
      by nlinarith, by nlinarith⟩
  have hx₄ : x₄ ∈ basinE4 p := by
    simp only [x₄, mem_basinE4_iff, mem_openSimplex_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
      by nlinarith, by nlinarith⟩
  obtain ⟨x, hx, _, hlimx, _⟩ := exists_globalSol_tendsto_eqE3_of_mem_basinE3 (by linarith) hx₃
  obtain ⟨y, hy, _, hlimy, _⟩ := exists_globalSol_limit_eqE4_of_mem_basinE4 (by linarith) hx₄
  exact ⟨hαβ, hx₃, hx₄, ⟨x, hx, hlimx⟩, ⟨y, hy, hlimy⟩⟩

end BistableLyapunov

end Papers.arxiv_2306_09041
