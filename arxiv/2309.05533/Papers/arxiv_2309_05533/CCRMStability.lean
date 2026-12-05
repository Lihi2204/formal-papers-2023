module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Autenrieb, Anuradha M. Annaswamy,
   "Safe and Stable Adaptive Control for a Class of Dynamic Systems", arXiv:2309.05533 (v1),
   https://arxiv.org/abs/2309.05533v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05533.CCRMArchitecture

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Analysis.ODE.HurwitzISS
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Calibrated Closed-Loop Reference Model: Region of Attraction, Boundedness, and ISS

Formalization of Section IV.A (`Safe_CCRM.tex`, Theorem `4` and surrounding unnumbered display
equations) of Johannes Autenrieb and Anuradha M. Annaswamy, *Safe and Stable Adaptive Control for
a Class of Dynamic Systems* (`arXiv:2309.05533v1`), under standard Lean axioms:

1. **Counterexample to the literal region-of-attraction formulas** (`literalCCRMA0`,
   `literalCCRMXMax`, `literalCCRMKMaxBar`, `literal_ccrm_kmax_bar_negative_and_xmax_blowup`):
   exhibits a concrete `n = 1, m = 1` Hurwitz parameter configuration showing that with consistent
   uniform input bound `u_min = u_max = u₀` and `a₀ = literalCCRMA0 u₀ K_max ‖θ_x^*‖`, the literal
   $\overline{K}_{\max}$ formula is strictly negative for every `u₀ > 0` and every well-posed
   `0 < K_max < q_min / (3 P_B)`, while $x_{\max}$ vanishes at $K_{\max} = 0$ and diverges as
   $K_{\max} \to (q_{\min} / (2 P_B))^-$.
2. **Repaired local domain-of-attraction stability and convergence (Theorem 4)**
   (`ccrm_domain_of_attraction_bounded`): establishes positive invariance of the unsaturated plant
   region $\|x_p(t)\| < x_{\max}$, global boundedness of all closed-loop signals, and Barbalat
   convergence $e_x(t) \to 0$ and $e_u(t) \to 0$.
3. **Global boundedness under plant damping** (`ccrm_bounded_of_plant_damping`): proves global
   boundedness of all closed-loop signals under active saturation whenever $2 P_B c_x < q_{\min}$.
4. **Unconditional input-to-state stability (ISS) bound** (`ccrm_stateError_iss_bound`): proves
   the exponential-plus-supremum state-error bound along arbitrary CCRM trajectories.

## Main declarations

- `literalCCRMA0`, `literalCCRMXMax`, `literalCCRMKMaxBar`,
  `literal_ccrm_kmax_bar_negative_and_xmax_blowup`.
- `ccrm_domain_of_attraction_bounded`, `ccrm_bounded_of_plant_damping`,
  `ccrm_stateError_iss_bound`.

## Source correspondence

- `Safe_CCRM.tex` (Section IV.A):
  - Unnumbered display formulas for $K_{\max}, \beta, a_0, x_{\min}, x_{\max},
    \overline{K}_{\max}$ and Theorem `4`:
    `literal_ccrm_kmax_bar_negative_and_xmax_blowup`, `ccrm_domain_of_attraction_bounded`,
    `ccrm_bounded_of_plant_damping`.
  - Unnumbered order bound $\|e_x(t)\| = \mathcal{O}[\sup_{\tau \le t} \|\Delta u(\tau)\|]$:
    `ccrm_stateError_iss_bound`.

## Formalization Notes

1. **Literal region-of-attraction formulas preceding Theorem `4` of
   `Safe_CCRM.tex` (`arXiv:2309.05533v1`)**: $\overline{K}_{\max}$ multiplies the subtracted
   numerator term by $q_{\min}$, making $\overline{K}_{\max} < 0$ on standard single-input
   parameters with consistent $\overline{u}_{\min} = \overline{u}_{\max} = u_0$ and
   $a_0 = u_0 K_{\max} / (\|\theta_x^*\| + K_{\max})$ for all $u_0 > 0$ and all well-posed
   $0 < K_{\max} < q_{\min} / (3 P_B)$ (e.g., $\theta_x^* = \theta_r^* = [1]$, $P_B = 1$,
   $q_{\min} = 2$, $\rho = 1$, $r_{\max} = 1$, $u_0 = 1$, $K_{\max} = 1/2$ gives $a_0 = 1/3$ and
   $\overline{K}_{\max} = -12 < 0$), while $x_{\max}$ vanishes at $K_{\max} = 0$ and blows up as
   $K_{\max} \to (q_{\min}/(2 P_B))^-$ (verified in
   `literal_ccrm_kmax_bar_negative_and_xmax_blowup` and repaired in
   `ccrm_domain_of_attraction_bounded`). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2309_05533

/-! ### 1. Region-of-Attraction Formulas, Counterexample, Local Stability, and ISS Bound -/

section CCRMBoundednessAndISS

/-- Literal `a₀` scaling parameter `u_min * K_max / (‖θ_x^*‖ + K_max)`. -/
def literalCCRMA0 (u_min K_max norm_θx : ℝ) : ℝ := u_min * K_max / (norm_θx + K_max)
theorem literalCCRMA0_def (u_min K_max norm_θx : ℝ) :
    literalCCRMA0 u_min K_max norm_θx = u_min * K_max / (norm_θx + K_max) := rfl

/-- Literal `x_max` radius `P_B * a₀ / |q_min - 2 * P_B * K_max|`. -/
def literalCCRMXMax (P_B a₀ q_min K_max : ℝ) : ℝ := P_B * a₀ / |q_min - 2 * P_B * K_max|
theorem literalCCRMXMax_def (P_B a₀ q_min K_max : ℝ) :
    literalCCRMXMax P_B a₀ q_min K_max = P_B * a₀ / |q_min - 2 * P_B * K_max| := rfl

/-- Literal `K̄_max` upper-bound threshold for the CCRM region of attraction. -/
def literalCCRMKMaxBar (q_min ρ a₀ norm_θr u_max P_B r_max norm_θx : ℝ) : ℝ :=
  (q_min - (ρ / a₀) * (3 * norm_θr * (2 * u_max)) * q_min) /
      (3 * P_B + (3 * ρ / a₀) * (r_max + 1) * |q_min - 2 * P_B * norm_θx|) - (2 * P_B * norm_θx) /
      (3 * P_B + (3 * ρ / a₀) * (r_max + 1) * |q_min - 2 * P_B * norm_θx|)
theorem literalCCRMKMaxBar_def (q_min ρ a₀ norm_θr u_max P_B r_max norm_θx : ℝ) :
    literalCCRMKMaxBar q_min ρ a₀ norm_θr u_max P_B r_max norm_θx =
      (q_min - (ρ / a₀) * (3 * norm_θr * (2 * u_max)) * q_min) /
          (3 * P_B + (3 * ρ / a₀) * (r_max + 1) * |q_min - 2 * P_B * norm_θx|) -
        (2 * P_B * norm_θx) /
          (3 * P_B + (3 * ρ / a₀) * (r_max + 1) * |q_min - 2 * P_B * norm_θx|) := rfl

/-- **Counterexample to the literal CCRM region-of-attraction formulas on `CCRMParams 1 1`**:
exhibits a genuine `n = 1, m = 1` Hurwitz CCRM system (`A_m = A_m - L = -1`, `P = 1`, `Q₀ = 2`,
`B_p = Λ = θ_x^* = θ_r^* = 1`, `P_B = 1`, `ρ = 1`, `q_min = 2`) where, with consistent single-input
saturation `u_min = u_max = u₀` and `a₀ = literalCCRMA0 u₀ K_max ‖θ_x^*‖`, `literalCCRMKMaxBar < 0`
holds for every `u₀ > 0` and every well-posed `0 < K_max < q_min / (3 * P_B)` (rendering the
Lyapunov initial-condition bound unsatisfiable), while `literalCCRMXMax` vanishes at `K_max = 0`
and diverges to `+∞` as `K_max → (q_min / (2 * P_B))⁻`. -/
theorem literal_ccrm_kmax_bar_negative_and_xmax_blowup :
    ∃ params : CCRMParams 1 1,
      let P_B : ℝ := ‖(params.P * params.B_p * params.Λ).toEuclideanLin.toContinuousLinearMap‖
      let q_min : ℝ := 2; let ρ : ℝ := 1; let r_max : ℝ := 1
      params.P = 1 ∧ params.Q₀ = (2 : ℝ) • 1 ∧ P_B = 1 ∧
        (∀ (u₀ K_max : ℝ), 0 < u₀ → 0 < K_max → 3 * P_B * K_max < q_min →
          let a₀ : ℝ := literalCCRMA0 u₀ K_max ‖params.θ_x_star‖
          literalCCRMKMaxBar q_min ρ a₀ ‖params.θ_r_star‖ u₀ P_B r_max ‖params.θ_x_star‖ < 0 ∧
            ∀ (V₀ lam_min γ_max : ℝ), 0 ≤ V₀ → 0 < lam_min → 0 < γ_max →
              ¬ (Real.sqrt V₀ <
                literalCCRMKMaxBar q_min ρ a₀ ‖params.θ_r_star‖ u₀ P_B r_max ‖params.θ_x_star‖ *
                  Real.sqrt (lam_min / γ_max))) ∧
        (∀ (u₀ : ℝ), 0 < u₀ →
          literalCCRMA0 u₀ 0 ‖params.θ_x_star‖ = 0 ∧
            literalCCRMXMax P_B (literalCCRMA0 u₀ 0 ‖params.θ_x_star‖) q_min 0 = 0 ∧
            Tendsto (fun K_max : ℝ ↦
              literalCCRMXMax P_B (literalCCRMA0 u₀ K_max ‖params.θ_x_star‖) q_min K_max)
              (𝓝[<] (q_min / (2 * P_B))) atTop) := by
  have hAm_hur : (-1 : Matrix (Fin 1) (Fin 1) ℝ).IsHurwitzStable := Matrix.isHurwitzStable_neg_one
  have hAmL_hur : ((-1 : Matrix (Fin 1) (Fin 1) ℝ) - 0).IsHurwitzStable := by simpa using hAm_hur
  have hBm_rk : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = 1 := by
    simp [Matrix.rank_one]
  have hMatch_x : (-1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ((-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) +
        (1 : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) *
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [Matrix.diagonal]; norm_num
  have hMatch_r : (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) *
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [Matrix.diagonal]
  have hQ₀_pos : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hLyap : ((-1 : Matrix (Fin 1) (Fin 1) ℝ) - 0)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) +
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * ((-1 : Matrix (Fin 1) (Fin 1) ℝ) - 0) =
      -((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp; norm_num
  let params : CCRMParams 1 1 :=
    ⟨(-2 : ℝ) • 1, 1, fun _ ↦ 1, fun _ ↦ zero_lt_one, -1, hAm_hur, 1, hBm_rk, 0, hAmL_hur,
      1, 1, hMatch_x, hMatch_r, 1, (2 : ℝ) • 1, Matrix.PosDef.one, hQ₀_pos, hLyap,
      1, Matrix.PosDef.one, 1, Matrix.PosDef.one, 1, Matrix.PosDef.one⟩
  have hθ_norm : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.norm_le_iff zero_le_one]
      intro i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
    · simp
  have hPB_mat : params.P * params.B_p * params.Λ = 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [params, CCRMParams.Λ_def, Matrix.diagonal]
  have hPB_norm :
      ‖(params.P * params.B_p * params.Λ).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    rw [hPB_mat]
    have hid : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      ext v i; simp [Matrix.toEuclideanLin]
    rw [hid, ContinuousLinearMap.norm_id]
  have hθx : ‖params.θ_x_star‖ = 1 := hθ_norm
  refine ⟨params, rfl, rfl, hPB_norm, ?_, ?_⟩
  · intro u₀ K_max hu₀ hK _
    dsimp only
    have hkbar_neg :
        literalCCRMKMaxBar 2 1 (literalCCRMA0 u₀ K_max ‖params.θ_x_star‖)
          ‖params.θ_r_star‖ u₀ 1 1 ‖params.θ_x_star‖ < 0 := by
      rw [literalCCRMKMaxBar_def, literalCCRMA0_def, hθx]
      have hden : 0 < 1 + K_max := by linarith
      have habs : |(2 : ℝ) - 2 * 1 * 1| = 0 := by norm_num
      rw [habs]
      have hval : (2 - 1 / (u₀ * K_max / (1 + K_max)) * (3 * 1 * (2 * u₀)) * 2) /
          (3 * 1 + 3 * 1 / (u₀ * K_max / (1 + K_max)) * (1 + 1) * 0) -
          2 * 1 * 1 / (3 * 1 + 3 * 1 / (u₀ * K_max / (1 + K_max)) * (1 + 1) * 0) =
          -(4 * (1 + K_max) / K_max) := by
        field_simp [hu₀.ne', hK.ne', hden.ne']
        ring
      rw [hval]
      linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hden) hK]
    refine ⟨by simpa only [hPB_norm] using hkbar_neg, fun V₀ lam_min γ_max _ _ _ hlt ↦ ?_⟩
    rw [hPB_norm] at hlt
    linarith [Real.sqrt_nonneg V₀,
      mul_nonpos_of_nonpos_of_nonneg hkbar_neg.le (Real.sqrt_nonneg (lam_min / γ_max))]
  · intro u₀ hu₀
    have ha0_zero : literalCCRMA0 u₀ 0 ‖params.θ_x_star‖ = 0 := by
      rw [literalCCRMA0_def, hθx]; norm_num
    have hxmax_zero : literalCCRMXMax 1 (literalCCRMA0 u₀ 0 ‖params.θ_x_star‖) 2 0 = 0 := by
      rw [ha0_zero, literalCCRMXMax_def]; norm_num
    have hblowup : Tendsto (fun K_max : ℝ ↦
        literalCCRMXMax 1 (literalCCRMA0 u₀ K_max ‖params.θ_x_star‖) 2 K_max)
        (𝓝[<] ((2 : ℝ) / (2 * 1))) atTop := by
      rw [show (2 : ℝ) / (2 * 1) = 1 by norm_num]
      have hnum_lim : Tendsto (fun K_max : ℝ ↦
          (1 : ℝ) * literalCCRMA0 u₀ K_max ‖params.θ_x_star‖) (𝓝[<] (1 : ℝ)) (𝓝 (u₀ / 2)) := by
        have hcont : ContinuousAt (fun K_max : ℝ ↦ (1 : ℝ) * (u₀ * K_max / (1 + K_max))) 1 :=
          ContinuousAt.mul continuousAt_const
            (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
        simpa only [literalCCRMA0_def, hθx,
          show (1 : ℝ) * (u₀ * (1 : ℝ) / (1 + 1)) = u₀ / 2 by ring] using
          hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hden_lim : Tendsto (fun K_max : ℝ ↦ |2 - 2 * 1 * K_max|⁻¹) (𝓝[<] (1 : ℝ)) atTop := by
        refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
        · have hcont : Continuous (fun K_max : ℝ ↦ |2 - 2 * 1 * K_max|) := by fun_prop
          simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with K hK
          exact abs_pos.mpr (by linarith [Set.mem_Iio.mp hK])
      exact (Tendsto.pos_mul_atTop (half_pos hu₀) hnum_lim hden_lim).congr
        fun K_max ↦ by rw [literalCCRMXMax_def, div_eq_mul_inv]
    simpa only [hPB_norm] using ⟨ha0_zero, hxmax_zero, hblowup⟩


private lemma posDef_eigenvalues₀_pos {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) (i : Fin (Fintype.card (Fin k))) : 0 < hM.isHermitian.eigenvalues₀ i := by
  have heq : hM.isHermitian.eigenvalues₀ i =
      hM.isHermitian.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin _) i) := by
    simp [Matrix.IsHermitian.eigenvalues]
  rw [heq]; exact (hM.isHermitian.posDef_iff_eigenvalues_pos.mp hM) _


private structure PlantLyapHyp {n m : ℕ} (params : CCRMParams n m) (t₀ u₀ : ℝ)
    (traj : CCRMTrajectory params t₀ u₀) (p_min p_max q_min P_B c_x : ℝ) where
  W : ℝ → ℝ
  W' : ℝ → ℝ
  hW_deriv : ∀ s ≥ t₀, HasDerivAt W (W' s) s
  hW_bound : ∀ s ≥ t₀, W' s ≤ -(1 / 2 : ℝ) * q_min * ‖traj.x_p s‖ ^ 2 + P_B * ‖traj.x_p s‖ *
      ‖vecSat u₀ (traj.controlInput s) - params.θ_x_star.toEuclideanLin (traj.x_p s)‖
  hW_sand : ∀ s : ℝ, (1 / 2 : ℝ) * p_min * ‖traj.x_p s‖ ^ 2 ≤ W s ∧
    W s ≤ (1 / 2 : ℝ) * p_max * ‖traj.x_p s‖ ^ 2
  hp_min : 0 < p_min
  hp_le : p_min ≤ p_max
  hPB_nn : 0 ≤ P_B
  hcx_op : ∀ v : EuclideanSpace ℝ (Fin n), ‖params.θ_x_star.toEuclideanLin v‖ ≤ c_x * ‖v‖

private def plantLyapHyp_of_posDef {n m : ℕ} [NeZero n] {params : CCRMParams n m}
    {t₀ u₀ : ℝ} (traj : CCRMTrajectory params t₀ u₀)
    (Q_m : Matrix (Fin n) (Fin n) ℝ) (hQm_posDef : Q_m.PosDef) :
    let P_m := solveLyapunov params.A_m Q_m
    let hPm_posDef := solveLyapunov_posDef params.hAm_hurwitz hQm_posDef
    let p_min := hPm_posDef.isHermitian.eigenvalues₀
      ⟨n - 1, by simp [Nat.sub_lt (NeZero.pos n) Nat.one_pos]⟩
    let p_max := hPm_posDef.isHermitian.eigenvalues₀ ⟨0, by simp [NeZero.pos n]⟩
    let q_min := hQm_posDef.isHermitian.eigenvalues₀
      ⟨n - 1, by simp [Nat.sub_lt (NeZero.pos n) Nat.one_pos]⟩
    let P_B := ‖(P_m * params.B_p * params.Λ).toEuclideanLin.toContinuousLinearMap‖
    let c_x := ‖params.θ_x_star.toEuclideanLin.toContinuousLinearMap‖
    PlantLyapHyp params t₀ u₀ traj p_min p_max q_min P_B c_x := by
  dsimp only
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  set P_m := solveLyapunov params.A_m Q_m
  have hPm_posDef := solveLyapunov_posDef params.hAm_hurwitz hQm_posDef
  have hPm_symm : P_m.IsSymm := solveLyapunov_isSymm params.A_m Q_m
  have hPm_lyap : params.A_mᵀ * P_m + P_m * params.A_m = -Q_m :=
    solveLyapunov_eq params.hAm_hurwitz hQm_posDef
  let PB_clm := (P_m * params.B_p * params.Λ).toEuclideanLin.toContinuousLinearMap
  refine
    { W := fun r ↦ (1 / 2 : ℝ) * ⟪traj.x_p r, P_m.toEuclideanLin (traj.x_p r)⟫_ℝ
      W' := fun s ↦ ⟪traj.x_p s, P_m.toEuclideanLin (params.A_p.toEuclideanLin (traj.x_p s) +
        (params.B_p * params.Λ).toEuclideanLin (vecSat u₀ (traj.controlInput s)))⟫_ℝ
      hW_deriv := fun s hs ↦ hasDerivAt_half_inner_toEuclideanLin hPm_symm (traj.hx_p_deriv s hs)
      hW_bound := fun s _ ↦ ?_
      hW_sand := fun s ↦ ?_
      hp_min := posDef_eigenvalues₀_pos hPm_posDef _
      hp_le := hPm_posDef.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
      hPB_nn := norm_nonneg _
      hcx_op := fun v ↦
        ContinuousLinearMap.le_opNorm params.θ_x_star.toEuclideanLin.toContinuousLinearMap v }
  · have hrhs : params.A_p.toEuclideanLin (traj.x_p s) +
        (params.B_p * params.Λ).toEuclideanLin (vecSat u₀ (traj.controlInput s)) =
        params.A_m.toEuclideanLin (traj.x_p s) + (params.B_p * params.Λ).toEuclideanLin
          (vecSat u₀ (traj.controlInput s) - params.θ_x_star.toEuclideanLin (traj.x_p s)) := by
      have hmx := params.hMatch_x; ext i
      simp only [CCRMParams.Λ_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_add,
        WithLp.ofLp_sub, hmx, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Pi.add_apply, Pi.sub_apply]; abel
    rw [hrhs, map_add, inner_add_right, lyap_quad_upper hPm_symm hPm_lyap]
    have hq := hQm_posDef.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin
      (traj.x_p s)
    simp only [Fintype.card_fin] at hq
    have hPB_eq : P_m.toEuclideanLin ((params.B_p * params.Λ).toEuclideanLin
        (vecSat u₀ (traj.controlInput s) - params.θ_x_star.toEuclideanLin (traj.x_p s))) =
        PB_clm (vecSat u₀ (traj.controlInput s) - params.θ_x_star.toEuclideanLin (traj.x_p s)) := by
      ext i; simp [PB_clm, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
    rw [hPB_eq]
    have hcross : ⟪traj.x_p s, PB_clm (vecSat u₀ (traj.controlInput s) -
        params.θ_x_star.toEuclideanLin (traj.x_p s))⟫_ℝ ≤ ‖PB_clm‖ * ‖traj.x_p s‖ *
          ‖vecSat u₀ (traj.controlInput s) - params.θ_x_star.toEuclideanLin (traj.x_p s)‖ :=
      (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_opNorm PB_clm _) (norm_nonneg _)).trans_eq (by ring))
    linarith
  · have hray := hPm_posDef.isHermitian.rayleigh_sandwich_toEuclideanLin (traj.x_p s)
    simp only [Fintype.card_fin] at hray
    exact ⟨by linarith [hray.1], by linarith [hray.2]⟩

private lemma uniformContinuousOn_Ici_of_hasDerivAt_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E} {t₀ M : ℝ}
    (hf : ∀ t ≥ t₀, HasDerivAt f (f' t) t) (hM : 0 ≤ M) (hbdd : ∀ t ≥ t₀, ‖f' t‖ ≤ M) :
    UniformContinuousOn f (Set.Ici t₀) := by
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun t ht s hs hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hlip := (convex_Ici t₀).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr ↦ (hf r hr).hasDerivWithinAt) (fun r hr ↦ hbdd r hr) hs ht
  have hpos : 0 < ε / (M + 1) := div_pos hε (by linarith)
  calc ‖f t - f s‖ ≤ M * ‖t - s‖ := hlip
    _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hdist.le hM
    _ < (M + 1) * (ε / (M + 1)) := by nlinarith
    _ = ε := mul_div_cancel₀ _ (by linarith)

private lemma tendsto_of_antitoneOn_bddBelow {V : ℝ → ℝ} {t₀ B : ℝ}
    (hanti : AntitoneOn V (Set.Ici t₀)) (hbdd : ∀ t ≥ t₀, B ≤ V t) :
    ∃ L : ℝ, Tendsto V atTop (𝓝 L) := by
  have hne : (V '' Set.Ici t₀).Nonempty := ⟨V t₀, ⟨t₀, le_rfl, rfl⟩⟩
  have hbb : BddBelow (V '' Set.Ici t₀) := ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hbdd t ht⟩
  refine ⟨sInf (V '' Set.Ici t₀), Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  refine ⟨max T t₀, fun s hs ↦ ?_⟩
  have hs0 : t₀ ≤ s := (le_max_right T t₀).trans hs
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbb ⟨s, hs0, rfl⟩))]
  linarith [hanti hT0 hs0 ((le_max_left T t₀).trans hs)]

private lemma tendsto_zero_of_mul_norm_sq_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {μ : ℝ} (hμ : 0 < μ) (h : Tendsto (fun t ↦ μ * ‖f t‖ ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have hsq : Tendsto (fun t ↦ ‖f t‖ ^ 2) atTop (𝓝 0) := by
    have hm : Tendsto (fun t ↦ μ⁻¹ * (μ * ‖f t‖ ^ 2)) atTop (𝓝 0) := by
      simpa using h.const_mul μ⁻¹
    refine hm.congr fun t ↦ ?_; rw [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h0 := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_zero] using
    h0.congr fun t ↦ Real.sqrt_sq (norm_nonneg (f t))

private lemma norm_neg_vecMulVec_BpTP_le {n m k : ℕ}
    (B_p : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Matrix (Fin k) (Fin k) ℝ) (e_x : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin k)) {ce cw : ℝ} (hce : 0 ≤ ce) (hcw : 0 ≤ cw)
    (he : ‖e_x‖ ≤ ce) (hw : ‖w‖ ≤ cw) :
    ‖-Matrix.vecMulVec (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) (Γ *ᵥ w.ofLp)‖ ≤
      (‖(B_pᵀ * P).toEuclideanLin.toContinuousLinearMap‖ * ce) *
        (‖Γ.toEuclideanLin.toContinuousLinearMap‖ * cw) := by
  let BpTP := (B_pᵀ * P).toEuclideanLin.toContinuousLinearMap
  let Γ_clm := Γ.toEuclideanLin.toContinuousLinearMap
  rw [norm_neg, Matrix.norm_le_iff (mul_nonneg (mul_nonneg (norm_nonneg _) hce)
    (mul_nonneg (norm_nonneg _) hcw))]
  intro i j; rw [Real.norm_eq_abs, Matrix.vecMulVec_apply, abs_mul]
  have hi : |(B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) i| ≤ ‖BpTP‖ * ce := by
    rw [show (B_pᵀ *ᵥ (P *ᵥ e_x.ofLp)) i = (BpTP e_x) i by
      simp [BpTP, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec],
      ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans
      ((ContinuousLinearMap.le_opNorm BpTP e_x).trans
        (mul_le_mul_of_nonneg_left he (norm_nonneg _)))
  have hj : |(Γ *ᵥ w.ofLp) j| ≤ ‖Γ_clm‖ * cw := by
    rw [show (Γ *ᵥ w.ofLp) j = (Γ_clm w) j from rfl, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ j).trans ((ContinuousLinearMap.le_opNorm Γ_clm w).trans
        (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
  exact mul_le_mul hi hj (abs_nonneg _) (mul_nonneg (norm_nonneg _) hce)

private def matEntryCLM {l k : ℕ} (i : Fin l) (j : Fin k) :
    Matrix (Fin l) (Fin k) ℝ →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  convert HasDerivAt.sum hf using 1; ext x; simp

private lemma norm_toEuclideanLin_mul_le {l k : ℕ} {M : Matrix (Fin l) (Fin k) ℝ}
    {v : EuclideanSpace ℝ (Fin k)} {cM cv : ℝ} (hcM : 0 ≤ cM) (hM : ‖M‖ ≤ cM) (hv : ‖v‖ ≤ cv) :
    ‖M.toEuclideanLin v‖ ≤ (l * k : ℝ) * cM * cv := (norm_toEuclideanLin_le M v).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hM (by positivity)) hv (norm_nonneg _) (by positivity))

private lemma hasDerivAt_toEuclideanLin_apply {l k : ℕ}
    {M : ℝ → Matrix (Fin l) (Fin k) ℝ} {dM : Matrix (Fin l) (Fin k) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin k)} {dv : EuclideanSpace ℝ (Fin k)} {t : ℝ}
    (hM : HasDerivAt M dM t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s ↦ (M s).toEuclideanLin (v s))
      (dM.toEuclideanLin (v t) + (M t).toEuclideanLin dv) t := by
  let e_l : (Fin l → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    (EuclideanSpace.equiv (Fin l) ℝ).symm.toContinuousLinearMap
  let e_k : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ) :=
    (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap
  have hcoord : ∀ i : Fin l, HasDerivAt (fun s ↦ ((M s).toEuclideanLin (v s)) i)
      ((dM.toEuclideanLin (v t) + (M t).toEuclideanLin dv) i) t := fun i ↦ by
    have hsum : HasDerivAt (fun s ↦ ∑ j : Fin k, M s i j * v s j)
        (∑ j : Fin k, (dM i j * v t j + M t i j * dv j)) t :=
      hasDerivAt_finset_sum Finset.univ fun j _ ↦
        (HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t ((matEntryCLM i j).hasFDerivAt (𝕜 := ℝ)) hM).mul
          (HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t
            (((ContinuousLinearMap.proj j).comp e_k).hasFDerivAt (𝕜 := ℝ)) hv)
    refine hsum.congr_deriv ?_
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.sum_add_distrib]
  exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t (e_l.hasFDerivAt (𝕜 := ℝ)) (hasDerivAt_pi.mpr hcoord)

private lemma exists_lt_barrier_of_deriv_nonpos_annulus {W W' : ℝ → ℝ} {t₀ B_min B : ℝ}
    (hW_cont : ContinuousOn W (Set.Ici t₀)) (hW_deriv : ∀ s ≥ t₀, HasDerivAt W (W' s) s)
    (hBmin_lt_B : B_min < B) (hWt₀ : W t₀ < B)
    (hW'_nonpos : ∀ s ≥ t₀, B_min ≤ W s → W s ≤ B → W' s ≤ 0) : ∀ t ≥ t₀, W t < B := fun t ht ↦ by
  by_contra hnot
  let S : Set ℝ := {s ∈ Set.Icc t₀ t | 0 ≤ W s - B}
  have hS_closed : IsClosed S :=
    ((hW_cont.mono Icc_subset_Ici_self).sub continuousOn_const).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let tstar := sInf S
  have hmem : tstar ∈ S :=
    hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, by linarith [not_lt.mp hnot]⟩ ⟨t₀, fun _ hs ↦ hs.1.1⟩
  have hlt : t₀ < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by linarith [h ▸ hmem.2])
  have hW_below : ∀ s ∈ Set.Ico t₀ tstar, W s - B < 0 := fun s hs ↦ by
    by_contra hnb; exact (not_le_of_gt hs.2)
      (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnb⟩)
  have hWstar_le : W tstar - B ≤ 0 := by
    have hc : ContinuousWithinAt (fun s ↦ W s - B) (Set.Ico t₀ tstar) tstar :=
      ((hW_cont tstar hmem.1.1).sub continuousWithinAt_const).mono (fun s hs ↦ hs.1)
    have hne : (𝓝[Set.Ico t₀ tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
    exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun s hs ↦ (hW_below s hs).le)
  have hWstar_eq : W tstar = B := by linarith [hmem.2]
  obtain ⟨δ, hδ_pos, hW_close⟩ := Metric.continuousWithinAt_iff.mp
    (hW_cont tstar hmem.1.1) (B - B_min) (sub_pos.mpr hBmin_lt_B)
  let c := max t₀ (tstar - δ / 2)
  have hct : c < tstar := max_lt hlt (by linarith); have ht₀c : t₀ ≤ c := le_max_left _ _
  have hW_anti : AntitoneOn W (Set.Icc c tstar) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c tstar)
      (hW_cont.mono fun s hs ↦ ht₀c.trans hs.1)
      (fun s hs ↦ (hW_deriv s (ht₀c.trans (interior_subset hs).1)).hasDerivWithinAt) fun s hs ↦ ?_
    have hs_Icc := interior_subset hs; have hs0 : t₀ ≤ s := ht₀c.trans hs_Icc.1
    have hWs_le_B : W s ≤ B := hs_Icc.2.eq_or_lt.elim (fun h ↦ h ▸ hWstar_eq.le)
      (fun hlt' ↦ by linarith [hW_below s ⟨hs0, hlt'⟩])
    have hdist : dist s tstar < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_Icc.2)]
      linarith [hs_Icc.1, le_max_right t₀ (tstar - δ / 2)]
    have hcl := hW_close hs0 hdist; rw [Real.dist_eq, hWstar_eq] at hcl
    exact hW'_nonpos s hs0 (by linarith [(abs_lt.mp hcl).1]) hWs_le_B
  linarith [hW_below c ⟨ht₀c, hct⟩, hW_anti ⟨le_rfl, hct.le⟩ ⟨hct.le, le_rfl⟩ hct.le]

private lemma ccrm_barbalat_convergence_of_sat_zero {n m : ℕ}
    {params : CCRMParams n m} {t₀ u₀ B_err M_xp M_u M_eu M_r M_dr : ℝ}
    (traj : CCRMTrajectory params t₀ u₀)
    (hB_err : 0 ≤ B_err) (hMxp : 0 ≤ M_xp) (hMeu : 0 ≤ M_eu) (hMr_nn : 0 ≤ M_r)
    (hex : ∀ t ≥ t₀, ‖traj.stateError t‖ ≤ B_err) (hxp : ∀ t ≥ t₀, ‖traj.x_p t‖ ≤ M_xp)
    (hθtx : ∀ t ≥ t₀, ‖traj.paramErrorX t‖ ≤ B_err) (hθtr : ∀ t ≥ t₀, ‖traj.paramErrorR t‖ ≤ B_err)
    (hu : ∀ t ≥ t₀, ‖traj.controlInput t‖ ≤ M_u) (heu : ∀ t ≥ t₀, ‖traj.controlError t‖ ≤ M_eu)
    (hMr : ∀ t ≥ t₀, ‖traj.r_s t‖ ≤ M_r) (hMdr : ∀ t ≥ t₀, ‖traj.r_s' t‖ ≤ M_dr)
    (hsat : ∀ t ≥ t₀, traj.satDisturbance t = 0) :
    Tendsto traj.stateError atTop (𝓝 0) ∧ Tendsto traj.controlError atTop (𝓝 0) := by
  let AmL_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) (params.A_m - params.L)
  let A_p_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) params.A_p
  let BpΛ := params.B_p * params.Λ
  let BpΛ_clm := BpΛ.toEuclideanLin.toContinuousLinearMap
  let Q₀_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) params.Q₀
  let BpTP := (params.B_pᵀ * params.P).toEuclideanLin.toContinuousLinearMap
  let Γx_clm := params.Γ_x.toEuclideanLin.toContinuousLinearMap
  let Γr_clm := params.Γ_r.toEuclideanLin.toContinuousLinearMap
  let e_x' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    AmL_clm (traj.stateError t) + BpΛ_clm (traj.controlError t)
  have hex_deriv : ∀ t ≥ t₀, HasDerivAt traj.stateError (e_x' t) t := fun t ht ↦ by
    refine (traj.stateError_hasDerivAt ht).congr_deriv ?_
    rw [hsat t ht, map_zero, add_zero]; rfl
  let V' : ℝ → ℝ := fun s ↦
    -((1 / 2 : ℝ) * ⟪traj.stateError s, params.Q₀.toEuclideanLin (traj.stateError s)⟫_ℝ)
  obtain ⟨L_V, hV_lim⟩ := tendsto_of_antitoneOn_bddBelow (ccrmLyapunov_traj_antitoneOn traj)
    (fun t _ ↦ ccrmLyapunov_nonneg params _ _ _ _)
  have hV'_lim : Tendsto V' atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
      (fun t ht ↦ (ccrmLyapunov_traj_hasDerivAt traj ht).continuousAt.continuousWithinAt)
      hV_lim (fun t ht ↦ ((ccrmLyapunov_traj_hasDerivAt traj ht).congr_deriv
        (by dsimp only [V']; ring)).hasDerivWithinAt (s := Set.Ici t))
      (uniformContinuousOn_Ici_of_hasDerivAt_bounded
        (M := B_err * (‖Q₀_clm‖ * (‖AmL_clm‖ * B_err + ‖BpΛ_clm‖ * M_eu)))
        (fun t ht ↦ (hasDerivAt_half_inner_toEuclideanLin
          (by rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
              exact params.hQ₀_posDef.isHermitian.eq)
          (hex_deriv t ht)).neg.congr_deriv rfl) (by positivity) fun t ht ↦ by
          rw [norm_neg, Real.norm_eq_abs]
          have hdex := (norm_add_le (AmL_clm (traj.stateError t))
            (BpΛ_clm (traj.controlError t))).trans (add_le_add
            ((ContinuousLinearMap.le_opNorm AmL_clm _).trans
              (mul_le_mul_of_nonneg_left (hex t ht) (norm_nonneg _)))
            ((ContinuousLinearMap.le_opNorm BpΛ_clm _).trans
              (mul_le_mul_of_nonneg_left (heu t ht) (norm_nonneg _))))
          exact (abs_real_inner_le_norm (traj.stateError t) (Q₀_clm (e_x' t))).trans
            (mul_le_mul (hex t ht) ((ContinuousLinearMap.le_opNorm Q₀_clm (e_x' t)).trans
              (mul_le_mul_of_nonneg_left hdex (norm_nonneg _))) (norm_nonneg _) hB_err))
  obtain ⟨μ_Q, hμ_Q, hQ_ray⟩ := inner_toEuclideanLin_posDef_lower params.hQ₀_posDef
  have hquad_lim : Tendsto
      (fun t ↦ (1 / 2 : ℝ) * ⟪traj.stateError t, params.Q₀.toEuclideanLin (traj.stateError t)⟫_ℝ)
      atTop (𝓝 0) := by
    have hneg := hV'_lim.neg
    rw [neg_zero] at hneg
    dsimp only [V'] at hneg
    simpa only [neg_neg] using hneg
  have hex_lim : Tendsto traj.stateError atTop (𝓝 0) :=
    tendsto_zero_of_mul_norm_sq_tendsto_zero (half_pos hμ_Q)
      (squeeze_zero (fun t ↦ mul_nonneg (half_pos hμ_Q).le (sq_nonneg _)) (fun t ↦ by
          have hray := hQ_ray (traj.stateError t)
          change (μ_Q / 2) * ‖traj.stateError t‖ ^ 2 ≤
            (1 / 2 : ℝ) * ⟪traj.stateError t, params.Q₀.toEuclideanLin (traj.stateError t)⟫_ℝ
          linarith) hquad_lim)
  set M_dxp := ‖A_p_clm‖ * M_xp + ‖BpΛ_clm‖ * M_u
  set M_dθx := (‖BpTP‖ * B_err) * (‖Γx_clm‖ * M_xp)
  set M_dθr := (‖BpTP‖ * B_err) * (‖Γr_clm‖ * M_r)
  have hMdxp_nn : 0 ≤ M_dxp := add_nonneg (mul_nonneg (norm_nonneg _) hMxp)
    (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hu t₀ le_rfl)))
  have hMdθx_nn : 0 ≤ M_dθx := mul_nonneg (mul_nonneg (norm_nonneg _) hB_err)
    (mul_nonneg (norm_nonneg _) hMxp)
  have hMdθr_nn : 0 ≤ M_dθr := mul_nonneg (mul_nonneg (norm_nonneg _) hB_err)
    (mul_nonneg (norm_nonneg _) hMr_nn)
  have hMdr_nn : 0 ≤ M_dr := (norm_nonneg _).trans (hMdr t₀ le_rfl)
  let x_p' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    A_p_clm (traj.x_p t) + BpΛ_clm (traj.controlInput t)
  let e_u' : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦
    ((-Matrix.vecMulVec (params.B_pᵀ *ᵥ (params.P *ᵥ (traj.x_p t - traj.x_m t).ofLp))
      (params.Γ_x *ᵥ (traj.x_p t).ofLp)).toEuclideanLin (traj.x_p t) +
      (traj.paramErrorX t).toEuclideanLin (x_p' t)) +
    ((-Matrix.vecMulVec (params.B_pᵀ *ᵥ (params.P *ᵥ (traj.x_p t - traj.x_m t).ofLp))
      (params.Γ_r *ᵥ (traj.r_s t).ofLp)).toEuclideanLin (traj.r_s t) +
      (traj.paramErrorR t).toEuclideanLin (traj.r_s' t))
  have hxp_deriv : ∀ t ≥ t₀, HasDerivAt traj.x_p (x_p' t) t := fun t ht ↦ by
    refine (traj.hx_p_deriv t ht).congr_deriv ?_
    have hvs : vecSat u₀ (traj.controlInput t) = traj.controlInput t := by
      have h := vecSat_eq_add_satResidual u₀ (traj.controlInput t)
      rw [← CCRMTrajectory.satDisturbance_def, hsat t ht, add_zero] at h; exact h
    change params.A_p.toEuclideanLin (traj.x_p t) +
      (params.B_p * params.Λ).toEuclideanLin (vecSat u₀ (traj.controlInput t)) = _
    rw [hvs]; rfl
  have heu_deriv : ∀ t ≥ t₀, HasDerivAt traj.controlError (e_u' t) t := fun t ht ↦ by
    rw [show traj.controlError = fun s ↦ (traj.paramErrorX s).toEuclideanLin (traj.x_p s) +
      (traj.paramErrorR s).toEuclideanLin (traj.r_s s) from funext traj.controlError_eq]
    exact (hasDerivAt_toEuclideanLin_apply ((traj.hθ_x_deriv t ht).sub_const params.θ_x_star)
      (hxp_deriv t ht)).add
      (hasDerivAt_toEuclideanLin_apply ((traj.hθ_r_deriv t ht).sub_const params.θ_r_star)
        (traj.hr_s_deriv t ht))
  have hex'_lim : Tendsto e_x' atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
      (fun t ht ↦ (hex_deriv t ht).continuousAt.continuousWithinAt)
      hex_lim (fun t ht ↦ (hex_deriv t ht).hasDerivWithinAt)
      (uniformContinuousOn_Ici_of_hasDerivAt_bounded
        (M := ‖AmL_clm‖ * (‖AmL_clm‖ * B_err + ‖BpΛ_clm‖ * M_eu) +
          ‖BpΛ_clm‖ * (((m * n : ℝ) * M_dθx * M_xp + (m * n : ℝ) * B_err * M_dxp) +
            ((m * m : ℝ) * M_dθr * M_r + (m * m : ℝ) * B_err * M_dr)))
        (fun t ht ↦ (HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t
          (AmL_clm.hasFDerivAt (𝕜 := ℝ)) (hex_deriv t ht)).add
          (HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t (BpΛ_clm.hasFDerivAt (𝕜 := ℝ)) (heu_deriv t ht)))
        (by positivity) fun t ht ↦ by
          have hdθx := norm_neg_vecMulVec_BpTP_le params.B_p params.P params.Γ_x
            (traj.stateError t) (traj.x_p t) hB_err hMxp (hex t ht) (hxp t ht)
          have hdθr := norm_neg_vecMulVec_BpTP_le params.B_p params.P params.Γ_r
            (traj.stateError t) (traj.r_s t) hB_err hMr_nn (hex t ht) (hMr t ht)
          have hdxp : ‖x_p' t‖ ≤ M_dxp :=
            (norm_add_le (A_p_clm (traj.x_p t)) (BpΛ_clm (traj.controlInput t))).trans (add_le_add
              ((ContinuousLinearMap.le_opNorm A_p_clm _).trans
                (mul_le_mul_of_nonneg_left (hxp t ht) (norm_nonneg _)))
              ((ContinuousLinearMap.le_opNorm BpΛ_clm _).trans
                (mul_le_mul_of_nonneg_left (hu t ht) (norm_nonneg _))))
          have hdeu : ‖e_u' t‖ ≤
              ((m * n : ℝ) * M_dθx * M_xp + (m * n : ℝ) * B_err * M_dxp) +
                ((m * m : ℝ) * M_dθr * M_r + (m * m : ℝ) * B_err * M_dr) :=
            (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
                (norm_toEuclideanLin_mul_le hMdθx_nn hdθx (hxp t ht))
                (norm_toEuclideanLin_mul_le hB_err (hθtx t ht) hdxp)))
              ((norm_add_le _ _).trans (add_le_add
                (norm_toEuclideanLin_mul_le hMdθr_nn hdθr (hMr t ht))
                (norm_toEuclideanLin_mul_le hB_err (hθtr t ht) (hMdr t ht)))))
          have hdex := (norm_add_le (AmL_clm (traj.stateError t))
            (BpΛ_clm (traj.controlError t))).trans (add_le_add
            ((ContinuousLinearMap.le_opNorm AmL_clm _).trans
              (mul_le_mul_of_nonneg_left (hex t ht) (norm_nonneg _)))
            ((ContinuousLinearMap.le_opNorm BpΛ_clm _).trans
              (mul_le_mul_of_nonneg_left (heu t ht) (norm_nonneg _))))
          exact (norm_add_le (AmL_clm (e_x' t)) (BpΛ_clm (e_u' t))).trans (add_le_add
            ((ContinuousLinearMap.le_opNorm AmL_clm (e_x' t)).trans
              (mul_le_mul_of_nonneg_left hdex (norm_nonneg _)))
            ((ContinuousLinearMap.le_opNorm BpΛ_clm (e_u' t)).trans
              (mul_le_mul_of_nonneg_left hdeu (norm_nonneg _)))))
  have hBpΛ_eu_lim : Tendsto (fun t ↦ BpΛ_clm (traj.controlError t)) atTop (𝓝 0) := by
    rw [show (fun t ↦ BpΛ_clm (traj.controlError t)) = fun t ↦ e_x' t - AmL_clm (traj.stateError t)
      from funext fun t ↦ by dsimp only [e_x']; abel]
    simpa using hex'_lim.sub ((AmL_clm.continuous.tendsto 0).comp hex_lim)
  have hBpΛ_rank : BpΛ.rank = m := le_antisymm BpΛ.rank_le_width
    (calc m = params.B_m.rank := params.hBm_rank.symm
      _ = (BpΛ * params.θ_r_star).rank := by rw [params.hMatch_r]; rfl
      _ ≤ BpΛ.rank := Matrix.rank_mul_le_left _ _)
  obtain ⟨μ_B, hμ_B, hB_ray⟩ :=
    inner_toEuclideanLin_posDef_lower (posDef_transpose_mul_self_of_rank_eq hBpΛ_rank)
  have hnorm_sq : Tendsto (fun t ↦ ‖BpΛ_clm (traj.controlError t)‖ ^ 2) atTop (𝓝 0) := by
    have h0 := ((continuous_pow 2).tendsto (0 : ℝ)).comp
      (tendsto_zero_iff_norm_tendsto_zero.mp hBpΛ_eu_lim)
    simpa only [Function.comp_def, sq, zero_mul] using h0
  refine ⟨hex_lim, tendsto_zero_of_mul_norm_sq_tendsto_zero hμ_B
    (squeeze_zero (fun t ↦ mul_nonneg hμ_B.le (sq_nonneg _)) (fun t ↦ ?_) hnorm_sq)⟩
  have hquad : ⟪traj.controlError t, (BpΛᵀ * BpΛ).toEuclideanLin (traj.controlError t)⟫_ℝ =
      ‖BpΛ_clm (traj.controlError t)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪traj.controlError t, (BpΛᵀ * BpΛ).toEuclideanLin (traj.controlError t)⟫_ℝ =
      ⟪BpΛ.toEuclideanLin (traj.controlError t), BpΛ.toEuclideanLin (traj.controlError t)⟫_ℝ
    rw [inner_rect_toEuclideanLin, inner_rect_toEuclideanLin,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; rfl
  rw [← hquad]; exact hB_ray (traj.controlError t)

private lemma ccrm_signal_bounds_of_xp_bdd {n m : ℕ} {params : CCRMParams n m}
    {t₀ u₀ M_xp B_err : ℝ} (traj : CCRMTrajectory params t₀ u₀)
    (hxp_bdd : ∀ t ≥ t₀, ‖traj.x_p t‖ ≤ M_xp) (herr_all : ∀ t ≥ t₀,
      ‖traj.stateError t‖ ≤ B_err ∧ ‖traj.paramErrorX t‖ ≤ B_err ∧
        ‖traj.paramErrorR t‖ ≤ B_err ∧ ‖traj.paramErrorΛ t‖ ≤ B_err) :
    (∃ M_xm : ℝ, ∀ t ≥ t₀, ‖traj.x_m t‖ ≤ M_xm) ∧ (∃ M_θx : ℝ, ∀ t ≥ t₀, ‖traj.θ_hat_x t‖ ≤ M_θx) ∧
    (∃ M_θr : ℝ, ∀ t ≥ t₀, ‖traj.θ_hat_r t‖ ≤ M_θr) ∧
    (∃ M_Λhat : ℝ, ∀ t ≥ t₀, ‖traj.Λ_hat t‖ ≤ M_Λhat) := ⟨⟨M_xp + B_err, fun t ht ↦ by
      rw [show traj.x_m t = traj.x_p t - traj.stateError t by simp [CCRMTrajectory.stateError_def]]
      exact (norm_sub_le _ _).trans (add_le_add (hxp_bdd t ht) (herr_all t ht).1)⟩,
    ⟨B_err + ‖params.θ_x_star‖, fun t ht ↦ by
      rw [show traj.θ_hat_x t = traj.paramErrorX t + params.θ_x_star by
        simp [CCRMTrajectory.paramErrorX_def]]
      exact (norm_add_le _ _).trans (add_le_add_left (herr_all t ht).2.1 _)⟩,
    ⟨B_err + ‖params.θ_r_star‖, fun t ht ↦ by
      rw [show traj.θ_hat_r t = traj.paramErrorR t + params.θ_r_star by
        simp [CCRMTrajectory.paramErrorR_def]]
      exact (norm_add_le _ _).trans (add_le_add_left (herr_all t ht).2.2.1 _)⟩,
    ⟨‖params.Λ‖ + B_err, fun t ht ↦ by
      rw [show traj.Λ_hat t = params.Λ - traj.paramErrorΛ t by
        simp [CCRMTrajectory.paramErrorΛ_def]]
      exact (norm_sub_le _ _).trans (add_le_add_right (herr_all t ht).2.2.2 _)⟩⟩

private lemma ccrm_plant_lyap_lt_barrier {n m : ℕ} {params : CCRMParams n m}
    {t₀ u₀ M_r K p_min p_max q_min P_B c_x c_r : ℝ} (traj : CCRMTrajectory params t₀ u₀)
    (hpl : PlantLyapHyp params t₀ u₀ traj p_min p_max q_min P_B c_x)
    (hcr_op : ∀ r : EuclideanSpace ℝ (Fin m), ‖params.θ_r_star.toEuclideanLin r‖ ≤ c_r * ‖r‖)
    (hMr : ∀ t ≥ t₀, ‖traj.r_s t‖ ≤ M_r) (hθtx_op : ∀ t ≥ t₀, ∀ v : EuclideanSpace ℝ (Fin n),
      ‖(traj.paramErrorX t).toEuclideanLin v‖ ≤ K * ‖v‖)
    (hθtr_op : ∀ t ≥ t₀, ∀ r : EuclideanSpace ℝ (Fin m),
      ‖(traj.paramErrorR t).toEuclideanLin r‖ ≤ K * ‖r‖)
    (hmargin : 2 * P_B * K < q_min) (hcrK_nn : 0 ≤ c_r + K) (hu_of_xp_le : ∀ t ≥ t₀,
      ‖traj.x_p t‖ ≤ (u₀ - (c_r + K) * M_r) / (c_x + K) → ‖traj.controlInput t‖ ≤ u₀)
    (hxmin_xmax : Real.sqrt (p_max / p_min) * (2 * P_B * (c_r + K) * M_r / (q_min - 2 * P_B * K)) <
      (u₀ - (c_r + K) * M_r) / (c_x + K))
    (hxp0 : ‖traj.x_p t₀‖ < ((u₀ - (c_r + K) * M_r) / (c_x + K)) / Real.sqrt (p_max / p_min)) :
    ∀ t ≥ t₀, hpl.W t < (1 / 2 : ℝ) * p_min * ((u₀ - (c_r + K) * M_r) / (c_x + K)) ^ 2 := by
  have hp_min := hpl.hp_min; have hp_le := hpl.hp_le; have hPB_nn := hpl.hPB_nn
  have hp_max : 0 < p_max := lt_of_lt_of_le hp_min hp_le
  set ρ := Real.sqrt (p_max / p_min)
  set x_min := 2 * P_B * (c_r + K) * M_r / (q_min - 2 * P_B * K)
  set x_max := (u₀ - (c_r + K) * M_r) / (c_x + K)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hp_min).mpr hp_le))
  have hMr_nn : 0 ≤ M_r := (norm_nonneg (traj.r_s t₀)).trans (hMr t₀ le_rfl)
  have hx_min_nn : 0 ≤ x_min := div_nonneg (by positivity) (by linarith)
  have hx_max_pos : 0 < x_max := lt_of_le_of_lt (mul_nonneg hρ_pos.le hx_min_nn) hxmin_xmax
  set B : ℝ := (1 / 2 : ℝ) * p_min * x_max ^ 2
  set B_min : ℝ := (1 / 2 : ℝ) * p_max * x_min ^ 2
  have hρ_sq : ρ ^ 2 = p_max / p_min := Real.sq_sqrt (div_nonneg hp_max.le hp_min.le)
  have hBmin_lt_B : B_min < B := by
    rw [show B_min = (1 / 2 : ℝ) * p_min * (ρ * x_min) ^ 2 by
      dsimp only [B_min]; rw [mul_pow, hρ_sq]; field_simp [hp_min.ne']]
    exact mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hxmin_xmax (mul_nonneg hρ_pos.le hx_min_nn) two_ne_zero)
      (by positivity : 0 < (1 / 2 : ℝ) * p_min)
  have hWt₀_lt_B : hpl.W t₀ < B := by
    have hrhs : (1 / 2 : ℝ) * p_max * (x_max / ρ) ^ 2 = B := by
      dsimp only [B]; rw [div_pow, hρ_sq]; field_simp [hp_min.ne', hp_max.ne']
    exact (hpl.hW_sand t₀).2.trans_lt
      ((mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxp0 (norm_nonneg _) two_ne_zero)
        (by positivity : 0 < (1 / 2 : ℝ) * p_max)).trans_eq hrhs)
  exact exists_lt_barrier_of_deriv_nonpos_annulus
    (fun s hs ↦ (hpl.hW_deriv s hs).continuousAt.continuousWithinAt)
    hpl.hW_deriv hBmin_lt_B hWt₀_lt_B fun s hs hWs_ge hWs_le ↦ by
      dsimp only [B, B_min] at hWs_ge hWs_le
      have hxp_le : ‖traj.x_p s‖ ≤ x_max := le_of_pow_le_pow_left₀ two_ne_zero hx_max_pos.le
        (by have := (hpl.hW_sand s).1; nlinarith [hp_min])
      have hxp_ge : x_min ≤ ‖traj.x_p s‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
        (by have := (hpl.hW_sand s).2; nlinarith [hp_max])
      have hdiff_eq : traj.controlInput s - params.θ_x_star.toEuclideanLin (traj.x_p s) =
          (traj.paramErrorX s).toEuclideanLin (traj.x_p s) +
            ((traj.paramErrorR s).toEuclideanLin (traj.r_s s) +
              params.θ_r_star.toEuclideanLin (traj.r_s s)) := by
        simp only [CCRMTrajectory.controlInput_def, CCRMTrajectory.paramErrorX_def,
          CCRMTrajectory.paramErrorR_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.sub_mulVec]; ext i; simp; abel
      have hdiff_norm :
          ‖vecSat u₀ (traj.controlInput s) - params.θ_x_star.toEuclideanLin (traj.x_p s)‖ ≤
            K * ‖traj.x_p s‖ + (c_r + K) * M_r := by
        rw [vecSat_of_le (hu_of_xp_le s hs hxp_le), hdiff_eq]
        have h1 := hθtx_op s hs (traj.x_p s); have h2 := hθtr_op s hs (traj.r_s s)
        have h3 := hcr_op (traj.r_s s)
        have h4 : (c_r + K) * ‖traj.r_s s‖ ≤ (c_r + K) * M_r :=
          mul_le_mul_of_nonneg_left (hMr s hs) hcrK_nn
        have h5 := (norm_add_le ((traj.paramErrorX s).toEuclideanLin (traj.x_p s))
          ((traj.paramErrorR s).toEuclideanLin (traj.r_s s) +
            params.θ_r_star.toEuclideanLin (traj.r_s s))).trans (add_le_add h1
          ((norm_add_le ((traj.paramErrorR s).toEuclideanLin (traj.r_s s))
            (params.θ_r_star.toEuclideanLin (traj.r_s s))).trans (add_le_add h2 h3)))
        linarith
      have hcross_le : P_B * ‖traj.x_p s‖ *
          ‖vecSat u₀ (traj.controlInput s) - params.θ_x_star.toEuclideanLin (traj.x_p s)‖ ≤
          P_B * ‖traj.x_p s‖ * (K * ‖traj.x_p s‖ + (c_r + K) * M_r) :=
        mul_le_mul_of_nonneg_left hdiff_norm (mul_nonneg hPB_nn (norm_nonneg _))
      have hstep : hpl.W' s ≤ -(1 / 2 : ℝ) * q_min * ‖traj.x_p s‖ ^ 2 +
          P_B * ‖traj.x_p s‖ * (K * ‖traj.x_p s‖ + (c_r + K) * M_r) := by
        linarith [hpl.hW_bound s hs, hcross_le]
      have hfactor : -(1 / 2 : ℝ) * q_min * ‖traj.x_p s‖ ^ 2 +
          P_B * ‖traj.x_p s‖ * (K * ‖traj.x_p s‖ + (c_r + K) * M_r) = -(1 / 2 : ℝ) * ‖traj.x_p s‖ *
            ((q_min - 2 * P_B * K) * ‖traj.x_p s‖ - 2 * P_B * (c_r + K) * M_r) := by ring
      have hbracket : 0 ≤ (q_min - 2 * P_B * K) * ‖traj.x_p s‖ - 2 * P_B * (c_r + K) * M_r := by
        have hmul := mul_le_mul_of_nonneg_left hxp_ge (show 0 ≤ q_min - 2 * P_B * K by linarith)
        have hcancel : (q_min - 2 * P_B * K) * x_min = 2 * P_B * (c_r + K) * M_r := by
          dsimp only [x_min]; exact mul_div_cancel₀ _ (by linarith)
        linarith
      have hnonpos : -(1 / 2 : ℝ) * ‖traj.x_p s‖ *
          ((q_min - 2 * P_B * K) * ‖traj.x_p s‖ - 2 * P_B * (c_r + K) * M_r) ≤ 0 := by
        nlinarith [norm_nonneg (traj.x_p s)]
      linarith

private lemma ccrm_domain_of_attraction_aux {n m : ℕ} [NeZero n] [NeZero m]
    {params : CCRMParams n m} {t₀ u₀ M_r K c_V p_min p_max q_min P_B c_x c_r : ℝ}
    (traj : CCRMTrajectory params t₀ u₀)
    (hpl : PlantLyapHyp params t₀ u₀ traj p_min p_max q_min P_B c_x)
    (hcr_op : ∀ r : EuclideanSpace ℝ (Fin m), ‖params.θ_r_star.toEuclideanLin r‖ ≤ c_r * ‖r‖)
    (hcx_nn : 0 ≤ c_x) (hcr_nn : 0 ≤ c_r) (hMr : ∀ t ≥ t₀, ‖traj.r_s t‖ ≤ M_r)
    (hK_pos : 0 < K) (hc_V : 0 < c_V)
    (hc_V_le : ∀ (e_x : EuclideanSpace ℝ (Fin n)) (θ_tilde_x : Matrix (Fin m) (Fin n) ℝ)
      (θ_tilde_r : Matrix (Fin m) (Fin m) ℝ) (Λ_tilde : Matrix (Fin m) (Fin m) ℝ),
      c_V * (‖e_x‖ ^ 2 + ‖θ_tilde_x‖ ^ 2 + ‖θ_tilde_r‖ ^ 2 + ‖Λ_tilde‖ ^ 2) ≤
        ccrmLyapunov params e_x θ_tilde_x θ_tilde_r Λ_tilde)
    (hmargin : 2 * P_B * K < q_min) (hu_margin : (c_r + K) * M_r < u₀)
    (hxmin_xmax : Real.sqrt (p_max / p_min) * (2 * P_B * (c_r + K) * M_r / (q_min - 2 * P_B * K)) <
      (u₀ - (c_r + K) * M_r) / (c_x + K))
    (hxp0 : ‖traj.x_p t₀‖ < ((u₀ - (c_r + K) * M_r) / (c_x + K)) / Real.sqrt (p_max / p_min))
    (hV0_bound : Real.sqrt (ccrmLyapunov params (traj.stateError t₀) (traj.paramErrorX t₀)
      (traj.paramErrorR t₀) (traj.paramErrorΛ t₀)) ≤
      K * Real.sqrt c_V / max (n * m : ℝ) (m * m : ℝ)) :
    let x_max := (u₀ - (c_r + K) * M_r) / (c_x + K)
    (∀ t ≥ t₀, ‖traj.x_p t‖ < x_max) ∧ (∀ t ≥ t₀, ‖traj.controlInput t‖ ≤ u₀) ∧
    (∀ t ≥ t₀, traj.satDisturbance t = 0) ∧
    (∃ M_xp : ℝ, ∀ t ≥ t₀, ‖traj.x_p t‖ ≤ M_xp) ∧ (∃ M_xm : ℝ, ∀ t ≥ t₀, ‖traj.x_m t‖ ≤ M_xm) ∧
    (∃ M_θx : ℝ, ∀ t ≥ t₀, ‖traj.θ_hat_x t‖ ≤ M_θx) ∧
    (∃ M_θr : ℝ, ∀ t ≥ t₀, ‖traj.θ_hat_r t‖ ≤ M_θr) ∧
    (∃ M_Λhat : ℝ, ∀ t ≥ t₀, ‖traj.Λ_hat t‖ ≤ M_Λhat) ∧
    (∃ M_u : ℝ, ∀ t ≥ t₀, ‖traj.controlInput t‖ ≤ M_u) ∧
    Tendsto traj.stateError atTop (𝓝 0) ∧ Tendsto traj.controlError atTop (𝓝 0) := by
  dsimp only
  have hp_min := hpl.hp_min
  have hMr_nn : 0 ≤ M_r := (norm_nonneg (traj.r_s t₀)).trans (hMr t₀ le_rfl)
  have hx_max_pos : 0 < (u₀ - (c_r + K) * M_r) / (c_x + K) := div_pos (by linarith) (by linarith)
  have hD_pos : 0 < max (n * m : ℝ) (m * m : ℝ) := lt_of_lt_of_le zero_lt_one
    ((by exact_mod_cast Nat.mul_pos (NeZero.pos n) (NeZero.pos m) : (1 : ℝ) ≤ (n * m : ℝ)).trans
      (le_max_left _ _))
  obtain ⟨hB_err_nn, herr_all⟩ := ccrm_lyapunov_error_bound traj hc_V hc_V_le
  set B_err := Real.sqrt (ccrmLyapunov params (traj.stateError t₀) (traj.paramErrorX t₀)
    (traj.paramErrorR t₀) (traj.paramErrorΛ t₀) / c_V)
  have hB_err_le_KD : B_err ≤ K / max (n * m : ℝ) (m * m : ℝ) := by
    rw [← Real.sqrt_sq (div_nonneg hK_pos.le hD_pos.le)]
    refine Real.sqrt_le_sqrt ((div_le_iff₀ hc_V).mpr ?_)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hV0_bound 2
    rw [Real.sq_sqrt (ccrmLyapunov_nonneg params _ _ _ _), div_pow, mul_pow,
      Real.sq_sqrt hc_V.le] at hsq
    calc ccrmLyapunov params (traj.stateError t₀) (traj.paramErrorX t₀)
          (traj.paramErrorR t₀) (traj.paramErrorΛ t₀)
        ≤ K ^ 2 * c_V / max (n * m : ℝ) (m * m : ℝ) ^ 2 := hsq
      _ = (K / max (n * m : ℝ) (m * m : ℝ)) ^ 2 * c_V := by rw [div_pow]; ring
  have hθtx_op : ∀ t ≥ t₀, ∀ v : EuclideanSpace ℝ (Fin n),
      ‖(traj.paramErrorX t).toEuclideanLin v‖ ≤ K * ‖v‖ := fun t ht v ↦
    (norm_toEuclideanLin_le (traj.paramErrorX t) v).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul (by rw [mul_comm]; exact le_max_left _ _)
        ((herr_all t ht).2.1.trans hB_err_le_KD) (norm_nonneg _) hD_pos.le).trans_eq
        (mul_div_cancel₀ K hD_pos.ne')) (norm_nonneg v))
  have hθtr_op : ∀ t ≥ t₀, ∀ r : EuclideanSpace ℝ (Fin m),
      ‖(traj.paramErrorR t).toEuclideanLin r‖ ≤ K * ‖r‖ := fun t ht r ↦
    (norm_toEuclideanLin_le (traj.paramErrorR t) r).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul (le_max_right _ _) ((herr_all t ht).2.2.1.trans hB_err_le_KD)
        (norm_nonneg _) hD_pos.le).trans_eq (mul_div_cancel₀ K hD_pos.ne')) (norm_nonneg r))
  have hu_of_xp_le : ∀ t ≥ t₀,
      ‖traj.x_p t‖ ≤ (u₀ - (c_r + K) * M_r) / (c_x + K) → ‖traj.controlInput t‖ ≤ u₀ :=
    fun t ht hxp_le ↦ by
      have hsplit : traj.controlInput t = params.θ_x_star.toEuclideanLin (traj.x_p t) +
            params.θ_r_star.toEuclideanLin (traj.r_s t) +
            ((traj.paramErrorX t).toEuclideanLin (traj.x_p t) +
              (traj.paramErrorR t).toEuclideanLin (traj.r_s t)) := by
        rw [← traj.controlError_eq, traj.controlError_def, traj.idealControlInput_def]; abel
      have hnorm : ‖traj.controlInput t‖ ≤ (c_x + K) * ‖traj.x_p t‖ + (c_r + K) * ‖traj.r_s t‖ := by
        rw [hsplit]
        have h1 := (norm_add_le _ _).trans
          (add_le_add (hpl.hcx_op (traj.x_p t)) (hcr_op (traj.r_s t)))
        have h2 := (norm_add_le _ _).trans (add_le_add (hθtx_op t ht (traj.x_p t))
          (hθtr_op t ht (traj.r_s t)))
        linarith [(norm_add_le _ _).trans (add_le_add h1 h2)]
      have hcxK_pos : 0 < c_x + K := by linarith
      calc ‖traj.controlInput t‖
          ≤ (c_x + K) * ‖traj.x_p t‖ + (c_r + K) * ‖traj.r_s t‖ := hnorm
        _ ≤ (c_x + K) * ((u₀ - (c_r + K) * M_r) / (c_x + K)) + (c_r + K) * M_r :=
            add_le_add (mul_le_mul_of_nonneg_left hxp_le hcxK_pos.le)
              (mul_le_mul_of_nonneg_left (hMr t ht) (by linarith))
        _ = u₀ := by rw [mul_div_cancel₀ _ hcxK_pos.ne']; ring
  have hW_lt_B := ccrm_plant_lyap_lt_barrier traj hpl hcr_op hMr hθtx_op hθtr_op
    hmargin (by linarith) hu_of_xp_le hxmin_xmax hxp0
  have hxp_lt : ∀ t ≥ t₀, ‖traj.x_p t‖ < (u₀ - (c_r + K) * M_r) / (c_x + K) := fun t ht ↦
    lt_of_pow_lt_pow_left₀ 2 hx_max_pos.le (lt_of_mul_lt_mul_left
      ((hpl.hW_sand t).1.trans_lt (hW_lt_B t ht)) (by positivity))
  have hu_le : ∀ t ≥ t₀, ‖traj.controlInput t‖ ≤ u₀ := fun t ht ↦ hu_of_xp_le t ht (hxp_lt t ht).le
  have hsat_zero : ∀ t ≥ t₀, traj.satDisturbance t = 0 := fun t ht ↦ satResidual_of_le (hu_le t ht)
  have hxp_bdd : ∀ t ≥ t₀, ‖traj.x_p t‖ ≤ (u₀ - (c_r + K) * M_r) / (c_x + K) :=
    fun t ht ↦ (hxp_lt t ht).le
  have heu_bdd : ∀ t ≥ t₀, ‖traj.controlError t‖ ≤
      (m * n : ℝ) * B_err * ((u₀ - (c_r + K) * M_r) / (c_x + K)) +
        (m * m : ℝ) * B_err * M_r := fun t ht ↦ by
    rw [traj.controlError_eq]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_toEuclideanLin_mul_le hB_err_nn (herr_all t ht).2.1 (hxp_bdd t ht))
      (norm_toEuclideanLin_mul_le hB_err_nn (herr_all t ht).2.2.1 (hMr t ht)))
  obtain ⟨M_dr, hMdr⟩ := traj.hr_s'_bdd
  obtain ⟨hex_lim, heu_lim⟩ := ccrm_barbalat_convergence_of_sat_zero
    (M_eu := (m * n : ℝ) * B_err * ((u₀ - (c_r + K) * M_r) / (c_x + K)) + (m * m : ℝ) * B_err * M_r)
    traj hB_err_nn hx_max_pos.le (by positivity) hMr_nn (fun t ht ↦ (herr_all t ht).1) hxp_bdd
    (fun t ht ↦ (herr_all t ht).2.1) (fun t ht ↦ (herr_all t ht).2.2.1) hu_le heu_bdd
    hMr hMdr hsat_zero
  obtain ⟨hxm, hθx, hθr, hΛh⟩ := ccrm_signal_bounds_of_xp_bdd traj hxp_bdd herr_all
  exact ⟨hxp_lt, hu_le, hsat_zero, ⟨_, hxp_bdd⟩, hxm, hθx, hθr, hΛh, ⟨u₀, hu_le⟩, hex_lim, heu_lim⟩

/-- **Local domain-of-attraction stability and convergence for CCRM adaptive control**:
For `[NeZero n] [NeZero m]`, `0 < u₀`, `params : CCRMParams n m`, and `Q_m.PosDef`, let
`P_m = solveLyapunov params.A_m Q_m` with extremal eigenvalues `p_min, p_max`, conditioning ratio
`ρ = √(p_max / p_min)`, `q_min = λ_min(Q_m)`, `P_B = ‖P_m B_p Λ‖_op`, `c_x = ‖θ_x^*‖_op`,
`c_r = ‖θ_r^*‖_op`, and `c_V = ccrmLyapCoercivity params`. Whenever `0 < K` satisfies
`2 * P_B * K < q_min`, `(c_r + K) * M_r < u₀`, and `ρ * x_min < x_max`, where
`x_min = 2 * P_B * (c_r + K) * M_r / (q_min - 2 * P_B * K)` and
`x_max = (u₀ - (c_r + K) * M_r) / (c_x + K)`, if `‖traj.x_p t₀‖ < x_max / ρ` and
`√V(t₀) ≤ K * √c_V / max (n * m) (m * m)`, then for all `t ≥ t₀`:
`‖traj.x_p t‖ < x_max`, `‖traj.controlInput t‖ ≤ u₀`, `traj.satDisturbance t = 0`, all closed-loop
signals are bounded, and `e_x(t) → 0`, `e_u(t) → 0` as `t → ∞`. -/
theorem ccrm_domain_of_attraction_bounded {n m : ℕ} [NeZero n] [NeZero m]
    {params : CCRMParams n m} {t₀ u₀ M_r K : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) (hMr : ∀ t ≥ t₀, ‖traj.r_s t‖ ≤ M_r)
    (Q_m : Matrix (Fin n) (Fin n) ℝ) (hQm_posDef : Q_m.PosDef) (hK_pos : 0 < K) :
    let P_m := solveLyapunov params.A_m Q_m
    let hPm_posDef := solveLyapunov_posDef params.hAm_hurwitz hQm_posDef
    let p_min := hPm_posDef.isHermitian.eigenvalues₀
      ⟨n - 1, by simp [Nat.sub_lt (NeZero.pos n) Nat.one_pos]⟩
    let p_max := hPm_posDef.isHermitian.eigenvalues₀ ⟨0, by simp [NeZero.pos n]⟩
    let ρ := Real.sqrt (p_max / p_min)
    let q_min := hQm_posDef.isHermitian.eigenvalues₀
      ⟨n - 1, by simp [Nat.sub_lt (NeZero.pos n) Nat.one_pos]⟩
    let P_B := ‖(P_m * params.B_p * params.Λ).toEuclideanLin.toContinuousLinearMap‖
    let c_x := ‖params.θ_x_star.toEuclideanLin.toContinuousLinearMap‖
    let c_r := ‖params.θ_r_star.toEuclideanLin.toContinuousLinearMap‖
    let c_V := ccrmLyapCoercivity params
    let x_min := 2 * P_B * (c_r + K) * M_r / (q_min - 2 * P_B * K)
    let x_max := (u₀ - (c_r + K) * M_r) / (c_x + K)
    2 * P_B * K < q_min → (c_r + K) * M_r < u₀ → ρ * x_min < x_max → ‖traj.x_p t₀‖ < x_max / ρ →
    Real.sqrt (ccrmLyapunov params (traj.stateError t₀) (traj.paramErrorX t₀)
      (traj.paramErrorR t₀) (traj.paramErrorΛ t₀)) ≤
      K * Real.sqrt c_V / max (n * m : ℝ) (m * m : ℝ) →
    (∀ t ≥ t₀, ‖traj.x_p t‖ < x_max) ∧ (∀ t ≥ t₀, ‖traj.controlInput t‖ ≤ u₀) ∧
    (∀ t ≥ t₀, traj.satDisturbance t = 0) ∧
    (∃ M_xp : ℝ, ∀ t ≥ t₀, ‖traj.x_p t‖ ≤ M_xp) ∧ (∃ M_xm : ℝ, ∀ t ≥ t₀, ‖traj.x_m t‖ ≤ M_xm) ∧
    (∃ M_θx : ℝ, ∀ t ≥ t₀, ‖traj.θ_hat_x t‖ ≤ M_θx) ∧
    (∃ M_θr : ℝ, ∀ t ≥ t₀, ‖traj.θ_hat_r t‖ ≤ M_θr) ∧
    (∃ M_Λhat : ℝ, ∀ t ≥ t₀, ‖traj.Λ_hat t‖ ≤ M_Λhat) ∧
    (∃ M_u : ℝ, ∀ t ≥ t₀, ‖traj.controlInput t‖ ≤ M_u) ∧
    Tendsto traj.stateError atTop (𝓝 0) ∧ Tendsto traj.controlError atTop (𝓝 0) := by
  dsimp only; intro hmargin hu_margin hxmin_xmax hxp0 hV0_bound
  exact ccrm_domain_of_attraction_aux traj (plantLyapHyp_of_posDef traj Q_m hQm_posDef)
    (fun r ↦ ContinuousLinearMap.le_opNorm params.θ_r_star.toEuclideanLin.toContinuousLinearMap r)
    (norm_nonneg _) (norm_nonneg _) hMr hK_pos (ccrmLyapCoercivity_pos params)
    (ccrmLyapCoercivity_mul_le params) hmargin hu_margin hxmin_xmax hxp0 hV0_bound

private lemma ccrm_bounded_of_plant_damping_aux {n m : ℕ}
    {params : CCRMParams n m} {t₀ u₀ p_min p_max q_min P_B c_x : ℝ}
    (traj : CCRMTrajectory params t₀ u₀)
    (hpl : PlantLyapHyp params t₀ u₀ traj p_min p_max q_min P_B c_x)
    (hdamp : 2 * P_B * c_x < q_min) : (∃ M_xp : ℝ, ∀ t ≥ t₀, ‖traj.x_p t‖ ≤ M_xp) ∧
    (∃ M_xm : ℝ, ∀ t ≥ t₀, ‖traj.x_m t‖ ≤ M_xm) ∧
    (∃ M_u : ℝ, ∀ t ≥ t₀, ‖traj.controlInput t‖ ≤ M_u) ∧
    (∃ M_Δu : ℝ, ∀ t ≥ t₀, ‖traj.satDisturbance t‖ ≤ M_Δu) := by
  have hp_min := hpl.hp_min; have hp_le := hpl.hp_le; have hPB_nn := hpl.hPB_nn
  have hp_max : 0 < p_max := lt_of_lt_of_le hp_min hp_le
  set μ : ℝ := q_min - 2 * P_B * c_x
  have hμ_pos : 0 < μ := sub_pos.mpr hdamp
  set rate : ℝ := μ / (2 * p_max); set c_aff : ℝ := (P_B * u₀) ^ 2 / μ
  have hrate_pos : 0 < rate := div_pos hμ_pos (by positivity)
  have hW'_le : ∀ s ≥ t₀, hpl.W' s ≤ -rate * hpl.W s + c_aff := fun s hs ↦ by
    have hdiff_norm :
        ‖vecSat u₀ (traj.controlInput s) - params.θ_x_star.toEuclideanLin (traj.x_p s)‖ ≤
          u₀ + c_x * ‖traj.x_p s‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_vecSat_le traj.hu₀ (traj.controlInput s))
        (hpl.hcx_op (traj.x_p s)))
    have hcross_le : P_B * ‖traj.x_p s‖ *
        ‖vecSat u₀ (traj.controlInput s) - params.θ_x_star.toEuclideanLin (traj.x_p s)‖ ≤
        P_B * ‖traj.x_p s‖ * (u₀ + c_x * ‖traj.x_p s‖) :=
      mul_le_mul_of_nonneg_left hdiff_norm (mul_nonneg hPB_nn (norm_nonneg _))
    have h1 : hpl.W' s ≤ -(1 / 2 : ℝ) * q_min * ‖traj.x_p s‖ ^ 2 +
        P_B * ‖traj.x_p s‖ * (u₀ + c_x * ‖traj.x_p s‖) := by linarith [hpl.hW_bound s hs, hcross_le]
    rw [show -(1 / 2 : ℝ) * q_min * ‖traj.x_p s‖ ^ 2 +
        P_B * ‖traj.x_p s‖ * (u₀ + c_x * ‖traj.x_p s‖) =
        -(μ / 2) * ‖traj.x_p s‖ ^ 2 + (P_B * u₀) * ‖traj.x_p s‖ by dsimp only [μ]; ring] at h1
    have hamgm : (P_B * u₀) * ‖traj.x_p s‖ ≤ (μ / 4) * ‖traj.x_p s‖ ^ 2 + c_aff := by
      have hsq : 0 ≤ ((μ / 2) * ‖traj.x_p s‖ - P_B * u₀) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ ((μ / 4) * ‖traj.x_p s‖ ^ 2 - (P_B * u₀) * ‖traj.x_p s‖ + c_aff) * μ := by
        rw [show ((μ / 4) * ‖traj.x_p s‖ ^ 2 - (P_B * u₀) * ‖traj.x_p s‖ + c_aff) * μ =
            (μ ^ 2 / 4) * ‖traj.x_p s‖ ^ 2 - μ * (P_B * u₀) * ‖traj.x_p s‖ + (P_B * u₀) ^ 2 by
          dsimp only [c_aff]; field_simp [hμ_pos.ne']]; linarith
      linarith [nonneg_of_mul_nonneg_left hdiv hμ_pos]
    have hrate_le : rate * hpl.W s ≤ (μ / 4) * ‖traj.x_p s‖ ^ 2 := by
      calc rate * hpl.W s ≤ rate * ((1 / 2 : ℝ) * p_max * ‖traj.x_p s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hpl.hW_sand s).2 hrate_pos.le
        _ = (μ / 4) * ‖traj.x_p s‖ ^ 2 := by dsimp only [rate]; field_simp [hp_max.ne']; ring
    linarith
  set W_max := max (hpl.W t₀) (c_aff / rate)
  have hW_max_nn : 0 ≤ W_max :=
    ((mul_nonneg (by positivity) (sq_nonneg ‖traj.x_p t₀‖)).trans
      (hpl.hW_sand t₀).1).trans (le_max_left _ _)
  have hW_bdd : ∀ t ≥ t₀, hpl.W t ≤ W_max := fun t ht ↦ by
    have hcmp := ODE.le_affine_exp_of_hasDerivWithinAt_le hrate_pos
      (fun s hs ↦ (hpl.hW_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hpl.hW_deriv s hs).hasDerivWithinAt) hW'_le ht
    have hexp_nn : 0 ≤ Real.exp (-rate * (t - t₀)) := (Real.exp_pos _).le
    have hexp_le1 : Real.exp (-rate * (t - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht])
    calc hpl.W t ≤ hpl.W t₀ * Real.exp (-rate * (t - t₀)) +
          (c_aff / rate) * (1 - Real.exp (-rate * (t - t₀))) := hcmp
      _ ≤ W_max * Real.exp (-rate * (t - t₀)) + W_max * (1 - Real.exp (-rate * (t - t₀))) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hexp_le1))
      _ = W_max := by ring
  set M_xp := Real.sqrt (2 * W_max / p_min)
  have hxp_bdd : ∀ t ≥ t₀, ‖traj.x_p t‖ ≤ M_xp := fun t ht ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ((le_div_iff₀ hp_min).mpr ?_)
    have := (hpl.hW_sand t).1; have := hW_bdd t ht; nlinarith [hp_min]
  obtain ⟨c_V, hc_V, hc_V_le⟩ := exists_pos_quadratic_le_ccrmLyapunov params
  obtain ⟨hB_err_nn, herr_all⟩ := ccrm_lyapunov_error_bound traj hc_V hc_V_le
  set B_err := Real.sqrt (ccrmLyapunov params (traj.stateError t₀) (traj.paramErrorX t₀)
    (traj.paramErrorR t₀) (traj.paramErrorΛ t₀) / c_V)
  obtain ⟨M_r_raw, hMr_raw⟩ := traj.hr_s_bdd
  set M_r := max M_r_raw 0
  have hMr : ∀ t ≥ t₀, ‖traj.r_s t‖ ≤ M_r := fun t ht ↦ (hMr_raw t ht).trans (le_max_left _ _)
  set M_u := (m * n : ℝ) * (B_err + ‖params.θ_x_star‖) * M_xp +
    (m * m : ℝ) * (B_err + ‖params.θ_r_star‖) * M_r
  have hu_bdd : ∀ t ≥ t₀, ‖traj.controlInput t‖ ≤ M_u := fun t ht ↦ by
    have hθx : ‖traj.θ_hat_x t‖ ≤ B_err + ‖params.θ_x_star‖ := by
      rw [show traj.θ_hat_x t = traj.paramErrorX t + params.θ_x_star by
        simp [CCRMTrajectory.paramErrorX_def]]
      exact (norm_add_le _ _).trans (add_le_add_left (herr_all t ht).2.1 _)
    have hθr : ‖traj.θ_hat_r t‖ ≤ B_err + ‖params.θ_r_star‖ := by
      rw [show traj.θ_hat_r t = traj.paramErrorR t + params.θ_r_star by
        simp [CCRMTrajectory.paramErrorR_def]]
      exact (norm_add_le _ _).trans (add_le_add_left (herr_all t ht).2.2.1 _)
    exact (norm_add_le _ _).trans (add_le_add
      (norm_toEuclideanLin_mul_le (by positivity) hθx (hxp_bdd t ht))
      (norm_toEuclideanLin_mul_le (by positivity) hθr (hMr t ht)))
  obtain ⟨hxm, _, _, _⟩ := ccrm_signal_bounds_of_xp_bdd traj hxp_bdd herr_all
  refine ⟨⟨M_xp, hxp_bdd⟩, hxm, ⟨M_u, hu_bdd⟩, ⟨M_u, fun t ht ↦ ?_⟩⟩
  rw [traj.satDisturbance_def, norm_satResidual_eq traj.hu₀]
  exact max_le (by positivity) (by linarith [hu_bdd t ht, traj.hu₀])

/-- **Global boundedness under plant damping**: whenever `2 * P_B * c_x < q_min`
(with `[NeZero n]`), the plant state `traj.x_p` and all CCRM closed-loop signals remain globally
bounded on `[t₀, ∞)` even when control input saturation is active. -/
theorem ccrm_bounded_of_plant_damping {n m : ℕ} [NeZero n]
    {params : CCRMParams n m} {t₀ u₀ : ℝ} (traj : CCRMTrajectory params t₀ u₀)
    (Q_m : Matrix (Fin n) (Fin n) ℝ) (hQm_posDef : Q_m.PosDef) :
    let P_m := solveLyapunov params.A_m Q_m
    let q_min := hQm_posDef.isHermitian.eigenvalues₀
      ⟨n - 1, by simp [Nat.sub_lt (NeZero.pos n) Nat.one_pos]⟩
    let P_B := ‖(P_m * params.B_p * params.Λ).toEuclideanLin.toContinuousLinearMap‖
    let c_x := ‖params.θ_x_star.toEuclideanLin.toContinuousLinearMap‖
    2 * P_B * c_x < q_min →
    (∃ M_xp : ℝ, ∀ t ≥ t₀, ‖traj.x_p t‖ ≤ M_xp) ∧ (∃ M_xm : ℝ, ∀ t ≥ t₀, ‖traj.x_m t‖ ≤ M_xm) ∧
    (∃ M_u : ℝ, ∀ t ≥ t₀, ‖traj.controlInput t‖ ≤ M_u) ∧
    (∃ M_Δu : ℝ, ∀ t ≥ t₀, ‖traj.satDisturbance t‖ ≤ M_Δu) := by
  dsimp only; intro hdamp
  exact ccrm_bounded_of_plant_damping_aux traj (plantLyapHyp_of_posDef traj Q_m hQm_posDef) hdamp

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Unconditional ISS bound for CCRM state error**:
there exist `K_iss > 0`, `α_iss > 0`, and `M_Λ ≥ 0` such that on every interval `[t₀, t]`,
`‖e_x(t)‖ ≤ K_iss * exp(-α_iss * (t - t₀)) * ‖e_x(t₀)‖ +
(K_iss / α_iss) * (M_eu_term + M_Λ * sup_Δu)`. -/
theorem ccrm_stateError_iss_bound {n m : ℕ} {params : CCRMParams n m} {t₀ u₀ : ℝ}
    (traj : CCRMTrajectory params t₀ u₀) : ∃ K_iss α_iss M_Λ : ℝ, 0 < K_iss ∧ 0 < α_iss ∧ 0 ≤ M_Λ ∧
      ∀ (t M_eu_term sup_Δu : ℝ), t₀ ≤ t → 0 ≤ M_eu_term → 0 ≤ sup_Δu → (∀ s ∈ Set.Icc t₀ t,
          ‖(params.B_p * params.Λ).toEuclideanLin (traj.controlError s)‖ ≤ M_eu_term) →
        (∀ s ∈ Set.Icc t₀ t, ‖traj.satDisturbance s‖ ≤ sup_Δu) → ‖traj.stateError t‖ ≤
          K_iss * Real.exp (-α_iss * (t - t₀)) * ‖traj.stateError t₀‖ +
            (K_iss / α_iss) * (M_eu_term + M_Λ * sup_Δu) := by
  let AmL_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) (params.A_m - params.L)
  obtain ⟨K_iss, α_iss, hK_iss, hα_iss, hiss⟩ := ODE.exists_iss_bound_of_isHurwitzStable
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff (params.A_m - params.L)).mpr params.hAmL_hurwitz)
  obtain ⟨c_V, hc_V, hc_V_le⟩ := exists_pos_quadratic_le_ccrmLyapunov params
  obtain ⟨hB_err_nn, herr_all⟩ := ccrm_lyapunov_error_bound traj hc_V hc_V_le
  set B_err := Real.sqrt (ccrmLyapunov params (traj.stateError t₀) (traj.paramErrorX t₀)
    (traj.paramErrorR t₀) (traj.paramErrorΛ t₀) / c_V)
  let Bp_clm := params.B_p.toEuclideanLin.toContinuousLinearMap
  set M_Λ := ‖Bp_clm‖ * ((m * m : ℝ) * B_err)
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    (params.B_p * params.Λ).toEuclideanLin (traj.controlError s) +
      (params.B_p * traj.paramErrorΛ s).toEuclideanLin (traj.satDisturbance s)
  have hu_cont : ContinuousOn traj.controlInput (Set.Ici t₀) := fun s hs ↦
    ((hasDerivAt_toEuclideanLin_apply (traj.hθ_x_deriv s hs) (traj.hx_p_deriv s hs)).add
      (hasDerivAt_toEuclideanLin_apply (traj.hθ_r_deriv s hs)
        (traj.hr_s_deriv s hs))).continuousAt.continuousWithinAt
  have heu_cont : ContinuousOn traj.controlError (Set.Ici t₀) := by
    rw [show traj.controlError = fun s ↦ (traj.paramErrorX s).toEuclideanLin (traj.x_p s) +
      (traj.paramErrorR s).toEuclideanLin (traj.r_s s) from funext traj.controlError_eq]
    exact fun s hs ↦
      ((hasDerivAt_toEuclideanLin_apply ((traj.hθ_x_deriv s hs).sub_const params.θ_x_star)
        (traj.hx_p_deriv s hs)).add
        (hasDerivAt_toEuclideanLin_apply ((traj.hθ_r_deriv s hs).sub_const params.θ_r_star)
          (traj.hr_s_deriv s hs))).continuousAt.continuousWithinAt
  have hΛt_cont : ContinuousOn traj.paramErrorΛ (Set.Ici t₀) := fun s hs ↦
    ((traj.hΛ_hat_deriv s hs).const_sub params.Λ).continuousAt.continuousWithinAt
  have hterm2_eq :
      (fun s ↦ (params.B_p * traj.paramErrorΛ s).toEuclideanLin (traj.satDisturbance s)) =
      fun s ↦ Bp_clm ((traj.paramErrorΛ s).toEuclideanLin (traj.satDisturbance s)) :=
    funext fun s ↦ by
      ext i; simp [Bp_clm, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hg_cont : ContinuousOn g (Set.Ici t₀) := by
    have hg_eq : g = fun s ↦ (params.B_p * params.Λ).toEuclideanLin (traj.controlError s) +
        Bp_clm ((traj.paramErrorΛ s).toEuclideanLin (traj.satDisturbance s)) :=
      funext fun s ↦ by dsimp only [g]; rw [congr_fun hterm2_eq s]
    rw [hg_eq]
    have hlin : ContinuousOn (fun s ↦ (traj.paramErrorΛ s).toEuclideanLin (traj.satDisturbance s))
        (Set.Ici t₀) := by
      let e_m : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm
      let eq_m : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
      have hΔu_cont := (continuous_satResidual traj.hu₀).comp_continuousOn hu_cont
      exact e_m.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦
        continuousOn_sum_finset Finset.univ fun j _ ↦
          ((matEntryCLM i j).continuous.comp_continuousOn hΛt_cont).mul
            (((continuous_apply j).comp eq_m.continuous).comp_continuousOn hΔu_cont))
    exact ((params.B_p * params.Λ).toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn
      heu_cont).add (Bp_clm.continuous.comp_continuousOn hlin)
  have hsol : ODE.IsLinearCaratheodorySolFrom AmL_clm g t₀ traj.stateError :=
    ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt
      (fun t ht ↦ (traj.stateError_hasDerivAt ht).congr_deriv (add_assoc _ _ _))
      fun T hT ↦ (hg_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
  refine ⟨K_iss, α_iss, M_Λ, hK_iss, hα_iss, by positivity,
    fun t M_eu_term sup_Δu ht hMeu hsup heu_int hΔu_int ↦ ?_⟩
  refine hiss traj.stateError g t₀ t (M_eu_term + M_Λ * sup_Δu) hsol ht (by positivity) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h1 := heu_int s hs
  have h2 : ‖(params.B_p * traj.paramErrorΛ s).toEuclideanLin (traj.satDisturbance s)‖ ≤
      M_Λ * sup_Δu := by
    rw [congr_fun hterm2_eq s]
    calc ‖Bp_clm ((traj.paramErrorΛ s).toEuclideanLin (traj.satDisturbance s))‖
        ≤ ‖Bp_clm‖ * ‖(traj.paramErrorΛ s).toEuclideanLin (traj.satDisturbance s)‖ :=
          ContinuousLinearMap.le_opNorm Bp_clm _
      _ ≤ ‖Bp_clm‖ * ((m * m : ℝ) * B_err * sup_Δu) :=
          mul_le_mul_of_nonneg_left
            (norm_toEuclideanLin_mul_le hB_err_nn (herr_all s hs.1).2.2.2 (hΔu_int s hs))
            (norm_nonneg _)
      _ = M_Λ * sup_Δu := by dsimp only [M_Λ]; ring
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end CCRMBoundednessAndISS

end Papers.arxiv_2309_05533
