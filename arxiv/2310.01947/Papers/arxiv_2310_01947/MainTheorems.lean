module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henna Koivusalo, Jason Levesley, Benjamin Ward, Xintian Zhang, "The dimension of the set of
$\psi$-badly approximable points in all ambient dimensions; on a question of Beresnevich and
Velani", arXiv:2310.01947 (v1), https://arxiv.org/abs/2310.01947. Original paper copyright (c)
2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2310_01947.CantorConstruction

/-!
# Lemma 8 (Ball Measure Bounds) and Main Hausdorff Dimension Theorems

Formalization of the remaining results of `arXiv:2310.01947v1`
(`compiler.tex`):

1. **Lemma 8 (`\label{lem:msrballs}`, Cases 1 and 2)**: Frostman measure bounds
   $\mu(B_i(\tau)) \le C_{\mathrm{ball}} r(B_i(\tau))^{s - \varepsilon}$ on tree balls
   $B_i(\tau) \in E_n$ ($n \ge 1$) and $\mu(F) \le C_{\mathrm{gen}} r_F^{s - \varepsilon}$ on
   arbitrary open balls $F = B(y, r_F)$ with $0 < r_F$, where $s = (d + 1) / (1 + \tau)$,
   together with a counterexample showing that the unscaled inequality
   $\mu(F) \le r(F)^{s - \varepsilon}$ in line 1055 fails for $F = B(x_0, r_0)$ when $r_0 < 1$.
2. **Theorem 2 (`\label{D-set}`)**: for $d \ge 1$, $\tau > 1/d$, and any nonempty open ball
   $B(x_0, r_0) \subseteq [0, 1]^d$, there exists $0 < C < 1$ such that
   $\dim_{\mathrm{H}}(D_d(\psi_\tau, C \psi_\tau) \cap B(x_0, r_0)) = \frac{d + 1}{1 + \tau}$.
3. **Theorem 1 (`\label{main}`)**: for $d \ge 1$, $\tau > 1/d$, and any nonempty open ball
   $B(x_0, r_0) \subseteq [0, 1]^d$,
   $\dim_{\mathrm{H}}(\mathrm{Bad}_d(\psi_\tau) \cap B(x_0, r_0)) = \frac{d + 1}{1 + \tau}$.
4. **Concrete non-vacuity witness**: explicit instantiation on $d = 2$, $\tau = 2$, and
   $B((1/2, 1/2), 1/4) \subseteq [0, 1]^2$ yielding
   $\dim_{\mathrm{H}}(\mathrm{Bad}_2(\psi_2) \cap B((1/2, 1/2), 1/4)) = 1$.

## Main declarations

- `cantorBallConst`, `cantorGeneralBallConst`: explicit Frostman constants for Lemma 8 (Case 1 and
  Case 2).
- `cantorMeasureD_treeBall_le`, `cantorMeasureD_ball_le`: Lemma 8 (Case 1 on $B_i(\tau) \in E_n$
  and Case 2 on arbitrary open balls $F = B(y, r_F)$).
- `cantorMeasureD_ball_unitConst_counterexample`: counterexample refuting the unscaled inequality
  $\mu(F) \le r(F)^{s - \varepsilon}$ at $F = B(x_0, r_0)$ when $r_0 < 1$.
- `dimH_cantorSetD_sub_le`: lower bound $\dim_{\mathrm{H}}(\mathcal{D}(B)) \ge s - \varepsilon$.
- `dimH_diffApproxCube_inter_ball_eq`: Theorem 2 (`\label{D-set}`).
- `dimH_psiBadlyApproxCube_inter_ball_eq`: Theorem 1 (`\label{main}`).
- `dimH_psiBadlyApproxCube_inter_ball_fin_two_witness`,
  `dimH_diffApproxCube_inter_ball_fin_two_witness`: joint non-vacuity witnesses for $d = 2$,
  $\tau = 2$, and $B((1/2, 1/2), 1/4) \subseteq [0, 1]^2$.

## Source correspondence

`compiler.tex` (`arXiv:2310.01947v1`):
- Lemma 8 (`\label{lem:msrballs}`, lines 1052–1147): `cantorBallConst`, `cantorGeneralBallConst`,
  `cantorMeasureD_treeBall_le`, `cantorMeasureD_ball_le`,
  `cantorMeasureD_ball_unitConst_counterexample`.
- Mass distribution conclusion (`\dim_H \mathcal{D}(B) \ge s - \varepsilon`, lines 1152–1156):
  `dimH_cantorSetD_sub_le`.
- Theorem 2 (`\label{D-set}`, lines 415–420): `dimH_diffApproxCube_inter_ball_eq`.
- Remark 1 & Theorem 1 (`\label{main}`, lines 395–401, 422–424):
  `dimH_psiBadlyApproxCube_inter_ball_eq`.

## Formalization notes

In `compiler.tex` (`arXiv:2310.01947v1`), Lemma 8
(`\label{lem:msrballs}`, line 1055) omits the implicit constant in its displayed inequality
$\mu(F) \le r(F)^{s - \varepsilon}$, whereas the proof establishes
$\mu(F) \le C'(N, d, u, \tau) r(F)^{s - \varepsilon}$ (lines 1083, 1091, and 1140). Choosing
$F = B$ when $r(B) < 1$ yields $\mu(B) = 1 > r(B)^{s - \varepsilon}$ for $0 < \varepsilon < s$,
recorded in `cantorMeasureD_ball_unitConst_counterexample`. In the proof, lines 1075 and 1134
place Lemma 6's constant $C(N, d, u, \tau)$ in the denominator rather than the numerator, lines
1133–1135 replace the parent mass $\mu(B_k(\tau))$ by the child mass $\mu(B_i(\tau))$ and pull it
outside the sum over $i$, and line 1144 misapplies `\eqref{assumption1}` to the parent radius
$r(B_k(\tau))^{-\varepsilon}$; `cantorMeasureD_ball_le` proves the sharp bound with explicit
constant `cantorGeneralBallConst`.
-/

public section

namespace Papers.arxiv_2310_01947

open Filter Finset MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Constants and Case 1 of Lemma 8 (Tree Balls $B_i(\tau) \in E_n$) -/

section Lemma8

private lemma gridCube_vol_toReal_eq_pow (d t M n : ℕ)
    (idx : Fin d → Fin (gridCount d t M n)) :
    (volume (gridCube t M n idx)).toReal = (gridSide d t M n) ^ d := by
  rw [volume_gridCube_eq_pow, ENNReal.toReal_ofReal (pow_nonneg (gridSide_nonneg d t M n) d)]

/-- Tree-ball Frostman constant
$C_{\mathrm{ball}} = \max\bigl(\frac{2^{2d}}{\kappa_1 \, \mathrm{gridSide}^d},\,
\frac{2^{2d} \, C_{\mathrm{nest}}}{\kappa_1}\bigr)$ governing measures of Cantor tree balls. -/
noncomputable def cantorBallConst (d t M u : ℕ) (τ C_dens : ℝ) : ℝ :=
  max ((2 : ℝ) ^ (2 * d) / (tgiConst d C_dens * (gridSide d t M (pruningLayer d u τ 1)) ^ d))
    ((2 : ℝ) ^ (2 * d) * nestingConst d t M u τ / tgiConst d C_dens)

/-- General-ball Frostman constant
$C_{\mathrm{gen}} = \max\bigl(C_{\mathrm{ball}},\,
\max\bigl(\frac{10^d}{\kappa_1 \, \mathrm{gridSide}^d},\,
\frac{5^d \, C_{\mathrm{nest}} \, C_{\mathrm{ball}}}{\kappa_1}\bigr)\bigr)$ governing measures of
arbitrary open balls under the Cantor mass distribution. -/
noncomputable def cantorGeneralBallConst (d t M u : ℕ) (τ C_dens : ℝ) : ℝ :=
  max (cantorBallConst d t M u τ C_dens)
    (max ((10 : ℝ) ^ d / (tgiConst d C_dens * (gridSide d t M (pruningLayer d u τ 1)) ^ d))
      ((5 : ℝ) ^ d * nestingConst d t M u τ * cantorBallConst d t M u τ C_dens /
        tgiConst d C_dens))

/-- Positivity of `cantorBallConst` under standard construction parameters. -/
theorem cantorBallConst_pos {d t M u : ℕ} {τ C_dens : ℝ} (ht : 0 < t) (hM : 0 < M)
    (hC_dens : 0 < C_dens) :
    0 < cantorBallConst d t M u τ C_dens := by
  have htgi : 0 < tgiConst d C_dens := tgiConst_pos d hC_dens
  have hnest : 0 < nestingConst d t M u τ := nestingConst_pos ht hM u τ
  dsimp only [cantorBallConst]
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-- Positivity of `cantorGeneralBallConst` under standard construction parameters. -/
theorem cantorGeneralBallConst_pos {d t M u : ℕ} {τ C_dens : ℝ} (ht : 0 < t) (hM : 0 < M)
    (hC_dens : 0 < C_dens) :
    0 < cantorGeneralBallConst d t M u τ C_dens := by
  dsimp only [cantorGeneralBallConst]
  exact lt_of_lt_of_le (cantorBallConst_pos ht hM hC_dens) (le_max_left _ _)

private lemma cantorBallConst_layer1_ge {d t M u : ℕ} {τ C_dens : ℝ}
    (idx₀ : Fin d → Fin (gridCount d t M (pruningLayer d u τ 1))) :
    (2 : ℝ) ^ (2 * d) /
        (tgiConst d C_dens * (volume (gridCube t M (pruningLayer d u τ 1) idx₀)).toReal) ≤
      cantorBallConst d t M u τ C_dens := by
  rw [gridCube_vol_toReal_eq_pow]
  dsimp only [cantorBallConst]
  exact le_max_left _ _

private lemma cantorBallConst_succ_ge (d t M u : ℕ) (τ C_dens : ℝ) :
    (2 : ℝ) ^ (2 * d) * nestingConst d t M u τ / tgiConst d C_dens ≤
      cantorBallConst d t M u τ C_dens := by
  dsimp only [cantorBallConst]
  exact le_max_right _ _

private lemma cantorGeneralBallConst_layer1_ge {d t M u : ℕ} {τ C_dens : ℝ}
    (idx₀ : Fin d → Fin (gridCount d t M (pruningLayer d u τ 1))) :
    (10 : ℝ) ^ d /
        (tgiConst d C_dens * (volume (gridCube t M (pruningLayer d u τ 1) idx₀)).toReal) ≤
      cantorGeneralBallConst d t M u τ C_dens := by
  rw [gridCube_vol_toReal_eq_pow]
  dsimp only [cantorGeneralBallConst]
  exact (le_max_left _ _).trans (le_max_right _ _)

private lemma cantorGeneralBallConst_succ_ge (d t M u : ℕ) (τ C_dens : ℝ) :
    (5 : ℝ) ^ d * nestingConst d t M u τ * cantorBallConst d t M u τ C_dens /
        tgiConst d C_dens ≤
      cantorGeneralBallConst d t M u τ C_dens := by
  dsimp only [cantorGeneralBallConst]
  exact (le_max_right _ _).trans (le_max_right _ _)

variable {d t M u : ℕ} {τ : ℝ} {x₀ : Fin d → ℝ} {r₀ C_dens ε : ℝ}
  {idx₀ : Fin d → Fin (gridCount d t M (pruningLayer d u τ 1))}
  (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
  (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) (hC_dens : 0 < C_dens) (hε : 0 < ε)
  (hidx₀_surv : idx₀ ∈ survivingCubes d t M u τ 1)
  (hidx₀_sub : gridCube t M (pruningLayer d u τ 1) idx₀ ⊆ Metric.ball x₀ r₀)
  (hdens : ∀ n : ℕ, 1 ≤ n → ∀ idx ∈ survivingCubes d t M u τ n,
    ENNReal.ofReal C_dens * volume (gridCube t M (pruningLayer d u τ n) idx) ≤
      volume (gridCube t M (pruningLayer d u τ n) idx ∩ prunedCantorSet d t M u τ))

include hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens

private lemma leadTauRadius_pos_of_mem {n i : ℕ} (hn : 1 ≤ n)
    (hi : i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n) :
    0 < leadTauRadius τ (leadEnum d t M u τ) i := by
  have hM1 : 1 ≤ M := by omega
  have hq_ge : (M ^ d) ^ (n + 1) ≤ (leadEnum d t M u τ i).2 :=
    cantorLayerIds_den_ge hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens hn hi
  have hq_pos : 0 < (leadEnum d t M u τ i).2 :=
    lt_of_lt_of_le (pow_pos (pow_pos hM1 d) (n + 1)) hq_ge
  exact leadTauRadius_pos τ hq_pos

private lemma leadTauRadius_le_one_of_mem {n i : ℕ} (hn : 1 ≤ n)
    (hi : i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n) :
    leadTauRadius τ (leadEnum d t M u τ) i ≤ 1 :=
  (cantorLayerIds_leadTauRadius_le hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
    hn hi).trans (pow_le_one₀ (by norm_num) (by norm_num))

private lemma cantorLayerWt_le_of_mem {n i : ℕ} (hn : 1 ≤ n)
    (hi : i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n) :
    cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n i ≤
      cantorBallConst d t M u τ C_dens *
        (leadTauRadius τ (leadEnum d t M u τ) i) ^ (((d : ℝ) + 1) / (1 + τ) - ε) := by
  set e := leadEnum d t M u τ
  set s : ℝ := ((d : ℝ) + 1) / (1 + τ)
  set C₀ : ℝ := cantorBallConst d t M u τ C_dens
  have hM1 : 1 ≤ M := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h1τ : 0 < 1 + τ := by linarith [lt_trans (inv_pos.2 hdR) hτ]
  have htgi_pos : 0 < tgiConst d C_dens := tgiConst_pos d hC_dens
  have hr_pos : 0 < leadTauRadius τ e i :=
    leadTauRadius_pos_of_mem hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens hn hi
  have hr_le1 : leadTauRadius τ e i ≤ 1 :=
    leadTauRadius_le_one_of_mem hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens hn hi
  have hq_ge : (M ^ d) ^ (n + 1) ≤ (e i).2 :=
    cantorLayerIds_den_ge hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens hn hi
  have hq_pos : 0 < (e i).2 := lt_of_lt_of_le (pow_pos (pow_pos hM1 d) (n + 1)) hq_ge
  have hvol_big : (volume (leadBigBall e i)).toReal =
      (2 : ℝ) ^ (2 * d) * (leadTauRadius τ e i) ^ s :=
    volume_leadBigBall_toReal_eq hd h1τ hq_pos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  cases m with
  | zero =>
    have hi_ch : i ∈ cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ 0 0 := by
      rwa [← cantorLayerIds_one hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens]
    have h0_mem : 0 ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ 0 := by
      rw [cantorLayerIds_zero hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens]
      exact Finset.mem_singleton_self 0
    have hwt_eq := cantorLayerWt_succ_eq hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
      hdens h0_mem hi_ch
    rw [cantorLayerWt_zero hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens,
      mul_one] at hwt_eq
    have hsum_ge := cantorLayer_sum_vol_zero_ge hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
      hidx₀_sub hdens
    have hvol0_pos : 0 < (volume (gridCube t M (pruningLayer d u τ 1) idx₀)).toReal :=
      ENNReal.toReal_pos (volume_gridCube_pos ht hM1 _ idx₀).ne'
        (volume_gridCube_ne_top _ _ _ idx₀)
    have hden_pos : 0 < tgiConst d C_dens *
        (volume (gridCube t M (pruningLayer d u τ 1) idx₀)).toReal :=
      mul_pos htgi_pos hvol0_pos
    have hr_s_le : (leadTauRadius τ e i) ^ s ≤ (leadTauRadius τ e i) ^ (s - ε) :=
      Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)
    calc cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ (0 + 1) i
        = (volume (leadBigBall e i)).toReal /
            (∑ m ∈ cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ 0 0,
              (volume (leadBigBall e m)).toReal) := hwt_eq
      _ ≤ (volume (leadBigBall e i)).toReal /
            (tgiConst d C_dens * (volume (gridCube t M (pruningLayer d u τ 1) idx₀)).toReal) := by
            gcongr
      _ = ((2 : ℝ) ^ (2 * d) /
            (tgiConst d C_dens * (volume (gridCube t M (pruningLayer d u τ 1) idx₀)).toReal)) *
            (leadTauRadius τ e i) ^ s := by
            rw [hvol_big]; ring
      _ ≤ C₀ * (leadTauRadius τ e i) ^ (s - ε) :=
            mul_le_mul (cantorBallConst_layer1_ge idx₀) hr_s_le
              (Real.rpow_nonneg hr_pos.le _) (cantorBallConst_pos ht hM1 hC_dens).le
  | succ k_idx =>
    obtain ⟨k, ⟨hk_mem, hi_ch⟩, -⟩ :=
      cantorLayerIds_succ_exists_unique_parent hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
        hidx₀_sub hdens hi
    have hk1 : 1 ≤ k_idx + 1 := Nat.succ_pos k_idx
    have hwt_eq := cantorLayerWt_succ_eq hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
      hdens hk_mem hi_ch
    have hsum_ge := cantorLayer_sum_vol_succ_ge hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
      hidx₀_sub hdens hk1 hk_mem
    have hnest_pos := cantorLayer_nestedCube_vol_pos hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
      hidx₀_sub hdens hk1 hk_mem
    have hden_pos : 0 < tgiConst d C_dens * (volume (leadNestedCube d t M u τ e k)).toReal :=
      mul_pos htgi_pos hnest_pos
    have hqk_ge : (M ^ d) ^ (k_idx + 1 + 1) ≤ (e k).2 :=
      cantorLayerIds_den_ge hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens hk1 hk_mem
    have hqk_pos : 0 < (e k).2 :=
      lt_of_lt_of_le (pow_pos (pow_pos hM1 d) _) hqk_ge
    have hvol_tau_k : (volume (leadTauBall τ e k)).toReal = (2 * leadTauRadius τ e k) ^ d :=
      volume_leadTauBall_toReal_eq τ hqk_pos
    have hnest_le := cantorLayer_nesting_vol_le hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
      hidx₀_sub hdens hk1 hk_mem
    have heps := cantorLayer_eps_bound hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
      hdens hk1 hk_mem hi_ch
    have hwtk_pos := cantorLayerWt_pos hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
      hdens hk_mem
    have hvol_k_inv :
        (volume (leadNestedCube d t M u τ e k)).toReal⁻¹ ≤
          nestingConst d t M u τ * ((2 * leadTauRadius τ e k) ^ d)⁻¹ := by
      have h1 : (volume (leadTauBall τ e k)).toReal⁻¹ * (volume (leadTauBall τ e k)).toReal ≤
          (nestingConst d t M u τ * (volume (leadNestedCube d t M u τ e k)).toReal) *
            (volume (leadTauBall τ e k)).toReal⁻¹ := by
        rw [mul_comm (nestingConst d t M u τ * _)]
        exact mul_le_mul_of_nonneg_left hnest_le (inv_nonneg.2 ENNReal.toReal_nonneg)
      have htau_pos : 0 < (volume (leadTauBall τ e k)).toReal := by
        rw [hvol_tau_k]; exact pow_pos (mul_pos zero_lt_two (leadTauRadius_pos τ hqk_pos)) d
      rw [inv_mul_cancel₀ htau_pos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hnest_pos.le)
      rw [mul_one, ← mul_assoc, ← mul_assoc,
        mul_comm ((volume (leadNestedCube d t M u τ e k)).toReal)⁻¹ _,
        mul_assoc (nestingConst d t M u τ), inv_mul_cancel₀ hnest_pos.ne', mul_one,
        hvol_tau_k] at h2
      exact h2
    have hsplit_rpow : (leadTauRadius τ e i) ^ (s - ε) =
        (leadTauRadius τ e i) ^ s * (leadTauRadius τ e i) ^ (-ε) := by
      rw [sub_eq_add_neg, Real.rpow_add hr_pos]
    calc cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ (k_idx + 1 + 1) i
        = (volume (leadBigBall e i)).toReal /
            (∑ m ∈ cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ (k_idx + 1) k,
              (volume (leadBigBall e m)).toReal) *
            cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ (k_idx + 1) k := hwt_eq
      _ ≤ (volume (leadBigBall e i)).toReal /
            (tgiConst d C_dens * (volume (leadNestedCube d t M u τ e k)).toReal) *
            cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ (k_idx + 1) k := by
            gcongr
      _ = ((volume (leadBigBall e i)).toReal / tgiConst d C_dens) *
            ((volume (leadNestedCube d t M u τ e k)).toReal⁻¹ *
              cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ (k_idx + 1) k) := by
            ring
      _ ≤ ((volume (leadBigBall e i)).toReal / tgiConst d C_dens) *
            ((nestingConst d t M u τ * ((2 * leadTauRadius τ e k) ^ d)⁻¹) *
              cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ (k_idx + 1) k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvol_k_inv hwtk_pos.le)
              (div_nonneg ENNReal.toReal_nonneg htgi_pos.le)
      _ = ((2 : ℝ) ^ (2 * d) * nestingConst d t M u τ / tgiConst d C_dens) *
            (leadTauRadius τ e i) ^ s *
            (cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ (k_idx + 1) k /
              (2 * leadTauRadius τ e k) ^ d) := by
            rw [hvol_big]; ring
      _ ≤ ((2 : ℝ) ^ (2 * d) * nestingConst d t M u τ / tgiConst d C_dens) *
            (leadTauRadius τ e i) ^ s * (leadTauRadius τ e i) ^ (-ε) :=
            mul_le_mul_of_nonneg_left heps (mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg
              zero_le_two _) (nestingConst_pos ht hM1 u τ).le) htgi_pos.le)
              (Real.rpow_nonneg hr_pos.le _))
      _ = ((2 : ℝ) ^ (2 * d) * nestingConst d t M u τ / tgiConst d C_dens) *
            (leadTauRadius τ e i) ^ (s - ε) := by
            rw [mul_assoc, ← hsplit_rpow]
      _ ≤ C₀ * (leadTauRadius τ e i) ^ (s - ε) :=
            mul_le_mul_of_nonneg_right (cantorBallConst_succ_ge d t M u τ C_dens)
              (Real.rpow_nonneg hr_pos.le _)

/-- Frostman upper bound on Cantor tree balls: for every $n \ge 1$ and every tree ball
$B_i(\tau) \in E_n$,
$\mu(B_i(\tau)) \le C_{\mathrm{ball}}\, r(B_i(\tau))^{s - \varepsilon}$, where
$s = (d + 1) / (1 + \tau)$. -/
theorem cantorMeasureD_treeBall_le {n i : ℕ} (hn : 1 ≤ n)
    (hi : i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n) :
    cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀ (leadTauBall τ (leadEnum d t M u τ) i) ≤
      ENNReal.ofReal (cantorBallConst d t M u τ C_dens *
        (leadTauRadius τ (leadEnum d t M u τ) i) ^ (((d : ℝ) + 1) / (1 + τ) - ε)) := by
  rw [cantorMeasureD_ball_eq hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens hn hi]
  exact ENNReal.ofReal_le_ofReal
    (cantorLayerWt_le_of_mem hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens hn hi)

/-! ### 2. Case 2 of Lemma 8 (General Balls $F \subseteq B$) -/

private lemma layer_exists_hitting_of_inter_cantorSetD_nonempty
    {F : Set (Fin d → ℝ)}
    (hne : (F ∩ cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀).Nonempty) (n : ℕ) :
    ∃ i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1),
      (leadTauBall τ (leadEnum d t M u τ) i ∩ F).Nonempty := by
  obtain ⟨x, hxF, hxD⟩ := hne
  rw [cantorSetD_eq_iInter hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens] at hxD
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hxD n)
  exact ⟨i, hi, x, hxi, hxF⟩

private lemma exists_splitting_layer_or_unique_ball
    {F : Set (Fin d → ℝ)}
    (hne : (F ∩ cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀).Nonempty) :
    (∀ n : ℕ, ∃! i, i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1) ∧
        (leadTauBall τ (leadEnum d t M u τ) i ∩ F).Nonempty) ∨
      ∃ (n_F : ℕ) (i₁ i₂ : ℕ), 1 ≤ n_F ∧
        i₁ ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n_F ∧
        i₂ ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n_F ∧
        i₁ ≠ i₂ ∧
        (leadTauBall τ (leadEnum d t M u τ) i₁ ∩ F).Nonempty ∧
        (leadTauBall τ (leadEnum d t M u τ) i₂ ∩ F).Nonempty ∧
        (∀ m : ℕ, 1 ≤ m → m < n_F →
          ∃! k, k ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ m ∧
            (leadTauBall τ (leadEnum d t M u τ) k ∩ F).Nonempty) := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ i₁ ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ (m + 1),
    ∃ i₂ ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ (m + 1), i₁ ≠ i₂ ∧
      (leadTauBall τ (leadEnum d t M u τ) i₁ ∩ F).Nonempty ∧
      (leadTauBall τ (leadEnum d t M u τ) i₂ ∩ F).Nonempty
  by_cases hex : ∃ m : ℕ, P m
  · right
    let m₀ : ℕ := Nat.find hex
    obtain ⟨i₁, hi₁, i₂, hi₂, hne_i, hit₁, hit₂⟩ := Nat.find_spec hex
    refine ⟨m₀ + 1, i₁, i₂, Nat.succ_pos m₀, hi₁, hi₂, hne_i, hit₁, hit₂, fun m hm1 hmlt ↦ ?_⟩
    obtain ⟨k₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨k, hk, hhit⟩ := layer_exists_hitting_of_inter_cantorSetD_nonempty
      hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens hne k₀
    refine ⟨k, ⟨hk, hhit⟩, fun k' ⟨hk', hhit'⟩ ↦ ?_⟩
    by_contra hk_ne
    exact Nat.find_min hex (by omega : k₀ < m₀) ⟨k', hk', k, hk, hk_ne, hhit', hhit⟩
  · left
    intro n
    obtain ⟨i, hi, hhit⟩ := layer_exists_hitting_of_inter_cantorSetD_nonempty
      hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens hne n
    refine ⟨i, ⟨hi, hhit⟩, fun i' ⟨hi', hhit'⟩ ↦ ?_⟩
    by_contra hi_ne
    exact hex ⟨n, i', hi', i, hi, hi_ne, hhit', hhit⟩

private lemma measureD_eq_zero_of_unique_ball_per_layer
    {F : Set (Fin d → ℝ)}
    (hsε : 0 < ((d : ℝ) + 1) / (1 + τ) - ε)
    (huniq : ∀ n : ℕ, ∃! i, i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1) ∧
      (leadTauBall τ (leadEnum d t M u τ) i ∩ F).Nonempty) :
    cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀ F = 0 := by
  set C₀ : ℝ := cantorBallConst d t M u τ C_dens
  set α : ℝ := ((d : ℝ) + 1) / (1 + τ) - ε
  have hC₀_pos : 0 < C₀ := cantorBallConst_pos ht (by omega) hC_dens
  have hlim : Tendsto (fun n : ℕ ↦ C₀ * ((1 / 2 : ℝ) ^ (n + 1 + 1)) ^ α) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)
    have hcont : Tendsto (fun x : ℝ ↦ x ^ α) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h := (Real.continuous_rpow_const hsε.le).tendsto 0
      rwa [Real.zero_rpow hsε.ne'] at h
    have hrpow : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 2)) ^ α) atTop (𝓝 0) :=
      hcont.comp hpow
    simpa [mul_zero] using hrpow.const_mul C₀
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) bot_le
  rw [zero_add]
  have hδ_real : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.2 hδ
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hδ_real))
  have hnn_ge := hn n le_rfl
  obtain ⟨i, ⟨hi, _⟩, hi_uniq⟩ := huniq n
  have hcov : cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀ F ≤
      ENNReal.ofReal (cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1) i) := by
    have hle := cantorMeasureD_le_sum_of_subset hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
      hidx₀_sub hdens F (Nat.succ_pos n) {i} (Finset.singleton_subset_iff.2 hi)
      fun j hj hj_hit ↦ Finset.mem_singleton.2 (hi_uniq j ⟨hj, hj_hit⟩)
    simpa using hle
  have hwt_le := cantorLayerWt_le_of_mem hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
    hidx₀_sub hdens (Nat.succ_pos n) hi
  have hrad_le := cantorLayerIds_leadTauRadius_le hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
    hidx₀_sub hdens (Nat.succ_pos n) hi
  have hrad_pos := leadTauRadius_pos_of_mem hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
    hidx₀_sub hdens (Nat.succ_pos n) hi
  have hrpow_le : (leadTauRadius τ (leadEnum d t M u τ) i) ^ α ≤
      ((1 / 2 : ℝ) ^ (n + 1 + 1)) ^ α :=
    Real.rpow_le_rpow hrad_pos.le hrad_le hsε.le
  have hreal_le : cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1) i ≤ (δ : ℝ) :=
    hwt_le.trans ((mul_le_mul_of_nonneg_left hrpow_le hC₀_pos.le).trans hnn_ge.le)
  exact hcov.trans (by simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hreal_le)

omit hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens in
private lemma real_rpow_le_rpow_of_lt_and_le_one {rF : ℝ} (hrF : 0 < rF) (hrF_lt : rF < 1)
    {s ε : ℝ} (hd_gt : s < (d : ℝ)) (hε0 : 0 ≤ ε) :
    rF ^ (d : ℝ) ≤ rF ^ (s - ε) :=
  Real.rpow_le_rpow_of_exponent_ge hrF hrF_lt.le (by linarith)

private lemma cantorMeasureD_ball_le_of_ge_one {y : Fin d → ℝ} {rF : ℝ}
    (hsε : 0 < ((d : ℝ) + 1) / (1 + τ) - ε) (hrF_ge1 : (1 : ℝ) ≤ rF) :
    cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀ (Metric.ball y rF) ≤
      ENNReal.ofReal (cantorGeneralBallConst d t M u τ C_dens *
        rF ^ (((d : ℝ) + 1) / (1 + τ) - ε)) := by
  have hM1 : 1 ≤ M := by omega
  have htgi_pos : 0 < tgiConst d C_dens := tgiConst_pos d hC_dens
  have h1_le_rpow : (1 : ℝ) ≤ rF ^ (((d : ℝ) + 1) / (1 + τ) - ε) :=
    Real.one_le_rpow hrF_ge1 hsε.le
  have hC_ge1 : (1 : ℝ) ≤ cantorGeneralBallConst d t M u τ C_dens := by
    have hgrid_vol : (volume (gridCube t M (pruningLayer d u τ 1) idx₀)).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (gridCube_subset_unitCube ht hM1 _)).trans
          (le_of_eq (by rw [Real.volume_Icc_pi]; simp)))
    have htgi_le1 : tgiConst d C_dens ≤ 1 := by
      have h1 : tgiConst d C_dens ≤ C_dens := by
        rw [tgiConst_def]
        have hpow5 : (5 : ℝ)⁻¹ ^ d ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        nlinarith
      have hdens1 := hdens 1 le_rfl idx₀ hidx₀_surv
      have hvol_pos := volume_gridCube_pos ht hM1 (pruningLayer d u τ 1) idx₀
      have hvol_ne_top := volume_gridCube_ne_top (d := d) t M (pruningLayer d u τ 1) idx₀
      have hle_vol : volume (gridCube t M (pruningLayer d u τ 1) idx₀ ∩
          prunedCantorSet d t M u τ) ≤ volume (gridCube t M (pruningLayer d u τ 1) idx₀) :=
        measure_mono Set.inter_subset_left
      have hmul_le : ENNReal.ofReal C_dens *
          volume (gridCube t M (pruningLayer d u τ 1) idx₀) ≤
          volume (gridCube t M (pruningLayer d u τ 1) idx₀) := hdens1.trans hle_vol
      have hC_le1_enn : ENNReal.ofReal C_dens ≤ 1 := by
        calc ENNReal.ofReal C_dens
            ≤ volume (gridCube t M (pruningLayer d u τ 1) idx₀) /
                volume (gridCube t M (pruningLayer d u τ 1) idx₀) :=
              (ENNReal.le_div_iff_mul_le (Or.inl hvol_pos.ne') (Or.inl hvol_ne_top)).2 hmul_le
          _ = 1 := ENNReal.div_self hvol_pos.ne' hvol_ne_top
      have hC_le1 : C_dens ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).1
        (by simpa [ENNReal.ofReal_one] using hC_le1_enn)
      exact h1.trans hC_le1
    have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * d) := one_le_pow₀ (by norm_num)
    have hden_pos : 0 < tgiConst d C_dens *
        (volume (gridCube t M (pruningLayer d u τ 1) idx₀)).toReal :=
      mul_pos htgi_pos (ENNReal.toReal_pos (volume_gridCube_pos ht hM1 _ _).ne'
        (volume_gridCube_ne_top _ _ _ _))
    have hden_le1 : tgiConst d C_dens *
        (volume (gridCube t M (pruningLayer d u τ 1) idx₀)).toReal ≤ 1 := by
      simpa [mul_one] using
        mul_le_mul htgi_le1 hgrid_vol ENNReal.toReal_nonneg zero_le_one
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * d) / (tgiConst d C_dens *
        (volume (gridCube t M (pruningLayer d u τ 1) idx₀)).toReal) :=
      (one_le_div hden_pos).2 (hden_le1.trans h2d)
    refine h1.trans ((cantorBallConst_layer1_ge idx₀).trans ?_)
    dsimp only [cantorGeneralBallConst]
    exact le_max_left _ _
  have htotal : cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀ (Metric.ball y rF) ≤ 1 := by
    calc cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀ (Metric.ball y rF)
        ≤ cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀
            (cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀) +
          cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀
            (cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀)ᶜ :=
          (measure_mono fun z _ ↦ by
            by_cases hz : z ∈ cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀
            · exact Or.inl hz
            · exact Or.inr hz).trans (measure_union_le _ _)
      _ = 1 := by
          rw [cantorMeasureD_cantorSetD_eq_one hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
            hidx₀_sub hdens, cantorMeasureD_compl_eq_zero hd ht ht_fac hM hu hτ hC_dens hε
            hidx₀_surv hidx₀_sub hdens, add_zero]
  exact htotal.trans (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith))

private lemma le_of_splitting_layer_one {y : Fin d → ℝ} {rF : ℝ} (hrF : 0 < rF)
    (hsε : 0 < ((d : ℝ) + 1) / (1 + τ) - ε)
    {i₁ i₂ : ℕ}
    (hi₁ : i₁ ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ 1)
    (hi₂ : i₂ ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ 1)
    (hi₁₂ : i₁ ≠ i₂)
    (hhit₁ : (leadTauBall τ (leadEnum d t M u τ) i₁ ∩ Metric.ball y rF).Nonempty)
    (hhit₂ : (leadTauBall τ (leadEnum d t M u τ) i₂ ∩ Metric.ball y rF).Nonempty) :
    cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀ (Metric.ball y rF) ≤
      ENNReal.ofReal (cantorGeneralBallConst d t M u τ C_dens *
        rF ^ (((d : ℝ) + 1) / (1 + τ) - ε)) := by
  classical
  set e := leadEnum d t M u τ
  set s : ℝ := ((d : ℝ) + 1) / (1 + τ)
  have hM1 : 1 ≤ M := by omega
  have h1τ : 0 < 1 + τ := by linarith [lt_trans (inv_pos.2 (Nat.cast_pos.2 hd)) hτ]
  have htgi_pos : 0 < tgiConst d C_dens := tgiConst_pos d hC_dens
  have hd_gt_s : s < (d : ℝ) := by
    have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
    have h1 : 1 < τ * (d : ℝ) := (inv_lt_iff_one_lt_mul₀ hdR).1 hτ
    dsimp only [s]
    rw [div_lt_iff₀ h1τ]
    nlinarith
  have h0_mem : 0 ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ 0 := by
    rw [cantorLayerIds_zero hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens]
    exact Finset.mem_singleton_self 0
  have hT_eq : cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ 0 0 =
      cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ 1 :=
    (cantorLayerIds_one hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens).symm
  by_cases hrF_ge1 : (1 : ℝ) ≤ rF
  · exact cantorMeasureD_ball_le_of_ge_one hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
      hdens hsε hrF_ge1
  · rw [not_le] at hrF_ge1
    let T : Finset ℕ := cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ 0 0
    let S : Finset ℕ := T.filter fun i ↦ (leadTauBall τ e i ∩ Metric.ball y rF).Nonempty
    have hi₁_T : i₁ ∈ T := by dsimp only [T]; rw [hT_eq]; exact hi₁
    have hi₂_T : i₂ ∈ T := by dsimp only [T]; rw [hT_eq]; exact hi₂
    have hT_disj : (T : Set ℕ).PairwiseDisjoint (leadBigBall e) :=
      cantorLayerChildIds_disj hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens h0_mem
    have hr_cond : ∀ i ∈ T,
        0 < leadTauRadius τ e i ∧ 4 * leadTauRadius τ e i ≤ leadBigRadius d e i :=
      fun i hiT ↦ ⟨leadTauRadius_pos_of_mem hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
          hidx₀_sub hdens le_rfl (by rw [← hT_eq]; exact hiT),
        cantorLayerChildIds_four_tau hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
          hdens h0_mem hiT⟩
    have hbig_eq : ∀ i, leadBigBall e i = Metric.ball (leadCenter e i) (leadBigRadius d e i) :=
      fun i ↦ leadBigBall_def e i
    have hpack := sum_volume_ball_le_five_mul_of_pairwiseDisjoint y hrF T
      (leadCenter e) (leadBigRadius d e) (leadTauRadius τ e)
      (by simpa only [← hbig_eq] using hT_disj) hr_cond
      ⟨i₁, hi₁_T, i₂, hi₂_T, hi₁₂,
        by simpa only [← leadTauBall_def τ e i₁] using hhit₁,
        by simpa only [← leadTauBall_def τ e i₂] using hhit₂⟩
    have hpack_vol : ∑ i ∈ S, (volume (leadBigBall e i)).toReal ≤
        (10 : ℝ) ^ d * rF ^ d := by
      let S' : Finset ℕ := T.filter fun i ↦
        (Metric.ball (leadCenter e i) (leadTauRadius τ e i) ∩ Metric.ball y rF).Nonempty
      have hSS' : S = S' := by
        ext i
        simp only [S, S', Finset.mem_filter, leadTauBall_def]
      have hfin' : ∀ i ∈ S', volume (Metric.ball (leadCenter e i) (leadBigRadius d e i)) ≠ ⊤ :=
        fun i hiS' ↦ by
          have hi1 : i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ 1 := by
            rw [← hT_eq]; exact (Finset.mem_filter.1 hiS').1
          have hqi_pos : 0 < (e i).2 := lt_of_lt_of_le (pow_pos (pow_pos hM1 d) 2)
            (cantorLayerIds_den_ge hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
              hdens le_rfl hi1)
          rw [volume_ball_pi _ (leadBigRadius_pos hqi_pos)]
          exact ENNReal.ofReal_ne_top
      have hrhs_ne_top : ENNReal.ofReal ((5 : ℝ) ^ d) * volume (Metric.ball y rF) ≠ ⊤ := by
        rw [volume_ball_pi y hrF]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      have hmono := ENNReal.toReal_mono hrhs_ne_top hpack.2
      rw [ENNReal.toReal_sum hfin', ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        volume_ball_pi y hrF, ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg zero_le_two
          hrF.le) d)] at hmono
      calc ∑ i ∈ S, (volume (leadBigBall e i)).toReal
          = ∑ i ∈ S', (volume (Metric.ball (leadCenter e i) (leadBigRadius d e i))).toReal := by
            rw [hSS']; exact Finset.sum_congr rfl fun i _ ↦ by rw [leadBigBall_def]
        _ ≤ (5 : ℝ) ^ d * (2 * rF) ^ d := hmono
        _ = (10 : ℝ) ^ d * rF ^ d := by
            rw [mul_pow, ← mul_assoc, ← mul_pow, show (5 : ℝ) * 2 = 10 by norm_num]
    have hS_sub : S ⊆ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ 1 := fun i hiS ↦ by
      rw [← hT_eq]; exact (Finset.mem_filter.1 hiS).1
    have hS_cov : ∀ i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ 1,
        (leadTauBall τ e i ∩ Metric.ball y rF).Nonempty → i ∈ S := fun i hi hi_hit ↦
      Finset.mem_filter.2 ⟨by dsimp only [T]; rw [hT_eq]; exact hi, hi_hit⟩
    have hmeas_le := cantorMeasureD_le_sum_of_subset hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
      hidx₀_sub hdens (Metric.ball y rF) le_rfl S hS_sub hS_cov
    refine hmeas_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hwt_congr : ∑ i ∈ S, cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ 1 i =
        (∑ i ∈ S, (volume (leadBigBall e i)).toReal) /
          (∑ m ∈ T, (volume (leadBigBall e m)).toReal) := by
      have h1 : ∀ i ∈ S, cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ 1 i =
          (volume (leadBigBall e i)).toReal /
            (∑ m ∈ T, (volume (leadBigBall e m)).toReal) := fun i hiS ↦ by
        have hw := cantorLayerWt_succ_eq hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
          hdens h0_mem (Finset.mem_filter.1 hiS).1
        rw [cantorLayerWt_zero hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens,
          mul_one] at hw
        exact hw
      rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
    have hsum_ge := cantorLayer_sum_vol_zero_ge hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
      hidx₀_sub hdens
    have hvol0_pos : 0 < (volume (gridCube t M (pruningLayer d u τ 1) idx₀)).toReal :=
      ENNReal.toReal_pos (volume_gridCube_pos ht hM1 _ idx₀).ne'
        (volume_gridCube_ne_top _ _ _ idx₀)
    have hden_pos : 0 < tgiConst d C_dens *
        (volume (gridCube t M (pruningLayer d u τ 1) idx₀)).toReal :=
      mul_pos htgi_pos hvol0_pos
    have hr_rpow : rF ^ d ≤ rF ^ (s - ε) := by
      rw [← Real.rpow_natCast rF d]
      exact real_rpow_le_rpow_of_lt_and_le_one hrF hrF_ge1 hd_gt_s hε.le
    calc ∑ i ∈ S, cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ 1 i
        = (∑ i ∈ S, (volume (leadBigBall e i)).toReal) /
            (∑ m ∈ T, (volume (leadBigBall e m)).toReal) := hwt_congr
      _ ≤ ((10 : ℝ) ^ d * rF ^ d) /
            (tgiConst d C_dens * (volume (gridCube t M (pruningLayer d u τ 1) idx₀)).toReal) := by
            gcongr
      _ = ((10 : ℝ) ^ d / (tgiConst d C_dens *
              (volume (gridCube t M (pruningLayer d u τ 1) idx₀)).toReal)) * rF ^ d := by ring
      _ ≤ cantorGeneralBallConst d t M u τ C_dens * rF ^ (s - ε) :=
            mul_le_mul (cantorGeneralBallConst_layer1_ge idx₀) hr_rpow
              (pow_nonneg hrF.le d) (cantorGeneralBallConst_pos ht hM1 hC_dens).le

private lemma le_of_splitting_layer_succ {y : Fin d → ℝ} {rF : ℝ} (hrF : 0 < rF)
    (hsε : 0 < ((d : ℝ) + 1) / (1 + τ) - ε)
    {n : ℕ} (hn1 : 1 ≤ n) {i₁ i₂ : ℕ}
    (hi₁ : i₁ ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1))
    (hi₂ : i₂ ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1))
    (hi₁₂ : i₁ ≠ i₂)
    (hhit₁ : (leadTauBall τ (leadEnum d t M u τ) i₁ ∩ Metric.ball y rF).Nonempty)
    (hhit₂ : (leadTauBall τ (leadEnum d t M u τ) i₂ ∩ Metric.ball y rF).Nonempty)
    (huniq_prev : ∃! k, k ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ n ∧
      (leadTauBall τ (leadEnum d t M u τ) k ∩ Metric.ball y rF).Nonempty) :
    cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀ (Metric.ball y rF) ≤
      ENNReal.ofReal (cantorGeneralBallConst d t M u τ C_dens *
        rF ^ (((d : ℝ) + 1) / (1 + τ) - ε)) := by
  classical
  set e := leadEnum d t M u τ
  set s : ℝ := ((d : ℝ) + 1) / (1 + τ)
  have hM1 : 1 ≤ M := by omega
  have h1τ : 0 < 1 + τ := by linarith [lt_trans (inv_pos.2 (Nat.cast_pos.2 hd)) hτ]
  have htgi_pos : 0 < tgiConst d C_dens := tgiConst_pos d hC_dens
  have hd_gt_s : s < (d : ℝ) := by
    have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
    have h1 : 1 < τ * (d : ℝ) := (inv_lt_iff_one_lt_mul₀ hdR).1 hτ
    dsimp only [s]
    rw [div_lt_iff₀ h1τ]
    nlinarith
  obtain ⟨k, ⟨hk_mem, _⟩, hk_uniq⟩ := huniq_prev
  obtain ⟨k₁, ⟨hk₁_mem, hi₁_ch⟩, -⟩ :=
    cantorLayerIds_succ_exists_unique_parent hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
      hidx₀_sub hdens hi₁
  obtain ⟨k₂, ⟨hk₂_mem, hi₂_ch⟩, -⟩ :=
    cantorLayerIds_succ_exists_unique_parent hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
      hidx₀_sub hdens hi₂
  have hsub₁ := cantorLayerChildIds_subset_parent_ball hd ht ht_fac hM hu hτ hC_dens hε
    hidx₀_surv hidx₀_sub hdens hn1 hk₁_mem hi₁_ch
  have hsub₂ := cantorLayerChildIds_subset_parent_ball hd ht ht_fac hM hu hτ hC_dens hε
    hidx₀_surv hidx₀_sub hdens hn1 hk₂_mem hi₂_ch
  have hk₁_hit : (leadTauBall τ e k₁ ∩ Metric.ball y rF).Nonempty :=
    hhit₁.mono (Set.inter_subset_inter_left _ hsub₁)
  have hk₂_hit : (leadTauBall τ e k₂ ∩ Metric.ball y rF).Nonempty :=
    hhit₂.mono (Set.inter_subset_inter_left _ hsub₂)
  have hk₁_eq : k₁ = k := hk_uniq k₁ ⟨hk₁_mem, hk₁_hit⟩
  have hk₂_eq : k₂ = k := hk_uniq k₂ ⟨hk₂_mem, hk₂_hit⟩
  rw [hk₁_eq] at hi₁_ch
  rw [hk₂_eq] at hi₂_ch
  have hC_ge : cantorBallConst d t M u τ C_dens ≤ cantorGeneralBallConst d t M u τ C_dens := by
    dsimp only [cantorGeneralBallConst]
    exact le_max_left _ _
  by_cases hrk_le : leadTauRadius τ e k ≤ rF
  · have hcov_k : cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀ (Metric.ball y rF) ≤
        ENNReal.ofReal (cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n k) := by
      have hle := cantorMeasureD_le_sum_of_subset hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
        hidx₀_sub hdens (Metric.ball y rF) hn1 {k} (Finset.singleton_subset_iff.2 hk_mem)
        fun j hj hj_hit ↦ Finset.mem_singleton.2 (hk_uniq j ⟨hj, hj_hit⟩)
      simpa using hle
    have hwt_k := cantorLayerWt_le_of_mem hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
      hidx₀_sub hdens hn1 hk_mem
    have hrk_pos := leadTauRadius_pos_of_mem hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
      hidx₀_sub hdens hn1 hk_mem
    have hrpow_le : (leadTauRadius τ e k) ^ (s - ε) ≤ rF ^ (s - ε) :=
      Real.rpow_le_rpow hrk_pos.le hrk_le hsε.le
    refine hcov_k.trans (ENNReal.ofReal_le_ofReal ?_)
    exact hwt_k.trans (mul_le_mul hC_ge hrpow_le (Real.rpow_nonneg hrk_pos.le _)
      (cantorGeneralBallConst_pos ht hM1 hC_dens).le)
  · rw [not_le] at hrk_le
    let T : Finset ℕ := cantorLayerChildIds d t M u τ x₀ r₀ C_dens ε idx₀ n k
    let S : Finset ℕ := T.filter fun i ↦ (leadTauBall τ e i ∩ Metric.ball y rF).Nonempty
    have hT_disj : (T : Set ℕ).PairwiseDisjoint (leadBigBall e) :=
      cantorLayerChildIds_disj hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens hk_mem
    have hr_cond : ∀ i ∈ T,
        0 < leadTauRadius τ e i ∧ 4 * leadTauRadius τ e i ≤ leadBigRadius d e i := fun i hiT ↦
      ⟨leadTauRadius_pos_of_mem hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
          (Nat.succ_pos n) (cantorLayerChildIds_subset_succ hd ht ht_fac hM hu hτ hC_dens hε
            hidx₀_surv hidx₀_sub hdens hk_mem hiT),
        cantorLayerChildIds_four_tau hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
          hk_mem hiT⟩
    have hbig_eq : ∀ i, leadBigBall e i = Metric.ball (leadCenter e i) (leadBigRadius d e i) :=
      fun i ↦ leadBigBall_def e i
    have hpack := sum_volume_ball_le_five_mul_of_pairwiseDisjoint y hrF T
      (leadCenter e) (leadBigRadius d e) (leadTauRadius τ e)
      (by simpa only [← hbig_eq] using hT_disj) hr_cond
      ⟨i₁, hi₁_ch, i₂, hi₂_ch, hi₁₂,
        by simpa only [← leadTauBall_def τ e i₁] using hhit₁,
        by simpa only [← leadTauBall_def τ e i₂] using hhit₂⟩
    have hpack_vol : ∑ i ∈ S, (volume (leadBigBall e i)).toReal ≤ (10 : ℝ) ^ d * rF ^ d := by
      let S' : Finset ℕ := T.filter fun i ↦
        (Metric.ball (leadCenter e i) (leadTauRadius τ e i) ∩ Metric.ball y rF).Nonempty
      have hSS' : S = S' := by
        ext i
        simp only [S, S', Finset.mem_filter, leadTauBall_def]
      have hfin' : ∀ i ∈ S', volume (Metric.ball (leadCenter e i) (leadBigRadius d e i)) ≠ ⊤ :=
        fun i hiS' ↦ by
          have hi_succ : i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1) :=
            cantorLayerChildIds_subset_succ hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
              hidx₀_sub hdens hk_mem (Finset.mem_filter.1 hiS').1
          have hqi_pos : 0 < (e i).2 := lt_of_lt_of_le (pow_pos (pow_pos hM1 d) _)
            (cantorLayerIds_den_ge hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
              (Nat.succ_pos n) hi_succ)
          rw [volume_ball_pi _ (leadBigRadius_pos hqi_pos)]
          exact ENNReal.ofReal_ne_top
      have hrhs_ne_top : ENNReal.ofReal ((5 : ℝ) ^ d) * volume (Metric.ball y rF) ≠ ⊤ := by
        rw [volume_ball_pi y hrF]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      have hmono := ENNReal.toReal_mono hrhs_ne_top hpack.2
      rw [ENNReal.toReal_sum hfin', ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        volume_ball_pi y hrF, ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg zero_le_two
          hrF.le) d)] at hmono
      calc ∑ i ∈ S, (volume (leadBigBall e i)).toReal
          = ∑ i ∈ S', (volume (Metric.ball (leadCenter e i) (leadBigRadius d e i))).toReal := by
            rw [hSS']; exact Finset.sum_congr rfl fun i _ ↦ by rw [leadBigBall_def]
        _ ≤ (5 : ℝ) ^ d * (2 * rF) ^ d := hmono
        _ = (10 : ℝ) ^ d * rF ^ d := by
            rw [mul_pow, ← mul_assoc, ← mul_pow, show (5 : ℝ) * 2 = 10 by norm_num]
    have hS_sub : S ⊆ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1) := fun i hiS ↦
      cantorLayerChildIds_subset_succ hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
        hdens hk_mem (Finset.mem_filter.1 hiS).1
    have hS_cov : ∀ i ∈ cantorLayerIds d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1),
        (leadTauBall τ e i ∩ Metric.ball y rF).Nonempty → i ∈ S := by
      intro i hi hi_hit
      refine Finset.mem_filter.2 ⟨?_, hi_hit⟩
      obtain ⟨k', ⟨hk'_mem, hik'⟩, -⟩ := cantorLayerIds_succ_exists_unique_parent hd ht ht_fac
        hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens hi
      have hsub := cantorLayerChildIds_subset_parent_ball hd ht ht_fac hM hu hτ hC_dens hε
        hidx₀_surv hidx₀_sub hdens hn1 hk'_mem hik'
      have hk'_eq : k' = k := hk_uniq k' ⟨hk'_mem, hi_hit.mono (Set.inter_subset_inter_left _ hsub)⟩
      dsimp only [T]
      rwa [← hk'_eq]
    have hmeas_le := cantorMeasureD_le_sum_of_subset hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
      hidx₀_sub hdens (Metric.ball y rF) (Nat.succ_pos n) S hS_sub hS_cov
    refine hmeas_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hwt_congr : ∑ i ∈ S, cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1) i =
        (∑ i ∈ S, (volume (leadBigBall e i)).toReal) /
          (∑ m ∈ T, (volume (leadBigBall e m)).toReal) *
          cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n k := by
      have h1 : ∀ i ∈ S, cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1) i =
          (volume (leadBigBall e i)).toReal /
            (∑ m ∈ T, (volume (leadBigBall e m)).toReal) *
            cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n k := fun i hiS ↦
        cantorLayerWt_succ_eq hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens
          hk_mem (Finset.mem_filter.1 hiS).1
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.sum_div]
    have hsum_ge := cantorLayer_sum_vol_succ_ge hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
      hidx₀_sub hdens hn1 hk_mem
    have hnest_pos := cantorLayer_nestedCube_vol_pos hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
      hidx₀_sub hdens hn1 hk_mem
    have hden_pos : 0 < tgiConst d C_dens * (volume (leadNestedCube d t M u τ e k)).toReal :=
      mul_pos htgi_pos hnest_pos
    have hqk_ge : (M ^ d) ^ (n + 1) ≤ (e k).2 :=
      cantorLayerIds_den_ge hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub hdens hn1 hk_mem
    have hqk_pos : 0 < (e k).2 := lt_of_lt_of_le (pow_pos (pow_pos hM1 d) _) hqk_ge
    have hrk_pos : 0 < leadTauRadius τ e k := leadTauRadius_pos τ hqk_pos
    have hvol_tau_k : (volume (leadTauBall τ e k)).toReal = (2 * leadTauRadius τ e k) ^ d :=
      volume_leadTauBall_toReal_eq τ hqk_pos
    have hnest_le := cantorLayer_nesting_vol_le hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
      hidx₀_sub hdens hn1 hk_mem
    have hwtk_pos := cantorLayerWt_pos hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
      hdens hk_mem
    have hwt_k := cantorLayerWt_le_of_mem hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
      hidx₀_sub hdens hn1 hk_mem
    have hvol_k_inv :
        (volume (leadNestedCube d t M u τ e k)).toReal⁻¹ ≤
          nestingConst d t M u τ * ((2 * leadTauRadius τ e k) ^ d)⁻¹ := by
      have h1 : (volume (leadTauBall τ e k)).toReal⁻¹ * (volume (leadTauBall τ e k)).toReal ≤
          (nestingConst d t M u τ * (volume (leadNestedCube d t M u τ e k)).toReal) *
            (volume (leadTauBall τ e k)).toReal⁻¹ := by
        rw [mul_comm (nestingConst d t M u τ * _)]
        exact mul_le_mul_of_nonneg_left hnest_le (inv_nonneg.2 ENNReal.toReal_nonneg)
      have htau_pos : 0 < (volume (leadTauBall τ e k)).toReal := by
        rw [hvol_tau_k]; exact pow_pos (mul_pos zero_lt_two hrk_pos) d
      rw [inv_mul_cancel₀ htau_pos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hnest_pos.le)
      rw [mul_one, ← mul_assoc, ← mul_assoc,
        mul_comm ((volume (leadNestedCube d t M u τ e k)).toReal)⁻¹ _,
        mul_assoc (nestingConst d t M u τ), inv_mul_cancel₀ hnest_pos.ne', mul_one,
        hvol_tau_k] at h2
      exact h2
    have hratio_pow : (rF / leadTauRadius τ e k) ^ d ≤
        (rF / leadTauRadius τ e k) ^ (s - ε) := by
      have hratio_pos : 0 < rF / leadTauRadius τ e k := div_pos hrF hrk_pos
      have hratio_lt1 : rF / leadTauRadius τ e k < 1 := (div_lt_one hrk_pos).2 hrk_le
      rw [← Real.rpow_natCast (rF / leadTauRadius τ e k) d]
      exact Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_lt1.le (by linarith)
    have hratio_eq :
        rF ^ d / (2 * leadTauRadius τ e k) ^ d =
          (2 : ℝ)⁻¹ ^ d * (rF / leadTauRadius τ e k) ^ d := by
      rw [mul_pow, div_pow, inv_pow]; ring
    have hrpow_div_eq :
        (rF / leadTauRadius τ e k) ^ (s - ε) * (leadTauRadius τ e k) ^ (s - ε) =
          rF ^ (s - ε) := by
      rw [Real.div_rpow hrF.le hrk_pos.le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hrk_pos _).ne']
    have hten_eq : (10 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ d = (5 : ℝ) ^ d := by
      rw [← mul_pow, show (10 : ℝ) * 2⁻¹ = 5 by norm_num]
    calc ∑ i ∈ S, cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ (n + 1) i
        = (∑ i ∈ S, (volume (leadBigBall e i)).toReal) /
            (∑ m ∈ T, (volume (leadBigBall e m)).toReal) *
            cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n k := hwt_congr
      _ ≤ ((10 : ℝ) ^ d * rF ^ d) /
            (tgiConst d C_dens * (volume (leadNestedCube d t M u τ e k)).toReal) *
            cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n k := by
            gcongr
      _ = ((10 : ℝ) ^ d * rF ^ d / tgiConst d C_dens) *
            ((volume (leadNestedCube d t M u τ e k)).toReal⁻¹ *
              cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n k) := by ring
      _ ≤ ((10 : ℝ) ^ d * rF ^ d / tgiConst d C_dens) *
            ((nestingConst d t M u τ * ((2 * leadTauRadius τ e k) ^ d)⁻¹) *
              cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvol_k_inv hwtk_pos.le)
              (div_nonneg (mul_nonneg (pow_nonneg (by norm_num) d) (pow_nonneg hrF.le d))
                htgi_pos.le)
      _ = ((10 : ℝ) ^ d * nestingConst d t M u τ / tgiConst d C_dens) *
            (rF ^ d / (2 * leadTauRadius τ e k) ^ d) *
            cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n k := by ring
      _ = ((5 : ℝ) ^ d * nestingConst d t M u τ / tgiConst d C_dens) *
            (rF / leadTauRadius τ e k) ^ d *
            cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n k := by
            rw [hratio_eq]; calc
              (10 : ℝ) ^ d * nestingConst d t M u τ / tgiConst d C_dens *
                  ((2 : ℝ)⁻¹ ^ d * (rF / leadTauRadius τ e k) ^ d) *
                  cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n k
                = ((10 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ d * nestingConst d t M u τ / tgiConst d C_dens) *
                    (rF / leadTauRadius τ e k) ^ d *
                    cantorLayerWt d t M u τ x₀ r₀ C_dens ε idx₀ n k := by ring
              _ = _ := by rw [hten_eq]
      _ ≤ ((5 : ℝ) ^ d * nestingConst d t M u τ / tgiConst d C_dens) *
            (rF / leadTauRadius τ e k) ^ (s - ε) *
            (cantorBallConst d t M u τ C_dens * (leadTauRadius τ e k) ^ (s - ε)) := by
            refine mul_le_mul ?_ hwt_k hwtk_pos.le ?_
            · exact mul_le_mul_of_nonneg_left hratio_pow (div_nonneg (mul_nonneg (pow_nonneg
                (by norm_num) d) (nestingConst_pos ht hM1 u τ).le) htgi_pos.le)
            · exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg (by norm_num) d)
                (nestingConst_pos ht hM1 u τ).le) htgi_pos.le)
                (Real.rpow_nonneg (div_nonneg hrF.le hrk_pos.le) _)
      _ = ((5 : ℝ) ^ d * nestingConst d t M u τ * cantorBallConst d t M u τ C_dens /
            tgiConst d C_dens) * rF ^ (s - ε) := by
            calc ((5 : ℝ) ^ d * nestingConst d t M u τ / tgiConst d C_dens) *
                  (rF / leadTauRadius τ e k) ^ (s - ε) *
                  (cantorBallConst d t M u τ C_dens * (leadTauRadius τ e k) ^ (s - ε))
                = ((5 : ℝ) ^ d * nestingConst d t M u τ * cantorBallConst d t M u τ C_dens /
                    tgiConst d C_dens) *
                    ((rF / leadTauRadius τ e k) ^ (s - ε) *
                      (leadTauRadius τ e k) ^ (s - ε)) := by ring
              _ = _ := by rw [hrpow_div_eq]
      _ ≤ cantorGeneralBallConst d t M u τ C_dens * rF ^ (s - ε) :=
            mul_le_mul_of_nonneg_right (cantorGeneralBallConst_succ_ge d t M u τ C_dens)
              (Real.rpow_nonneg hrF.le _)

/-- General-ball Frostman upper bound: for any `ε` with `0 < ε < (d + 1) / (1 + τ)` and any open
ball $F = B(y, r_F)$ with $0 < r_F$, the Cantor mass distribution $\mu$ satisfies
$\mu(B(y, r_F)) \le C_{\mathrm{gen}}\, r_F^{s - \varepsilon}$, where $s = (d + 1) / (1 + \tau)$. -/
theorem cantorMeasureD_ball_le (hsε : 0 < ((d : ℝ) + 1) / (1 + τ) - ε)
    (y : Fin d → ℝ) {rF : ℝ} (hrF : 0 < rF) :
    cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀ (Metric.ball y rF) ≤
      ENNReal.ofReal (cantorGeneralBallConst d t M u τ C_dens *
        rF ^ (((d : ℝ) + 1) / (1 + τ) - ε)) := by
  by_cases hhit : (Metric.ball y rF ∩ cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀).Nonempty
  · rcases exists_splitting_layer_or_unique_ball hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
        hidx₀_sub hdens hhit with huniq | ⟨n_F, i₁, i₂, hnF, hi₁, hi₂, hi₁₂, hhit₁, hhit₂, hprev⟩
    · rw [measureD_eq_zero_of_unique_ball_per_layer hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv
        hidx₀_sub hdens hsε huniq]
      exact bot_le
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n_F ≠ 0)
      cases m with
      | zero =>
        exact le_of_splitting_layer_one hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
          hdens hrF hsε hi₁ hi₂ hi₁₂ hhit₁ hhit₂
      | succ m' =>
        exact le_of_splitting_layer_succ hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
          hdens hrF hsε (Nat.succ_pos m') hi₁ hi₂ hi₁₂ hhit₁ hhit₂
          (hprev (m' + 1) (Nat.succ_pos m') (Nat.lt_succ_self _))
  · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hhit
    rw [cantorMeasureD_eq_zero_of_disjoint hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
      hdens hhit]
    exact bot_le

/-- Unit-constant Frostman counterexample: if `r₀ < 1` and `0 < ε < (d + 1) / (1 + τ)`, then
taking $F = B(x_0, r_0)$ gives $\mu(B(x_0, r_0)) = 1 > r_0^{s - \varepsilon}$, showing that a
multiplicative constant greater than `1` is necessary in the general-ball Frostman bound. -/
theorem cantorMeasureD_ball_unitConst_counterexample
    (hsε : 0 < ((d : ℝ) + 1) / (1 + τ) - ε) (hr₀_lt : r₀ < 1) :
    ENNReal.ofReal (r₀ ^ (((d : ℝ) + 1) / (1 + τ) - ε)) <
      cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀ (Metric.ball x₀ r₀) := by
  have hr₀_pos : 0 < r₀ := by
    obtain ⟨y, hy⟩ := nonempty_gridCube t M (pruningLayer d u τ 1) idx₀
    exact dist_nonneg.trans_lt (Metric.mem_ball.1 (hidx₀_sub hy))
  rw [cantorMeasureD_ball_root_eq_one hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
    hdens, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
  exact Real.rpow_lt_one hr₀_pos.le hr₀_lt hsε

end Lemma8

/-! ### 3. Lower Bound on $\dim_{\mathrm{H}}(\mathcal{D}(B))$, Theorem 2, and Theorem 1 -/

section MainTheorems

/-- Lower bound $\dim_{\mathrm{H}}(\mathcal{D}(B)) \ge \frac{d + 1}{1 + \tau} - \varepsilon$ for
every $0 < \varepsilon < \frac{d + 1}{1 + \tau}$, deduced via the Mass Distribution Principle. -/
theorem dimH_cantorSetD_sub_le {d t M u : ℕ} {τ : ℝ} {x₀ : Fin d → ℝ} {r₀ C_dens ε : ℝ}
    {idx₀ : Fin d → Fin (gridCount d t M (pruningLayer d u τ 1))}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
    (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ) (hC_dens : 0 < C_dens) (hε : 0 < ε)
    (hsε : 0 < ((d : ℝ) + 1) / (1 + τ) - ε)
    (hidx₀_surv : idx₀ ∈ survivingCubes d t M u τ 1)
    (hidx₀_sub : gridCube t M (pruningLayer d u τ 1) idx₀ ⊆ Metric.ball x₀ r₀)
    (hdens : ∀ n : ℕ, 1 ≤ n → ∀ idx ∈ survivingCubes d t M u τ n,
      ENNReal.ofReal C_dens * volume (gridCube t M (pruningLayer d u τ n) idx) ≤
        volume (gridCube t M (pruningLayer d u τ n) idx ∩ prunedCantorSet d t M u τ)) :
    ENNReal.ofReal (((d : ℝ) + 1) / (1 + τ) - ε) ≤
      dimH (cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀) := by
  have hM1 : 1 ≤ M := by omega
  obtain ⟨ρ, _, hρ_lt, hsub_closed⟩ := exists_closedBall_superset_cantorSetD hd ht ht_fac hM hu hτ
    hC_dens hε hidx₀_surv hidx₀_sub hdens
  have hsupp := cantorMeasureD_compl_eq_zero hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
    hdens
  have hpos : 0 < cantorMeasureD d t M u τ x₀ r₀ C_dens ε idx₀
      (cantorSetD d t M u τ x₀ r₀ C_dens ε idx₀) := by
    rw [cantorMeasureD_cantorSetD_eq_one hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
      hdens]
    exact one_pos
  exact ofReal_le_dimH_of_measure_ball_subset_le hρ_lt hsε
    (cantorGeneralBallConst_pos ht hM1 hC_dens) one_pos hsupp hpos hsub_closed
    fun y r hr _ _ ↦ cantorMeasureD_ball_le hd ht ht_fac hM hu hτ hC_dens hε hidx₀_surv hidx₀_sub
      hdens hsε y hr

private lemma dimH_sub_le_of_forall_eps {d : ℕ} {S : Set (Fin d → ℝ)} {s : ℝ} (hs : 0 < s)
    (h : ∀ ε : ℝ, 0 < ε → ε < s → ENNReal.ofReal (s - ε) ≤ dimH S) :
    ENNReal.ofReal s ≤ dimH S := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδ_real : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.2 hδ
  let ε : ℝ := min (δ : ℝ) (s / 2)
  have hε_pos : 0 < ε := lt_min hδ_real (half_pos hs)
  have hε_lt : ε < s := (min_le_right _ _).trans_lt (half_lt_self hs)
  have hε_le_δ : ENNReal.ofReal ε ≤ (δ : ℝ≥0∞) :=
    (ENNReal.ofReal_le_ofReal (min_le_left (δ : ℝ) (s / 2))).trans_eq ENNReal.ofReal_coe_nnreal
  calc ENNReal.ofReal s = ENNReal.ofReal ((s - ε) + ε) := by ring_nf
    _ = ENNReal.ofReal (s - ε) + ENNReal.ofReal ε := ENNReal.ofReal_add (by linarith) hε_pos.le
    _ ≤ dimH S + (δ : ℝ≥0∞) := add_le_add (h ε hε_pos hε_lt) hε_le_δ

/-- Hausdorff dimension of the difference approximation set: for $d \ge 1$, $\tau > 1/d$, and any
nonempty open ball $B(x_0, r_0) \subseteq [0, 1]^d$, there exists a constant $0 < C < 1$ such that
$\dim_{\mathrm{H}}\bigl(D_d(\psi_\tau, C \psi_\tau) \cap B(x_0, r_0)\bigr) = \frac{d + 1}{1 +
\tau}$. -/
theorem dimH_diffApproxCube_inter_ball_eq {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : (d : ℝ)⁻¹ < τ)
    (x₀ : Fin d → ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : Metric.ball x₀ r₀ ⊆ Icc (0 : Fin d → ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ C < 1 ∧
      dimH (diffApproxCube d (psiPower τ) (fun q ↦ C * psiPower τ q) ∩ Metric.ball x₀ r₀) =
        ENNReal.ofReal (((d : ℝ) + 1) / (1 + τ)) := by
  obtain ⟨t, ht2, ht_fac⟩ := exists_baseSplit_factorial_lt_pow hd
  have ht : 0 < t := by omega
  let u : ℕ := 4
  have hu : 3 < u := by norm_num
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hτ0 : 0 < τ := lt_trans (inv_pos.2 hdR) hτ
  have h1τ : 0 < 1 + τ := by linarith
  have hs_pos : 0 < ((d : ℝ) + 1) / (1 + τ) := by positivity
  obtain ⟨M₁, _, hM₁⟩ := exists_uniform_survivingCube_density (t := t) (u := u) hd ht ht_fac hu hτ
    (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨M₂, _, hM₂⟩ := exists_survivingCube_one_subset_ball (t := t) (u := u) hd ht ht_fac hu hτ
    hr₀ hball
  let M : ℕ := max (max M₁ M₂) 2
  have hM : 2 ≤ M := le_max_right _ _
  have hM1 : 1 ≤ M := by omega
  have hdens : ∀ n : ℕ, 1 ≤ n → ∀ idx ∈ survivingCubes d t M u τ n,
      ENNReal.ofReal (3 / 4 : ℝ) * volume (gridCube t M (pruningLayer d u τ n) idx) ≤
        volume (gridCube t M (pruningLayer d u τ n) idx ∩ prunedCantorSet d t M u τ) := by
    have h := (hM₁ M ((le_max_left M₁ M₂).trans (le_max_left _ _))).2
    simpa only [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num] using h
  obtain ⟨idx₀, hidx₀_surv, hidx₀_sub⟩ := hM₂ M ((le_max_right M₁ M₂).trans (le_max_left _ _))
  let C : ℝ := dangerConst t (M ^ d) u τ
  have hC_pos : 0 < C := dangerConst_pos ht (pow_pos hM1 d) u τ
  have hC_lt : C < 1 := dangerConst_lt_one ht2 (one_le_pow₀ hM1) u h1τ.le
  refine ⟨C, hC_pos, hC_lt, le_antisymm ?_ ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_one] using
      dimH_diffApproxCube_inter_le hd hτ (fun q ↦ C * psiPower τ q) (Metric.ball x₀ r₀)
  · refine dimH_sub_le_of_forall_eps hs_pos fun ε hε hε_lt ↦ ?_
    have hsub := cantorSetD_subset_diffApproxCube (C_dens := 3 / 4) (ε := ε) hd ht ht_fac hM hu
      hτ (by norm_num) hε hidx₀_surv hidx₀_sub hdens
    exact (dimH_cantorSetD_sub_le hd ht ht_fac hM hu hτ (by norm_num) hε (sub_pos.2 hε_lt)
      hidx₀_surv hidx₀_sub hdens).trans (dimH_mono hsub)

/-- Hausdorff dimension of $\psi_\tau$-badly approximable points: for $d \ge 1$, $\tau > 1/d$, and
any nonempty open ball $B(x_0, r_0) \subseteq [0, 1]^d$,
$\dim_{\mathrm{H}}\bigl(\mathrm{Bad}_d(\psi_\tau) \cap B(x_0, r_0)\bigr) = \frac{d + 1}{1 +
\tau}$. -/
theorem dimH_psiBadlyApproxCube_inter_ball_eq {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : (d : ℝ)⁻¹ < τ)
    (x₀ : Fin d → ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : Metric.ball x₀ r₀ ⊆ Icc (0 : Fin d → ℝ) 1) :
    dimH (psiBadlyApproxCube d (psiPower τ) ∩ Metric.ball x₀ r₀) =
      ENNReal.ofReal (((d : ℝ) + 1) / (1 + τ)) := by
  obtain ⟨C, hC_pos, _, hdim⟩ := dimH_diffApproxCube_inter_ball_eq hd hτ x₀ hr₀ hball
  refine le_antisymm ?_ ?_
  · simpa only [Nat.cast_add, Nat.cast_one] using
      dimH_psiBadlyApproxCube_inter_le hd hτ (Metric.ball x₀ r₀)
  · rw [← hdim]
    refine dimH_mono (Set.inter_subset_inter_left _ ?_)
    exact diffApproxCube_mul_subset_psiBadlyApproxCube hC_pos fun q hq ↦ (psiPower_pos τ hq).le

end MainTheorems

/-! ### 4. Concrete Non-Vacuity Witnesses on $\mathrm{Fin}\,2 \to \mathbb{R}$ -/

section PlanarNonVacuityWitness

private lemma ball_half_quarter_subset_unitCube :
    Metric.ball (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4) ⊆ Icc (0 : Fin 2 → ℝ) 1 := by
  intro x hx
  rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 4)] at hx
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
  · have hi := hx i
    rw [Real.dist_eq, abs_lt] at hi
    simp only [Pi.zero_apply, Pi.one_apply]
    linarith

/-- Concrete non-vacuity witness for the difference approximation set dimension theorem on
`Fin 2 → ℝ` with `τ = 2` and $B = B((1/2, 1/2), 1/4) \subseteq [0, 1]^2$: there exists $0 < C < 1$
with $\dim_{\mathrm{H}}(D_2(\psi_2, C \psi_2) \cap B) = 1$. -/
theorem dimH_diffApproxCube_inter_ball_fin_two_witness :
    ∃ C : ℝ, 0 < C ∧ C < 1 ∧
      dimH (diffApproxCube 2 (psiPower 2) (fun q ↦ C * psiPower 2 q) ∩
          Metric.ball (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4)) = 1 := by
  obtain ⟨C, hC_pos, hC_lt, hdim⟩ := dimH_diffApproxCube_inter_ball_eq (d := 2) (by omega)
    (by norm_num : ((2 : ℕ) : ℝ)⁻¹ < 2) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (by norm_num)
    ball_half_quarter_subset_unitCube
  refine ⟨C, hC_pos, hC_lt, ?_⟩
  rw [hdim]
  norm_num [ENNReal.ofReal_one]

/-- Concrete non-vacuity witness for the $\psi_\tau$-badly approximable dimension theorem on
`Fin 2 → ℝ` with `τ = 2` and $B = B((1/2, 1/2), 1/4) \subseteq [0, 1]^2$:
$\dim_{\mathrm{H}}(\mathrm{Bad}_2(\psi_2) \cap B((1/2, 1/2), 1/4)) = 1$. -/
theorem dimH_psiBadlyApproxCube_inter_ball_fin_two_witness :
    dimH (psiBadlyApproxCube 2 (psiPower 2) ∩
        Metric.ball (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4)) = 1 := by
  have h := dimH_psiBadlyApproxCube_inter_ball_eq (d := 2) (by omega)
    (by norm_num : ((2 : ℕ) : ℝ)⁻¹ < 2) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (by norm_num)
    ball_half_quarter_subset_unitCube
  rw [h]
  norm_num [ENNReal.ofReal_one]

end PlanarNonVacuityWitness

end Papers.arxiv_2310_01947
