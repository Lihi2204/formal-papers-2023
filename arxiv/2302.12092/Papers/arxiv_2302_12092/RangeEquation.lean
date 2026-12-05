module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Kosovalic, Brian Pigott, "Hopf-Like
   Bifurcation in a Wave Equation at a Removable Singularity", arXiv:2302.12092 (v1),
   https://arxiv.org/abs/2302.12092v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12092.LinearInverse
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Range Equation Fixed Point, Contraction, and Parameter Regularity

Lyapunov--Schmidt range map `\mathcal{A}`, zero-value estimate,
self-mapping contraction, unique fixed-point solution `v(ρ, ω, α)`, joint `(ω, α)` continuity,
and `α`-derivative estimate
`\Vert ∂_α v(α) \Vert_{V^s} \le C(p, m, k₀) \rho^{1/2}` for Kosovali\'c--Pigott, *Hopf-like
bifurcation in a wave equation at
a removable singularity* (`revision_2023.tex`).

## Main declarations

* **Nonlinear range map & contraction ball**: `Papers.arxiv_2302_12092.rangeInput`,
  `Papers.arxiv_2302_12092.rangeNonlin`, `Papers.arxiv_2302_12092.rangeMap`,
  `Papers.arxiv_2302_12092.rangeBall`, `Papers.arxiv_2302_12092.waveOddPowDerivCLM`,
  `Papers.arxiv_2302_12092.rangeDerivV`, `Papers.arxiv_2302_12092.rangeSol`.
* **Estimates & fixed-point existence**: `Papers.arxiv_2302_12092.nonlinear_zero`,
  `Papers.arxiv_2302_12092.contraction`,
  `Papers.arxiv_2302_12092.rangeSol_spec_of_contraction`,
  `Papers.arxiv_2302_12092.linWaveOpV_rangeSol`,
  `Papers.arxiv_2302_12092.good_re_sol`,
  `Papers.arxiv_2302_12092.continuousOn_rangeSol`,
  `Papers.arxiv_2302_12092.est_der_nonlinear_map`,
  `Papers.arxiv_2302_12092.est_der_rangeeq_within`,
  `Papers.arxiv_2302_12092.est_der_rangeeq`.
* **Witnesses**: `Papers.arxiv_2302_12092.exists_freq_interval`,
  `Papers.arxiv_2302_12092.rangeMap_zero_ne_zero`,
  `Papers.arxiv_2302_12092.rangeSol_ne_zero`.

## Source correspondence

* Section 4.1 (`\eqref{nonlinear_map}`, , `\eqref{A_decompose}`,
  , `\eqref{Acontracts}`, , `\eqref{v_estimate}`,
  , ):
  `Papers.arxiv_2302_12092.rangeMap`, `Papers.arxiv_2302_12092.nonlinear_zero`,
  `Papers.arxiv_2302_12092.contraction`, `Papers.arxiv_2302_12092.rangeSol`,
  `Papers.arxiv_2302_12092.good_re_sol`,
  `Papers.arxiv_2302_12092.est_der_nonlinear_map`,
  `Papers.arxiv_2302_12092.est_der_rangeeq`.

## Formalization notes

* In  (line 680), the paper claims the high-`n` small-`k` ratio
  bound `\le D(p, m) R(n, k)^2`, which fails as `|n| \to \infty`; `est_der_nonlinear_map` uses
  the sharp repaired bound `Papers.arxiv_2302_12092.small_inv_dAlpha_lemma` via `Q(n, k)` and
  `R(n, k)` (see `Papers/arxiv_2302_12092/README.md`).

Note: `contraction`, `rangeSol_spec_of_contraction`, `good_re_sol`, `est_der_nonlinear_map`, and
`est_der_rangeeq` carry the standing hypothesis `1 ≤ p` from `\eqref{dnlw}` (line 105),
which is a standing assumption of the paper.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2302_12092

/-! ### 1. Nonlinear Range Operator and Bound at Zero -/
section NonlinearMap
/-- Time-derivative input `∂_t (ρ cos(t) sin(x) + v)` in `WaveX (s - 1)`. -/
def rangeInput (s ρ : ℝ) (v : WaveV s) : WaveX (s - 1) :=
  waveDt s (ρ • cosSinMode s 1 1 + waveVToX s v)

theorem rangeInput_def (s ρ : ℝ) (v : WaveV s) :
    rangeInput s ρ v = waveDt s (ρ • cosSinMode s 1 1 + waveVToX s v) := rfl

@[simp] theorem rangeInput_eq (s ρ : ℝ) (v : WaveV s) :
    rangeInput s ρ v =
      (-ρ) • sinSinMode (s - 1) 1 1 + waveVToX (s - 1) (waveDtV s v) := by
  rw [rangeInput_def, map_add, map_smul, waveDt_cosSinMode, Int.cast_one, neg_smul, one_smul,
    smul_neg, neg_smul, waveVToX_waveDtV]

theorem rangeInput_zero (s ρ : ℝ) :
    rangeInput s ρ 0 = (-ρ) • sinSinMode (s - 1) 1 1 := by
  simp [rangeInput_eq]

theorem rangeInput_sub (s ρ : ℝ) (v w : WaveV s) :
    rangeInput s ρ v - rangeInput s ρ w = waveVToX (s - 1) (waveDtV s (v - w)) := by
  simp only [rangeInput_eq, map_sub]
  abel

/-- Uniform upper bound `‖sinSinMode (s - 1) 1 1‖ ≤ ‖sinSinMode (k₀ + 19) 1 1‖` for
`s ≤ k₀ + 20`. -/
theorem norm_sinSinMode_sub_one_le {k₀ : ℕ} {s : ℝ} (hs1 : s ≤ (k₀ : ℝ) + 20) :
    ‖sinSinMode (s - 1) 1 1‖ ≤ ‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ := by
  rw [← waveXInclusion_sinSinMode (by linarith : s - 1 ≤ (k₀ : ℝ) + 19) 1 1]
  exact norm_waveXInclusion_le _ _

/-- Contraction bound `‖rangeInput s ρ v - rangeInput s ρ w‖ ≤ ‖v - w‖`. -/
theorem norm_rangeInput_sub_le (s ρ : ℝ) (v w : WaveV s) :
    ‖rangeInput s ρ v - rangeInput s ρ w‖ ≤ ‖v - w‖ := by
  rw [rangeInput_sub, norm_waveVToX]
  exact norm_waveDtV_le s (v - w)

/-- Pointwise bound on `rangeInput s ρ v` for `0 ≤ ρ` and `s ≤ k₀ + 20`. -/
theorem norm_rangeInput_le {k₀ : ℕ} {s ρ : ℝ} (hs1 : s ≤ (k₀ : ℝ) + 20) (hρ : 0 ≤ ρ)
    (v : WaveV s) :
    ‖rangeInput s ρ v‖ ≤ ρ * ‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + ‖v‖ := by
  rw [rangeInput_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hρ]
    exact mul_le_mul_of_nonneg_left (norm_sinSinMode_sub_one_le hs1) hρ
  · rw [norm_waveVToX]
    exact norm_waveDtV_le s v

/-- Nonlinear projected source term `ω^{2p+1} Π_{V^{s-1}} (∂_t [ρ cos(t) sin(x) + v])^{2p+1}`
in `WaveV (s - 1)` for `2 < s`. -/
def rangeNonlin {s : ℝ} (hs : 2 < s) (p : ℕ) (ω ρ : ℝ) (v : WaveV s) : WaveV (s - 1) :=
  (ω ^ (2 * p + 1)) • projV (s - 1)
    (waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
      (rangeInput s ρ v))
theorem rangeNonlin_def {s : ℝ} (hs : 2 < s) (p : ℕ) (ω ρ : ℝ) (v : WaveV s) :
    rangeNonlin hs p ω ρ v = (ω ^ (2 * p + 1)) • projV (s - 1)
      (waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
        (rangeInput s ρ v)) := rfl

@[simp] theorem rangeNonlin_zero {s : ℝ} (hs : 2 < s) (p : ℕ) (ω ρ : ℝ) :
    rangeNonlin hs p ω ρ 0 = (-(ω ^ (2 * p + 1) * ρ ^ (2 * p + 1))) • projV (s - 1)
      (waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
        (sinSinMode (s - 1) 1 1)) := by
  rw [rangeNonlin_def, rangeInput_zero, waveOddPow_real_smul, (odd_two_mul_add_one p).neg_pow,
    map_smul, smul_smul]
  ring_nf

/-- High-spatial-frequency vanishing at `v = 0` for `kpVal p ≤ K`. -/
theorem projSpatialGt_rangeNonlin_zero {s : ℝ} (hs : 2 < s) (p : ℕ) {K : ℕ}
    (hK : kpVal p ≤ K) (ω ρ : ℝ) :
    projSpatialGt K (s - 1) (rangeNonlin hs p ω ρ 0) = 0 := by
  rw [rangeNonlin_zero, map_smul,
    projSpatialGt_projV_waveOddPow_sinSin (by linarith : 1 < s - 1) p hK, smul_zero]

private lemma omega_pos_and_le {m ω W₀ W₁ : ℝ} (hW₀ : 0 < W₀) (hW₁_lt : W₁ ^ 2 < m + 2)
    (hω0 : W₀ ≤ ω) (hω1 : ω ≤ W₁) : 0 < ω ∧ ω ≤ Real.sqrt (m + 2) := by
  have hω_pos : 0 < ω := lt_of_lt_of_le hW₀ hω0
  have hω_sq : ω ^ 2 < m + 2 := (pow_le_pow_left₀ hω_pos.le hω1 2).trans_lt hW₁_lt
  exact ⟨hω_pos, Real.le_sqrt_of_sq_le hω_sq.le⟩

private lemma norm_rangeNonlin_zero_le {m ω W₀ W₁ ρ s : ℝ} {p k₀ : ℕ}
    (hW₀ : 0 < W₀) (hW₁_lt : W₁ ^ 2 < m + 2) (hω0 : W₀ ≤ ω) (hω1 : ω ≤ W₁)
    (hρ : 0 ≤ ρ) (hk₀ : 2 ≤ k₀) (hs0 : (k₀ : ℝ) + 10 ≤ s) (hs1 : s ≤ (k₀ : ℝ) + 20)
    (hs : 2 < s) :
    ‖rangeNonlin hs p ω ρ 0‖ ≤
      (Real.sqrt (m + 2) ^ (2 * p + 1) * waveAlgBound k₀ ^ (2 * p) *
        ‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ ^ (2 * p + 1)) * ρ ^ (2 * p + 1) := by
  obtain ⟨hω_pos, hω_le⟩ := omega_pos_and_le hW₀ hW₁_lt hω0 hω1
  rw [rangeNonlin_zero, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (mul_nonneg (pow_nonneg hω_pos.le _) (pow_nonneg hρ _))]
  have hpj := norm_projV_le (s - 1)
    (waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
      (sinSinMode (s - 1) 1 1))
  have hpow := norm_waveOddPow_le (by linarith : 1 < s - 1) (2 * p + 1)
    (odd_two_mul_add_one p) (sinSinMode (s - 1) 1 1)
  rw [Nat.add_sub_cancel] at hpow
  have halg : PeriodicBox.algConst box2PiLen (s - 1) ≤ waveAlgBound k₀ :=
    algConst_sub_one_le_waveAlgBound hk₀ hs0 hs1
  have hsin := norm_sinSinMode_sub_one_le hs1
  have hnorm : ‖projV (s - 1) (waveOddPow (by linarith : 1 < s - 1) (2 * p + 1)
      (odd_two_mul_add_one p) (sinSinMode (s - 1) 1 1))‖ ≤
      waveAlgBound k₀ ^ (2 * p) * ‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ ^ (2 * p + 1) := by
    refine hpj.trans (hpow.trans ?_)
    have hnn := PeriodicBox.algConst_nonneg box2PiLen (s - 1)
    have hawb := (waveAlgBound_pos k₀).le
    gcongr
  have hωp : ω ^ (2 * p + 1) ≤ Real.sqrt (m + 2) ^ (2 * p + 1) :=
    pow_le_pow_left₀ hω_pos.le hω_le _
  calc ω ^ (2 * p + 1) * ρ ^ (2 * p + 1) *
        ‖projV (s - 1) (waveOddPow _ (2 * p + 1) _ (sinSinMode (s - 1) 1 1))‖
      ≤ Real.sqrt (m + 2) ^ (2 * p + 1) * ρ ^ (2 * p + 1) *
          (waveAlgBound k₀ ^ (2 * p) * ‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ ^ (2 * p + 1)) := by
        have : 0 ≤ ρ ^ (2 * p + 1) := pow_nonneg hρ _
        gcongr
    _ = (Real.sqrt (m + 2) ^ (2 * p + 1) * waveAlgBound k₀ ^ (2 * p) *
          ‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ ^ (2 * p + 1)) * ρ ^ (2 * p + 1) := by ring

/-- Nonlinear range map `\mathcal{A}(v) = L_{ω, α}^{-1} Π_{V^{s-1}} ω^{2p+1}
(∂_t [ρ cos(t) sin(x) + v])^{2p+1}` on `WaveV s`. -/
def rangeMap (m ω α s : ℝ) (hs : 2 < s) (p : ℕ) (ρ : ℝ) (v : WaveV s) : WaveV s :=
  linWaveInvPred m ω α s (rangeNonlin hs p ω ρ v)
theorem rangeMap_def (m ω α s : ℝ) (hs : 2 < s) (p : ℕ) (ρ : ℝ) (v : WaveV s) :
    rangeMap m ω α s hs p ρ v = linWaveInvPred m ω α s (rangeNonlin hs p ω ρ v) := rfl

/-- Right-inverse PDE identity `L_{ω, α}(\mathcal{A}(v)) = ι(rangeNonlin v)`. -/
theorem linWaveOpV_rangeMap {m ω α s : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α)
    (hs : 2 < s) (p : ℕ) (ρ : ℝ) (v : WaveV s) :
    linWaveOpV m ω α s (rangeMap m ω α s hs p ρ v) =
      waveVInclusion (by linarith : s - 3 ≤ s - 1) (rangeNonlin hs p ω ρ v) :=
  linWaveOpV_linWaveInvPred hm hω hα s (rangeNonlin hs p ω ρ v)

/-- Zero estimate `\Vert \mathcal{A}(0) \Vert_{V^s} \le C(p, m, k₀) \rho^{2p + 1}` for
irrational `m > 0`, `2 ≤ k₀`, `0 < α`, `0 ≤ ρ`, `s ∈ [k₀ + 10, k₀ + 20]`, and `ω ∈ [W₀, W₁]`
narrowly straddling `√(1 + m)`. -/
theorem nonlinear_zero {m : ℝ} (hm : 0 < m) (hm_irr : Irrational m) (p k₀ : ℕ) (hk₀ : 2 ≤ k₀) :
    ∃ δ > 0, ∃ C > 0, ∀ {ω W₀ W₁ α ρ s : ℝ},
      0 < W₀ → 1 < W₀ ^ 2 → W₀ ^ 2 < 1 + m → 1 + m < W₁ ^ 2 → W₁ ^ 2 < m + 2 →
      W₁ ^ 2 - W₀ ^ 2 < δ → W₀ ≤ ω → ω ≤ W₁ → 0 < α → 0 ≤ ρ →
      (k₀ : ℝ) + 10 ≤ s → s ≤ (k₀ : ℝ) + 20 →
      ∀ hs : 2 < s, ‖rangeMap m ω α s hs p ρ 0‖ ≤ C * ρ ^ (2 * p + 1) := by
  obtain ⟨δ, hδ_pos, C₀, hC₀_pos, hsm⟩ := small_inv_lemma hm hm_irr (kpVal p)
  have hawb := (waveAlgBound_pos k₀).le
  let B : ℝ := Real.sqrt (m + 2) ^ (2 * p + 1) * waveAlgBound k₀ ^ (2 * p) *
    ‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ ^ (2 * p + 1)
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨δ, hδ_pos, C₀ * B + 1, by positivity, ?_⟩
  intro ω W₀ W₁ α ρ s hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ hω0 hω1 hα hρ hs0 hs1 hs
  rw [rangeMap_def, linWaveInvPred_def, ContinuousLinearMap.comp_apply]
  have hsplit : rangeNonlin hs p ω ρ 0 = projSpatialLe (kpVal p) (s - 1) (rangeNonlin hs p ω ρ 0) +
      projSpatialGt (kpVal p) (s - 1) (rangeNonlin hs p ω ρ 0) :=
    (projSpatialLe_add_projSpatialGt (kpVal p) (s - 1) _).symm
  have hzero : projSpatialGt (kpVal p) (s - 1) (rangeNonlin hs p ω ρ 0) = 0 :=
    projSpatialGt_rangeNonlin_zero hs p le_rfl ω ρ
  have hincl : ‖waveVInclusion (by linarith : s ≤ (s - 1) + 1)
      (linWaveInv m ω α (s - 1) (rangeNonlin hs p ω ρ 0))‖ ≤
      ‖linWaveInv m ω α (s - 1) (rangeNonlin hs p ω ρ 0)‖ :=
    norm_waveVInclusion_le _ _
  have hinv_eq : linWaveInv m ω α (s - 1) (rangeNonlin hs p ω ρ 0) =
      linWaveInv m ω α (s - 1) (projSpatialLe (kpVal p) (s - 1) (rangeNonlin hs p ω ρ 0)) := by
    conv_lhs => rw [hsplit, hzero, add_zero]
  have hsm_le := hsm (s - 1) hW₀ hW₀_gt hW₀_sq hW₁_sq hδ hω0 hω1 hα (rangeNonlin hs p ω ρ 0)
  have hle_nl := norm_projSpatialLe_le (kpVal p) (s - 1) (rangeNonlin hs p ω ρ 0)
  have hnl := norm_rangeNonlin_zero_le (p := p) hW₀ hW₁_lt hω0 hω1 hρ hk₀ hs0 hs1 hs
  calc ‖waveVInclusion (by linarith : s ≤ (s - 1) + 1)
        (linWaveInv m ω α (s - 1) (rangeNonlin hs p ω ρ 0))‖
      ≤ ‖linWaveInv m ω α (s - 1) (rangeNonlin hs p ω ρ 0)‖ := hincl
    _ = ‖linWaveInv m ω α (s - 1) (projSpatialLe (kpVal p) (s - 1) (rangeNonlin hs p ω ρ 0))‖ :=
        congrArg norm hinv_eq
    _ ≤ C₀ * ‖projSpatialLe (kpVal p) (s - 1) (rangeNonlin hs p ω ρ 0)‖ := hsm_le
    _ ≤ C₀ * ‖rangeNonlin hs p ω ρ 0‖ := mul_le_mul_of_nonneg_left hle_nl hC₀_pos.le
    _ ≤ C₀ * (B * ρ ^ (2 * p + 1)) := mul_le_mul_of_nonneg_left hnl hC₀_pos.le
    _ ≤ (C₀ * B + 1) * ρ ^ (2 * p + 1) := by
        have h1 : C₀ * (B * ρ ^ (2 * p + 1)) = (C₀ * B) * ρ ^ (2 * p + 1) := by ring
        have hρp : 0 ≤ ρ ^ (2 * p + 1) := pow_nonneg hρ _
        rw [h1]; gcongr; linarith

end NonlinearMap

/-! ### 2. Contraction Ball, Contraction Estimate, and Range Fixed Point -/
section ContractionAndFixedPoint
/-- Closed contraction ball `\mathscr{B}_{V^s}(0, \rho^{2p + 1/2})` in `WaveV s`. -/
def rangeBall (s : ℝ) (p : ℕ) (ρ : ℝ) : Set (WaveV s) :=
  Metric.closedBall (0 : WaveV s) (ρ ^ (2 * p) * Real.sqrt ρ)
theorem rangeBall_def (s : ℝ) (p : ℕ) (ρ : ℝ) :
    rangeBall s p ρ = Metric.closedBall (0 : WaveV s) (ρ ^ (2 * p) * Real.sqrt ρ) := rfl

@[simp] theorem mem_rangeBall_iff {s : ℝ} {p : ℕ} {ρ : ℝ} {v : WaveV s} :
    v ∈ rangeBall s p ρ ↔ ‖v‖ ≤ ρ ^ (2 * p) * Real.sqrt ρ := by
  simp [rangeBall_def, Metric.mem_closedBall, dist_zero_right]

private lemma norm_le_rho_of_mem_rangeBall {s : ℝ} {p : ℕ} {ρ : ℝ} (hp : 1 ≤ p) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) {v : WaveV s} (hv : v ∈ rangeBall s p ρ) : ‖v‖ ≤ ρ := by
  rw [mem_rangeBall_iff] at hv
  have hsqrt : Real.sqrt ρ ≤ 1 := Real.sqrt_le_one.2 hρ1
  have h2p : ρ ^ (2 * p) ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0 hρ1 (by omega)
  rw [pow_one] at h2p
  exact hv.trans ((mul_le_mul h2p hsqrt (Real.sqrt_nonneg _) hρ0).trans_eq (mul_one ρ))

private lemma norm_linWaveInvPred_band_le {m ω α W₀ ρ s C₀ : ℝ} {p K : ℕ}
    (hm : 0 < m) (hW₀ : 0 < W₀) (hW₀_gt : 1 < W₀ ^ 2) (hω0 : W₀ ≤ ω) (hρ0 : 0 < ρ)
    (hK : 1 ≤ K) (hα : W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 ≤ α) (hC₀ : 0 ≤ C₀)
    (w : WaveV (s - 1))
    (hsm : ‖linWaveInv m ω α (s - 1) (projSpatialLe K (s - 1) w)‖ ≤
      C₀ * ‖projSpatialLe K (s - 1) w‖) :
    ‖linWaveInvPred m ω α s w‖ ≤
      (C₀ + (4 * Real.sqrt 5 / thetaNorm p) * (1 / ((K : ℝ) ^ 2 * ρ ^ (2 * p)) + 2)) * ‖w‖ := by
  rw [linWaveInvPred_def, ContinuousLinearMap.comp_apply]
  refine (norm_waveVInclusion_le _ _).trans ?_
  have hsp : w = projSpatialLe K (s - 1) w + projSpatialGt K (s - 1) w :=
    (projSpatialLe_add_projSpatialGt K (s - 1) w).symm
  have hadd : linWaveInv m ω α (s - 1) w =
      linWaveInv m ω α (s - 1) (projSpatialLe K (s - 1) w) +
        linWaveInv m ω α (s - 1) (projSpatialGt K (s - 1) w) := by
    conv_lhs => rw [hsp, map_add]
  have hgt := invlemma_high hm hW₀ hW₀_gt hω0 hρ0 hK hα (s := s - 1) (K := K) w
  have hle1 : ‖projSpatialLe K (s - 1) w‖ ≤ ‖w‖ := norm_projSpatialLe_le K (s - 1) w
  have hgt1 : ‖projSpatialGt K (s - 1) w‖ ≤ ‖w‖ := norm_projSpatialGt_le K (s - 1) w
  have hθ : 0 < thetaNorm p := thetaNorm_pos p
  calc ‖linWaveInv m ω α (s - 1) w‖
      ≤ ‖linWaveInv m ω α (s - 1) (projSpatialLe K (s - 1) w)‖ +
          ‖linWaveInv m ω α (s - 1) (projSpatialGt K (s - 1) w)‖ := hadd ▸ norm_add_le _ _
    _ ≤ C₀ * ‖projSpatialLe K (s - 1) w‖ +
          (4 * Real.sqrt 5 / thetaNorm p) * (1 / ((K : ℝ) ^ 2 * ρ ^ (2 * p)) + 2) *
            ‖projSpatialGt K (s - 1) w‖ := add_le_add hsm hgt
    _ ≤ C₀ * ‖w‖ +
          (4 * Real.sqrt 5 / thetaNorm p) * (1 / ((K : ℝ) ^ 2 * ρ ^ (2 * p)) + 2) * ‖w‖ := by
        gcongr
    _ = (C₀ + (4 * Real.sqrt 5 / thetaNorm p) *
          (1 / ((K : ℝ) ^ 2 * ρ ^ (2 * p)) + 2)) * ‖w‖ := by ring

/-- Continuous linear directional derivative operator
`du ↦ (n : ℝ) • u ^ (n - 1) * du` on `WaveX s` (`1 < s`, `Odd n`). -/
def waveOddPowDerivCLM {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n) (u : WaveX s) :
    WaveX s →L[ℝ] WaveX s :=
  LinearMap.mkContinuous
    { toFun := waveOddPowDerivTerm hs n hn u
      map_add' := fun a b ↦ Subtype.ext <| by
        simp only [waveOddPowDerivTerm_coe, Submodule.coe_add]
        rw [PeriodicBox.mul_add, smul_add]
      map_smul' := fun c a ↦ Subtype.ext <| by
        simp only [waveOddPowDerivTerm_coe, SetLike.val_smul, RingHom.id_apply,
          ← Complex.coe_smul]
        rw [PeriodicBox.mul_smul, smul_comm] }
    ((n : ℝ) * PeriodicBox.algConst box2PiLen s ^ (n - 1) * ‖u‖ ^ (n - 1))
    fun du ↦ norm_waveOddPowDerivTerm_le hs n hn u du
@[simp] theorem waveOddPowDerivCLM_apply {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : Odd n)
    (u du : WaveX s) :
    waveOddPowDerivCLM hs n hn u du = waveOddPowDerivTerm hs n hn u du := rfl

/-- Fréchet derivative `D_v \mathcal{A}(v) : WaveV s →L[ℝ] WaveV s` of the range map (`2 < s`). -/
def rangeDerivV (m ω α s : ℝ) (hs : 2 < s) (p : ℕ) (ρ : ℝ) (v : WaveV s) :
    WaveV s →L[ℝ] WaveV s :=
  (linWaveInvPred m ω α s).comp <|
    (ω ^ (2 * p + 1)) • ((projV (s - 1)).comp
      ((waveOddPowDerivCLM (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
        (rangeInput s ρ v)).comp ((waveVToX (s - 1)).comp (waveDtV s))))
@[simp] theorem rangeDerivV_apply (m ω α s : ℝ) (hs : 2 < s) (p : ℕ) (ρ : ℝ)
    (v ζ : WaveV s) :
    rangeDerivV m ω α s hs p ρ v ζ = linWaveInvPred m ω α s
      ((ω ^ (2 * p + 1)) • projV (s - 1) (waveOddPowDerivTerm (by linarith : 1 < s - 1)
        (2 * p + 1) (odd_two_mul_add_one p) (rangeInput s ρ v)
        (waveVToX (s - 1) (waveDtV s ζ)))) := rfl

private lemma norm_rangeInput_ball_le {k₀ p : ℕ} {s ρ : ℝ} (hp : 1 ≤ p) (hs1 : s ≤ (k₀ : ℝ) + 20)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {v : WaveV s} (hv : v ∈ rangeBall s p ρ) :
    ‖rangeInput s ρ v‖ ≤ (‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) * ρ := by
  have hv1 := norm_le_rho_of_mem_rangeBall hp hρ0 hρ1 hv
  have hv2 := norm_rangeInput_le hs1 hρ0 v
  linarith

private lemma norm_rangeNonlin_sub_ball_le {m ω W₀ W₁ ρ s : ℝ} {p k₀ : ℕ}
    (hp : 1 ≤ p) (hk₀ : 2 ≤ k₀) (hW₀ : 0 < W₀) (hW₁_lt : W₁ ^ 2 < m + 2)
    (hω0 : W₀ ≤ ω) (hω1 : ω ≤ W₁) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hs0 : (k₀ : ℝ) + 10 ≤ s) (hs1 : s ≤ (k₀ : ℝ) + 20) (hs : 2 < s)
    {v w : WaveV s} (hv : v ∈ rangeBall s p ρ) (hw : w ∈ rangeBall s p ρ) :
    ‖rangeNonlin hs p ω ρ v - rangeNonlin hs p ω ρ w‖ ≤
      (Real.sqrt (m + 2) ^ (2 * p + 1) * (2 * p + 1 : ℝ) * waveAlgBound k₀ ^ (2 * p) *
        (‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) ^ (2 * p)) * ρ ^ (2 * p) * ‖v - w‖ := by
  obtain ⟨hω_pos, hω_le⟩ := omega_pos_and_le hW₀ hW₁_lt hω0 hω1
  rw [rangeNonlin_def, rangeNonlin_def, ← smul_sub, ← map_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hω_pos.le _)]
  have hpj := norm_projV_le (s - 1)
    (waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p) (rangeInput s ρ v) -
      waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
        (rangeInput s ρ w))
  have hsub := waveOddPow_sub_bound (by linarith : 1 < s - 1) (2 * p + 1)
    (odd_two_mul_add_one p) (rangeInput s ρ v) (rangeInput s ρ w)
  rw [Nat.add_sub_cancel] at hsub
  have hin1 := norm_rangeInput_ball_le hp hs1 hρ0 hρ1 hv
  have hin2 := norm_rangeInput_ball_le hp hs1 hρ0 hρ1 hw
  have hmax : max ‖rangeInput s ρ v‖ ‖rangeInput s ρ w‖ ≤
      (‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) * ρ := max_le hin1 hin2
  have hdif := norm_rangeInput_sub_le s ρ v w
  have halg := algConst_sub_one_le_waveAlgBound hk₀ hs0 hs1
  have halg_nn := PeriodicBox.algConst_nonneg box2PiLen (s - 1)
  have hawb := (waveAlgBound_pos k₀).le
  have hsin_nn : 0 ≤ (‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) * ρ := by positivity
  have h2p_nn : (0 : ℝ) ≤ (2 * p + 1 : ℕ) := Nat.cast_nonneg _
  have hωp : ω ^ (2 * p + 1) ≤ Real.sqrt (m + 2) ^ (2 * p + 1) :=
    pow_le_pow_left₀ hω_pos.le hω_le _
  calc ω ^ (2 * p + 1) * ‖projV (s - 1) _‖
      ≤ ω ^ (2 * p + 1) * ‖waveOddPow _ (2 * p + 1) _ (rangeInput s ρ v) -
          waveOddPow _ (2 * p + 1) _ (rangeInput s ρ w)‖ :=
        mul_le_mul_of_nonneg_left hpj (pow_nonneg hω_pos.le _)
    _ ≤ Real.sqrt (m + 2) ^ (2 * p + 1) *
          (((2 * p + 1 : ℕ) : ℝ) * waveAlgBound k₀ ^ (2 * p) *
            ((‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) * ρ) ^ (2 * p) * ‖v - w‖) := by
        refine mul_le_mul hωp (hsub.trans ?_) (norm_nonneg _) (by positivity)
        gcongr
    _ = (Real.sqrt (m + 2) ^ (2 * p + 1) * (2 * p + 1 : ℝ) * waveAlgBound k₀ ^ (2 * p) *
          (‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) ^ (2 * p)) * ρ ^ (2 * p) * ‖v - w‖ := by
        rw [mul_pow]; push_cast; ring

private lemma norm_rangeDerivTerm_ball_le {m ω W₀ W₁ ρ s : ℝ} {p k₀ : ℕ}
    (hp : 1 ≤ p) (hk₀ : 2 ≤ k₀) (hW₀ : 0 < W₀) (hW₁_lt : W₁ ^ 2 < m + 2)
    (hω0 : W₀ ≤ ω) (hω1 : ω ≤ W₁) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hs0 : (k₀ : ℝ) + 10 ≤ s) (hs1 : s ≤ (k₀ : ℝ) + 20)
    {v : WaveV s} (hv : v ∈ rangeBall s p ρ) (ζ : WaveV s) :
    ‖(ω ^ (2 * p + 1)) • projV (s - 1) (waveOddPowDerivTerm (by linarith : 1 < s - 1)
        (2 * p + 1) (odd_two_mul_add_one p) (rangeInput s ρ v)
        (waveVToX (s - 1) (waveDtV s ζ)))‖ ≤
      (Real.sqrt (m + 2) ^ (2 * p + 1) * (2 * p + 1 : ℝ) * waveAlgBound k₀ ^ (2 * p) *
        (‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) ^ (2 * p)) * ρ ^ (2 * p) * ‖ζ‖ := by
  obtain ⟨hω_pos, hω_le⟩ := omega_pos_and_le hW₀ hW₁_lt hω0 hω1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hω_pos.le _)]
  have hpj := norm_projV_le (s - 1)
    (waveOddPowDerivTerm (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
      (rangeInput s ρ v) (waveVToX (s - 1) (waveDtV s ζ)))
  have hdt := norm_waveOddPowDerivTerm_le (by linarith : 1 < s - 1) (2 * p + 1)
    (odd_two_mul_add_one p) (rangeInput s ρ v) (waveVToX (s - 1) (waveDtV s ζ))
  rw [Nat.add_sub_cancel, norm_waveVToX] at hdt
  have hin := norm_rangeInput_ball_le hp hs1 hρ0 hρ1 hv
  have hζ := norm_waveDtV_le s ζ
  have halg := algConst_sub_one_le_waveAlgBound hk₀ hs0 hs1
  have halg_nn := PeriodicBox.algConst_nonneg box2PiLen (s - 1)
  have hawb := (waveAlgBound_pos k₀).le
  have hsin_nn : 0 ≤ (‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) * ρ := by positivity
  have h2p_nn : (0 : ℝ) ≤ (2 * p + 1 : ℕ) := Nat.cast_nonneg _
  have hωp : ω ^ (2 * p + 1) ≤ Real.sqrt (m + 2) ^ (2 * p + 1) :=
    pow_le_pow_left₀ hω_pos.le hω_le _
  calc ω ^ (2 * p + 1) * ‖projV (s - 1) _‖
      ≤ ω ^ (2 * p + 1) * ‖waveOddPowDerivTerm _ (2 * p + 1) _ (rangeInput s ρ v)
          (waveVToX (s - 1) (waveDtV s ζ))‖ :=
        mul_le_mul_of_nonneg_left hpj (pow_nonneg hω_pos.le _)
    _ ≤ Real.sqrt (m + 2) ^ (2 * p + 1) *
          (((2 * p + 1 : ℕ) : ℝ) * waveAlgBound k₀ ^ (2 * p) *
            ((‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) * ρ) ^ (2 * p) * ‖ζ‖) := by
        refine mul_le_mul hωp (hdt.trans ?_) (norm_nonneg _) (by positivity)
        gcongr
    _ = (Real.sqrt (m + 2) ^ (2 * p + 1) * (2 * p + 1 : ℝ) * waveAlgBound k₀ ^ (2 * p) *
          (‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) ^ (2 * p)) * ρ ^ (2 * p) * ‖ζ‖ := by
        rw [mul_pow]; push_cast; ring

/-- Self-mapping and contraction estimate on `rangeBall s p ρ` for irrational `m > 0`, `1 ≤ p`,
`2 ≤ k₀`, `s ∈ [k₀ + 10, k₀ + 20]`, narrow `[W₀, W₁]` around `√(1 + m)`, small `0 < ρ < M`, and
`W₀^{2p} thetaNorm p ρ^{2p} / 4 ≤ α`. -/
theorem contraction {m : ℝ} (hm : 0 < m) (hm_irr : Irrational m) {p k₀ : ℕ} (hp : 1 ≤ p)
    (hk₀ : 2 ≤ k₀) :
    ∃ δ > 0, ∃ M > 0, M ≤ 1 ∧ ∀ {ω W₀ W₁ α ρ s : ℝ},
      0 < W₀ → 1 < W₀ ^ 2 → W₀ ^ 2 < 1 + m → 1 + m < W₁ ^ 2 → W₁ ^ 2 < m + 2 →
      W₁ ^ 2 - W₀ ^ 2 < δ → W₀ ≤ ω → ω ≤ W₁ → 0 < ρ → ρ < M →
      W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 ≤ α →
      (k₀ : ℝ) + 10 ≤ s → s ≤ (k₀ : ℝ) + 20 →
      ∀ hs : 2 < s,
        MapsTo (rangeMap m ω α s hs p ρ) (rangeBall s p ρ) (rangeBall s p ρ) ∧
        (∀ v ∈ rangeBall s p ρ, ∀ w ∈ rangeBall s p ρ,
          ‖rangeMap m ω α s hs p ρ v - rangeMap m ω α s hs p ρ w‖ ≤ (1 / 2 : ℝ) * ‖v - w‖) ∧
        (∀ v ∈ rangeBall s p ρ, ‖rangeDerivV m ω α s hs p ρ v‖ ≤ 1 / 2) := by
  let c₁ : ℝ := 4 * Real.sqrt 5 / thetaNorm p
  have hθ : 0 < thetaNorm p := thetaNorm_pos p
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  let Cnl : ℝ := Real.sqrt (m + 2) ^ (2 * p + 1) * (2 * p + 1 : ℝ) * waveAlgBound k₀ ^ (2 * p) *
    (‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) ^ (2 * p)
  have hCnl : 0 < Cnl := by
    have ha := waveAlgBound_pos k₀
    have hs : 0 ≤ ‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ := norm_nonneg _
    dsimp [Cnl]; positivity
  let K : ℕ := Nat.ceil (Real.sqrt (4 * c₁ * Cnl)) + 1
  have hK : 1 ≤ K := by omega
  have hK_sq : 4 * c₁ * Cnl ≤ (K : ℝ) ^ 2 := by
    have h1 : Real.sqrt (4 * c₁ * Cnl) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hK_bd : c₁ * Cnl / (K : ℝ) ^ 2 ≤ 1 / 4 := by
    have hKp : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hKp (by norm_num)]; linarith
  obtain ⟨δ₀, hδ₀, C₀, hC₀, hzero⟩ := nonlinear_zero hm hm_irr p k₀ hk₀
  obtain ⟨δ₁, hδ₁, C_le, hC_le, hsm⟩ := small_inv_lemma hm hm_irr K
  let Blip : ℝ := (C_le + 2 * c₁) * Cnl
  have hBlip : 0 < Blip := by positivity
  let M : ℝ := min 1 (min (1 / (4 * (Blip + 1))) (1 / (2 * (C₀ + 1)) ^ 2))
  have hM : 0 < M := by dsimp [M]; positivity
  have hM1 : M ≤ 1 := min_le_left _ _
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, M, hM, hM1, ?_⟩
  intro ω W₀ W₁ α ρ s hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ hω0 hω1 hρ0 hρM hα hs0 hs1 hs
  have hρ1 : ρ ≤ 1 := (hρM.trans_le hM1).le
  have hδ_0 : W₁ ^ 2 - W₀ ^ 2 < δ₀ := hδ.trans_le (min_le_left _ _)
  have hδ_1 : W₁ ^ 2 - W₀ ^ 2 < δ₁ := hδ.trans_le (min_le_right _ _)
  have hα_pos : 0 < α := lt_of_lt_of_le (by
    have := pow_pos hW₀ (2 * p)
    have := pow_pos hρ0 (2 * p)
    positivity) hα
  have hband_factor : (C_le + c₁ * (1 / ((K : ℝ) ^ 2 * ρ ^ (2 * p)) + 2)) *
      (Cnl * ρ ^ (2 * p)) ≤ 1 / 2 := by
    have hM_lip : ρ ^ (2 * p) ≤ 1 / (4 * (Blip + 1)) := by
      have h2p : ρ ^ (2 * p) ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
      rw [pow_one] at h2p
      exact h2p.trans (hρM.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hB : Blip * ρ ^ (2 * p) ≤ 1 / 4 := by
      have h1 : Blip * ρ ^ (2 * p) ≤ Blip * (1 / (4 * (Blip + 1))) :=
        mul_le_mul_of_nonneg_left hM_lip hBlip.le
      refine h1.trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have heq : (C_le + c₁ * (1 / ((K : ℝ) ^ 2 * ρ ^ (2 * p)) + 2)) * (Cnl * ρ ^ (2 * p)) =
        c₁ * Cnl / (K : ℝ) ^ 2 + Blip * ρ ^ (2 * p) := by
      dsimp [Blip]
      field_simp [(pow_pos hρ0 (2 * p)).ne']
      ring
    rw [heq]
    linarith
  have hlip : ∀ v ∈ rangeBall s p ρ, ∀ w ∈ rangeBall s p ρ,
      ‖rangeMap m ω α s hs p ρ v - rangeMap m ω α s hs p ρ w‖ ≤ (1 / 2 : ℝ) * ‖v - w‖ := by
    intro v hv w hw
    rw [rangeMap_def, rangeMap_def, ← map_sub]
    let dnl := rangeNonlin hs p ω ρ v - rangeNonlin hs p ω ρ w
    have hinv := norm_linWaveInvPred_band_le (K := K) (C₀ := C_le) hm hW₀ hW₀_gt hω0 hρ0 hK
      hα hC_le.le dnl (hsm (s - 1) hW₀ hW₀_gt hW₀_sq hW₁_sq hδ_1 hω0 hω1 hα_pos dnl)
    have hnl := norm_rangeNonlin_sub_ball_le (m := m) (W₀ := W₀) (W₁ := W₁) (p := p) (k₀ := k₀)
      hp hk₀ hW₀ hW₁_lt hω0 hω1 hρ0.le hρ1 hs0 hs1 hs hv hw
    dsimp only [Cnl, c₁] at hband_factor ⊢
    calc ‖linWaveInvPred m ω α s (rangeNonlin hs p ω ρ v - rangeNonlin hs p ω ρ w)‖
        ≤ (C_le + c₁ * (1 / ((K : ℝ) ^ 2 * ρ ^ (2 * p)) + 2)) * ‖dnl‖ := hinv
      _ ≤ (C_le + c₁ * (1 / ((K : ℝ) ^ 2 * ρ ^ (2 * p)) + 2)) *
            (Cnl * ρ ^ (2 * p) * ‖v - w‖) := mul_le_mul_of_nonneg_left hnl (by positivity)
      _ = ((C_le + c₁ * (1 / ((K : ℝ) ^ 2 * ρ ^ (2 * p)) + 2)) * (Cnl * ρ ^ (2 * p))) *
            ‖v - w‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖v - w‖ := mul_le_mul_of_nonneg_right hband_factor (norm_nonneg _)
  have hmap : MapsTo (rangeMap m ω α s hs p ρ) (rangeBall s p ρ) (rangeBall s p ρ) := by
    intro v hv
    rw [mem_rangeBall_iff]
    have h0mem : (0 : WaveV s) ∈ rangeBall s p ρ := by
      simp only [mem_rangeBall_iff, norm_zero]; positivity
    have hz1 := hlip v hv 0 h0mem
    rw [sub_zero] at hz1
    have hz0 := hzero hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ_0 hω0 hω1 hα_pos hρ0.le hs0 hs1 hs
    have hsqrt_le : Real.sqrt ρ ≤ 1 / (2 * (C₀ + 1)) := by
      have hM_sq : ρ ≤ (1 / (2 * (C₀ + 1))) ^ 2 := by
        rw [one_div, inv_pow, ← one_div]
        exact hρM.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      exact (Real.sqrt_le_sqrt hM_sq).trans_eq (Real.sqrt_sq (by positivity))
    have hC₀_sqrt : C₀ * Real.sqrt ρ ≤ 1 / 2 := by
      have h1 : C₀ * Real.sqrt ρ ≤ C₀ * (1 / (2 * (C₀ + 1))) :=
        mul_le_mul_of_nonneg_left hsqrt_le hC₀.le
      refine h1.trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hz0' : C₀ * ρ ^ (2 * p + 1) ≤ (1 / 2 : ℝ) * (ρ ^ (2 * p) * Real.sqrt ρ) := by
      have hpow : ρ ^ (2 * p + 1) = ρ ^ (2 * p) * (Real.sqrt ρ * Real.sqrt ρ) := by
        rw [Real.mul_self_sqrt hρ0.le, pow_succ]
      rw [hpow]
      calc C₀ * (ρ ^ (2 * p) * (Real.sqrt ρ * Real.sqrt ρ))
          = (C₀ * Real.sqrt ρ) * (ρ ^ (2 * p) * Real.sqrt ρ) := by ring
        _ ≤ (1 / 2 : ℝ) * (ρ ^ (2 * p) * Real.sqrt ρ) :=
            mul_le_mul_of_nonneg_right hC₀_sqrt (by positivity)
    rw [mem_rangeBall_iff] at hv
    calc ‖rangeMap m ω α s hs p ρ v‖
        = ‖(rangeMap m ω α s hs p ρ v - rangeMap m ω α s hs p ρ 0) +
            rangeMap m ω α s hs p ρ 0‖ := by congr 1; abel
      _ ≤ ‖rangeMap m ω α s hs p ρ v - rangeMap m ω α s hs p ρ 0‖ +
            ‖rangeMap m ω α s hs p ρ 0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖v‖ + C₀ * ρ ^ (2 * p + 1) := add_le_add hz1 hz0
      _ ≤ (1 / 2 : ℝ) * (ρ ^ (2 * p) * Real.sqrt ρ) +
            (1 / 2 : ℝ) * (ρ ^ (2 * p) * Real.sqrt ρ) := by gcongr
      _ = ρ ^ (2 * p) * Real.sqrt ρ := by ring
  have hder : ∀ v ∈ rangeBall s p ρ, ‖rangeDerivV m ω α s hs p ρ v‖ ≤ 1 / 2 := by
    intro v hv
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun ζ ↦ ?_
    rw [rangeDerivV_apply]
    let dterm : WaveV (s - 1) := (ω ^ (2 * p + 1)) • projV (s - 1)
      (waveOddPowDerivTerm (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
        (rangeInput s ρ v) (waveVToX (s - 1) (waveDtV s ζ)))
    have hinv := norm_linWaveInvPred_band_le (K := K) (C₀ := C_le) hm hW₀ hW₀_gt hω0 hρ0 hK
      hα hC_le.le dterm (hsm (s - 1) hW₀ hW₀_gt hW₀_sq hW₁_sq hδ_1 hω0 hω1 hα_pos dterm)
    have hdt := norm_rangeDerivTerm_ball_le (m := m) (W₀ := W₀) (W₁ := W₁) (p := p) (k₀ := k₀)
      hp hk₀ hW₀ hW₁_lt hω0 hω1 hρ0.le hρ1 hs0 hs1 hv ζ
    dsimp only [Cnl, c₁] at hband_factor ⊢
    calc ‖linWaveInvPred m ω α s dterm‖
        ≤ (C_le + c₁ * (1 / ((K : ℝ) ^ 2 * ρ ^ (2 * p)) + 2)) * ‖dterm‖ := hinv
      _ ≤ (C_le + c₁ * (1 / ((K : ℝ) ^ 2 * ρ ^ (2 * p)) + 2)) * (Cnl * ρ ^ (2 * p) * ‖ζ‖) :=
          mul_le_mul_of_nonneg_left hdt (by positivity)
      _ = ((C_le + c₁ * (1 / ((K : ℝ) ^ 2 * ρ ^ (2 * p)) + 2)) * (Cnl * ρ ^ (2 * p))) *
            ‖ζ‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖ζ‖ := mul_le_mul_of_nonneg_right hband_factor (norm_nonneg _)
  exact ⟨hmap, hlip, hder⟩

/-- Unique fixed point solution `v(ρ, ω, α)` of the Lyapunov--Schmidt range equation in
`rangeBall s p ρ` (equal to `0` when contraction hypotheses do not hold). -/
def rangeSol (m ω α s : ℝ) (hs : 2 < s) (p : ℕ) (ρ : ℝ) : WaveV s := by
  classical
  exact if h : 0 ≤ ρ ∧
      ∃ hmap : MapsTo (rangeMap m ω α s hs p ρ) (rangeBall s p ρ) (rangeBall s p ρ),
        ContractingWith (1 / 2 : NNReal) (hmap.restrict _ _ _) then
    ContractingWith.efixedPoint' (rangeMap m ω α s hs p ρ)
      Metric.isClosed_closedBall.isComplete h.2.choose h.2.choose_spec 0
      (mem_rangeBall_iff.2
        (norm_zero.trans_le (mul_nonneg (pow_nonneg h.1 _) (Real.sqrt_nonneg ρ))))
      (edist_ne_top _ _)
  else 0

private lemma dist_fixedPt_le_of_lip {E : Type*} [NormedAddCommGroup E] {f g : E → E}
    {S : Set E} {v w : E} (hv : v ∈ S) (hw : w ∈ S) (hfv : f v = v) (hgw : g w = w)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) :
    ‖v - w‖ ≤ 2 * ‖f w - g w‖ := by
  have h := calc ‖v - w‖ = ‖f v - g w‖ := by rw [hfv, hgw]
    _ = ‖(f v - f w) + (f w - g w)‖ := by congr 1; abel
    _ ≤ ‖f v - f w‖ + ‖f w - g w‖ := norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * ‖v - w‖ + ‖f w - g w‖ := add_le_add (hlip v hv w hw) le_rfl
  linarith

/-- Specification of `rangeSol`: whenever `rangeMap` is a `1/2`-contraction on `rangeBall s p ρ`
with `0 ≤ ρ`, `rangeSol` lies in `rangeBall s p ρ`, solves `rangeMap ... v = v` uniquely inside
`rangeBall s p ρ`, and solves `L_{ω, α} v = ι(rangeNonlin ... v)`. -/
theorem rangeSol_spec_of_contraction {m ω α s : ℝ} (hs : 2 < s) {p : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hmap : MapsTo (rangeMap m ω α s hs p ρ) (rangeBall s p ρ) (rangeBall s p ρ))
    (hlip : ∀ v ∈ rangeBall s p ρ, ∀ w ∈ rangeBall s p ρ,
      ‖rangeMap m ω α s hs p ρ v - rangeMap m ω α s hs p ρ w‖ ≤ (1 / 2 : ℝ) * ‖v - w‖) :
    rangeSol m ω α s hs p ρ ∈ rangeBall s p ρ ∧
      rangeMap m ω α s hs p ρ (rangeSol m ω α s hs p ρ) = rangeSol m ω α s hs p ρ ∧
      (∀ w ∈ rangeBall s p ρ, rangeMap m ω α s hs p ρ w = w →
        w = rangeSol m ω α s hs p ρ) := by
  classical
  have hcw : ContractingWith (1 / 2 : NNReal) (hmap.restrict _ _ _) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨v, hv⟩ ⟨w, hw⟩ ↦ by
      simpa [Subtype.dist_eq, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
        hlip v hv w hw⟩
  have hcond : 0 ≤ ρ ∧
      ∃ hmap' : MapsTo (rangeMap m ω α s hs p ρ) (rangeBall s p ρ) (rangeBall s p ρ),
        ContractingWith (1 / 2 : NNReal) (hmap'.restrict _ _ _) := ⟨hρ, hmap, hcw⟩
  have hdef : rangeSol m ω α s hs p ρ =
      ContractingWith.efixedPoint' (rangeMap m ω α s hs p ρ)
        Metric.isClosed_closedBall.isComplete hcond.2.choose hcond.2.choose_spec 0
        (mem_rangeBall_iff.2 (norm_zero.trans_le (mul_nonneg (pow_nonneg hρ _)
          (Real.sqrt_nonneg ρ))))
        (edist_ne_top _ _) := by
    dsimp only [rangeSol]; rw [dite_eq_left hcond]
  have hmem : rangeSol m ω α s hs p ρ ∈ rangeBall s p ρ := by
    rw [hdef]; exact ContractingWith.efixedPoint_mem' _ _ _ _ _
  have hfix : rangeMap m ω α s hs p ρ (rangeSol m ω α s hs p ρ) = rangeSol m ω α s hs p ρ := by
    rw [hdef]; exact ContractingWith.efixedPoint_isFixedPt' _ _ _ _ _
  refine ⟨hmem, hfix, fun w hw hfw ↦ ?_⟩
  have hle := dist_fixedPt_le_of_lip hmem hw hfix hfw hlip
  rw [sub_self, norm_zero, mul_zero] at hle
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 hle)).symm

/-- Range PDE identity for `rangeSol` whenever `m, ω, α > 0` and `rangeSol` is a fixed point of
`rangeMap`. -/
theorem linWaveOpV_rangeSol {m ω α s : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α)
    (hs : 2 < s) {p : ℕ} {ρ : ℝ}
    (hfix : rangeMap m ω α s hs p ρ (rangeSol m ω α s hs p ρ) = rangeSol m ω α s hs p ρ) :
    linWaveOpV m ω α s (rangeSol m ω α s hs p ρ) =
      waveVInclusion (by linarith : s - 3 ≤ s - 1)
        (rangeNonlin hs p ω ρ (rangeSol m ω α s hs p ρ)) := by
  conv_lhs => rw [← hfix]
  exact linWaveOpV_rangeMap hm hω hα hs p ρ _

/-- Range equation fixed-point existence and Sobolev estimate:
under Assumptions 1–3, for sufficiently narrow `[W₀, W₁]` around `√(1 + m)` and sufficiently
small `0 < ρ < M`, `v = rangeSol m ω α s hs p ρ` satisfies `‖v‖ ≤ ρ^{2p} √ρ`, solves the
fixed-point equation `\eqref{inv_rangeeq_g}` uniquely in `rangeBall s p ρ`, and solves the
range PDE `\eqref{rangeeq_g}` (`L_{ω, α} v = ι(rangeNonlin v)`). -/
theorem good_re_sol {m : ℝ} (hm : 0 < m) (hm_irr : Irrational m) {p k₀ : ℕ} (hp : 1 ≤ p)
    (hk₀ : 2 ≤ k₀) :
    ∃ δ > 0, ∃ M > 0, M ≤ 1 ∧ ∀ {ω W₀ W₁ α ρ s : ℝ},
      0 < W₀ → 1 < W₀ ^ 2 → W₀ ^ 2 < 1 + m → 1 + m < W₁ ^ 2 → W₁ ^ 2 < m + 2 →
      W₁ ^ 2 - W₀ ^ 2 < δ → W₀ ≤ ω → ω ≤ W₁ → 0 < ρ → ρ < M →
      W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 ≤ α →
      (k₀ : ℝ) + 10 ≤ s → s ≤ (k₀ : ℝ) + 20 →
      ∀ hs : 2 < s,
        let v := rangeSol m ω α s hs p ρ
        ‖v‖ ≤ ρ ^ (2 * p) * Real.sqrt ρ ∧
        rangeMap m ω α s hs p ρ v = v ∧
        (∀ w ∈ rangeBall s p ρ, rangeMap m ω α s hs p ρ w = w → w = v) ∧
        linWaveOpV m ω α s v =
          waveVInclusion (by linarith : s - 3 ≤ s - 1) (rangeNonlin hs p ω ρ v) := by
  obtain ⟨δ, hδ, M, hM, hM1, hcon⟩ := contraction hm hm_irr hp hk₀
  refine ⟨δ, hδ, M, hM, hM1, ?_⟩
  intro ω W₀ W₁ α ρ s hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ_lt hω0 hω1 hρ0 hρM hα hs0 hs1 hs
  obtain ⟨hmap, hlip, _⟩ := hcon hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ_lt hω0 hω1 hρ0 hρM hα hs0 hs1 hs
  obtain ⟨hmem, hfix, huniq⟩ := rangeSol_spec_of_contraction hs hρ0.le hmap hlip
  have hω_pos : 0 < ω := lt_of_lt_of_le hW₀ hω0
  have hθ : 0 < thetaNorm p := thetaNorm_pos p
  have hα_pos : 0 < α := lt_of_lt_of_le (by
    have := pow_pos hW₀ (2 * p); have := pow_pos hρ0 (2 * p); positivity) hα
  exact ⟨mem_rangeBall_iff.1 hmem, hfix, huniq, linWaveOpV_rangeSol hm hω_pos hα_pos hs hfix⟩

end ContractionAndFixedPoint

/-! ### 3. Parameter Continuity and `\alpha`-Derivative -/
section ParameterRegularity
/-- Joint `(ω, α)` continuity of `rangeSol m ω α s hs p ρ` on
`[W₀, W₁] × [W₀^{2p} thetaNorm p ρ^{2p} / 4, ∞)` under contraction hypotheses. -/
theorem continuousOn_rangeSol {m W₀ W₁ ρ s : ℝ} {p k₀ : ℕ} (hm : 0 < m)
    (hW₀ : 0 < W₀) (hW₁_lt : W₁ ^ 2 < m + 2)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hp : 1 ≤ p) (hs1 : s ≤ (k₀ : ℝ) + 20) (hs : 2 < s)
    (hcon : ∀ {ω α : ℝ}, W₀ ≤ ω → ω ≤ W₁ →
      W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 ≤ α →
      MapsTo (rangeMap m ω α s hs p ρ) (rangeBall s p ρ) (rangeBall s p ρ) ∧
      (∀ v ∈ rangeBall s p ρ, ∀ w ∈ rangeBall s p ρ,
        ‖rangeMap m ω α s hs p ρ v - rangeMap m ω α s hs p ρ w‖ ≤ (1 / 2 : ℝ) * ‖v - w‖)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ rangeSol m q.1 q.2 s hs p ρ)
      (Set.Icc W₀ W₁ ×ˢ Set.Ici (W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4)) := by
  let α_min : ℝ := W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4
  have hθ : 0 < thetaNorm p := thetaNorm_pos p
  have hα_min_pos : 0 < α_min := by
    have := pow_pos hW₀ (2 * p); have := pow_pos hρ0 (2 * p); positivity
  let M_base : ℝ := PeriodicBox.algConst box2PiLen (s - 1) ^ (2 * p) *
    ((‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) * ρ) ^ (2 * p + 1)
  have hM_base : ∀ v ∈ rangeBall s p ρ, ‖projV (s - 1) (waveOddPow (by linarith : 1 < s - 1)
      (2 * p + 1) (odd_two_mul_add_one p) (rangeInput s ρ v))‖ ≤ M_base := by
    intro v hv
    have hpj := norm_projV_le (s - 1) (waveOddPow (by linarith : 1 < s - 1)
      (2 * p + 1) (odd_two_mul_add_one p) (rangeInput s ρ v))
    have hpow := norm_waveOddPow_le (by linarith : 1 < s - 1) (2 * p + 1)
      (odd_two_mul_add_one p) (rangeInput s ρ v)
    rw [Nat.add_sub_cancel] at hpow
    have hin := norm_rangeInput_ball_le hp hs1 hρ0.le hρ1 hv
    have halg_nn := PeriodicBox.algConst_nonneg box2PiLen (s - 1)
    have hmul : PeriodicBox.algConst box2PiLen (s - 1) ^ (2 * p) *
        ‖rangeInput s ρ v‖ ^ (2 * p + 1) ≤ M_base := by
      dsimp [M_base]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hin (2 * p + 1))
        (pow_nonneg halg_nn _)
    exact hpj.trans (hpow.trans hmul)
  have hM_base_nn : 0 ≤ M_base :=
    (norm_nonneg _).trans (hM_base 0 (mem_rangeBall_iff.2
      (norm_zero.trans_le (mul_nonneg (pow_nonneg hρ0.le _) (Real.sqrt_nonneg ρ)))))
  let B_nl : ℝ := Real.sqrt (m + 2) ^ (2 * p + 1) * M_base
  have hB_nl_nn : 0 ≤ B_nl := mul_nonneg (by positivity) hM_base_nn
  let B_inv : ℝ := invGlobalBound W₀ α_min
  have hB_inv_nn : 0 ≤ B_inv := invGlobalBound_nonneg _ _
  rintro ⟨ω₀, α₀⟩ ⟨⟨hω₀_0, hω₀_1⟩, hα₀⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let S_dom : Set (ℝ × ℝ) := Set.Icc W₀ W₁ ×ˢ Set.Ici α_min
  have hω₀_pos : 0 < ω₀ := lt_of_lt_of_le hW₀ hω₀_0
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le hα_min_pos hα₀
  have hcont_inv : ContinuousWithinAt (fun q : ℝ × ℝ ↦ linWaveInvPred m q.1 q.2 s)
      S_dom (ω₀, α₀) :=
    (continuousOn_linWaveInvPred hm s (ω₀, α₀) ⟨hω₀_pos, hα₀_pos⟩).mono fun ⟨ω, α⟩ hq ↦
      ⟨lt_of_lt_of_le hW₀ hq.1.1, lt_of_lt_of_le hα_min_pos hq.2⟩
  have hcont_pow : ContinuousWithinAt (fun q : ℝ × ℝ ↦ q.1 ^ (2 * p + 1)) S_dom (ω₀, α₀) :=
    ((continuous_pow (2 * p + 1)).comp continuous_fst).continuousWithinAt
  have hev1 : ∀ᶠ q in 𝓝[S_dom] (ω₀, α₀),
      2 * (‖linWaveInvPred m ω₀ α₀ s - linWaveInvPred m q.1 q.2 s‖ * B_nl) < ε / 2 := by
    have ht : Tendsto (fun q : ℝ × ℝ ↦
        2 * (‖linWaveInvPred m ω₀ α₀ s - linWaveInvPred m q.1 q.2 s‖ * B_nl))
        (𝓝[S_dom] (ω₀, α₀)) (𝓝 0) := by
      have h0 : Tendsto (fun q : ℝ × ℝ ↦
          ‖linWaveInvPred m ω₀ α₀ s - linWaveInvPred m q.1 q.2 s‖)
          (𝓝[S_dom] (ω₀, α₀)) (𝓝 0) := by
        simpa [dist_eq_norm, norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.1 hcont_inv
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (h0.mul tendsto_const_nhds)
    exact ht.eventually (gt_mem_nhds (half_pos hε))
  have hev2 : ∀ᶠ q in 𝓝[S_dom] (ω₀, α₀),
      2 * (B_inv * (|ω₀ ^ (2 * p + 1) - q.1 ^ (2 * p + 1)| * M_base)) < ε / 2 := by
    have ht : Tendsto (fun q : ℝ × ℝ ↦
        2 * (B_inv * (|ω₀ ^ (2 * p + 1) - q.1 ^ (2 * p + 1)| * M_base)))
        (𝓝[S_dom] (ω₀, α₀)) (𝓝 0) := by
      have h0 : Tendsto (fun q : ℝ × ℝ ↦ |ω₀ ^ (2 * p + 1) - q.1 ^ (2 * p + 1)|)
          (𝓝[S_dom] (ω₀, α₀)) (𝓝 0) := by
        simpa [Real.norm_eq_abs, abs_sub_comm] using tendsto_iff_norm_sub_tendsto_zero.1 hcont_pow
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_const_nhds (x := B_inv)).mul (h0.mul tendsto_const_nhds))
    exact ht.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [self_mem_nhdsWithin, hev1, hev2] with ⟨ω, α⟩ ⟨⟨hω0, hω1⟩, hα⟩ hbd1 hbd2
  change W₀ ≤ ω at hω0
  change ω ≤ W₁ at hω1
  change α_min ≤ α at hα
  obtain ⟨hmap₀, hlip₀⟩ := hcon hω₀_0 hω₀_1 hα₀
  obtain ⟨hmap, hlip⟩ := hcon hω0 hω1 hα
  obtain ⟨hv₀_mem, hv₀_fix, _⟩ := rangeSol_spec_of_contraction hs hρ0.le hmap₀ hlip₀
  obtain ⟨hv_mem, hv_fix, _⟩ := rangeSol_spec_of_contraction hs hρ0.le hmap hlip
  have hω_pos : 0 < ω := lt_of_lt_of_le hW₀ hω0
  have hα_pos : 0 < α := lt_of_lt_of_le hα_min_pos hα
  have hdist := dist_fixedPt_le_of_lip hv₀_mem hv_mem hv₀_fix hv_fix hlip₀
  rw [norm_sub_rev] at hdist
  set v := rangeSol m ω α s hs p ρ
  let u₀ : WaveV (s - 1) := projV (s - 1)
    (waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p) (rangeInput s ρ v))
  have hu₀ : ‖u₀‖ ≤ M_base := hM_base v hv_mem
  have hnl₀ : ‖rangeNonlin hs p ω₀ ρ v‖ ≤ B_nl := by
    rw [rangeNonlin_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hω₀_pos.le _)]
    have hωp : ω₀ ^ (2 * p + 1) ≤ Real.sqrt (m + 2) ^ (2 * p + 1) :=
      pow_le_pow_left₀ hω₀_pos.le (omega_pos_and_le hW₀ hW₁_lt hω₀_0 hω₀_1).2 _
    exact mul_le_mul hωp hu₀ (norm_nonneg _) (by positivity)
  have hdiff_nl : rangeNonlin hs p ω₀ ρ v - rangeNonlin hs p ω ρ v =
      (ω₀ ^ (2 * p + 1) - ω ^ (2 * p + 1)) • u₀ := by
    simp only [rangeNonlin_def, u₀, sub_smul]
  have hsplit : rangeMap m ω₀ α₀ s hs p ρ v - rangeMap m ω α s hs p ρ v =
      (linWaveInvPred m ω₀ α₀ s - linWaveInvPred m ω α s) (rangeNonlin hs p ω₀ ρ v) +
        linWaveInvPred m ω α s (rangeNonlin hs p ω₀ ρ v - rangeNonlin hs p ω ρ v) := by
    rw [rangeMap_def, rangeMap_def, sub_apply, map_sub]
    abel
  have hinv_le : ‖linWaveInvPred m ω α s ((ω₀ ^ (2 * p + 1) - ω ^ (2 * p + 1)) • u₀)‖ ≤
      B_inv * (|ω₀ ^ (2 * p + 1) - ω ^ (2 * p + 1)| * M_base) := by
    have h1 := norm_linWaveInvPred_le hm hω_pos hα_pos s
      ((ω₀ ^ (2 * p + 1) - ω ^ (2 * p + 1)) • u₀)
    have h2 : invGlobalBound ω α ≤ B_inv := by
      dsimp [B_inv]; rw [invGlobalBound_def, invGlobalBound_def]
      refine Real.sqrt_le_sqrt ?_
      have hω2 : W₀ ^ 2 ≤ ω ^ 2 := pow_le_pow_left₀ hW₀.le hω0 2
      have hα2 : α_min ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hα_min_pos.le hα 2
      have hωα : W₀ ^ 2 * α_min ^ 2 ≤ ω ^ 2 * α ^ 2 :=
        mul_le_mul hω2 hα2 (sq_nonneg _) (sq_nonneg _)
      have ha : 1 / (ω ^ 2 * α ^ 2) ≤ 1 / (W₀ ^ 2 * α_min ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hωα
      have hb : 2 / α ^ 2 ≤ 2 / α_min ^ 2 :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) hα2
      have hc : max 4 (2 / α ^ 2) ≤ max 4 (2 / α_min ^ 2) :=
        max_le (le_max_left _ _) (hb.trans (le_max_right _ _))
      linarith
    have h3 : ‖(ω₀ ^ (2 * p + 1) - ω ^ (2 * p + 1)) • u₀‖ ≤
        |ω₀ ^ (2 * p + 1) - ω ^ (2 * p + 1)| * M_base := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hu₀ (abs_nonneg _)
    calc ‖linWaveInvPred m ω α s _‖
        ≤ invGlobalBound ω α * ‖_‖ := h1
      _ ≤ B_inv * (|ω₀ ^ (2 * p + 1) - ω ^ (2 * p + 1)| * M_base) :=
          mul_le_mul h2 h3 (norm_nonneg _) hB_inv_nn
  have hdiff_le : ‖rangeMap m ω₀ α₀ s hs p ρ v - rangeMap m ω α s hs p ρ v‖ ≤
      ‖linWaveInvPred m ω₀ α₀ s - linWaveInvPred m ω α s‖ * B_nl +
        B_inv * (|ω₀ ^ (2 * p + 1) - ω ^ (2 * p + 1)| * M_base) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((linWaveInvPred m ω₀ α₀ s - linWaveInvPred m ω α s).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hnl₀ (norm_nonneg _))
    · rw [hdiff_nl]; exact hinv_le
  rw [dist_eq_norm]
  calc ‖rangeSol m ω α s hs p ρ - rangeSol m ω₀ α₀ s hs p ρ‖
      ≤ 2 * ‖rangeMap m ω₀ α₀ s hs p ρ v - rangeMap m ω α s hs p ρ v‖ := hdist
    _ ≤ 2 * (‖linWaveInvPred m ω₀ α₀ s - linWaveInvPred m ω α s‖ * B_nl) +
          2 * (B_inv * (|ω₀ ^ (2 * p + 1) - ω ^ (2 * p + 1)| * M_base)) := by linarith
    _ < ε / 2 + ε / 2 := add_lt_add hbd1 hbd2
    _ = ε := add_halves ε

/-- Derivative estimate with respect to `α` of the nonlinear range map: for irrational `m > 0`,
`1 ≤ p`, `2 ≤ k₀`, `s ∈ [k₀ + 10, k₀ + 20]`, narrow `[W₀, W₁]` around `√(1 + m)` inside
`(1, √(m + 2))`, `ρ ∈ (0, 1]`, `W₀^{2p} thetaNorm p ρ^{2p} / 4 ≤ α`, and `v ∈ rangeBall s p ρ`,
`\Vert ∂_α \mathcal{A}(α, v) \Vert_{V^s} \le C(p, m, k₀) \sqrt{\rho}`. -/
theorem est_der_nonlinear_map {m : ℝ} (hm : 0 < m) (hm_irr : Irrational m) {p k₀ : ℕ}
    (hp : 1 ≤ p) (hk₀ : 2 ≤ k₀) :
    ∃ δ > 0, ∃ C > 0, ∀ {ω W₀ W₁ α ρ s : ℝ},
      0 < W₀ → 1 < W₀ ^ 2 → W₀ ^ 2 < 1 + m → 1 + m < W₁ ^ 2 → W₁ ^ 2 < m + 2 →
      W₁ ^ 2 - W₀ ^ 2 < δ → W₀ ≤ ω → ω ≤ W₁ → 0 < ρ → ρ ≤ 1 →
      W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 ≤ α →
      (k₀ : ℝ) + 10 ≤ s → s ≤ (k₀ : ℝ) + 20 →
      ∀ hs : 2 < s, ∀ v ∈ rangeBall s p ρ,
        ‖linWaveInvDAlphaPred m ω α s (rangeNonlin hs p ω ρ v)‖ ≤ C * Real.sqrt ρ := by
  obtain ⟨δ, hδ_pos, C₀, hC₀_pos, hsm⟩ := small_inv_dAlpha_lemma hm hm_irr (kpVal p)
  let B₀ : ℝ := Real.sqrt (m + 2) ^ (2 * p + 1) * waveAlgBound k₀ ^ (2 * p) *
    ‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ ^ (2 * p + 1)
  let Cin : ℝ := ‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1
  let B₁ : ℝ := (16 * Real.sqrt 3 / thetaNorm p ^ 2) * Real.sqrt (m + 2) ^ (2 * p + 1) *
    (2 * p + 1 : ℝ) * waveAlgBound k₀ ^ (2 * p) * Cin ^ (2 * p)
  have hθ : 0 < thetaNorm p := thetaNorm_pos p
  have hawb := (waveAlgBound_pos k₀).le
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hCin : 0 < Cin := by dsimp [Cin]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  let C : ℝ := C₀ * Real.sqrt (m + 2) * B₀ + B₁ + 1
  refine ⟨δ, hδ_pos, C, by positivity, ?_⟩
  intro ω W₀ W₁ α ρ s hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ hω0 hω1 hρ0 hρ1 hα hs0 hs1 hs v hv
  obtain ⟨hω_pos, hω_le⟩ := omega_pos_and_le hW₀ hW₁_lt hω0 hω1
  have hW₀_ge1 : 1 ≤ W₀ := (one_lt_sq_iff₀ hW₀.le).1 hW₀_gt |>.le
  have hα_pos : 0 < α := lt_of_lt_of_le (by
    have := pow_pos hW₀ (2 * p); have := pow_pos hρ0 (2 * p); positivity) hα
  let a : WaveX (s - 1) := (-ρ) • sinSinMode (s - 1) 1 1
  let b : WaveX (s - 1) := waveVToX (s - 1) (waveDtV s v)
  have hin : rangeInput s ρ v = a + b := rangeInput_eq s ρ v
  let t1 : WaveV (s - 1) := rangeNonlin hs p ω ρ 0
  let t2 : WaveV (s - 1) := (ω ^ (2 * p + 1)) • projV (s - 1)
    (waveBinomialRest (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p) a b)
  have hsplit : rangeNonlin hs p ω ρ v = t1 + t2 := by
    rw [rangeNonlin_def, hin, waveOddPow_add, map_add, smul_add]
    congr 1; simp [t1, rangeNonlin_def, a]
  have hI : ‖linWaveInvDAlphaPred m ω α s t1‖ ≤ C₀ * Real.sqrt (m + 2) * B₀ * Real.sqrt ρ := by
    rw [linWaveInvDAlphaPred_def, ContinuousLinearMap.comp_apply]
    refine (norm_waveVInclusion_le _ _).trans ?_
    have hsp : t1 = projSpatialLe (kpVal p) (s - 1) t1 + projSpatialGt (kpVal p) (s - 1) t1 :=
      (projSpatialLe_add_projSpatialGt (kpVal p) (s - 1) t1).symm
    have hzero : projSpatialGt (kpVal p) (s - 1) t1 = 0 :=
      projSpatialGt_rangeNonlin_zero hs p le_rfl ω ρ
    have hinveq : linWaveInvDAlpha m ω α (s - 1) t1 =
        linWaveInvDAlpha m ω α (s - 1) (projSpatialLe (kpVal p) (s - 1) t1) := by
      conv_lhs => rw [hsp, hzero, add_zero]
    have hsm_le : ‖linWaveInvDAlpha m ω α (s - 1) t1‖ ≤
        C₀ * ω * ‖projSpatialLe (kpVal p) (s - 1) t1‖ := by
      rw [hinveq]
      exact hsm (s - 1) hW₀ hW₀_gt hW₀_sq hW₁_sq hδ hω0 hω1 hα_pos t1
    have hle_nl := norm_projSpatialLe_le (kpVal p) (s - 1) t1
    have hnl0 := norm_rangeNonlin_zero_le (p := p) hW₀ hW₁_lt hω0 hω1 hρ0.le hk₀ hs0 hs1 hs
    have hpow_le : ρ ^ (2 * p + 1) ≤ Real.sqrt ρ := by
      have hsq1 : Real.sqrt ρ ≤ 1 := Real.sqrt_le_one.2 hρ1
      have h2p1 : ρ ^ (2 * p) ≤ 1 := pow_le_one₀ hρ0.le hρ1
      calc ρ ^ (2 * p + 1) = ρ ^ (2 * p) * (Real.sqrt ρ * Real.sqrt ρ) := by
            rw [Real.mul_self_sqrt hρ0.le, pow_succ]
        _ ≤ 1 * (1 * Real.sqrt ρ) := by gcongr
        _ = Real.sqrt ρ := by ring
    calc ‖linWaveInvDAlpha m ω α (s - 1) t1‖
        ≤ C₀ * ω * ‖projSpatialLe (kpVal p) (s - 1) t1‖ := hsm_le
      _ ≤ C₀ * Real.sqrt (m + 2) * (B₀ * ρ ^ (2 * p + 1)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hω_le hC₀_pos.le) (hle_nl.trans hnl0)
            (norm_nonneg _) (by positivity)
      _ ≤ C₀ * Real.sqrt (m + 2) * (B₀ * Real.sqrt ρ) := by gcongr
      _ = C₀ * Real.sqrt (m + 2) * B₀ * Real.sqrt ρ := by ring
  have hII : ‖linWaveInvDAlphaPred m ω α s t2‖ ≤ B₁ * Real.sqrt ρ := by
    rw [linWaveInvDAlphaPred_def, ContinuousLinearMap.comp_apply]
    refine (norm_waveVInclusion_le _ _).trans ?_
    have hinv := norm_linWaveInvDAlpha_assumption hm hW₀ hW₀_gt hω0 hρ0 hα (s := s - 1) t2
    have ha_norm : ‖a‖ ≤ ‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ * ρ := by
      dsimp [a]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hρ0.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_sinSinMode_sub_one_le hs1) hρ0.le
    have hb_norm : ‖b‖ ≤ ρ ^ (2 * p) * Real.sqrt ρ := by
      dsimp [b]
      change ‖(waveDtV s v).1‖ ≤ _
      exact (norm_waveDtV_le s v).trans (mem_rangeBall_iff.1 hv)
    have hb_rho : ‖b‖ ≤ ρ := by
      have h1 : ‖b‖ ≤ ‖v‖ := by
        dsimp [b]; change ‖(waveDtV s v).1‖ ≤ ‖v.1‖; exact norm_waveDtV_le s v
      exact h1.trans (norm_le_rho_of_mem_rangeBall hp hρ0.le hρ1 hv)
    have hab : ‖a‖ + ‖b‖ ≤ Cin * ρ := by
      have hcin : Cin * ρ = ‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ * ρ + ρ := by
        dsimp [Cin]; ring
      linarith
    have halg := algConst_sub_one_le_waveAlgBound hk₀ hs0 hs1
    have halg_nn := PeriodicBox.algConst_nonneg box2PiLen (s - 1)
    have hbr := norm_waveBinomialRest_le (by linarith : 1 < s - 1) (2 * p + 1)
      (odd_two_mul_add_one p) a b
    rw [Nat.add_sub_cancel] at hbr
    have ht2_norm : ‖t2‖ ≤ Real.sqrt (m + 2) ^ (2 * p + 1) * (2 * p + 1 : ℝ) *
        waveAlgBound k₀ ^ (2 * p) * Cin ^ (2 * p) * ρ ^ (2 * p) * (ρ ^ (2 * p) * Real.sqrt ρ) := by
      dsimp [t2]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hω_pos.le _)]
      have hωp : ω ^ (2 * p + 1) ≤ Real.sqrt (m + 2) ^ (2 * p + 1) :=
        pow_le_pow_left₀ hω_pos.le hω_le _
      have hpj := norm_projV_le (s - 1) (waveBinomialRest (by linarith : 1 < s - 1)
        (2 * p + 1) (odd_two_mul_add_one p) a b)
      have h2p_pos : (0 : ℝ) ≤ (2 * p + 1 : ℕ) := Nat.cast_nonneg _
      have hwab_pow : 0 ≤ waveAlgBound k₀ ^ (2 * p) := pow_nonneg hawb _
      calc ω ^ (2 * p + 1) * ‖projV (s - 1) _‖
          ≤ Real.sqrt (m + 2) ^ (2 * p + 1) *
              (((2 * p + 1 : ℕ) : ℝ) * waveAlgBound k₀ ^ (2 * p) * (Cin * ρ) ^ (2 * p) *
                (ρ ^ (2 * p) * Real.sqrt ρ)) := by
            refine mul_le_mul hωp (hpj.trans (hbr.trans ?_)) (norm_nonneg _) (by positivity)
            gcongr
        _ = Real.sqrt (m + 2) ^ (2 * p + 1) * (2 * p + 1 : ℝ) * waveAlgBound k₀ ^ (2 * p) *
              Cin ^ (2 * p) * ρ ^ (2 * p) * (ρ ^ (2 * p) * Real.sqrt ρ) := by
            rw [mul_pow]; push_cast; ring
    have hw_den : 16 * Real.sqrt 3 / thetaNorm p ^ 2 / (W₀ * ρ ^ (4 * p)) ≤
        (16 * Real.sqrt 3 / thetaNorm p ^ 2) / ρ ^ (4 * p) := by
      have h1 : ρ ^ (4 * p) ≤ W₀ * ρ ^ (4 * p) :=
        le_mul_of_one_le_left (pow_nonneg hρ0.le _) hW₀_ge1
      have h2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 16 * Real.sqrt 3 / thetaNorm p ^ 2)
        (pow_pos hρ0 (4 * p)) h1
      simpa [div_div] using h2
    calc ‖linWaveInvDAlpha m ω α (s - 1) t2‖
        ≤ (16 * Real.sqrt 3 / thetaNorm p ^ 2 / (W₀ * ρ ^ (4 * p))) * ‖t2‖ := hinv
      _ ≤ ((16 * Real.sqrt 3 / thetaNorm p ^ 2) / ρ ^ (4 * p)) *
            (Real.sqrt (m + 2) ^ (2 * p + 1) * (2 * p + 1 : ℝ) * waveAlgBound k₀ ^ (2 * p) *
              Cin ^ (2 * p) * ρ ^ (2 * p) * (ρ ^ (2 * p) * Real.sqrt ρ)) :=
          mul_le_mul hw_den ht2_norm (norm_nonneg _) (by positivity)
      _ = B₁ * Real.sqrt ρ := by
          dsimp [B₁]
          rw [show ρ ^ (4 * p) = ρ ^ (2 * p) * ρ ^ (2 * p) by rw [← pow_add]; congr 1; ring]
          field_simp [(pow_pos hρ0 (2 * p)).ne', hθ.ne']
  rw [hsplit, map_add]
  calc ‖linWaveInvDAlphaPred m ω α s t1 + linWaveInvDAlphaPred m ω α s t2‖
      ≤ ‖linWaveInvDAlphaPred m ω α s t1‖ + ‖linWaveInvDAlphaPred m ω α s t2‖ := norm_add_le _ _
    _ ≤ C₀ * Real.sqrt (m + 2) * B₀ * Real.sqrt ρ + B₁ * Real.sqrt ρ := add_le_add hI hII
    _ ≤ C * Real.sqrt ρ := by
        dsimp [C]
        have : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
        linarith

private lemma norm_oneSub_inv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1 / 2) :
    ‖(↑(Units.oneSub T (hT.trans_lt (by norm_num)))⁻¹ : E →L[ℝ] E)‖ ≤ 2 := by
  have hlt : ‖T‖ < 1 := hT.trans_lt (by norm_num)
  have hpow : ∀ n : ℕ, ‖T ^ n‖ ≤ ‖T‖ ^ n := fun n ↦ match n with
    | 0 => by simp only [pow_zero]; exact ContinuousLinearMap.norm_id_le
    | n + 1 => norm_pow_le' T n.succ_pos
  have hsm : Summable (fun n : ℕ ↦ ‖T ^ n‖) :=
    (summable_geometric_of_lt_one (norm_nonneg T) hlt).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow
  refine (norm_tsum_le_tsum_norm hsm).trans ((hsm.tsum_le_tsum hpow
    (summable_geometric_of_lt_one (norm_nonneg T) hlt)).trans ?_)
  rw [tsum_geometric_of_lt_one (norm_nonneg T) hlt, inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

private lemma norm_waveOddPow_taylor_sub_le {r : ℝ} (hr : 1 < r) {n : ℕ} (hn2 : 2 ≤ n)
    (hn : Odd n) (u du : WaveX r) :
    ‖waveOddPow hr n hn (u + du) - waveOddPow hr n hn u - waveOddPowDerivTerm hr n hn u du‖ ≤
      (∑ j ∈ Finset.Icc 2 n, (Nat.choose n j : ℝ) *
        PeriodicBox.algConst box2PiLen r ^ (n - 1) * (‖u‖ + ‖du‖) ^ (n - 2)) * ‖du‖ ^ 2 := by
  let A := PeriodicBox.algConst box2PiLen r
  have halg_nn : 0 ≤ A := PeriodicBox.algConst_nonneg box2PiLen r
  have hsub : (waveOddPow hr n hn (u + du) - waveOddPow hr n hn u -
      waveOddPowDerivTerm hr n hn u du).1 =
      ∑ j ∈ Finset.Icc 2 n, (Nat.choose n j : ℝ) •
        PeriodicBox.mul (by norm_num; exact hr) (sobolevPow hr u.1 (n - j))
          (sobolevPow hr du.1 j) := by
    rw [Submodule.coe_sub, Submodule.coe_sub, waveOddPow_coe, waveOddPow_coe,
      Submodule.coe_add, waveOddPowDerivTerm_coe,
      sobolevPow_binomial_add hr u.1 du.1 (by omega : 1 ≤ n), add_sub_cancel_left]
    have hset : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp), Nat.choose_one_right, sobolevPow_one,
      add_sub_cancel_left]
  change ‖(waveOddPow hr n hn (u + du) - waveOddPow hr n hn u -
      waveOddPowDerivTerm hr n hn u du).1‖ ≤ _
  rw [hsub]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.1 hj
  have hnmul : ‖PeriodicBox.mul (by norm_num; exact hr)
        (sobolevPow hr u.1 (n - j)) (sobolevPow hr du.1 j)‖ ≤
      A ^ (n - 1) * ‖u.1‖ ^ (n - j) * ‖du.1‖ ^ j := by
    by_cases hjn' : j = n
    · subst j; rw [Nat.sub_self, sobolevPow_zero, mul_single_zero_one_left, pow_zero, mul_one]
      exact norm_sobolevPow_le hr du.1 (by omega)
    · have hu_pos : 1 ≤ n - j := by omega
      have hdu_pos : 1 ≤ j := by omega
      have hm := PeriodicBox.norm_mul_le (by norm_num; exact hr)
        (sobolevPow hr u.1 (n - j)) (sobolevPow hr du.1 j)
      have hua := norm_sobolevPow_le hr u.1 hu_pos
      have hdub := norm_sobolevPow_le hr du.1 hdu_pos
      calc ‖PeriodicBox.mul (by norm_num; exact hr)
              (sobolevPow hr u.1 (n - j)) (sobolevPow hr du.1 j)‖
          ≤ A * ‖sobolevPow hr u.1 (n - j)‖ * ‖sobolevPow hr du.1 j‖ := hm
        _ ≤ A * (A ^ (n - j - 1) * ‖u.1‖ ^ (n - j)) * (A ^ (j - 1) * ‖du.1‖ ^ j) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hua halg_nn) hdub (norm_nonneg _)
              (mul_nonneg halg_nn (by positivity))
        _ = A ^ (1 + (n - j - 1) + (j - 1)) * ‖u.1‖ ^ (n - j) * ‖du.1‖ ^ j := by
            rw [pow_add, pow_add, pow_one]; ring
        _ = A ^ (n - 1) * ‖u.1‖ ^ (n - j) * ‖du.1‖ ^ j := by
            rw [show 1 + (n - j - 1) + (j - 1) = n - 1 by omega]
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hnmul (Nat.cast_nonneg _)).trans ?_
  have hpow_split : ‖du.1‖ ^ j = ‖du.1‖ ^ (j - 2) * ‖du.1‖ ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hj2]
  have hdu_le : ‖du.1‖ ^ (j - 2) ≤ (‖u‖ + ‖du‖) ^ (j - 2) :=
    pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left (norm_nonneg _)) _
  have hu_le : ‖u.1‖ ^ (n - j) ≤ (‖u‖ + ‖du‖) ^ (n - j) :=
    pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) _
  have hpow_comb : ‖u.1‖ ^ (n - j) * ‖du.1‖ ^ (j - 2) ≤ (‖u‖ + ‖du‖) ^ (n - 2) := by
    calc ‖u.1‖ ^ (n - j) * ‖du.1‖ ^ (j - 2)
        ≤ (‖u‖ + ‖du‖) ^ (n - j) * (‖u‖ + ‖du‖) ^ (j - 2) :=
          mul_le_mul hu_le hdu_le (by positivity) (by positivity)
      _ = (‖u‖ + ‖du‖) ^ (n - 2) := by
          rw [← pow_add, show (n - j) + (j - 2) = n - 2 by omega]
  have hdu_coe : ‖du.1‖ = ‖du‖ := rfl
  calc (Nat.choose n j : ℝ) * (A ^ (n - 1) * ‖u.1‖ ^ (n - j) * ‖du.1‖ ^ j)
      = (Nat.choose n j : ℝ) * A ^ (n - 1) * (‖u.1‖ ^ (n - j) * ‖du.1‖ ^ (j - 2)) *
          ‖du‖ ^ 2 := by rw [hpow_split, hdu_coe]; ring
    _ ≤ (Nat.choose n j : ℝ) * A ^ (n - 1) * (‖u‖ + ‖du‖) ^ (n - 2) * ‖du‖ ^ 2 := by gcongr

private lemma norm_rangeNonlin_ball_le {ω ρ s : ℝ} {p k₀ : ℕ} (hω_pos : 0 < ω) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hp : 1 ≤ p) (hs1 : s ≤ (k₀ : ℝ) + 20) (hs : 2 < s) {v : WaveV s}
    (hv : v ∈ rangeBall s p ρ) :
    ‖rangeNonlin hs p ω ρ v‖ ≤
      ω ^ (2 * p + 1) * PeriodicBox.algConst box2PiLen (s - 1) ^ (2 * p) *
        ((‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) * ρ) ^ (2 * p + 1) := by
  rw [rangeNonlin_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hω_pos.le _)]
  have hpj := norm_projV_le (s - 1) (waveOddPow (by linarith : 1 < s - 1)
    (2 * p + 1) (odd_two_mul_add_one p) (rangeInput s ρ v))
  have hpow := norm_waveOddPow_le (by linarith : 1 < s - 1) (2 * p + 1)
    (odd_two_mul_add_one p) (rangeInput s ρ v)
  rw [Nat.add_sub_cancel] at hpow
  have hin := norm_rangeInput_ball_le hp hs1 hρ0 hρ1 hv
  have halg_nn := PeriodicBox.algConst_nonneg box2PiLen (s - 1)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (hpj.trans (hpow.trans ?_)) (pow_nonneg hω_pos.le _)
  gcongr

private lemma rangeSol_eventually_lipschitz_in_alpha {m ω α₀ ρ s α_min M_nl : ℝ} {p : ℕ}
    (hs : 2 < s) (hρ0 : 0 ≤ ρ) (hα₀ : α₀ ∈ Set.Ici α_min)
    (hd_inv : HasDerivAt (fun α ↦ linWaveInvPred m ω α s) (linWaveInvDAlphaPred m ω α₀ s) α₀)
    (hcon_α : ∀ α ∈ Set.Ici α_min,
      MapsTo (rangeMap m ω α s hs p ρ) (rangeBall s p ρ) (rangeBall s p ρ) ∧
      ∀ v ∈ rangeBall s p ρ, ∀ w ∈ rangeBall s p ρ,
        ‖rangeMap m ω α s hs p ρ v - rangeMap m ω α s hs p ρ w‖ ≤ (1 / 2 : ℝ) * ‖v - w‖)
    (hM_nl : ∀ v ∈ rangeBall s p ρ, ‖rangeNonlin hs p ω ρ v‖ ≤ M_nl) :
    ∀ᶠ α in 𝓝[Set.Ici α_min] α₀,
      ‖rangeSol m ω α s hs p ρ - rangeSol m ω α₀ s hs p ρ‖ ≤
        (2 * ((‖linWaveInvDAlphaPred m ω α₀ s‖ + 1) * M_nl)) * |α - α₀| := by
  obtain ⟨hmap₀, hlip₀⟩ := hcon_α α₀ hα₀
  obtain ⟨hv₀_mem, hv₀_fix, _⟩ := rangeSol_spec_of_contraction hs hρ0 hmap₀ hlip₀
  set v₀ := rangeSol m ω α₀ s hs p ρ
  have hM_nl_nn : 0 ≤ M_nl := (norm_nonneg _).trans (hM_nl v₀ hv₀_mem)
  have h1 : ∀ᶠ α in 𝓝[Set.Ici α_min] α₀,
      ‖linWaveInvPred m ω α s - linWaveInvPred m ω α₀ s -
        (α - α₀) • linWaveInvDAlphaPred m ω α₀ s‖ ≤ 1 * |α - α₀| := by
    have hlo := (Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO.1 hd_inv)
      zero_lt_one).filter_mono (nhdsWithin_le_nhds (s := Set.Ici α_min))
    refine hlo.mono fun α h ↦ ?_
    simpa [Real.norm_eq_abs] using h
  filter_upwards [self_mem_nhdsWithin, h1] with α hα hinv
  obtain ⟨hmap, hlip⟩ := hcon_α α hα
  obtain ⟨hv_mem, hv_fix, _⟩ := rangeSol_spec_of_contraction hs hρ0 hmap hlip
  have hdist := dist_fixedPt_le_of_lip hv₀_mem hv_mem hv₀_fix hv_fix hlip₀
  rw [norm_sub_rev] at hdist
  have hop_le : ‖linWaveInvPred m ω α₀ s - linWaveInvPred m ω α s‖ ≤
      (‖linWaveInvDAlphaPred m ω α₀ s‖ + 1) * |α - α₀| := by
    have htri : ‖linWaveInvPred m ω α s - linWaveInvPred m ω α₀ s‖ ≤
        ‖linWaveInvPred m ω α s - linWaveInvPred m ω α₀ s -
          (α - α₀) • linWaveInvDAlphaPred m ω α₀ s‖ +
        ‖(α - α₀) • linWaveInvDAlphaPred m ω α₀ s‖ := by
      calc ‖linWaveInvPred m ω α s - linWaveInvPred m ω α₀ s‖
          = ‖(linWaveInvPred m ω α s - linWaveInvPred m ω α₀ s -
              (α - α₀) • linWaveInvDAlphaPred m ω α₀ s) +
              (α - α₀) • linWaveInvDAlphaPred m ω α₀ s‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev]
    refine htri.trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith
  calc ‖rangeSol m ω α s hs p ρ - v₀‖
      ≤ 2 * ‖rangeMap m ω α₀ s hs p ρ (rangeSol m ω α s hs p ρ) -
          rangeMap m ω α s hs p ρ (rangeSol m ω α s hs p ρ)‖ := hdist
    _ = 2 * ‖(linWaveInvPred m ω α₀ s - linWaveInvPred m ω α s)
          (rangeNonlin hs p ω ρ (rangeSol m ω α s hs p ρ))‖ := rfl
    _ ≤ 2 * (‖linWaveInvPred m ω α₀ s - linWaveInvPred m ω α s‖ * M_nl) := by
        gcongr
        exact ((linWaveInvPred m ω α₀ s - linWaveInvPred m ω α s).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hM_nl _ hv_mem) (norm_nonneg _))
    _ ≤ 2 * (((‖linWaveInvDAlphaPred m ω α₀ s‖ + 1) * |α - α₀|) * M_nl) := by gcongr
    _ = (2 * ((‖linWaveInvDAlphaPred m ω α₀ s‖ + 1) * M_nl)) * |α - α₀| := by ring

private lemma rangeMap_taylor_rem_eventually_le {m ω α₀ ρ s α_min C_lip ε : ℝ} {p : ℕ}
    (hm : 0 < m) (hω_pos : 0 < ω) (hs : 2 < s) (hp : 1 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hα_min_pos : 0 < α_min) (hα₀ : α₀ ∈ Set.Ici α_min) (hε : 0 < ε)
    (hcon_α : ∀ α ∈ Set.Ici α_min,
      MapsTo (rangeMap m ω α s hs p ρ) (rangeBall s p ρ) (rangeBall s p ρ) ∧
      ∀ v ∈ rangeBall s p ρ, ∀ w ∈ rangeBall s p ρ,
        ‖rangeMap m ω α s hs p ρ v - rangeMap m ω α s hs p ρ w‖ ≤ (1 / 2 : ℝ) * ‖v - w‖)
    (hev_lip : ∀ᶠ α in 𝓝[Set.Ici α_min] α₀,
      ‖rangeSol m ω α s hs p ρ - rangeSol m ω α₀ s hs p ρ‖ ≤ C_lip * |α - α₀|) :
    ∀ᶠ α in 𝓝[Set.Ici α_min] α₀,
      ‖rangeMap m ω α s hs p ρ (rangeSol m ω α s hs p ρ) -
          rangeMap m ω α s hs p ρ (rangeSol m ω α₀ s hs p ρ) -
          rangeDerivV m ω α s hs p ρ (rangeSol m ω α₀ s hs p ρ)
            (rangeSol m ω α s hs p ρ - rangeSol m ω α₀ s hs p ρ)‖ ≤
        (ε / 6) * |α - α₀| := by
  obtain ⟨hmap₀, hlip₀⟩ := hcon_α α₀ hα₀
  obtain ⟨hv₀_mem, _, _⟩ := rangeSol_spec_of_contraction hs hρ0 hmap₀ hlip₀
  set v₀ := rangeSol m ω α₀ s hs p ρ
  let B_inv : ℝ := invGlobalBound ω α_min
  have hB_inv_nn : 0 ≤ B_inv := invGlobalBound_nonneg _ _
  let u₀ : WaveX (s - 1) := rangeInput s ρ v₀
  let C_tay_base : ℝ := (∑ j ∈ Finset.Icc 2 (2 * p + 1), (Nat.choose (2 * p + 1) j : ℝ) *
    PeriodicBox.algConst box2PiLen (s - 1) ^ (2 * p) * (‖u₀‖ + 2 * ρ) ^ (2 * p + 1 - 2))
  have hC_tay_nn : 0 ≤ C_tay_base := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have halg_nn := PeriodicBox.algConst_nonneg box2PiLen (s - 1)
    positivity
  let K_tay : ℝ := B_inv * ω ^ (2 * p + 1) * C_tay_base * C_lip ^ 2
  have hev_lin : ∀ᶠ α in 𝓝[Set.Ici α_min] α₀, K_tay * |α - α₀| ≤ ε / 6 := by
    have h0 : Tendsto (fun α : ℝ ↦ |α - α₀|) (𝓝[Set.Ici α_min] α₀) (𝓝 0) := by
      have ht0 : Tendsto (fun α : ℝ ↦ |α - α₀|) (𝓝 α₀) (𝓝 |α₀ - α₀|) :=
        (continuous_id.sub continuous_const).abs.tendsto α₀
      rw [sub_self, abs_zero] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds
    have ht : Tendsto (fun α : ℝ ↦ K_tay * |α - α₀|) (𝓝[Set.Ici α_min] α₀) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K_tay)).mul h0
    exact (ht.eventually (gt_mem_nhds (by positivity : 0 < ε / 6))).mono fun _ h ↦ h.le
  filter_upwards [self_mem_nhdsWithin, hev_lip, hev_lin] with α hα hlip_bd hlin_bd
  obtain ⟨hmap, hlip⟩ := hcon_α α hα
  obtain ⟨hv_mem, _, _⟩ := rangeSol_spec_of_contraction hs hρ0 hmap hlip
  set v := rangeSol m ω α s hs p ρ
  have hα_pos : 0 < α := lt_of_lt_of_le hα_min_pos hα
  let du : WaveX (s - 1) := waveVToX (s - 1) (waveDtV s (v - v₀))
  have hdu_le : ‖du‖ ≤ ‖v - v₀‖ := by
    dsimp [du]; change ‖(waveDtV s (v - v₀)).1‖ ≤ ‖(v - v₀).1‖; exact norm_waveDtV_le s _
  have hdu_2r : ‖du‖ ≤ 2 * ρ := by
    have hv_r := norm_le_rho_of_mem_rangeBall hp hρ0 hρ1 hv_mem
    have hv₀_r := norm_le_rho_of_mem_rangeBall hp hρ0 hρ1 hv₀_mem
    exact hdu_le.trans ((norm_sub_le v v₀).trans (by linarith))
  have hdiff_u : rangeInput s ρ v = u₀ + du := by dsimp [u₀, du]; rw [← rangeInput_sub]; abel
  have hcomb : rangeMap m ω α s hs p ρ v - rangeMap m ω α s hs p ρ v₀ -
      rangeDerivV m ω α s hs p ρ v₀ (v - v₀) =
      linWaveInvPred m ω α s ((ω ^ (2 * p + 1)) • projV (s - 1)
        (waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p) (u₀ + du) -
          waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p) u₀ -
          waveOddPowDerivTerm (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
            u₀ du)) := by
    simp only [rangeMap_def, rangeNonlin_def, rangeDerivV_apply, du, ← map_sub, ← smul_sub]
    rw [show rangeInput s ρ v₀ = u₀ from rfl, hdiff_u]
  have hinv_le : ‖linWaveInvPred m ω α s‖ ≤ B_inv := by
    refine ContinuousLinearMap.opNorm_le_bound _ hB_inv_nn fun w ↦ ?_
    have h1 := norm_linWaveInvPred_le hm hω_pos hα_pos s w
    have h2 : invGlobalBound ω α ≤ B_inv := by
      dsimp [B_inv]; rw [invGlobalBound_def, invGlobalBound_def]
      refine Real.sqrt_le_sqrt ?_
      have hα_ge : α_min ≤ α := mem_Ici.1 hα
      have hα2 : α_min ^ 2 ≤ α ^ 2 := by gcongr
      have hωα : ω ^ 2 * α_min ^ 2 ≤ ω ^ 2 * α ^ 2 := by gcongr
      have ha : 1 / (ω ^ 2 * α ^ 2) ≤ 1 / (ω ^ 2 * α_min ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hωα
      have hb : 2 / α ^ 2 ≤ 2 / α_min ^ 2 :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) hα2
      have hc : max 4 (2 / α ^ 2) ≤ max 4 (2 / α_min ^ 2) :=
        max_le (le_max_left _ _) (hb.trans (le_max_right _ _))
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have htay := norm_waveOddPow_taylor_sub_le (by linarith : 1 < s - 1)
    (show 2 ≤ 2 * p + 1 by omega) (odd_two_mul_add_one p) u₀ du
  rw [Nat.add_sub_cancel] at htay
  have htay2 : ‖waveOddPow (by linarith : 1 < s - 1) (2 * p + 1)
        (odd_two_mul_add_one p) (u₀ + du) -
      waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p) u₀ -
      waveOddPowDerivTerm (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
        u₀ du‖ ≤ C_tay_base * (C_lip * |α - α₀|) ^ 2 := by
    refine htay.trans ?_
    have hdu_sq : ‖du‖ ^ 2 ≤ (C_lip * |α - α₀|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hdu_le.trans hlip_bd) 2
    have hsum_le : (∑ j ∈ Finset.Icc 2 (2 * p + 1), (Nat.choose (2 * p + 1) j : ℝ) *
          PeriodicBox.algConst box2PiLen (s - 1) ^ (2 * p) * (‖u₀‖ + ‖du‖) ^ (2 * p + 1 - 2)) ≤
        C_tay_base := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have halg_nn := PeriodicBox.algConst_nonneg box2PiLen (s - 1)
      gcongr
    exact mul_le_mul hsum_le hdu_sq (sq_nonneg _) hC_tay_nn
  rw [hcomb]
  calc ‖linWaveInvPred m ω α s _‖
      ≤ B_inv * ‖(ω ^ (2 * p + 1)) • projV (s - 1) _‖ :=
        (linWaveInvPred m ω α s).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hinv_le
          (norm_nonneg _))
    _ ≤ B_inv * (ω ^ (2 * p + 1) * (C_tay_base * (C_lip * |α - α₀|) ^ 2)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hω_pos.le _)]
        gcongr
        exact (norm_projV_le _ _).trans htay2
    _ = (K_tay * |α - α₀|) * |α - α₀| := by dsimp [K_tay]; ring
    _ ≤ (ε / 6) * |α - α₀| := mul_le_mul_of_nonneg_right hlin_bd (abs_nonneg _)

private lemma rangeDerivV_sub_eventually_le {m ω α₀ ρ s α_min C_lip ε : ℝ} {p : ℕ}
    (hs : 2 < s) (hε : 0 < ε)
    (hcont_inv : ContinuousWithinAt (fun α ↦ linWaveInvPred m ω α s) (Set.Ici α_min) α₀)
    (hev_lip : ∀ᶠ α in 𝓝[Set.Ici α_min] α₀,
      ‖rangeSol m ω α s hs p ρ - rangeSol m ω α₀ s hs p ρ‖ ≤ C_lip * |α - α₀|) :
    ∀ᶠ α in 𝓝[Set.Ici α_min] α₀,
      ‖(rangeDerivV m ω α s hs p ρ (rangeSol m ω α₀ s hs p ρ) -
          rangeDerivV m ω α₀ s hs p ρ (rangeSol m ω α₀ s hs p ρ))
          (rangeSol m ω α s hs p ρ - rangeSol m ω α₀ s hs p ρ)‖ ≤
        (ε / 6) * |α - α₀| := by
  let u₀ : WaveX (s - 1) := rangeInput s ρ (rangeSol m ω α₀ s hs p ρ)
  let D₀ : WaveV s →L[ℝ] WaveV (s - 1) :=
    (ω ^ (2 * p + 1)) • ((projV (s - 1)).comp
      ((waveOddPowDerivCLM (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
        u₀).comp ((waveVToX (s - 1)).comp (waveDtV s))))
  have hcont_drv : ContinuousWithinAt
      (fun α ↦ rangeDerivV m ω α s hs p ρ (rangeSol m ω α₀ s hs p ρ)) (Set.Ici α_min) α₀ := by
    have heq : (fun α ↦ rangeDerivV m ω α s hs p ρ (rangeSol m ω α₀ s hs p ρ)) =
        (ContinuousLinearMap.compL ℝ (WaveV s) (WaveV (s - 1)) (WaveV s)).flip D₀ ∘
          (fun α ↦ linWaveInvPred m ω α s) := by
      ext α ζ μ; rfl
    rw [heq]
    exact (ContinuousLinearMap.continuous _).continuousWithinAt.comp hcont_inv (mapsTo_univ _ _)
  have hev_diff : ∀ᶠ α in 𝓝[Set.Ici α_min] α₀,
      ‖rangeDerivV m ω α s hs p ρ (rangeSol m ω α₀ s hs p ρ) -
        rangeDerivV m ω α₀ s hs p ρ (rangeSol m ω α₀ s hs p ρ)‖ * C_lip ≤ ε / 6 := by
    have ht : Tendsto (fun α : ℝ ↦
        ‖rangeDerivV m ω α s hs p ρ (rangeSol m ω α₀ s hs p ρ) -
          rangeDerivV m ω α₀ s hs p ρ (rangeSol m ω α₀ s hs p ρ)‖ * C_lip)
        (𝓝[Set.Ici α_min] α₀) (𝓝 0) := by
      have h0 := tendsto_iff_norm_sub_tendsto_zero.1 hcont_drv
      simpa using h0.mul tendsto_const_nhds
    exact (ht.eventually (gt_mem_nhds (by positivity : 0 < ε / 6))).mono fun _ h ↦ h.le
  filter_upwards [hev_lip, hev_diff] with α hlip_bd hdiff_bd
  calc ‖(rangeDerivV m ω α s hs p ρ (rangeSol m ω α₀ s hs p ρ) -
          rangeDerivV m ω α₀ s hs p ρ (rangeSol m ω α₀ s hs p ρ))
          (rangeSol m ω α s hs p ρ - rangeSol m ω α₀ s hs p ρ)‖
      ≤ ‖rangeDerivV m ω α s hs p ρ (rangeSol m ω α₀ s hs p ρ) -
          rangeDerivV m ω α₀ s hs p ρ (rangeSol m ω α₀ s hs p ρ)‖ *
          ‖rangeSol m ω α s hs p ρ - rangeSol m ω α₀ s hs p ρ‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖rangeDerivV m ω α s hs p ρ (rangeSol m ω α₀ s hs p ρ) -
          rangeDerivV m ω α₀ s hs p ρ (rangeSol m ω α₀ s hs p ρ)‖ * (C_lip * |α - α₀|) :=
        mul_le_mul_of_nonneg_left hlip_bd (norm_nonneg _)
    _ = (‖rangeDerivV m ω α s hs p ρ (rangeSol m ω α₀ s hs p ρ) -
          rangeDerivV m ω α₀ s hs p ρ (rangeSol m ω α₀ s hs p ρ)‖ * C_lip) * |α - α₀| := by
        ring
    _ ≤ (ε / 6) * |α - α₀| := mul_le_mul_of_nonneg_right hdiff_bd (abs_nonneg _)

/-- Closed-ray parameter-derivative estimate on `[W₀^{2p} thetaNorm p ρ^{2p} / 4, ∞)` for
`α ↦ rangeSol m ω α s hs p ρ`: yields `v'` satisfying `HasDerivWithinAt` with
`\Vert v' \Vert_{V^s} \le C(p, m, k₀) \sqrt{\rho}`. -/
theorem est_der_rangeeq_within {m : ℝ} (hm : 0 < m) (hm_irr : Irrational m) {p k₀ : ℕ}
    (hp : 1 ≤ p) (hk₀ : 2 ≤ k₀) :
    ∃ δ > 0, ∃ M > 0, M ≤ 1 ∧ ∃ C > 0, ∀ {ω W₀ W₁ α₀ ρ s : ℝ},
      0 < W₀ → 1 < W₀ ^ 2 → W₀ ^ 2 < 1 + m → 1 + m < W₁ ^ 2 → W₁ ^ 2 < m + 2 →
      W₁ ^ 2 - W₀ ^ 2 < δ → W₀ ≤ ω → ω ≤ W₁ → 0 < ρ → ρ < M →
      W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 ≤ α₀ →
      (k₀ : ℝ) + 10 ≤ s → s ≤ (k₀ : ℝ) + 20 →
      ∀ hs : 2 < s, ∃ v' : WaveV s,
        HasDerivWithinAt (fun α ↦ rangeSol m ω α s hs p ρ) v'
          (Set.Ici (W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4)) α₀ ∧
        ‖v'‖ ≤ C * Real.sqrt ρ := by
  obtain ⟨δ₀, hδ₀, M, hM, hM1, hcon⟩ := contraction hm hm_irr hp hk₀
  obtain ⟨δ₁, hδ₁, C_nl, hC_nl, hdA⟩ := est_der_nonlinear_map hm hm_irr hp hk₀
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, M, hM, hM1, 2 * C_nl, by positivity, ?_⟩
  intro ω W₀ W₁ α₀ ρ s hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ hω0 hω1 hρ0 hρM hα₀ hs0 hs1 hs
  let α_min : ℝ := W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4
  have hθ : 0 < thetaNorm p := thetaNorm_pos p
  have hα_min_pos : 0 < α_min := by
    have := pow_pos hW₀ (2 * p); have := pow_pos hρ0 (2 * p); positivity
  have hδ_0 : W₁ ^ 2 - W₀ ^ 2 < δ₀ := hδ.trans_le (min_le_left _ _)
  have hδ_1 : W₁ ^ 2 - W₀ ^ 2 < δ₁ := hδ.trans_le (min_le_right _ _)
  have hρ1 : ρ ≤ 1 := (hρM.trans_le hM1).le
  have hcon_α : ∀ α ∈ Set.Ici α_min,
      MapsTo (rangeMap m ω α s hs p ρ) (rangeBall s p ρ) (rangeBall s p ρ) ∧
      ∀ v ∈ rangeBall s p ρ, ∀ w ∈ rangeBall s p ρ,
        ‖rangeMap m ω α s hs p ρ v - rangeMap m ω α s hs p ρ w‖ ≤ (1 / 2 : ℝ) * ‖v - w‖ :=
    fun α hα ↦
      let h := hcon hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ_0 hω0 hω1 hρ0 hρM hα hs0 hs1 hs
      ⟨h.1, h.2.1⟩
  have hder₀ := (hcon hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ_0 hω0 hω1 hρ0 hρM hα₀ hs0 hs1 hs).2.2
  obtain ⟨hmap₀, hlip₀⟩ := hcon_α α₀ hα₀
  obtain ⟨hv₀_mem, hv₀_fix, _⟩ := rangeSol_spec_of_contraction hs hρ0.le hmap₀ hlip₀
  set v₀ := rangeSol m ω α₀ s hs p ρ
  let T : WaveV s →L[ℝ] WaveV s := rangeDerivV m ω α₀ s hs p ρ v₀
  have hT : ‖T‖ ≤ 1 / 2 := hder₀ v₀ hv₀_mem
  have hT_lt : ‖T‖ < 1 := hT.trans_lt (by norm_num)
  let S : WaveV s →L[ℝ] WaveV s := ↑(Units.oneSub T hT_lt)⁻¹
  have hS : ‖S‖ ≤ 2 := norm_oneSub_inv_le hT
  have hS_inv : ∀ y : WaveV s, S (y - T y) = y := fun y ↦ by
    have hcomp : S.comp (1 - T) = 1 := Units.inv_mul (Units.oneSub T hT_lt)
    exact congrArg (fun L : WaveV s →L[ℝ] WaveV s ↦ L y) hcomp
  let f₀ : WaveV s := linWaveInvDAlphaPred m ω α₀ s (rangeNonlin hs p ω ρ v₀)
  let v' : WaveV s := S f₀
  have hf₀ : ‖f₀‖ ≤ C_nl * Real.sqrt ρ :=
    hdA hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ_1 hω0 hω1 hρ0 hρ1 hα₀ hs0 hs1 hs v₀ hv₀_mem
  have hv' : ‖v'‖ ≤ 2 * C_nl * Real.sqrt ρ := by
    calc ‖S f₀‖ ≤ ‖S‖ * ‖f₀‖ := S.le_opNorm f₀
      _ ≤ 2 * (C_nl * Real.sqrt ρ) := mul_le_mul hS hf₀ (norm_nonneg _) zero_le_two
      _ = 2 * C_nl * Real.sqrt ρ := by ring
  refine ⟨v', ?_, hv'⟩
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hω_pos : 0 < ω := lt_of_lt_of_le hW₀ hω0
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le hα_min_pos hα₀
  have hd_inv : HasDerivAt (fun α ↦ linWaveInvPred m ω α s) (linWaveInvDAlphaPred m ω α₀ s) α₀ :=
    hasDerivAt_linWaveInvPred hm hω_pos hα₀_pos s
  have hcont_inv : ContinuousWithinAt (fun α ↦ linWaveInvPred m ω α s) (Set.Ici α_min) α₀ :=
    hd_inv.continuousAt.continuousWithinAt
  have hd_A₀ : HasDerivAt (fun α ↦ rangeMap m ω α s hs p ρ v₀) f₀ α₀ :=
    (hd_inv.clm_apply (hasDerivAt_const α₀ (rangeNonlin hs p ω ρ v₀))).congr_deriv (by simp [f₀])
  let M_nl : ℝ := ω ^ (2 * p + 1) * PeriodicBox.algConst box2PiLen (s - 1) ^ (2 * p) *
    ((‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) * ρ) ^ (2 * p + 1)
  have hM_nl : ∀ v ∈ rangeBall s p ρ, ‖rangeNonlin hs p ω ρ v‖ ≤ M_nl :=
    fun v hv ↦ norm_rangeNonlin_ball_le hω_pos hρ0.le hρ1 hp hs1 hs hv
  have hev_lip := rangeSol_eventually_lipschitz_in_alpha hs hρ0.le hα₀ hd_inv hcon_α hM_nl
  have hev_r1 := rangeMap_taylor_rem_eventually_le hm hω_pos hs hp hρ0.le hρ1 hα_min_pos hα₀ hε
    hcon_α hev_lip
  have hev_r2 := rangeDerivV_sub_eventually_le hs hε hcont_inv hev_lip
  have hev_r3 : ∀ᶠ α in 𝓝[Set.Ici α_min] α₀,
      ‖rangeMap m ω α s hs p ρ v₀ - rangeMap m ω α₀ s hs p ρ v₀ - (α - α₀) • f₀‖ ≤
      (ε / 6) * |α - α₀| := by
    have hlo := (Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO.1 hd_A₀)
      (by positivity : 0 < ε / 6)).filter_mono (nhdsWithin_le_nhds (s := Set.Ici α_min))
    refine hlo.mono fun α h ↦ ?_
    simpa [Real.norm_eq_abs] using h
  filter_upwards [self_mem_nhdsWithin, hev_r1, hev_r2, hev_r3] with α hα hr1 hr2 hr3
  obtain ⟨hmap, hlip⟩ := hcon_α α hα
  obtain ⟨_, hv_fix, _⟩ := rangeSol_spec_of_contraction hs hρ0.le hmap hlip
  set v := rangeSol m ω α s hs p ρ
  have hid : (v - v₀) - T (v - v₀) - (α - α₀) • f₀ =
      (rangeMap m ω α s hs p ρ v - rangeMap m ω α s hs p ρ v₀ -
        rangeDerivV m ω α s hs p ρ v₀ (v - v₀)) +
      (rangeDerivV m ω α s hs p ρ v₀ - T) (v - v₀) +
      (rangeMap m ω α s hs p ρ v₀ - rangeMap m ω α₀ s hs p ρ v₀ - (α - α₀) • f₀) := by
    rw [hv_fix, hv₀_fix, sub_apply]; abel
  have hid2 : v - v₀ - (α - α₀) • v' = S ((v - v₀) - T (v - v₀) - (α - α₀) • f₀) := by
    rw [map_sub, hS_inv, map_smul]
  rw [hid2, Real.norm_eq_abs]
  calc ‖S ((v - v₀) - T (v - v₀) - (α - α₀) • f₀)‖
      ≤ ‖S‖ * ‖(v - v₀) - T (v - v₀) - (α - α₀) • f₀‖ := S.le_opNorm _
    _ ≤ 2 * ((ε / 6) * |α - α₀| + (ε / 6) * |α - α₀| + (ε / 6) * |α - α₀|) := by
        refine mul_le_mul hS ?_ (norm_nonneg _) zero_le_two
        rw [hid]
        exact (norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add hr1 hr2)) hr3)
    _ = ε * |α - α₀| := by ring

/-- Open-ray parameter-derivative estimate for `α ↦ rangeSol m ω α s hs p ρ` when
`W₀^{2p} thetaNorm p ρ^{2p} / 4 < α₀`: yields `v'` satisfying `HasDerivAt` with
`\Vert v' \Vert_{V^s} \le C(p, m, k₀) \sqrt{\rho}`. -/
theorem est_der_rangeeq {m : ℝ} (hm : 0 < m) (hm_irr : Irrational m) {p k₀ : ℕ}
    (hp : 1 ≤ p) (hk₀ : 2 ≤ k₀) :
    ∃ δ > 0, ∃ M > 0, M ≤ 1 ∧ ∃ C > 0, ∀ {ω W₀ W₁ α₀ ρ s : ℝ},
      0 < W₀ → 1 < W₀ ^ 2 → W₀ ^ 2 < 1 + m → 1 + m < W₁ ^ 2 → W₁ ^ 2 < m + 2 →
      W₁ ^ 2 - W₀ ^ 2 < δ → W₀ ≤ ω → ω ≤ W₁ → 0 < ρ → ρ < M →
      W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 < α₀ →
      (k₀ : ℝ) + 10 ≤ s → s ≤ (k₀ : ℝ) + 20 →
      ∀ hs : 2 < s, ∃ v' : WaveV s,
        HasDerivAt (fun α ↦ rangeSol m ω α s hs p ρ) v' α₀ ∧ ‖v'‖ ≤ C * Real.sqrt ρ := by
  obtain ⟨δ, hδ, M, hM, hM1, C, hC, hwithin⟩ := est_der_rangeeq_within hm hm_irr hp hk₀
  refine ⟨δ, hδ, M, hM, hM1, C, hC, ?_⟩
  intro ω W₀ W₁ α₀ ρ s hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ_lt hω0 hω1 hρ0 hρM hα₀ hs0 hs1 hs
  obtain ⟨v', hdw, hbd⟩ := hwithin hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ_lt hω0 hω1 hρ0 hρM hα₀.le
    hs0 hs1 hs
  exact ⟨v', hdw.hasDerivAt (Ici_mem_nhds hα₀), hbd⟩

end ParameterRegularity

/-! ### 4. Concrete Non-Vacuity and Non-Triviality Witnesses -/
section Witnesses
/-- Existence of a nondegenerate frequency interval `[W₀, W₁]` straddling `√(1 + m)` inside
`(1, √(m + 2))` with `W₁² - W₀² < δ` for any `m > 0` and any width tolerance `δ > 0`. -/
theorem exists_freq_interval {m : ℝ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W₀ W₁ : ℝ, 0 < W₀ ∧ W₀ < W₁ ∧ 1 < W₀ ^ 2 ∧ W₀ ^ 2 < 1 + m ∧
      1 + m < W₁ ^ 2 ∧ W₁ ^ 2 < m + 2 ∧ W₁ ^ 2 - W₀ ^ 2 < δ := by
  let ε : ℝ := min (min (m / 2) (1 / 2)) (δ / 4)
  have hε : 0 < ε := by positivity
  have hεm : ε ≤ m / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεδ : ε ≤ δ / 4 := min_le_right _ _
  let W₀ : ℝ := Real.sqrt (1 + m - ε)
  let W₁ : ℝ := Real.sqrt (1 + m + ε)
  have hW₀_sq : W₀ ^ 2 = 1 + m - ε := Real.sq_sqrt (by linarith)
  have hW₁_sq : W₁ ^ 2 = 1 + m + ε := Real.sq_sqrt (by linarith)
  refine ⟨W₀, W₁, Real.sqrt_pos.2 (by linarith), Real.sqrt_lt_sqrt (by linarith) (by linarith), ?_⟩
  rw [hW₀_sq, hW₁_sq]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma coeff_sinSinMode_three_one {s : ℝ} (hs : 1 < s) :
    (sobolevPow hs (sinSinMode s 1 1).1 3).coeff ![3, 1] = (3 / 64 : ℂ) := by
  let u := (sinSinMode s 1 1).1
  let S : Finset (Fin 2 → ℤ) := {![1, 1], ![1, -1], ![-1, 1], ![-1, -1]}
  have hmem_S : ∀ m ∉ S, u.coeff m = 0 := fun m hm ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [u, sinSinMode_coeff, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
  have hs_mul (w : PeriodicBox.PeriodicBoxSobolev box2PiLen s) (k : Fin 2 → ℤ) :
      (PeriodicBox.mul (by norm_num; exact hs) u w).coeff k =
        u.coeff ![1, 1] * w.coeff (k - ![1, 1]) + u.coeff ![1, -1] * w.coeff (k - ![1, -1]) +
        u.coeff ![-1, 1] * w.coeff (k - ![-1, 1]) +
        u.coeff ![-1, -1] * w.coeff (k - ![-1, -1]) := by
    rw [PeriodicBox.mul_coeff, tsum_eq_sum fun m hm ↦ by rw [hmem_S m hm, zero_mul]]
    have h12 : ![1, 1] ∉ ({![1, -1], ![-1, 1], ![-1, -1]} : Finset (Fin 2 → ℤ)) := by decide
    have h23 : ![1, -1] ∉ ({![-1, 1], ![-1, -1]} : Finset (Fin 2 → ℤ)) := by decide
    have h34 : ![-1, 1] ∉ ({![-1, -1]} : Finset (Fin 2 → ℤ)) := by decide
    simp only [S, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_insert h34,
      Finset.sum_singleton]; ring
  have hsq : sobolevPow hs u 2 = PeriodicBox.mul (by norm_num; exact hs) u u := by
    simpa only [sobolevPow_one] using sobolevPow_add hs u 1 1
  have hcu : sobolevPow hs u 3 =
      PeriodicBox.mul (by norm_num; exact hs) u (sobolevPow hs u 2) := by
    simpa only [sobolevPow_one] using sobolevPow_add hs u 1 2
  rw [hcu, hs_mul, hsq, hs_mul, hs_mul, hs_mul, hs_mul]
  simp only [u, sinSinMode_coeff]
  norm_num [funext_iff, Fin.forall_fin_two]

/-- Positive non-degeneracy witness for `p = 1`: `rangeMap m ω α s hs 1 ρ 0 ≠ 0` whenever
`m, ω, α, ρ > 0`. -/
theorem rangeMap_zero_ne_zero {m ω α ρ s : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α)
    (hρ : 0 < ρ) (hs : 2 < s) : rangeMap m ω α s hs 1 ρ 0 ≠ 0 := by
  intro h
  have hc := congrArg (fun w : WaveV s ↦ w.1.coeff ![3, 1]) h
  rw [rangeMap_def, linWaveInvPred_coeff hm hω hα, rangeNonlin_zero, SetLike.val_smul,
    PeriodicBox.real_smul_coeff, projV_apply_coeff,
    ite_eq_right (fun h' : isKernelMode ![3, 1] ↦ by simp [isKernelMode_def] at h'),
    waveOddPow_coe, show (2 * 1 + 1 : ℕ) = 3 by rfl,
    coeff_sinSinMode_three_one (by linarith : 1 < s - 1)] at hc
  simp only [Submodule.coe_zero, PeriodicBox.zero_coeff, mul_eq_zero] at hc
  rcases hc with hsym | hval
  · rw [invSymbol_def,
      ite_eq_right (fun h' : isKernelMode ![3, 1] ∨ (![3, 1] : Fin 2 → ℤ) 1 = 0 ↦ by
        simp [isKernelMode_def] at h'), inv_eq_zero] at hsym
    exact linWaveSymbol_ne_zero hm hω hα (by simp) hsym
  · have hrl := congrArg Complex.re (by simpa using hval :
      -((ω ^ (2 * 1 + 1) * ρ ^ (2 * 1 + 1) : ℝ) : ℂ) * (3 / 64 : ℂ) = 0)
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.zero_re] at hrl
    norm_num at hrl
    rcases hrl with rfl | rfl <;> linarith

/-- Positive non-degeneracy witness for `p = 1`: under contraction hypotheses, `rangeSol` is
strictly non-zero whenever `m, ω, α, ρ > 0`. -/
theorem rangeSol_ne_zero {m ω α ρ s : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α)
    (hρ : 0 < ρ) (hs : 2 < s)
    (hfix : rangeMap m ω α s hs 1 ρ (rangeSol m ω α s hs 1 ρ) = rangeSol m ω α s hs 1 ρ) :
    rangeSol m ω α s hs 1 ρ ≠ 0 :=
  fun hz ↦ rangeMap_zero_ne_zero hm hω hα hρ hs (by rwa [hz] at hfix)

end Witnesses
end Papers.arxiv_2302_12092
end
