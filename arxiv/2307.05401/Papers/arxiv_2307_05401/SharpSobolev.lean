module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Hyder, Quôc Anh Ngô, "On the Hang–Yang
   conjecture for GJMS equations on $${\mathbb {S}}^n$$", arXiv:2307.05401,
   https://arxiv.org/abs/2307.05401, DOI: https://doi.org/10.1007/s00208-023-02678-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.SphereSobolev.HigherOrderRegularity
public import Papers.arxiv_2307_05401.MainTheorem
public import Papers.arxiv_2307_05401.SobolevOrder
public import Papers.arxiv_2307_05401.VariationalMinimizer

import PaperLib.Geometry.Riemannian.SphereSobolev.Volume

/-!
# Sharp GJMS Sobolev and Logarithmic Sobolev Inequalities on `Sⁿ`

This module combines the variational existence and spectral Euler–Lagrange equation
(`VariationalMinimizer`), nonlinear spherical GJMS elliptic regularity (`HigherOrderRegularity`),
the main Liouville classification (`MainTheorem`), and the Sobolev inequality ordering hierarchy
(`SobolevOrder`) to establish Lemma `\label{lem-SSexistence}`, Theorem `\label{thm-SS}`
(`\eqref{eq-sSobolev}`, including the critical case `\eqref{eq-cSobolev}`), and Corollary
`\label{cor-SS-limit}` (`\eqref{eq-sSobolev-limit}`) of Hyder–Ngô under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.05401».exists_smooth_sobolev_minimizer`: full Lemma `\label{lem-SSexistence}`
  producing a positive smooth minimizer `v_ε ∈ C^∞(Sⁿ)` solving the classical Euler–Lagrange PDE
  `P_n^{2m}(v_ε) - ε ((n - 2m) / 2) Q_n^{2m} v_ε = S_ε v_ε^{-α}`.
* `Papers.«arxiv-2307.05401».sharp_sobolev_gjms`,
  `Papers.«arxiv-2307.05401».sharp_sobolev_gjms_smooth`,
  `Papers.«arxiv-2307.05401».sharp_sobolev_gjms_const_eq`: Theorem `\label{thm-SS}`
  (`\eqref{eq-sSobolev}`) on `H^m(Sⁿ)` and `C^∞(Sⁿ)`, together with constant-function equality.
* `Papers.«arxiv-2307.05401».sharp_critical_sobolev_gjms`: Remark `\label{rmk}` critical
  specialization `\eqref{eq-cSobolev}` (`α = 2n + 1`).
* `Papers.«arxiv-2307.05401».sharp_log_sobolev_gjms`,
  `Papers.«arxiv-2307.05401».sharp_log_sobolev_gjms_smooth`,
  `Papers.«arxiv-2307.05401».sharp_log_sobolev_gjms_const_eq`: Corollary `\label{cor-SS-limit}`
  (`\eqref{eq-sSobolev-limit}`) on `H^m(Sⁿ)` and `C^∞(Sⁿ)`, together with constant-function
  equality.
* `Papers.«arxiv-2307.05401».sharp_sobolev_order_chain_gjms`: Proposition `\label{prop-order}`
  instantiated directly on `SphereSobolevH m n` with `gjmsSpectralEnergy m n`.

## Source correspondence

`main.tex` (`arXiv:2307.05401`):
* `\label{lem-SSexistence}` (lines 1354–1425):
  `Papers.«arxiv-2307.05401».exists_smooth_sobolev_minimizer`.
* `\label{thm-SS}` (`\eqref{eq-sSobolev}`, lines 288–295, proof lines 1429–1459):
  `Papers.«arxiv-2307.05401».sharp_sobolev_gjms`,
  `Papers.«arxiv-2307.05401».sharp_sobolev_gjms_smooth`,
  `Papers.«arxiv-2307.05401».sharp_sobolev_gjms_const_eq`.
* `\label{rmk}` (`\eqref{eq-cSobolev}`, lines 303–308):
  `Papers.«arxiv-2307.05401».sharp_critical_sobolev_gjms`.
* `\label{cor-SS-limit}` (`\eqref{eq-sSobolev-limit}`, lines 324–335):
  `Papers.«arxiv-2307.05401».sharp_log_sobolev_gjms`,
  `Papers.«arxiv-2307.05401».sharp_log_sobolev_gjms_smooth`,
  `Papers.«arxiv-2307.05401».sharp_log_sobolev_gjms_const_eq`.
* `\label{prop-order}` (lines 1471–1550):
  `Papers.«arxiv-2307.05401».sharp_sobolev_order_chain_gjms`.

## Formalization notes

None (see `SobolevOrder.lean` and `README.md#formalization-notes` for the `γ > 0` sign clarification
in intermediate
proof steps `\eqref{eq-sSobolev-limit-2}` and `\eqref{eq-sSobolev-limit-3}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05401

open ConformalGeometry Filter MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: Smooth Positive Variational Minimizer (`\label{lem-SSexistence}`) -/

private lemma norm_toLp_ofSmooth_sq (m n : ℕ)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) :
    ‖(ofSmooth m n hv).toLp‖ ^ 2 =
      ∫ x, (v x) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  have h1 : (ofSmooth m n hv).toLp =
      ContinuousMap.toLp 2 σ ℝ ⟨v, hv.continuous⟩ := toLp_ofSmooth m n hv
  rw [h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (μ := σ) (𝕜 := ℝ)
    ⟨v, hv.continuous⟩] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial]
  dsimp only [ContinuousMap.coe_mk]
  ring

/-- **Lemma `\label{lem-SSexistence}`** of Hyder–Ngô: for odd `n ≥ 3`, `2 * m = n + 1`,
`ε ∈ (0, 1)`, and `α ∈ (0, 1) ∪ (1, 2n + 1]`, the variational infimum `sobolevInf` is finite and
attained by a positive smooth function `v_ε ∈ C^∞(Sⁿ)` solving the classical Euler–Lagrange PDE
`P_n^{2m}(v_ε) - ε ((n - 2m) / 2) Q_n^{2m} v_ε = S_ε v_ε^{-α}` on `Sⁿ`, where
`S_ε = sobolevInf / (∫ v_ε^{1 - α})^{(α + 1) / (α - 1)}`. -/
theorem exists_smooth_sobolev_minimizer {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hm : 2 * m = n + 1) {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioc 1 (2 * (n : ℝ) + 1)) :
    let hn2 : 2 ≤ n := by omega
    let hnm : n < 2 * m := by omega
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
    BddBelow (sobolevFunctional m n hn2 hnm ε α '' sobolevAdmissible m n hn2 hnm) ∧
      ∃ v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ,
        ∃ hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v,
          (∀ x, 0 < v x) ∧
          sobolevFunctional m n hn2 hnm ε α (ofSmooth m n hv) = sobolevInf m n hn2 hnm ε α ∧
          (∫ x, (v x) ^ (1 - α) ∂σ) ^ (2 / (α - 1)) *
              (∫ x, (v x * gjmsOperator m n v x -
                ε * ((((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n) * (v x) ^ 2) ∂σ) =
            sobolevInf m n hn2 hnm ε α ∧
          ∀ x, gjmsOperator m n v x -
              ε * ((((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n) * v x =
            (sobolevInf m n hn2 hnm ε α /
              (∫ y, (v y) ^ (1 - α) ∂σ) ^ ((α + 1) / (α - 1))) * (v x) ^ (-α) := by
  have hn2 : 2 ≤ n := by omega
  have hnm : n < 2 * m := by omega
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  obtain ⟨hbdd, -, u, hu_adm, hu_min, hEL⟩ := exists_sobolev_minimizer hodd hn hm hε0 hε1 hα
  have hv_pos : ∀ x, 0 < toContinuous hn2 hnm u x :=
    (mem_sobolevAdmissible_iff m n hn2 hnm).mp hu_adm
  let v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ := fun x ↦ toContinuous hn2 hnm u x
  set S_ε : ℝ := sobolevInf m n hn2 hnm ε α /
    (∫ y, (v y) ^ (1 - α) ∂σ) ^ ((α + 1) / (α - 1))
  obtain ⟨hv_cd, hv_pde⟩ :=
    contMDiff_infty_and_gjmsEq_of_spectral_power_eq hodd hn hnm hε0.le hε1 u hv_pos hEL
  have hu_eq : ofSmooth m n hv_cd = u := by
    apply SphereSobolevH.ext
    have hcm : (⟨v, hv_cd.continuous⟩ : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) =
        toContinuous hn2 hnm u := ContinuousMap.ext fun _ ↦ rfl
    rw [toLp_ofSmooth m n hv_cd, hcm, toLp_toContinuous_eq hn2 hnm u]
  have hint_eq : (∫ x, (v x) ^ (1 - α) ∂σ) ^ (2 / (α - 1)) *
      (∫ x, (v x * gjmsOperator m n v x -
        ε * ((((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n) * (v x) ^ 2) ∂σ) =
      sobolevInf m n hn2 hnm ε α := by
    have hE := gjmsSpectralEnergy_ofSmooth_eq_integral m n hv_cd
    have hL2 := norm_toLp_ofSmooth_sq m n hv_cd
    have hμ0 := gjmsSpectralWeight_zero_eq_half_sub_mul_gjmsQCurvature m hodd
    have hfun := hu_min
    rw [← hu_eq, sobolevFunctional_def, hE, hL2, hμ0] at hfun
    have hsub : ∫ x, (v x * gjmsOperator m n v x -
          ε * ((((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n) * (v x) ^ 2) ∂σ =
        (∫ x, v x * gjmsOperator m n v x ∂σ) -
          ε * ((((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n) * ∫ x, (v x) ^ 2 ∂σ := by
      have hint1 : Integrable (fun x ↦ v x * gjmsOperator m n v x) σ :=
        (hv_cd.continuous.mul (contMDiff_infty_gjmsOperator hv_cd).continuous
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      have hint2 : Integrable
          (fun x ↦ ε * ((((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n) * (v x) ^ 2) σ :=
        (continuous_const.mul (hv_cd.continuous.pow 2)
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      rw [integral_sub hint1 hint2, integral_const_mul]
    rw [hsub]
    simpa only [toContinuous_ofSmooth, ContinuousMap.coe_mk] using hfun
  exact ⟨hbdd, v, hv_cd, hv_pos, by rwa [hu_eq], hint_eq, hv_pde⟩

/-! ### Section 2: Sharp Sobolev Inequality (`\label{thm-SS}`) -/

private lemma gamma_ratio_eq_gjmsSpectralWeight_zero {m n : ℕ} (hodd : Odd n)
    (hm : 2 * m = n + 1) :
    Real.Gamma ((n : ℝ) / 2 + (((n + 1) / 2 : ℕ) : ℝ)) /
        Real.Gamma ((n : ℝ) / 2 - (((n + 1) / 2 : ℕ) : ℝ)) =
      gjmsSpectralWeight m n 0 := by
  have hm_eq : (n + 1) / 2 = m := by omega
  rw [hm_eq, gjmsSpectralWeight_eq_gjmsEigenvalue m hodd 0, TauCeti.Sobolev.gjmsEigenvalue_def]
  simp only [Nat.cast_zero, zero_add]

/-- **Theorem `\label{thm-SS}`** (`\eqref{eq-sSobolev}`): for odd `n ≥ 3`, `2 * m = n + 1`,
`α ∈ (0, 1) ∪ (1, 2n + 1]`, and every `φ ∈ H^m(Sⁿ)` with strictly positive continuous
representative `toContinuous φ > 0`, the sharp GJMS Sobolev inequality holds. -/
theorem sharp_sobolev_gjms {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hm : 2 * m = n + 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioc 1 (2 * (n : ℝ) + 1))
    (φ : SphereSobolevH m n)
    (hφ_pos : ∀ x, 0 < toContinuous (by omega : 2 ≤ n) (by omega : n < 2 * m) φ x) :
    SobolevIneqAt n α (toContinuous (by omega : 2 ≤ n) (by omega : n < 2 * m) φ)
      (gjmsSpectralEnergy m n φ) := by
  have hn2 : 2 ≤ n := by omega
  have hnm : n < 2 * m := by omega
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere
  have hα_pos : 0 < α := by rcases hα with h | h <;> linarith [h.1]
  have hα_ne : α ≠ 1 := by
    rcases hα with h | h
    · exact h.2.ne
    · exact h.1.ne'
  have hα_le_crit : α ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n) := by
    have hcrit : ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n) = 2 * (n : ℝ) + 1 := by
      have hmR : (2 : ℝ) * (m : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hm
      rw [hmR]
      have : (n : ℝ) + 1 - (n : ℝ) = 1 := by ring
      rw [this, div_one]; ring
    rw [hcrit]
    rcases hα with h | h
    · have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [h.2]
    · exact h.2
  have hμ0_neg : gjmsSpectralWeight m n 0 < 0 :=
    gjmsSpectralWeight_zero_neg_of_two_mul_eq_succ hodd hm
  have hμ0_eq := gjmsSpectralWeight_zero_eq_half_sub_mul_gjmsQCurvature m hodd
  have hV_pos : 0 < roundSphereVolume n := roundSphereVolume_pos n
  -- Obtain `ε_* ∈ (0, 1)` from Theorem `\label{thm-main}`.
  obtain ⟨ε_star, hε_star, hliouv⟩ := liouville_of_gjmsEq (m := m) hodd hn hnm
  -- For every `ε ∈ (0, ε_*)`, evaluate `sobolevInf = (1 - ε) * μ_0 * |Sⁿ|^{(α+1)/(α-1)}`.
  have hbound_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) ε_star,
      (1 - ε) * gjmsSpectralWeight m n 0 * roundSphereVolume n ^ ((α + 1) / (α - 1)) ≤
        sobolevFunctional m n hn2 hnm ε α φ := by
    intro ε hε
    have hε1 : ε < 1 := lt_trans hε.2 hε_star.2
    obtain ⟨hbdd, v, hv_cd, hv_pos, hv_min, -, hv_pde⟩ :=
      exists_smooth_sobolev_minimizer hodd hn hm hε.1 hε1 hα
    have hinf_neg : sobolevInf m n hn2 hnm ε α < 0 := by
      have hconst_adm : ofConst m n 1 ∈ sobolevAdmissible m n hn2 hnm := by
        rw [mem_sobolevAdmissible_iff]; intro x; rw [toContinuous_ofConst]; exact zero_lt_one
      have hle : sobolevInf m n hn2 hnm ε α ≤
          sobolevFunctional m n hn2 hnm ε α (ofConst m n 1) := by
        rw [sobolevInf_def]
        exact csInf_le hbdd ⟨ofConst m n 1, hconst_adm, rfl⟩
      rw [sobolevFunctional_ofConst hn2 hnm zero_lt_one hα_ne] at hle
      exact hle.trans_lt (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (sub_pos.mpr hε1) hμ0_neg)
        (Real.rpow_pos_of_pos hV_pos _))
    have hA_pos : 0 < ∫ y, (v y) ^ (1 - α) ∂σ := by
      have huniv_ne : (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).Nonempty :=
        ⟨southPole n, Set.mem_univ _⟩
      obtain ⟨p₀, -, hp₀_min⟩ :=
        IsCompact.exists_isMinOn isCompact_univ huniv_ne hv_cd.continuous.continuousOn
      obtain ⟨p₁, -, hp₁_max⟩ :=
        IsCompact.exists_isMaxOn isCompact_univ huniv_ne hv_cd.continuous.continuousOn
      have hp₀ : ∀ p, v p₀ ≤ v p := fun p ↦ hp₀_min (Set.mem_univ p)
      have hp₁ : ∀ p, v p ≤ v p₁ := fun p ↦ hp₁_max (Set.mem_univ p)
      have hconst_pos : 0 < (v p₀) ^ (1 - α) := Real.rpow_pos_of_pos (hv_pos p₀) _
      have hc_lb : ∃ c > 0, ∀ p, c ≤ (v p) ^ (1 - α) := by
        by_cases h1 : 1 - α ≥ 0
        · exact ⟨(v p₀) ^ (1 - α), hconst_pos, fun p ↦
            Real.rpow_le_rpow (hv_pos p₀).le (hp₀ p) h1⟩
        · exact ⟨(v p₁) ^ (1 - α), Real.rpow_pos_of_pos (hv_pos p₁) _, fun p ↦
            Real.rpow_le_rpow_of_nonpos (hv_pos p) (hp₁ p) (le_of_not_ge h1)⟩
      obtain ⟨c, hc, hcle⟩ := hc_lb
      have hint_pos : 0 < ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, c ∂σ := by
        rw [integral_const, smul_eq_mul, TauCeti.Sobolev.toSphere_real_univ_eq_roundSphereVolume]
        exact mul_pos hV_pos hc
      exact hint_pos.trans_le (integral_mono (integrable_const c)
        ((hv_cd.continuous.rpow_const fun x ↦ Or.inl (hv_pos x).ne').integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) hcle)
    set S_ε : ℝ := sobolevInf m n hn2 hnm ε α / (∫ y, (v y) ^ (1 - α) ∂σ) ^ ((α + 1) / (α - 1))
    have hS_neg : S_ε < 0 :=
      div_neg_of_neg_of_pos hinf_neg (Real.rpow_pos_of_pos hA_pos _)
    -- Rescale `v` by `c := (μ_0 / S_ε) ^ (1 / (α + 1)) > 0` to obtain a solution to `GjmsEq`.
    have hratio_pos : 0 < gjmsSpectralWeight m n 0 / S_ε :=
      div_pos_of_neg_of_neg hμ0_neg hS_neg
    set c : ℝ := (gjmsSpectralWeight m n 0 / S_ε) ^ (1 / (α + 1))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hratio_pos _
    have hc_pow : c ^ (α + 1) = gjmsSpectralWeight m n 0 / S_ε := by
      dsimp only [c]
      rw [← Real.rpow_mul hratio_pos.le, one_div_mul_cancel (by linarith : α + 1 ≠ 0),
        Real.rpow_one]
    let w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ := fun x ↦ c * v x
    have hw_cd : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w := contMDiff_const.mul hv_cd
    have hw_pos : ∀ x, 0 < w x := fun x ↦ mul_pos hc_pos (hv_pos x)
    have hw_sol : GjmsEq m n ε α w := by
      rw [gjmsEq_iff]
      intro x
      have hsmul : gjmsOperator m n w x = c * gjmsOperator m n v x := by
        have hw_eq : w = c • v := funext fun _ ↦ rfl
        have h1 := congrFun (gjmsOperator_smul (m := m) (n := n) c
          (hv_cd.of_le (WithTop.coe_le_coe.mpr le_top))) x
        rw [hw_eq]
        simpa only [Pi.smul_apply, smul_eq_mul] using h1
      have hpde_x := hv_pde x
      have hw_rpow : (w x) ^ (-α) = c ^ (-α) * (v x) ^ (-α) :=
        Real.mul_rpow hc_pos.le (hv_pos x).le
      have hc_mul : c * S_ε = (((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n * c ^ (-α) := by
        rw [← hμ0_eq]
        have h1 : c ^ (α + 1) * S_ε = gjmsSpectralWeight m n 0 := by
          rw [hc_pow, div_mul_cancel₀ _ hS_neg.ne]
        have h2 : c ^ (α + 1) * c ^ (-α) = c := by
          rw [← Real.rpow_add hc_pos]
          have : α + 1 + -α = 1 := by ring
          rw [this, Real.rpow_one]
        calc c * S_ε = c ^ (α + 1) * c ^ (-α) * S_ε := by rw [h2]
          _ = (c ^ (α + 1) * S_ε) * c ^ (-α) := by ring
          _ = gjmsSpectralWeight m n 0 * c ^ (-α) := by rw [h1]
      rw [hsmul, hw_rpow]
      dsimp only [w]
      have hlin : c * gjmsOperator m n v x =
          ε * ((((n : ℝ) - 2 * m) / 2) * gjmsQCurvature m n) * (c * v x) +
            (c * S_ε) * (v x) ^ (-α) := by linarith [congrArg (c * ·) hpde_x]
      rw [hlin, hc_mul]
      ring
    -- By Theorem `\label{thm-main}`, `w` (and hence `v`) is constant!
    obtain ⟨c_w, hcw⟩ := hliouv (Or.inl ⟨hε, ⟨hα_pos, hα_le_crit⟩⟩) hw_cd hw_pos hw_sol
    set c_v : ℝ := c_w / c
    have hcv_pos : 0 < c_v := by
      have hp := hw_pos (southPole n)
      rw [hcw (southPole n)] at hp
      exact div_pos hp hc_pos
    have hv_const : ∀ x, v x = c_v := fun x ↦ by
      have hx := hcw x
      dsimp only [w] at hx
      dsimp only [c_v]
      field_simp [hc_pos.ne']
      linarith
    have hofSmooth_eq : ofSmooth m n hv_cd = ofConst m n c_v := by
      apply SphereSobolevH.ext
      rw [toLp_ofSmooth, toLp_ofConst]
      congr 1
      ext x
      exact hv_const x
    have hinf_val : sobolevInf m n hn2 hnm ε α =
        (1 - ε) * gjmsSpectralWeight m n 0 * roundSphereVolume n ^ ((α + 1) / (α - 1)) := by
      rw [← hv_min, hofSmooth_eq, sobolevFunctional_ofConst hn2 hnm hcv_pos hα_ne]
    rw [← hinf_val, sobolevInf_def]
    exact csInf_le hbdd ⟨φ, (mem_sobolevAdmissible_iff m n hn2 hnm).mpr hφ_pos, rfl⟩
  -- Pass to the limit `ε → 0⁺`.
  have hlim_lhs : Tendsto
      (fun ε : ℝ ↦ (1 - ε) * gjmsSpectralWeight m n 0 * roundSphereVolume n ^ ((α + 1) / (α - 1)))
      (𝓝[>] 0)
      (𝓝 (gjmsSpectralWeight m n 0 * roundSphereVolume n ^ ((α + 1) / (α - 1)))) := by
    have h1 : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (continuous_id.tendsto' 0 0 rfl |>.mono_left nhdsWithin_le_nhds)
    simpa only [sub_zero, one_mul] using
      (h1.mul_const (gjmsSpectralWeight m n 0)).mul_const
        (roundSphereVolume n ^ ((α + 1) / (α - 1)))
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ sobolevFunctional m n hn2 hnm ε α φ) (𝓝[>] 0)
      (𝓝 ((∫ x, (toContinuous hn2 hnm φ x) ^ (1 - α) ∂σ) ^ (2 / (α - 1)) *
        gjmsSpectralEnergy m n φ)) := by
    simp_rw [sobolevFunctional_def]
    have hlin : Tendsto
        (fun ε : ℝ ↦ gjmsSpectralEnergy m n φ - ε * gjmsSpectralWeight m n 0 * ‖φ.toLp‖ ^ 2)
        (𝓝[>] 0) (𝓝 (gjmsSpectralEnergy m n φ - 0 * gjmsSpectralWeight m n 0 * ‖φ.toLp‖ ^ 2)) :=
      tendsto_const_nhds.sub
        (((continuous_id.tendsto' 0 0 rfl |>.mono_left nhdsWithin_le_nhds).mul_const _).mul_const
          _)
    simpa only [zero_mul, sub_zero] using hlin.const_mul _
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (1 - ε) * gjmsSpectralWeight m n 0 * roundSphereVolume n ^ ((α + 1) / (α - 1)) ≤
        sobolevFunctional m n hn2 hnm ε α φ :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hε_star.1) hbound_eps
  have hineq := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
  rw [sobolevIneqAt_iff, riemannianVolume_sphere_eq_toSphere (n := n),
    gamma_ratio_eq_gjmsSpectralWeight_zero hodd hm]
  exact hineq

/-- **Theorem `\label{thm-SS}`** (`\eqref{eq-sSobolev}`) stated directly on smooth positive
functions `φ ∈ C^∞(Sⁿ)` with classical GJMS energy `∫ φ P_n^{2m}(φ) dμ_{Sⁿ}`. -/
theorem sharp_sobolev_gjms_smooth {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hm : 2 * m = n + 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioc 1 (2 * (n : ℝ) + 1))
    {φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x) :
    SobolevIneqAt n α φ
      (∫ x, φ x * gjmsOperator m n φ x
        ∂riemannianVolume (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  have hfun : (toContinuous (by omega : 2 ≤ n) (by omega : n < 2 * m) (ofSmooth m n hφ) :
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) = φ :=
    funext fun x ↦ by simp only [toContinuous_ofSmooth]
  have h := sharp_sobolev_gjms hodd hn hm hα (ofSmooth m n hφ) (by
    intro x; rw [hfun]; exact hφ_pos x)
  rw [hfun, gjmsSpectralEnergy_ofSmooth_eq_integral m n hφ,
    ← riemannianVolume_sphere_eq_toSphere (n := n)] at h
  exact h

/-- Equality holds in Theorem `\label{thm-SS}` (`\eqref{eq-sSobolev}`) for every positive constant
function `c > 0` on `Sⁿ`. -/
theorem sharp_sobolev_gjms_const_eq {m n : ℕ} (hodd : Odd n) (hm : 2 * m = n + 1)
    {α c : ℝ} (hα : α ≠ 1) (hc : 0 < c) :
    (∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, c ^ (1 - α)
        ∂riemannianVolume (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^
        (2 / (α - 1)) * gjmsSpectralEnergy m n (ofConst m n c) =
      (Real.Gamma ((n : ℝ) / 2 + m) / Real.Gamma ((n : ℝ) / 2 - m)) *
        roundSphereVolume n ^ ((α + 1) / (α - 1)) := by
  have hm_eq : (n + 1) / 2 = m := by omega
  rw [gjmsSpectralEnergy_ofConst, ← gamma_ratio_eq_gjmsSpectralWeight_zero hodd hm, hm_eq]
  have h := sobolevIneqAt_const_eq (n := n) hα hc
  rw [hm_eq] at h
  convert h using 2
  ring

/-- **Critical sharp GJMS Sobolev inequality** (`\eqref{eq-cSobolev}`, Remark `\label{rmk}`):
specialization of Theorem `\label{thm-SS}` to the critical exponent `α = 2n + 1`. -/
theorem sharp_critical_sobolev_gjms {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hm : 2 * m = n + 1)
    (φ : SphereSobolevH m n)
    (hφ_pos : ∀ x, 0 < toContinuous (by omega : 2 ≤ n) (by omega : n < 2 * m) φ x) :
    SobolevIneqAt n (2 * (n : ℝ) + 1)
      (toContinuous (by omega : 2 ≤ n) (by omega : n < 2 * m) φ)
      (gjmsSpectralEnergy m n φ) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact sharp_sobolev_gjms hodd hn hm (Or.inr ⟨by linarith, le_rfl⟩) φ hφ_pos

/-! ### Section 3: Sharp Logarithmic Sobolev Inequality (`\label{cor-SS-limit}`) and Order Chain -/

/-- **Corollary `\label{cor-SS-limit}`** (`\eqref{eq-sSobolev-limit}`): for odd `n ≥ 3`,
`2 * m = n + 1`, and every `φ ∈ H^m(Sⁿ)` with strictly positive continuous representative
`toContinuous φ > 0`, the sharp GJMS logarithmic Sobolev inequality holds. -/
theorem sharp_log_sobolev_gjms {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hm : 2 * m = n + 1)
    (φ : SphereSobolevH m n)
    (hφ_pos : ∀ x, 0 < toContinuous (by omega : 2 ≤ n) (by omega : n < 2 * m) φ x) :
    LogSobolevIneqAt n (toContinuous (by omega : 2 ≤ n) (by omega : n < 2 * m) φ)
      (gjmsSpectralEnergy m n φ) := by
  have h2_le : (2 : ℝ) ≤ 2 * (n : ℝ) + 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hβ := sharp_sobolev_gjms hodd hn hm (α := 2) (Or.inr ⟨by norm_num, h2_le⟩) φ hφ_pos
  exact logSobolevIneqAt_of_sobolevIneqAt hodd hn (by norm_num : (1 : ℝ) < 2)
    (toContinuous (by omega) (by omega) φ).continuous hφ_pos hβ

/-- **Corollary `\label{cor-SS-limit}`** (`\eqref{eq-sSobolev-limit}`) stated directly on smooth
positive functions `φ ∈ C^∞(Sⁿ)` with classical GJMS energy `∫ φ P_n^{2m}(φ) dμ_{Sⁿ}`. -/
theorem sharp_log_sobolev_gjms_smooth {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hm : 2 * m = n + 1)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x) :
    LogSobolevIneqAt n φ
      (∫ x, φ x * gjmsOperator m n φ x
        ∂riemannianVolume (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  have hfun : (toContinuous (by omega : 2 ≤ n) (by omega : n < 2 * m) (ofSmooth m n hφ) :
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) = φ :=
    funext fun x ↦ by simp only [toContinuous_ofSmooth]
  have h := sharp_log_sobolev_gjms hodd hn hm (ofSmooth m n hφ) (by
    intro x; rw [hfun]; exact hφ_pos x)
  rw [hfun, gjmsSpectralEnergy_ofSmooth_eq_integral m n hφ,
    ← riemannianVolume_sphere_eq_toSphere (n := n)] at h
  exact h

/-- Equality holds in Corollary `\label{cor-SS-limit}` (`\eqref{eq-sSobolev-limit}`) for every
positive constant function `c > 0` on `Sⁿ`. -/
theorem sharp_log_sobolev_gjms_const_eq {m n : ℕ} (hodd : Odd n) (hm : 2 * m = n + 1)
    {c : ℝ} (hc : 0 < c) :
    Real.exp (-(2 / roundSphereVolume n) *
        ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Real.log c
          ∂riemannianVolume (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) *
      ((roundSphereVolume n)⁻¹ * gjmsSpectralEnergy m n (ofConst m n c)) =
      Real.Gamma ((n : ℝ) / 2 + m) / Real.Gamma ((n : ℝ) / 2 - m) := by
  have hm_eq : (n + 1) / 2 = m := by omega
  rw [gjmsSpectralEnergy_ofConst, ← gamma_ratio_eq_gjmsSpectralWeight_zero hodd hm, hm_eq]
  have h := logSobolevIneqAt_const_eq (n := n) hc
  rw [hm_eq] at h
  convert h using 2
  ring

/-- **Proposition `\label{prop-order}`** instantiated directly on `SphereSobolevH m n` with the
actual spectral GJMS energy `gjmsSpectralEnergy m n`: critical `(2n + 1)` implies subcritical
`β ∈ (1, 2n + 1)`, which implies the logarithmic inequality, which implies `α < 1` (in particular
`α ∈ (0, 1)`). -/
theorem sharp_sobolev_order_chain_gjms {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hm : 2 * m = n + 1)
    {β α : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2 * (n : ℝ) + 1) (hα1 : α < 1)
    (φ : SphereSobolevH m n)
    (hφ_pos : ∀ x, 0 < toContinuous (by omega : 2 ≤ n) (by omega : n < 2 * m) φ x) :
    let v := toContinuous (by omega : 2 ≤ n) (by omega : n < 2 * m) φ
    let E := gjmsSpectralEnergy m n φ
    (SobolevIneqAt n (2 * (n : ℝ) + 1) v E → SobolevIneqAt n β v E) ∧
      (SobolevIneqAt n β v E → LogSobolevIneqAt n v E) ∧
      (LogSobolevIneqAt n v E → SobolevIneqAt n α v E) ∧
      (SobolevIneqAt n β v E → SobolevIneqAt n α v E) :=
  ⟨sobolevIneqAt_of_critical hodd hn hβ1 hβ2 (toContinuous _ _ φ).continuous hφ_pos,
    logSobolevIneqAt_of_sobolevIneqAt hodd hn hβ1 (toContinuous _ _ φ).continuous hφ_pos,
    sobolevIneqAt_of_logSobolevIneqAt hodd hn hα1 (toContinuous _ _ φ).continuous hφ_pos,
    sobolevIneqAt_of_beta_direct hodd hn hα1 hβ1 (toContinuous _ _ φ).continuous hφ_pos⟩

end Papers.arxiv_2307_05401

end
