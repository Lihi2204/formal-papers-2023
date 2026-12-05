module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Papers.arxiv_2305_18634.Defs

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Potter Bounds, Tail Integrability, and Increment Estimates for Theorem 3

Supporting asymptotic, Potter-bound, Fubini, and $L^\gamma$-domination bounds used in
`Papers.«arxiv-2305.18634».TriangularArray` for Theorem 3 (`thrm: conv of powers`) in Grabchak and
Zhang (`arXiv:2305.18634`).

## Main declarations

- `Papers.«arxiv-2305.18634».tendsto_nat_mul_one_sub_rpow_inv`:
  asymptotic limit $n(1 - r^{1/n}) \to -\log r$ for $r \in (0, 1)$.
- `Papers.«arxiv-2305.18634».tendsto_slowlyVaryingAtZero_div`:
  ratio limit $\ell(1 - r^{1/n}) / \ell(1/n) \to 1$ for $r \in (0, 1)$.
- `Papers.«arxiv-2305.18634».potter_bound_tail_power`:
  uniform Potter-type upper bound on $N_n \mathbb{P}(X_1 > r^{1/n})$ for $r \in (0, 1)$.
- `Papers.«arxiv-2305.18634».hasFiniteVarLevyMeasure_bdlmMeasure_smul_restrict`:
  finite-variation Lévy property of $M_\alpha(\nu)$ under $\mathbb{E}\|T_1\|^\gamma < \infty$.
- `Papers.«arxiv-2305.18634».finVarInfDivCgf_bdlm_eq_tail_integral`:
  Fubini–integration-by-parts representation of the $L^*_\alpha(\nu, 0)$ cumulant generating
  function.
- `Papers.«arxiv-2305.18634».tendsto_tail_integral_bounds_aux`:
  uniform $O(|y|^\gamma)$ domination of $N_n \mathbb{E}[|e^{i y X_1^n} - 1|]$.

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 194–209 (`thrm: conv of powers`).
- `GrabchakZhangArXiv.tex` lines 455–509 (Proof of Theorem 3, `eq: log bound`).
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_18634

public section

/-! ### 1. Asymptotic and Potter-bound estimates for `1 - r^{1/n}` and `ℓ(1 - r^{1/n})` -/

private lemma rpow_nat_inv_eq_exp {r : ℝ} (hr0 : 0 < r) (n : ℕ) :
    r ^ ((n : ℝ)⁻¹) = Real.exp (-((-Real.log r) / (n : ℝ))) := by
  rw [Real.rpow_def_of_pos hr0]; congr 1; ring

private lemma nat_mul_one_sub_rpow_inv_le_neg_log {r : ℝ} (hr0 : 0 < r) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * (1 - r ^ ((n : ℝ)⁻¹)) ≤ -Real.log r := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [rpow_nat_inv_eq_exp hr0]
  have h1 := Real.add_one_le_exp (-((-Real.log r) / (n : ℝ)))
  calc (n : ℝ) * (1 - Real.exp (-((-Real.log r) / (n : ℝ))))
      ≤ (n : ℝ) * ((-Real.log r) / (n : ℝ)) := by gcongr; linarith
    _ = -Real.log r := mul_div_cancel₀ _ hn_pos.ne'

/-- For $r \in (0, 1)$, $n(1 - r^{1/n}) \to -\log r$ as $n \to \infty$
(`GrabchakZhangArXiv.tex` line 468). -/
theorem tendsto_nat_mul_one_sub_rpow_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - r ^ ((n : ℝ)⁻¹))) atTop (𝓝 (-Real.log r)) := by
  have hlog0 : Real.log r ≠ 0 := (Real.log_neg hr0 hr1).ne
  have hslope : Tendsto (fun h : ℝ ↦ (Real.exp h - 1) / h) (𝓝[≠] 0) (𝓝 1) := by
    refine ((by simpa using Real.hasDerivAt_exp 0 : HasDerivAt Real.exp 1 0).tendsto_slope).congr
      fun h ↦ by simp [slope_def_field]
  have hseq : Tendsto (fun n : ℕ ↦ -((-Real.log r) / (n : ℝ))) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun n : ℕ ↦ (-Real.log r) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using h0.neg
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simp [hlog0, hn.ne']
  have hlim : Tendsto (fun n : ℕ ↦
      (-Real.log r) * ((Real.exp (-((-Real.log r) / (n : ℝ))) - 1) /
        (-((-Real.log r) / (n : ℝ))))) atTop (𝓝 ((-Real.log r) * 1)) :=
    tendsto_const_nhds.mul (hslope.comp hseq)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [rpow_nat_inv_eq_exp hr0]
  field_simp [hlog0, hn']
  ring

/-- For measurable $\ell$ slowly varying at $0$ and $r \in (0, 1)$,
$\ell(1 - r^{1/n}) / \ell(1/n) \to 1$ as $n \to \infty$ (`GrabchakZhangArXiv.tex` line 476). -/
theorem tendsto_slowlyVaryingAtZero_div {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVaryingAtZero ℓ)
    (hmeas : Measurable ℓ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ ℓ (1 - r ^ ((n : ℝ)⁻¹)) / ℓ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  let L : ℝ → ℝ := fun x ↦ ℓ x⁻¹
  have hL : Asymptotics.IsSlowlyVarying L :=
    Asymptotics.isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hℓ
  have hlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hc_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (1 - r ^ ((n : ℝ)⁻¹)))⁻¹) atTop
      (𝓝 ((-Real.log r)⁻¹)) :=
    (tendsto_nat_mul_one_sub_rpow_inv hr0 hr1).inv₀ hlog.ne'
  let a : ℝ := (1 / 2) * (-Real.log r)⁻¹
  let b : ℝ := 2 * (-Real.log r)⁻¹
  have ha : 0 < a := by positivity
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (hL.tendstoUniformlyOn_div (hmeas.comp measurable_inv) (b := b) ha)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hunif ε hε)
  have hmem : Icc a b ∈ 𝓝 ((-Real.log r)⁻¹) :=
    Icc_mem_nhds (by dsimp [a]; linarith [inv_pos.mpr hlog])
      (by dsimp [b]; linarith [inv_pos.mpr hlog])
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hc_lim.eventually hmem)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (max X₀ 1)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn_ge_X₀ : X₀ ≤ (n : ℝ) := (le_max_left _ _).trans (hN₂.trans (Nat.cast_le.mpr hn2))
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := (le_max_right _ _).trans (hN₂.trans (Nat.cast_le.mpr hn2))
    linarith
  have heq : ℓ (1 - r ^ ((n : ℝ)⁻¹)) / ℓ ((n : ℝ)⁻¹) =
      L (((n : ℝ) * (1 - r ^ ((n : ℝ)⁻¹)))⁻¹ * (n : ℝ)) / L (n : ℝ) := by
    dsimp [L]
    have hmul : (((n : ℝ) * (1 - r ^ ((n : ℝ)⁻¹)))⁻¹ * (n : ℝ))⁻¹ = 1 - r ^ ((n : ℝ)⁻¹) := by
      field_simp [hn_ne]
    rw [hmul]
  rw [heq, dist_comm]
  exact hX₀ (n : ℝ) hn_ge_X₀ _ (hN₁ n hn1)

/-- Uniform Potter-type upper bound on $N_n \mathbb{P}(X_1 > r^{1/n})$ for $r \in (0, 1)$ and large
$n$ (`GrabchakZhangArXiv.tex` equation `eq: log bound`). -/
theorem potter_bound_tail_power {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVaryingAtZero ℓ) (hℓ_meas : Measurable ℓ)
    (hℓ_compact : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioc (0 : ℝ) 1 →
      (∃ m > 0, ∀ u ∈ K, m ≤ ℓ u) ∧ (∃ M > 0, ∀ u ∈ K, ℓ u ≤ M))
    {μ_X : Measure ℝ}
    (hμ_X_tail : ∀ x ∈ Icc (0 : ℝ) 1, μ_X.real (Ioi x) = (1 - x) ^ α * ℓ (1 - x))
    {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ (N n : ℝ) * (n : ℝ) ^ (-α) * ℓ ((n : ℝ)⁻¹)) atTop (𝓝 c)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ r ∈ Ioo (0 : ℝ) 1,
      (N n : ℝ) * μ_X.real (Ioi (r ^ ((n : ℝ)⁻¹))) ≤
        C * ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) := by
  let L : ℝ → ℝ := fun x ↦ ℓ x⁻¹
  have hL := Asymptotics.isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hℓ
  obtain ⟨T, hT_pos, hL_pos, hpotter⟩ := hL.exists_potter_bound (hℓ_meas.comp measurable_inv)
    (by norm_num : (1 : ℝ) < 2) (by positivity : 0 < α / 2)
  let ε : ℝ := min (1 / 2) T⁻¹
  have hε_pos : 0 < ε := lt_min (by norm_num) (inv_pos.mpr hT_pos)
  have hε_inv : T ≤ ε⁻¹ := (le_inv_comm₀ hT_pos hε_pos).mpr (min_le_right _ _)
  have hℓ_ε_pos : 0 < ℓ ε := by simpa [L] using hL_pos ε⁻¹ hε_inv
  obtain ⟨⟨m₁, hm₁_pos, hm₁_le⟩, M₁, hM₁_pos, hℓ_le_M₁⟩ :=
    hℓ_compact (Icc ε 1) isCompact_Icc (fun u hu ↦ ⟨hε_pos.trans_le hu.1, hu.2⟩)
  let K : ℝ := max 2 (2 * M₁ / ℓ ε)
  refine ⟨2 * c * K, by positivity, ?_⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hN.eventually (Iic_mem_nhds (by linarith : c < 2 * c)))
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ε⁻¹
  filter_upwards [eventually_ge_atTop (max N₁ (max N₂ 1))] with n hn r hr
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_ge_one : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_inv_le_ε : (n : ℝ)⁻¹ ≤ ε :=
    (inv_le_comm₀ hn_pos hε_pos).mpr (hN₂.trans (Nat.cast_le.mpr hn2))
  have hn_ge_T : T ≤ (n : ℝ) := hε_inv.trans (hN₂.trans (Nat.cast_le.mpr hn2))
  have hℓ_n_pos : 0 < ℓ (n : ℝ)⁻¹ := by simpa [L] using hL_pos (n : ℝ) hn_ge_T
  have hrpow_mem : r ^ ((n : ℝ)⁻¹) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hr.1 _, Real.rpow_lt_one hr.1.le hr.2 (inv_pos.mpr hn_pos)⟩
  rw [hμ_X_tail _ ⟨hrpow_mem.1.le, hrpow_mem.2.le⟩]
  set u : ℝ := 1 - r ^ ((n : ℝ)⁻¹)
  have hu_pos : 0 < u := sub_pos.mpr hrpow_mem.2
  have hu_lt_one : u < 1 := sub_lt_self _ hrpow_mem.1
  have hnu_pos : 0 < (n : ℝ) * u := mul_pos hn_pos hu_pos
  have hnu_le_log : (n : ℝ) * u ≤ -Real.log r :=
    nat_mul_one_sub_rpow_inv_le_neg_log hr.1 (by omega)
  have hlog_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr.1 hr.2)
  have hrewrite : (N n : ℝ) * (u ^ α * ℓ u) = ((N n : ℝ) * (n : ℝ) ^ (-α) * ℓ ((n : ℝ)⁻¹)) *
      (((n : ℝ) * u) ^ α * (ℓ u / ℓ ((n : ℝ)⁻¹))) := by
    rw [Real.mul_rpow hn_pos.le hu_pos.le, Real.rpow_neg hn_pos.le]
    field_simp [hn_pos.ne', hℓ_n_pos.ne', (Real.rpow_pos_of_pos hn_pos α).ne']
  have hratio_of_ge : ∀ w : ℝ, 0 < w → T ≤ w⁻¹ →
      ℓ w / ℓ ((n : ℝ)⁻¹) ≤ 2 * max (((n : ℝ) * w) ^ (α / 2)) (((n : ℝ) * w) ^ (-(α / 2))) := by
    intro w hw hwT
    have hpot := hpotter (n : ℝ) hn_ge_T w⁻¹ hwT
    have hdiv : w⁻¹ / (n : ℝ) = ((n : ℝ) * w)⁻¹ := by field_simp
    have hpot' : ℓ w / ℓ ((n : ℝ)⁻¹) ≤
        2 * max ((((n : ℝ) * w)⁻¹) ^ (α / 2)) ((((n : ℝ) * w)⁻¹) ^ (-(α / 2))) := by
      simpa only [L, inv_inv, hdiv] using hpot
    rw [Real.inv_rpow (mul_pos hn_pos hw).le, ← Real.rpow_neg (mul_pos hn_pos hw).le,
      Real.inv_rpow (mul_pos hn_pos hw).le, ← Real.rpow_neg (mul_pos hn_pos hw).le, neg_neg,
      max_comm] at hpot'
    exact hpot'
  have hmain_bound : ((n : ℝ) * u) ^ α * (ℓ u / ℓ ((n : ℝ)⁻¹)) ≤
      K * ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) := by
    by_cases hu_le : u ≤ ε
    · have h1 := hratio_of_ge u hu_pos (hε_inv.trans ((inv_le_inv₀ hε_pos hu_pos).mpr hu_le))
      have h2 : ((n : ℝ) * u) ^ α * (ℓ u / ℓ ((n : ℝ)⁻¹)) ≤
          2 * max (((n : ℝ) * u) ^ (3 * α / 2)) (((n : ℝ) * u) ^ (α / 2)) := by
        calc ((n : ℝ) * u) ^ α * (ℓ u / ℓ ((n : ℝ)⁻¹))
            ≤ ((n : ℝ) * u) ^ α *
                (2 * max (((n : ℝ) * u) ^ (α / 2)) (((n : ℝ) * u) ^ (-(α / 2)))) := by gcongr
          _ = 2 * max (((n : ℝ) * u) ^ α * ((n : ℝ) * u) ^ (α / 2))
                (((n : ℝ) * u) ^ α * ((n : ℝ) * u) ^ (-(α / 2))) := by
              rw [mul_left_comm, mul_max_of_nonneg _ _ (Real.rpow_nonneg hnu_pos.le _)]
          _ = 2 * max (((n : ℝ) * u) ^ (3 * α / 2)) (((n : ℝ) * u) ^ (α / 2)) := by
              rw [← Real.rpow_add hnu_pos, ← Real.rpow_add hnu_pos]
              congr 2 <;> ring_nf
      have h3 : max (((n : ℝ) * u) ^ (3 * α / 2)) (((n : ℝ) * u) ^ (α / 2)) ≤
          (-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2) := max_le
        ((Real.rpow_le_rpow hnu_pos.le hnu_le_log (by positivity)).trans
          (le_add_of_nonneg_left (by positivity)))
        ((Real.rpow_le_rpow hnu_pos.le hnu_le_log (by positivity)).trans
          (le_add_of_nonneg_right (by positivity)))
      exact h2.trans (mul_le_mul (le_max_left _ _) h3 (by positivity) (by positivity))
    · push Not at hu_le
      have hnε_ge : 1 ≤ (n : ℝ) * ε := by
        calc (1 : ℝ) = (n : ℝ) * (n : ℝ)⁻¹ := (mul_inv_cancel₀ hn_pos.ne').symm
          _ ≤ (n : ℝ) * ε := by gcongr
      have hε_div := hratio_of_ge ε hε_pos hε_inv
      rw [max_eq_left ((Real.rpow_le_one_of_one_le_of_nonpos hnε_ge (by linarith)).trans
        (Real.one_le_rpow hnε_ge (by positivity)))] at hε_div
      have hratio : ℓ u / ℓ ((n : ℝ)⁻¹) ≤ (2 * M₁ / ℓ ε) * ((n : ℝ) * u) ^ (α / 2) := by
        calc ℓ u / ℓ ((n : ℝ)⁻¹) = (ℓ u / ℓ ε) * (ℓ ε / ℓ ((n : ℝ)⁻¹)) := by
              field_simp [hℓ_ε_pos.ne', hℓ_n_pos.ne']
          _ ≤ (M₁ / ℓ ε) * (2 * ((n : ℝ) * ε) ^ (α / 2)) :=
              mul_le_mul (div_le_div_of_nonneg_right (hℓ_le_M₁ u ⟨hu_le.le, hu_lt_one.le⟩)
                hℓ_ε_pos.le) hε_div (div_nonneg hℓ_ε_pos.le hℓ_n_pos.le) (by positivity)
          _ ≤ (M₁ / ℓ ε) * (2 * ((n : ℝ) * u) ^ (α / 2)) := by gcongr
          _ = (2 * M₁ / ℓ ε) * ((n : ℝ) * u) ^ (α / 2) := by ring
      calc ((n : ℝ) * u) ^ α * (ℓ u / ℓ ((n : ℝ)⁻¹))
          ≤ ((n : ℝ) * u) ^ α * ((2 * M₁ / ℓ ε) * ((n : ℝ) * u) ^ (α / 2)) := by gcongr
        _ = (2 * M₁ / ℓ ε) * (((n : ℝ) * u) ^ α * ((n : ℝ) * u) ^ (α / 2)) := by ring
        _ = (2 * M₁ / ℓ ε) * ((n : ℝ) * u) ^ (3 * α / 2) := by
            rw [← Real.rpow_add hnu_pos]; congr 2; ring
        _ ≤ K * ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) :=
            mul_le_mul (le_max_right _ _) ((Real.rpow_le_rpow hnu_pos.le hnu_le_log
              (by positivity)).trans (le_add_of_nonneg_left (by positivity)))
              (by positivity) (by positivity)
  have hℓ_u_nonneg : 0 ≤ ℓ u := by
    by_cases hu_le : u ≤ ε
    · have hpos : 0 < ℓ u := by
        simpa [L] using hL_pos u⁻¹ (hε_inv.trans ((inv_le_inv₀ hε_pos hu_pos).mpr hu_le))
      exact hpos.le
    · push Not at hu_le
      exact hm₁_pos.le.trans (hm₁_le u ⟨hu_le.le, hu_lt_one.le⟩)
  rw [hrewrite]
  calc ((N n : ℝ) * (n : ℝ) ^ (-α) * ℓ ((n : ℝ)⁻¹)) *
        (((n : ℝ) * u) ^ α * (ℓ u / ℓ ((n : ℝ)⁻¹)))
      ≤ (2 * c) * (K * ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2))) :=
        mul_le_mul (hN₁ n hn1) hmain_bound
          (mul_nonneg (by positivity) (div_nonneg hℓ_u_nonneg hℓ_n_pos.le)) (by positivity)
    _ = (2 * c * K) * ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) := by ring

/-! ### 2. Log-power integrability and finite-variation Lévy property of $M_\alpha(\nu)$ -/

/-- Integrability of $(-\log r)^p r^q$ on $(0, 1)$ for $p > -1$ and $q > -1$. -/
theorem integrableOn_neg_log_rpow_mul_rpow {p q : ℝ} (hp : -1 < p) (hq : -1 < q) :
    IntegrableOn (fun r : ℝ ↦ (-Real.log r) ^ p * r ^ q) (Ioo (0 : ℝ) 1) volume := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have hf_img : f '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext r; simp only [mem_image, mem_Ioi, mem_Ioo, f]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩,
      fun ⟨hr0, hr1⟩ ↦ ⟨-Real.log r, neg_pos.mpr (Real.log_neg hr0 hr1), by
        rw [neg_neg, Real.exp_log hr0]⟩⟩
  rw [← hf_img]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul (f := f)
    (f' := fun t ↦ Real.exp (-t) * -1) measurableSet_Ioi
    (fun t _ ↦ ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))
    (fun r : ℝ ↦ (-Real.log r) ^ p * r ^ q)]
  have h_eq : EqOn (fun t : ℝ ↦ |Real.exp (-t) * -1| • ((-Real.log (f t)) ^ p * (f t) ^ q))
      (fun t : ℝ ↦ t ^ p * Real.exp (-(q + 1) * t)) (Ioi 0) := by
    intro t ht; rw [mem_Ioi] at ht
    simp only [f, smul_eq_mul, mul_neg, mul_one, abs_neg, abs_of_pos (Real.exp_pos _),
      Real.log_exp, neg_neg, ← Real.exp_mul]
    rw [← mul_assoc, mul_comm (Real.exp (-t)), mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [integrableOn_congr_fun h_eq measurableSet_Ioi]
  let c : ℝ := q + 1
  have hc : 0 < c := by dsimp [c]; linarith
  let g : ℝ → ℝ := fun u ↦ c⁻¹ * u
  have hg_img : g '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi, g]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ mul_pos (inv_pos.mpr hc) hu,
      fun ht ↦ ⟨c * t, mul_pos hc ht, inv_mul_cancel_left₀ hc.ne' t⟩⟩
  rw [← hg_img]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul (f := g)
    (f' := fun _ ↦ c⁻¹ * 1) measurableSet_Ioi
    (fun u _ ↦ ((hasDerivAt_id u).const_mul c⁻¹).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero hc.ne') h)
    (fun t : ℝ ↦ t ^ p * Real.exp (-(q + 1) * t))]
  have h_eq2 : EqOn (fun u : ℝ ↦ |c⁻¹ * 1| • ((g u) ^ p * Real.exp (-(q + 1) * (g u))))
      (fun u : ℝ ↦ (c⁻¹ * (c⁻¹) ^ p) * (Real.exp (-u) * u ^ ((p + 1) - 1))) (Ioi 0) := by
    intro u hu; rw [mem_Ioi] at hu
    simp only [g, smul_eq_mul, mul_one, abs_of_pos (inv_pos.mpr hc),
      Real.mul_rpow (inv_nonneg.mpr hc.le) hu.le, add_sub_cancel_right]
    have hcu : -(q + 1) * (c⁻¹ * u) = -u := by
      dsimp [c]; rw [← mul_assoc, neg_mul, mul_inv_cancel₀ (by dsimp [c] at hc; exact hc.ne'),
        neg_one_mul]
    rw [hcu]; ring
  rw [integrableOn_congr_fun h_eq2 measurableSet_Ioi]
  exact (Real.GammaIntegral_convergent (by linarith : 0 < p + 1)).const_mul _

private noncomputable def bdlmProdMeasure {d : ℕ} (α : ℝ) (ν : Measure (Vec d)) :
    Measure (Vec d × ℝ) :=
  (ν.prod (volume.restrict (Ioo (0 : ℝ) 1))).withDensity
    (fun p : Vec d × ℝ ↦ ENNReal.ofReal ((-Real.log p.2) ^ (α - 1) * p.2⁻¹))

private lemma bdlmMeasure_eq_map_prod {d : ℕ} (α : ℝ) (ν : Measure (Vec d)) :
    bdlmMeasure α ν = (bdlmProdMeasure α ν).map (fun p : Vec d × ℝ ↦ p.2 • p.1) := by
  ext B hB
  have hsmul : Measurable (fun p : Vec d × ℝ ↦ p.2 • p.1) := measurable_snd.smul measurable_fst
  have hw : Measurable (fun p : Vec d × ℝ ↦
      ENNReal.ofReal ((-Real.log p.2) ^ (α - 1) * p.2⁻¹)) :=
    ENNReal.measurable_ofReal.comp
      (((Real.measurable_log.comp measurable_snd).neg.pow_const (α - 1)).mul measurable_snd.inv)
  rw [bdlmMeasure_apply α ν hB, Measure.map_apply hsmul hB, bdlmProdMeasure,
    withDensity_apply _ (hsmul hB), ← lintegral_indicator (hsmul hB),
    lintegral_prod _ (hw.indicator (hsmul hB)).aemeasurable]
  refine lintegral_congr fun y ↦ setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  by_cases hr : r • y ∈ B <;> simp [hr]

private lemma norm_smul_min_le_rpow {d : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {r : ℝ} (hr0 : 0 < r) (y : Vec d) :
    min ‖r • y‖ 1 ≤ r ^ γ * ‖y‖ ^ γ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, ← Real.mul_rpow hr0.le (norm_nonneg y)]
  rcases le_total (r * ‖y‖) 1 with hle | hge
  · exact (min_le_left _ _).trans
      (by simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' (mul_nonneg hr0.le (norm_nonneg y)) hle hγ0.le hγ1.le)
  · exact (min_le_right _ _).trans (Real.one_le_rpow hge hγ0.le)

/-- For $\alpha > 0$, $c \ge 0$, and $\nu_0$ with $\int \|x\|^\gamma \, \nu_0(\mathrm{d}x) < \infty$
for some $\gamma \in (0, 1)$, the background driving Lévy measure
$M_\alpha(\alpha c \mathbf{1}_{[\|x\| > 0]} \nu_0)$ has finite variation. -/
theorem hasFiniteVarLevyMeasure_bdlmMeasure_smul_restrict {d : ℕ} {α c γ : ℝ}
    (hα : 0 < α) (_hc : 0 ≤ c) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ν₀ : Measure (Vec d)} [IsFiniteMeasure ν₀]
    (hγ_int : Integrable (fun x : Vec d ↦ ‖x‖ ^ γ) ν₀) :
    HasFiniteVarLevyMeasure
      (bdlmMeasure α (ENNReal.ofReal (α * c) • ν₀.restrict {x : Vec d | 0 < ‖x‖})) := by
  let S : Set (Vec d) := {x : Vec d | 0 < ‖x‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  let ν : Measure (Vec d) := ENNReal.ofReal (α * c) • ν₀.restrict S
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have h0 : bdlmMeasure α ν {0} = 0 := by
    rw [bdlmMeasure_apply α ν (measurableSet_singleton 0)]
    have hm : Measurable (fun p : Vec d × ℝ ↦ ({0} : Set (Vec d)).indicator
        (fun _ ↦ ENNReal.ofReal ((-Real.log p.2) ^ (α - 1) * p.2⁻¹)) (p.2 • p.1)) :=
      (ENNReal.measurable_ofReal.comp (((Real.measurable_log.comp measurable_snd).neg.pow_const
        (α - 1)).mul measurable_snd.inv)).indicator
        ((measurable_snd.smul measurable_fst) (measurableSet_singleton 0))
    refine (lintegral_eq_zero_iff' hm.lintegral_prod_right'.aemeasurable).mpr ?_
    change ∀ᵐ y ∂ν, (∫⁻ r in Ioo (0 : ℝ) 1,
      ({0} : Set (Vec d)).indicator (fun _ ↦ ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r⁻¹))
        (r • y) ∂volume) = 0
    rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]
    have hsub : {y : Vec d | ¬ (∫⁻ r in Ioo (0 : ℝ) 1,
        ({0} : Set (Vec d)).indicator (fun _ ↦ ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r⁻¹))
          (r • y) ∂volume) = 0} ⊆ Sᶜ := by
      intro y hy hyS
      apply hy
      refine setLIntegral_eq_zero measurableSet_Ioo fun r hr ↦ Set.indicator_of_notMem ?_ _
      have hy_pos : y ≠ 0 := norm_pos_iff.mp (by simpa [S] using hyS)
      exact smul_ne_zero hr.1.ne' hy_pos
    refine Or.inr (measure_mono_null hsub ?_)
    rw [Measure.restrict_apply hS.compl, compl_inter_self, measure_empty]
  have hfin1 : ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂(bdlmMeasure α ν) < ∞ := by
    rw [bdlmMeasure_eq_map_prod]
    have hf_meas : Measurable (fun x : Vec d ↦ ENNReal.ofReal (min ‖x‖ 1)) :=
      ENNReal.measurable_ofReal.comp (measurable_norm.min measurable_const)
    have hg_meas : Measurable (fun p : Vec d × ℝ ↦ p.2 • p.1) := measurable_snd.smul measurable_fst
    have hfg_meas : Measurable (fun p : Vec d × ℝ ↦ ENNReal.ofReal (min ‖p.2 • p.1‖ 1)) :=
      hf_meas.comp hg_meas
    have hw : Measurable (fun p : Vec d × ℝ ↦
        ENNReal.ofReal ((-Real.log p.2) ^ (α - 1) * p.2⁻¹)) :=
      ENNReal.measurable_ofReal.comp
        (((Real.measurable_log.comp measurable_snd).neg.pow_const (α - 1)).mul measurable_snd.inv)
    have hmul_meas : Measurable (fun p : Vec d × ℝ ↦
        ENNReal.ofReal ((-Real.log p.2) ^ (α - 1) * p.2⁻¹) * ENNReal.ofReal (min ‖p.2 • p.1‖ 1)) :=
      hw.mul hfg_meas
    rw [lintegral_map hf_meas hg_meas, bdlmProdMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hw hfg_meas]
    have hle : ∫⁻ p, ENNReal.ofReal ((-Real.log p.2) ^ (α - 1) * p.2⁻¹) *
        ENNReal.ofReal (min ‖p.2 • p.1‖ 1) ∂(ν.prod (volume.restrict (Ioo (0 : ℝ) 1))) ≤
        (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r ^ (γ - 1)) ∂volume) *
          (∫⁻ y, ENNReal.ofReal (‖y‖ ^ γ) ∂ν) := by
      have hm_y : Measurable (fun y : Vec d ↦ ENNReal.ofReal (‖y‖ ^ γ)) :=
        ENNReal.measurable_ofReal.comp (measurable_norm.pow_const γ)
      have hm_r : Measurable (fun r : ℝ ↦
          ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r ^ (γ - 1))) :=
        ENNReal.measurable_ofReal.comp
          (((Real.measurable_log.neg).pow_const (α - 1)).mul (measurable_id.pow_const (γ - 1)))
      rw [lintegral_prod _ hmul_meas.aemeasurable, ← lintegral_const_mul _ hm_y]
      refine lintegral_mono fun y ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_mul_const _ (hm_r.indicator measurableSet_Ioo)]
      refine lintegral_mono fun r ↦ ?_
      by_cases hr : r ∈ Ioo (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hr]
        have hlog_nn : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)
        have hw_nn : 0 ≤ (-Real.log r) ^ (α - 1) * r⁻¹ :=
          mul_nonneg (Real.rpow_nonneg hlog_nn _) (inv_nonneg.mpr hr.1.le)
        rw [← ENNReal.ofReal_mul hw_nn, ← ENNReal.ofReal_mul
          (mul_nonneg (Real.rpow_nonneg hlog_nn _) (Real.rpow_nonneg hr.1.le _))]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (-Real.log r) ^ (α - 1) * r⁻¹ * min ‖r • y‖ 1
            ≤ (-Real.log r) ^ (α - 1) * r⁻¹ * (r ^ γ * ‖y‖ ^ γ) :=
              mul_le_mul_of_nonneg_left (norm_smul_min_le_rpow hγ0 hγ1 hr.1 y) hw_nn
          _ = (-Real.log r) ^ (α - 1) * r ^ (γ - 1) * ‖y‖ ^ γ := by
              rw [Real.rpow_sub hr.1, Real.rpow_one]; ring
      · simp [Set.indicator_of_notMem hr]
    have hlog_int :
        (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r ^ (γ - 1)) ∂volume) <
          ∞ := by
      have hfin := (integrableOn_neg_log_rpow_mul_rpow (p := α - 1) (q := γ - 1)
        (by linarith) (by linarith)).2
      rw [HasFiniteIntegral] at hfin
      have hcongr :
          (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r ^ (γ - 1)) ∂volume) =
            ∫⁻ r in Ioo (0 : ℝ) 1, ‖(-Real.log r) ^ (α - 1) * r ^ (γ - 1)‖ₑ ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        have hnn : 0 ≤ (-Real.log r) ^ (α - 1) * r ^ (γ - 1) :=
          mul_nonneg (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)) _)
            (Real.rpow_nonneg hr.1.le _)
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
      rwa [hcongr]
    have hγ_lt : (∫⁻ x : Vec d, ENNReal.ofReal (‖x‖ ^ γ) ∂ν₀) < ∞ := by
      have hfin := hγ_int.2
      rw [HasFiniteIntegral] at hfin
      have hcongr : (∫⁻ x : Vec d, ENNReal.ofReal (‖x‖ ^ γ) ∂ν₀) =
          ∫⁻ x : Vec d, ‖‖x‖ ^ γ‖ₑ ∂ν₀ := by
        refine lintegral_congr fun x ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
      rwa [hcongr]
    refine hle.trans_lt (ENNReal.mul_lt_top hlog_int ?_)
    dsimp [ν]
    rw [lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((setLIntegral_le_lintegral S (fun x ↦ ENNReal.ofReal (‖x‖ ^ γ))).trans_lt hγ_lt)
  have hfin2 : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(bdlmMeasure α ν) < ∞ := by
    refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt hfin1
    rcases le_total ‖x‖ 1 with hle | hge
    · exact min_le_min (by nlinarith [norm_nonneg x]) le_rfl
    · exact (min_le_right _ _).trans (le_min hge le_rfl)
  rw [hasFiniteVarLevyMeasure_iff, ProbabilityTheory.isLevyMeasure_iff]
  exact ⟨⟨h0, hfin2⟩, hfin1⟩

/-! ### 3. Fubini and integration-by-parts identities for characteristic increments -/

/-- Representation of $e^{i\theta u} - 1$ for $u \in [0, 1]$ as an integral on $(0, 1)$. -/
theorem exp_mul_I_sub_one_eq_integral_Ioo (θ : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Complex.exp (((θ * u : ℝ) : ℂ) * Complex.I) - 1 =
      ∫ r in Ioo (0 : ℝ) 1,
        (Ioi r).indicator (fun _ ↦ ((θ : ℂ) * Complex.I) *
          Complex.exp (((θ * r : ℝ) : ℂ) * Complex.I)) u := by
  let g : ℝ → ℂ := fun r ↦ ((θ : ℂ) * Complex.I) * Complex.exp (((θ * r : ℝ) : ℂ) * Complex.I)
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) u,
      HasDerivAt (fun r : ℝ ↦ Complex.exp (((θ * r : ℝ) : ℂ) * Complex.I)) (g r) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ ((θ * x : ℝ) : ℂ) * Complex.I)
        (((θ * 1 : ℝ) : ℂ) * Complex.I) r :=
      (((hasDerivAt_id r).const_mul θ).ofReal_comp).mul_const Complex.I
    simpa [g, mul_comm, Function.comp_def] using
      (Complex.hasDerivAt_exp (((θ * r : ℝ) : ℂ) * Complex.I)).comp r h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 u)
  rw [intervalIntegral.integral_of_le hu0] at hftc
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc, integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_indicator measurableSet_Ioo]
  congr 1 with r
  by_cases hr01 : r ∈ Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hr01]
    by_cases hru : r < u
    · rw [Set.indicator_of_mem (⟨hr01.1, hru⟩ : r ∈ Ioo 0 u),
        Set.indicator_of_mem (mem_Ioi.mpr hru)]
    · rw [Set.indicator_of_notMem (fun h : r ∈ Ioo 0 u ↦ hru h.2),
        Set.indicator_of_notMem (mem_Ioi.not.mpr hru)]
  · rw [Set.indicator_of_notMem hr01,
      Set.indicator_of_notMem (fun h : r ∈ Ioo 0 u ↦ hr01 ⟨h.1, h.2.trans_le hu1⟩)]

private lemma norm_exp_mul_I_sub_one_le_min {d : ℕ} (z x : Vec d) :
    ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 * (1 + ‖z‖) * min ‖x‖ 1 := by
  have h1 : ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 := by
    calc ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖
        ≤ ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp, show ((⟪z, x⟫ : ℂ) * Complex.I).re = 0 by simp,
          Real.exp_zero, norm_one]; norm_num
  have h2 : ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 * (‖z‖ * ‖x‖) := by
    rcases le_total ‖(⟪z, x⟫ : ℂ) * Complex.I‖ 1 with hle | hge
    · calc ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖
          ≤ 2 * ‖(⟪z, x⟫ : ℂ) * Complex.I‖ := Complex.norm_exp_sub_one_le hle
        _ = 2 * |⟪z, x⟫| := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 * (‖z‖ * ‖x‖) := by gcongr; exact abs_real_inner_le_norm z x
    · have habs : 1 ≤ |⟪z, x⟫| := by simpa [Complex.norm_real, Real.norm_eq_abs] using hge
      calc ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 := h1
        _ ≤ 2 * |⟪z, x⟫| := by linarith
        _ ≤ 2 * (‖z‖ * ‖x‖) := by gcongr; exact abs_real_inner_le_norm z x
  rcases le_total ‖x‖ 1 with hx | hx
  · rw [min_eq_left hx]; exact h2.trans (by nlinarith [norm_nonneg z, norm_nonneg x])
  · rw [min_eq_right hx]; exact h1.trans (by nlinarith [norm_nonneg z])

private lemma setIntegral_Ioo_neg_log_rpow_div (α : ℝ) (hα : 0 < α) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ r in Ioo s 1, (-Real.log r) ^ (α - 1) * r⁻¹ = (-Real.log s) ^ α / α := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs1.le]
  let F : ℝ → ℝ := fun r ↦ -((-Real.log r) ^ α / α)
  have hderiv : ∀ r ∈ Ioo s 1, HasDerivAt F ((-Real.log r) ^ (α - 1) * r⁻¹) r := by
    intro r hr
    have hr0 : 0 < r := hs0.trans hr.1
    have hlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr.2)
    have hlog_d : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-r⁻¹) r :=
      (Real.hasDerivAt_log hr0.ne').neg
    have hpow_d := hlog_d.rpow_const (p := α) (Or.inl hlog.ne')
    refine ((hpow_d.div_const α).neg).congr_deriv ?_
    field_simp [hα.ne']
  have hint : IntervalIntegrable (fun r ↦ (-Real.log r) ^ (α - 1) * r⁻¹) volume s 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs1.le, integrableOn_Ioc_iff_integrableOn_Ioo]
    have hI : IntegrableOn (fun r : ℝ ↦ (-Real.log r) ^ (α - 1)) (Ioo s 1) volume := by
      simpa [Real.rpow_zero, mul_one] using (integrableOn_neg_log_rpow_mul_rpow
        (by linarith : (-1 : ℝ) < α - 1) (by norm_num : (-1 : ℝ) < 0)).mono_set
        (Ioo_subset_Ioo_left hs0.le)
    refine (hI.const_mul s⁻¹).mono' ?_ ?_
    · exact (((Real.measurable_log.neg).pow_const (α - 1)).mul
        measurable_inv).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_
      have hr0 : 0 < r := hs0.trans hr.1
      have hlog_nn : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr0.le hr.2.le)
      have hpow_nn : 0 ≤ (-Real.log r) ^ (α - 1) := Real.rpow_nonneg hlog_nn _
      have hinv : r⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 hr.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpow_nn (inv_nonneg.mpr hr0.le))]
      calc (-Real.log r) ^ (α - 1) * r⁻¹ ≤ (-Real.log r) ^ (α - 1) * s⁻¹ := by gcongr
        _ = s⁻¹ * (-Real.log r) ^ (α - 1) := mul_comm _ _
  have ha : Tendsto F (𝓝[>] s) (𝓝 (F s)) := by
    have hlog_s : 0 < -Real.log s := neg_pos.mpr (Real.log_neg hs0 hs1)
    have hc : ContinuousAt F s :=
      (((Real.continuousAt_log hs0.ne').neg.rpow_const (Or.inl hlog_s.ne')).div_const α).neg
    exact hc.continuousWithinAt.tendsto
  have hb : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have hlog1 : Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun r : ℝ ↦ -Real.log r) 1 :=
        (Real.continuousAt_log one_ne_zero).neg
      simpa using hc.continuousWithinAt (s := Iio 1) |>.tendsto
    have hrpow := hlog1.rpow_const_nhds_zero hα
    simpa [F] using (hrpow.div_const α).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs1 hderiv hint ha hb]
  dsimp [F]; ring

/-- Fubini–integration-by-parts representation of the cumulant generating function of
$L^*_\alpha(\alpha c \mathbf{1}_{[\|x\|>0]} \nu_0, 0)$. -/
theorem finVarInfDivCgf_bdlm_eq_tail_integral {d : ℕ} {α c γ : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {ν₀ : Measure (Vec d)} [IsFiniteMeasure ν₀]
    (hγ_int : Integrable (fun x : Vec d ↦ ‖x‖ ^ γ) ν₀) (z : Vec d) :
    finVarInfDivCgf (bdlmMeasure α (ENNReal.ofReal (α * c) • ν₀.restrict {x : Vec d | 0 < ‖x‖}))
        0 z =
      ∫ y in {x : Vec d | 0 < ‖x‖}, ∫ s in Ioo (0 : ℝ) 1,
        ((c * (-Real.log s) ^ α : ℝ) : ℂ) *
          (((⟪z, y⟫ : ℂ) * Complex.I) *
            Complex.exp ((⟪z, s • y⟫ : ℂ) * Complex.I)) ∂volume ∂ν₀ := by
  let S : Set (Vec d) := {x : Vec d | 0 < ‖x‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  let ν : Measure (Vec d) := ENNReal.ofReal (α * c) • ν₀.restrict S
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hM := hasFiniteVarLevyMeasure_bdlmMeasure_smul_restrict hα hc hγ0 hγ1 hγ_int
  have hint_bdlm : Integrable (fun x : Vec d ↦ Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1)
      (bdlmMeasure α ν) := by
    refine ⟨by fun_prop, ?_⟩
    have hC : ENNReal.ofReal (2 * (1 + ‖z‖)) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc ∫⁻ x, ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ₑ ∂(bdlmMeasure α ν)
        ≤ ∫⁻ x, ENNReal.ofReal (2 * (1 + ‖z‖)) * ENNReal.ofReal (min ‖x‖ 1) ∂(bdlmMeasure α ν) := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (norm_exp_mul_I_sub_one_le_min z x)
      _ = ENNReal.ofReal (2 * (1 + ‖z‖)) * ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂(bdlmMeasure α ν) :=
          lintegral_const_mul' _ _ hC
      _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) (hasFiniteVarLevyMeasure_iff.mp hM).2
  rw [finVarInfDivCgf_def]
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, zero_add]
  rw [bdlmMeasure_eq_map_prod] at hint_bdlm ⊢
  have hsmul : Measurable (fun p : Vec d × ℝ ↦ p.2 • p.1) := measurable_snd.smul measurable_fst
  have hf_meas : AEStronglyMeasurable (fun x : Vec d ↦ Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1)
      ((bdlmProdMeasure α ν).map (fun p : Vec d × ℝ ↦ p.2 • p.1)) := by fun_prop
  rw [integral_map hsmul.aemeasurable hf_meas]
  have hint_prod := (integrable_map_measure hf_meas hsmul.aemeasurable).mp hint_bdlm
  have hw_meas : Measurable (fun p : Vec d × ℝ ↦
      ENNReal.ofReal ((-Real.log p.2) ^ (α - 1) * p.2⁻¹)) :=
    ENNReal.measurable_ofReal.comp
      (((Real.measurable_log.comp measurable_snd).neg.pow_const (α - 1)).mul measurable_snd.inv)
  have hw_lt_top : ∀ᵐ p ∂(ν.prod (volume.restrict (Ioo (0 : ℝ) 1))),
      ENNReal.ofReal ((-Real.log p.2) ^ (α - 1) * p.2⁻¹) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hint_smul : Integrable (fun p : Vec d × ℝ ↦
      (ENNReal.ofReal ((-Real.log p.2) ^ (α - 1) * p.2⁻¹)).toReal •
        (Complex.exp ((⟪z, p.2 • p.1⟫ : ℂ) * Complex.I) - 1))
      (ν.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    simpa only [Function.comp_def] using
      (integrable_withDensity_iff_integrable_smul' hw_meas hw_lt_top).mp hint_prod
  rw [bdlmProdMeasure] at hint_prod ⊢
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt_top, integral_prod _ hint_smul]
  have hinner_eq : ∀ y : Vec d, (∫ r in Ioo (0 : ℝ) 1,
      (ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r⁻¹)).toReal •
        (Complex.exp ((⟪z, r • y⟫ : ℂ) * Complex.I) - 1) ∂volume) =
      ∫ r in Ioo (0 : ℝ) 1, ((-Real.log r) ^ (α - 1) * r⁻¹ : ℝ) •
        (Complex.exp ((⟪z, r • y⟫ : ℂ) * Complex.I) - 1) ∂volume := by
    intro y
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg
      (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)) _)
      (inv_nonneg.mpr hr.1.le))]
  simp_rw [hinner_eq]
  dsimp [ν]
  rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg hα.le hc), Complex.real_smul,
    ← integral_const_mul]
  refine setIntegral_congr_fun hS fun y _ ↦ ?_
  rw [← integral_const_mul]
  let μI := volume.restrict (Ioo (0 : ℝ) 1)
  let θ : ℝ := ⟪z, y⟫
  let g : ℝ → ℂ := fun s ↦ ((θ : ℂ) * Complex.I) * Complex.exp (((θ * s : ℝ) : ℂ) * Complex.I)
  let w : ℝ → ℝ := fun r ↦ α * c * ((-Real.log r) ^ (α - 1) * r⁻¹)
  let F : ℝ → ℝ → ℂ := fun r s ↦ (Ioi s).indicator (fun _ ↦ (w r : ℂ) * g s) r
  have hF_eq : ∀ r ∈ Ioo (0 : ℝ) 1,
      ((α * c : ℝ) : ℂ) * ((((-Real.log r) ^ (α - 1) * r⁻¹ : ℝ) : ℂ) *
        (Complex.exp ((⟪z, r • y⟫ : ℂ) * Complex.I) - 1)) = ∫ s in Ioo (0 : ℝ) 1, F r s := by
    intro r hr
    have hinner : ⟪z, r • y⟫ = θ * r := by dsimp [θ]; rw [inner_smul_right, mul_comm]
    rw [hinner, exp_mul_I_sub_one_eq_integral_Ioo θ hr.1.le hr.2.le,
      ← mul_assoc, ← Complex.ofReal_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      dsimp [F, w, g]; by_cases hsr : s < r <;> simp [hsr]
  rw [setIntegral_congr_fun measurableSet_Ioo hF_eq]
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μI.prod μI) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have hfn : Function.uncurry F = {p : ℝ × ℝ | p.2 < p.1}.indicator
        (fun p ↦ (w p.1 : ℂ) * g p.2) := by
      ext ⟨r, s⟩; by_cases hsr : s < r <;> simp [F, hsr]
    rw [hfn]
    refine (Measurable.indicator ?_ hset).aestronglyMeasurable
    exact ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul
      (((Real.measurable_log.neg).pow_const (α - 1)).mul measurable_inv))).comp measurable_fst).mul
      (by fun_prop)
  have hbound : ∀ r s : ℝ, r ∈ Ioo 0 1 → ‖F r s‖ ≤ if s < r then |w r| * |θ| else 0 := by
    intro r s _
    by_cases hsr : s < r
    · simp only [F, mem_Ioi.mpr hsr, Set.indicator_of_mem, hsr, ↓reduceIte, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have hg_norm : ‖g s‖ = |θ| := by
        dsimp [g]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
          Complex.norm_exp, show (((θ * s : ℝ) : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero,
          mul_one]
      rw [hg_norm]
    · simp [F, hsr]
  have hF_meas_left : ∀ r : ℝ, AEStronglyMeasurable (fun s ↦ F r s) μI := by
    intro r
    have hcont : Continuous (fun s ↦ (w r : ℂ) * g s) := by dsimp [g]; fun_prop
    have heq : (fun s ↦ F r s) = (Iio r).indicator (fun s ↦ (w r : ℂ) * g s) := by
      ext s; by_cases hsr : s < r <;> simp [F, hsr]
    rw [heq]
    exact (hcont.measurable.indicator measurableSet_Iio).aestronglyMeasurable
  have hF_int : Integrable (Function.uncurry F) (μI.prod μI) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_
      refine Integrable.of_bound (hF_meas_left r) (|w r| * |θ|) ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ by
        dsimp only [Function.uncurry]
        have := hbound r s hr
        split_ifs at this <;> linarith [mul_nonneg (abs_nonneg (w r)) (abs_nonneg θ)]
    · have hnorm_le : ∀ r ∈ Ioo (0 : ℝ) 1,
          ∫ s in Ioo (0 : ℝ) 1, ‖F r s‖ ≤ α * c * |θ| * (-Real.log r) ^ (α - 1) := by
        intro r hr
        have hw_nn : 0 ≤ w r := mul_nonneg (mul_nonneg hα.le hc)
          (mul_nonneg (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)) _)
            (inv_nonneg.mpr hr.1.le))
        have hIoo_int : IntegrableOn (fun s ↦ (Iio r).indicator (fun _ ↦ |w r| * |θ|) s)
            (Ioo 0 1) volume :=
          (integrableOn_const (hs := by simp [Real.volume_Ioo])).indicator measurableSet_Iio
        calc ∫ s in Ioo (0 : ℝ) 1, ‖F r s‖
            ≤ ∫ s in Ioo (0 : ℝ) 1, (Iio r).indicator (fun _ ↦ |w r| * |θ|) s := by
              refine setIntegral_mono_on ?_ hIoo_int measurableSet_Ioo fun s _ ↦ ?_
              · refine Integrable.of_bound (hF_meas_left r).norm (|w r| * |θ|) ?_
                exact Filter.Eventually.of_forall fun s ↦ by
                  have := hbound r s hr
                  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
                  split_ifs at this <;> linarith [mul_nonneg (abs_nonneg (w r)) (abs_nonneg θ)]
              · have := hbound r s hr
                by_cases hsr : s < r
                · rw [Set.indicator_of_mem (mem_Iio.mpr hsr)]
                  simpa only [hsr, ↓reduceIte] using this
                · rw [Set.indicator_of_notMem (mem_Iio.not.mpr hsr)]
                  simp only [hsr, ↓reduceIte] at this
                  exact this
          _ = ∫ s in Ioo 0 1 ∩ Iio r, |w r| * |θ| := setIntegral_indicator measurableSet_Iio
          _ = volume.real (Ioo 0 r) * (|w r| * |θ|) := by
              rw [show Ioo (0 : ℝ) 1 ∩ Iio r = Ioo 0 r by ext x; simp; grind,
                setIntegral_const, smul_eq_mul]
          _ = r * (w r * |θ|) := by
              rw [Real.volume_real_Ioo_of_le hr.1.le, sub_zero, abs_of_nonneg hw_nn]
          _ = α * c * |θ| * (-Real.log r) ^ (α - 1) := by
              dsimp [w]; field_simp [hr.1.ne']
      have hdom : IntegrableOn (fun r ↦ α * c * |θ| * (-Real.log r) ^ (α - 1))
          (Ioo 0 1) volume := by
        rw [IntegrableOn]
        simpa [Real.rpow_zero, mul_one] using (integrableOn_neg_log_rpow_mul_rpow
          (by linarith : (-1 : ℝ) < α - 1) (by norm_num : (-1 : ℝ) < 0)).const_mul (α * c * |θ|)
      exact hdom.mono' hF_meas.norm.integral_prod_right'
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          exact hnorm_le r hr)
  rw [integral_integral_swap hF_int]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hinner_s : (∫ r in Ioo (0 : ℝ) 1, F r s) =
      (∫ r in Ioo s 1, (w r : ℂ)) * g s := by
    have heq_s : ∀ r ∈ Ioo (0 : ℝ) 1, F r s = (Ioi s).indicator (fun r ↦ (w r : ℂ)) r * g s := by
      intro r _; by_cases hsr : s < r <;> simp [F, hsr]
    rw [setIntegral_congr_fun measurableSet_Ioo heq_s, integral_mul_const,
      setIntegral_indicator measurableSet_Ioi,
      show Ioo (0 : ℝ) 1 ∩ Ioi s = Ioo s 1 by
        ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]; grind]
  rw [hinner_s, integral_complex_ofReal,
    show ∫ r in Ioo s 1, w r = α * c * ∫ r in Ioo s 1, (-Real.log r) ^ (α - 1) * r⁻¹ from
      integral_const_mul _ _,
    setIntegral_Ioo_neg_log_rpow_div α hα hs.1 hs.2]
  have hcoef : α * c * ((-Real.log s) ^ α / α) = c * (-Real.log s) ^ α := by
    field_simp [hα.ne']
  rw [hcoef]
  dsimp [g, θ]
  have hinner_sy : ⟪z, s • y⟫ = ⟪z, y⟫ * s := by rw [inner_smul_right, mul_comm]
  rw [hinner_sy]

/-! ### 4. Measurable extension of `ℓ` and $L^\gamma$-domination of single-summand increments -/

/-- Constructs a Borel measurable slowly varying extension `ℓ'` agreeing with `ℓ` on `(0, 1]`
from monotonicity of the tail function $\mu_X((1 - u, \infty))$. -/
theorem exists_measurable_sv_eq_on_Ioc {α : ℝ} {ℓ : ℝ → ℝ}
    (hℓ : Asymptotics.IsSlowlyVaryingAtZero ℓ)
    (hℓ_compact : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioc (0 : ℝ) 1 →
      (∃ m > 0, ∀ u ∈ K, m ≤ ℓ u) ∧ (∃ M > 0, ∀ u ∈ K, ℓ u ≤ M))
    {μ_X : Measure ℝ} [IsFiniteMeasure μ_X]
    (hμ_X_tail : ∀ x ∈ Icc (0 : ℝ) 1, μ_X.real (Ioi x) = (1 - x) ^ α * ℓ (1 - x)) :
    ∃ ℓ' : ℝ → ℝ, Measurable ℓ' ∧ (∀ u ∈ Ioc (0 : ℝ) 1, ℓ' u = ℓ u) ∧
      Asymptotics.IsSlowlyVaryingAtZero ℓ' ∧
      (∀ K : Set ℝ, IsCompact K → K ⊆ Ioc (0 : ℝ) 1 →
        (∃ m > 0, ∀ u ∈ K, m ≤ ℓ' u) ∧ (∃ M > 0, ∀ u ∈ K, ℓ' u ≤ M)) ∧
      (0 < α → ∀ x ∈ Icc (0 : ℝ) 1, μ_X.real (Ioi x) = (1 - x) ^ α * ℓ' (1 - x)) := by
  let ℓ' : ℝ → ℝ := fun u ↦ if u ∈ Ioc (0 : ℝ) 1 then u ^ (-α) * μ_X.real (Ioi (1 - u)) else 1
  have hanti : Antitone (fun x : ℝ ↦ μ_X.real (Ioi x)) := fun _ _ hxy ↦
    measureReal_mono (Ioi_subset_Ioi hxy)
  have hmeas_ℓ' : Measurable ℓ' := by
    refine Measurable.ite measurableSet_Ioc ?_ measurable_const
    exact (measurable_id.pow_const (-α)).mul
      (hanti.measurable.comp (measurable_const.sub measurable_id))
  have heq : ∀ u ∈ Ioc (0 : ℝ) 1, ℓ' u = ℓ u := by
    intro u hu
    simp only [ℓ', hu, ↓reduceIte]
    have h1u : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1.le⟩
    have htail := hμ_X_tail (1 - u) h1u
    rw [sub_sub_cancel] at htail
    rw [htail, ← mul_assoc, ← Real.rpow_add hu.1, neg_add_cancel, Real.rpow_zero, one_mul]
  have hsv' : Asymptotics.IsSlowlyVaryingAtZero ℓ' := by
    have hev : ℓ =ᶠ[𝓝[>] (0 : ℝ)] ℓ' := by
      filter_upwards [mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Ioc_self] with u hu
      exact (heq u hu).symm
    exact hℓ.congr hev
  have hcomp' : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioc (0 : ℝ) 1 →
      (∃ m > 0, ∀ u ∈ K, m ≤ ℓ' u) ∧ (∃ M > 0, ∀ u ∈ K, ℓ' u ≤ M) := by
    intro K hK hKI
    obtain ⟨⟨m, hm, hml⟩, ⟨M, hM, hMu⟩⟩ := hℓ_compact K hK hKI
    exact ⟨⟨m, hm, fun u hu ↦ by rw [heq u (hKI hu)]; exact hml u hu⟩,
      ⟨M, hM, fun u hu ↦ by rw [heq u (hKI hu)]; exact hMu u hu⟩⟩
  have htail' : 0 < α → ∀ x ∈ Icc (0 : ℝ) 1, μ_X.real (Ioi x) = (1 - x) ^ α * ℓ' (1 - x) := by
    intro hα x hx
    rw [hμ_X_tail x hx]
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp [Real.zero_rpow hα.ne']
    · have h1x : 1 - x ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr hx1, sub_le_self _ hx.1⟩
      rw [heq (1 - x) h1x]
  exact ⟨ℓ', hmeas_ℓ', heq, hsv', hcomp', htail'⟩

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) θ, HasDerivAt f (Complex.I * f t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.I) (1 * Complex.I) t :=
      ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
    exact ((Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1).congr_deriv
      (by dsimp [f]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 θ)
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0] at hftc
  rw [← hftc]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
    (f := fun t ↦ Complex.I * f t) (a := 0) (b := θ) fun t _ ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp,
        show ((t : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero]
  simpa using hbound

private lemma rpow_log_le_mul_rpow {p γ M : ℝ} (hp : 0 < p) (hγ : 0 < γ) (hM : 1 < M) :
    (Real.log M) ^ p ≤ (p / γ) ^ p * M ^ γ := by
  have hM_pos : 0 < M := zero_lt_one.trans hM
  have hexp_pos : 0 < M ^ (γ / p) := Real.rpow_pos_of_pos hM_pos _
  have hlog_nn : 0 ≤ Real.log M := (Real.log_pos hM).le
  have hlog_le : Real.log M ≤ (p / γ) * M ^ (γ / p) := by
    have h1 : Real.log (M ^ (γ / p)) ≤ M ^ (γ / p) - 1 := Real.log_le_sub_one_of_pos hexp_pos
    rw [Real.log_rpow hM_pos] at h1
    have h2 : (γ / p) * Real.log M ≤ M ^ (γ / p) := by linarith
    calc Real.log M = (p / γ) * ((γ / p) * Real.log M) := by field_simp [hp.ne', hγ.ne']
      _ ≤ (p / γ) * M ^ (γ / p) := mul_le_mul_of_nonneg_left h2 (div_pos hp hγ).le
  calc (Real.log M) ^ p
      ≤ ((p / γ) * M ^ (γ / p)) ^ p := Real.rpow_le_rpow hlog_nn hlog_le hp.le
    _ = (p / γ) ^ p * (M ^ (γ / p)) ^ p := Real.mul_rpow (div_pos hp hγ).le hexp_pos.le
    _ = (p / γ) ^ p * M ^ γ := by
        rw [← Real.rpow_mul hM_pos.le, div_mul_cancel₀ _ hp.ne']

/-- Power inversion equivalence $r < x^n \iff r^{1/n} < x$ for $r > 0$, $x \ge 0$, $n \ge 1$. -/
theorem rpow_nat_inv_lt_iff {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    r < x ^ n ↔ r ^ ((n : ℝ)⁻¹) < x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : r < x ^ (n : ℝ) ↔ r ^ ((n : ℝ)⁻¹) < (x ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) :=
    (Real.rpow_lt_rpow_iff hr.le (Real.rpow_nonneg hx _) (inv_pos.mpr hn_pos)).symm
  rw [← Real.rpow_mul hx, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one, Real.rpow_natCast] at h1
  exact h1

/-- Uniform $O(M^\gamma)$ domination of $N_n \mathbb{E}[|e^{i y X_1^n} - 1|]$ for $|y| \le M$. -/
theorem tendsto_tail_integral_bounds_aux {α c γ : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {ℓ : ℝ → ℝ} (hℓ : Asymptotics.IsSlowlyVaryingAtZero ℓ)
    (hℓ_meas : Measurable ℓ)
    (hℓ_compact : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioc (0 : ℝ) 1 →
      (∃ m > 0, ∀ u ∈ K, m ≤ ℓ u) ∧ (∃ M > 0, ∀ u ∈ K, ℓ u ≤ M))
    {μ_X : Measure ℝ} [IsProbabilityMeasure μ_X]
    (hμ_X_supp : μ_X (Icc (0 : ℝ) 1)ᶜ = 0)
    (hμ_X_tail : ∀ x ∈ Icc (0 : ℝ) 1, μ_X.real (Ioi x) = (1 - x) ^ α * ℓ (1 - x))
    {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ ↦ (N n : ℝ) * (n : ℝ) ^ (-α) * ℓ ((n : ℝ)⁻¹)) atTop (𝓝 c)) :
    ∃ K_dom > 0, ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ) (M : ℝ), 0 ≤ M →
      (N n : ℝ) * ∫ x, ‖Complex.exp (((y * x ^ n : ℝ) : ℂ) * Complex.I) - 1‖ ∂μ_X ≤
        K_dom * M ^ γ ∨ M < |y| := by
  obtain ⟨C, hC_pos, hpotter⟩ :=
    potter_bound_tail_power hα hc hℓ hℓ_meas hℓ_compact hμ_X_tail hN
  let I₁ : ℝ := ∫ r in Ioo (0 : ℝ) 1, (-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)
  let I₂ : ℝ := ∫ r in Ioo (0 : ℝ) 1,
    ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) * r ^ (γ - 1)
  have hint1 : IntegrableOn (fun r : ℝ ↦ (-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2))
      (Ioo (0 : ℝ) 1) volume := by
    have ha := integrableOn_neg_log_rpow_mul_rpow (p := α / 2) (q := 0) (by linarith)
      (by norm_num)
    have hb := integrableOn_neg_log_rpow_mul_rpow (p := 3 * α / 2) (q := 0) (by linarith)
      (by norm_num)
    have hadd_eq : (fun r : ℝ ↦ (-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) =
        (fun r ↦ (-Real.log r) ^ (α / 2) * r ^ (0 : ℝ)) +
          fun r ↦ (-Real.log r) ^ (3 * α / 2) * r ^ (0 : ℝ) := by
      ext r; simp
    rw [hadd_eq]
    exact ha.add hb
  have hint2 : IntegrableOn (fun r : ℝ ↦
      ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) * r ^ (γ - 1))
      (Ioo (0 : ℝ) 1) volume := by
    have ha := integrableOn_neg_log_rpow_mul_rpow (p := α / 2) (q := γ - 1) (by linarith)
      (by linarith)
    have hb := integrableOn_neg_log_rpow_mul_rpow (p := 3 * α / 2) (q := γ - 1) (by linarith)
      (by linarith)
    have hadd_eq : (fun r : ℝ ↦
        ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) * r ^ (γ - 1)) =
        (fun r ↦ (-Real.log r) ^ (α / 2) * r ^ (γ - 1)) +
          fun r ↦ (-Real.log r) ^ (3 * α / 2) * r ^ (γ - 1) := by
      ext r; simp only [Pi.add_apply]; ring
    rw [hadd_eq]
    exact ha.add hb
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioo fun r hr ↦
    add_nonneg (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)) _)
      (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)) _)
  have hI₂_nn : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioo fun r hr ↦
    mul_nonneg (add_nonneg (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)) _)
      (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)) _))
      (Real.rpow_nonneg hr.1.le _)
  let K_log : ℝ := (α / 2 / γ) ^ (α / 2) + (3 * α / 2 / γ) ^ (3 * α / 2)
  let K_dom : ℝ := 2 * C * (I₁ + K_log + I₂) + 1
  refine ⟨K_dom, by positivity, ?_⟩
  filter_upwards [hpotter, eventually_ge_atTop 1] with n hpot hn y M hM
  rcases lt_or_ge M |y| with hy_gt | hy_le
  · exact Or.inr hy_gt
  · refine Or.inl ?_
    have hsupp : ∀ᵐ x ∂μ_X, x ∈ Icc (0 : ℝ) 1 := by rw [ae_iff]; exact hμ_X_supp
    have hpow_le : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) 1,
        ‖Complex.exp (((y * x ^ n : ℝ) : ℂ) * Complex.I) - 1‖ ≤
          2 * (Ioi ε).indicator (fun _ ↦ (1 : ℝ)) (x ^ n) +
          2 * M * ∫ r in Ioo (0 : ℝ) ε, (Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x ^ n) := by
      intro x hx ε hε
      have hxn0 : 0 ≤ x ^ n := pow_nonneg hx.1 n
      by_cases hxn_le : x ^ n ≤ ε
      · have hind1 : (Ioi ε).indicator (fun _ ↦ (1 : ℝ)) (x ^ n) = 0 :=
          Set.indicator_of_notMem (not_lt.mpr hxn_le) _
        have hind_int : ∫ r in Ioo (0 : ℝ) ε, (Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x ^ n) =
            x ^ n := by
          have heq_on : EqOn (fun r ↦ (Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x ^ n))
              ((Ioo (0 : ℝ) (x ^ n)).indicator (fun _ ↦ (1 : ℝ))) (Ioo (0 : ℝ) ε) := by
            intro r hr
            dsimp only
            by_cases hr_lt : r < x ^ n
            · rw [Set.indicator_of_mem (mem_Ioi.mpr hr_lt),
                Set.indicator_of_mem (mem_Ioo.mpr ⟨hr.1, hr_lt⟩)]
            · rw [Set.indicator_of_notMem (mem_Ioi.not.mpr hr_lt),
                Set.indicator_of_notMem (fun h : r ∈ Ioo 0 (x ^ n) ↦ hr_lt h.2)]
          rw [setIntegral_congr_fun measurableSet_Ioo heq_on,
            setIntegral_indicator measurableSet_Ioo,
            show Ioo (0 : ℝ) ε ∩ Ioo 0 (x ^ n) = Ioo 0 (x ^ n) by
              ext r; simp only [mem_inter_iff, mem_Ioo]; grind,
            setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hxn0, sub_zero]
        have h1 : ‖Complex.exp (((y * x ^ n : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |y| * x ^ n := by
          refine (norm_exp_ofReal_mul_I_sub_one_le (y * x ^ n)).trans_eq ?_
          rw [abs_mul, abs_of_nonneg hxn0]
        rw [hind1, mul_zero, zero_add, hind_int]
        nlinarith
      · push Not at hxn_le
        have hind1 : (Ioi ε).indicator (fun _ ↦ (1 : ℝ)) (x ^ n) = 1 :=
          Set.indicator_of_mem (mem_Ioi.mpr hxn_le) _
        have h2 : ‖Complex.exp (((y * x ^ n : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 2 := by
          calc ‖Complex.exp (((y * x ^ n : ℝ) : ℂ) * Complex.I) - 1‖
              ≤ ‖Complex.exp (((y * x ^ n : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by
                rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
                  Complex.ofReal_re, Complex.ofReal_im]
                simp; norm_num
        have hint_nn : 0 ≤ ∫ r in Ioo (0 : ℝ) ε, (Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x ^ n) :=
          setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        rw [hind1, mul_one]
        nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * M) hint_nn]
    have htail_prob : ∀ r ∈ Ioo (0 : ℝ) 1,
        (∫ x, (Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x ^ n) ∂μ_X) =
          μ_X.real (Ioi (r ^ ((n : ℝ)⁻¹))) := by
      intro r hr
      have hae : (fun x : ℝ ↦ (Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x ^ n)) =ᵐ[μ_X]
          (Ioi (r ^ ((n : ℝ)⁻¹))).indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [hsupp] with x hx
        by_cases hxr : r ^ ((n : ℝ)⁻¹) < x
        · have hxn : r < x ^ n := (rpow_nat_inv_lt_iff hr.1 hx.1 hn).mpr hxr
          rw [Set.indicator_of_mem (mem_Ioi.mpr hxn), Set.indicator_of_mem (mem_Ioi.mpr hxr)]
        · have hxn : ¬ r < x ^ n := fun h ↦ hxr ((rpow_nat_inv_lt_iff hr.1 hx.1 hn).mp h)
          rw [Set.indicator_of_notMem (mem_Ioi.not.mpr hxn),
            Set.indicator_of_notMem (mem_Ioi.not.mpr hxr)]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi, setIntegral_const,
        smul_eq_mul, mul_one]
    have hint_bound : ∀ ε ∈ Ioc (0 : ℝ) 1,
        (N n : ℝ) * ∫ x, ‖Complex.exp (((y * x ^ n : ℝ) : ℂ) * Complex.I) - 1‖ ∂μ_X ≤
          2 * (N n : ℝ) * μ_X.real (Ioi (ε ^ ((n : ℝ)⁻¹))) +
          2 * M * ∫ r in Ioo (0 : ℝ) ε, (N n : ℝ) * μ_X.real (Ioi (r ^ ((n : ℝ)⁻¹))) := by
      intro ε hε
      have hLHS_int : Integrable (fun x : ℝ ↦
          ‖Complex.exp (((y * x ^ n : ℝ) : ℂ) * Complex.I) - 1‖) μ_X :=
        Integrable.of_bound (by fun_prop) 2 (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          calc ‖Complex.exp (((y * x ^ n : ℝ) : ℂ) * Complex.I) - 1‖
              ≤ ‖Complex.exp (((y * x ^ n : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by
                rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
                  Complex.ofReal_re, Complex.ofReal_im]
                simp; norm_num)
      have h1_int : Integrable (fun x : ℝ ↦
          2 * (Ioi ε).indicator (fun _ ↦ (1 : ℝ)) (x ^ n)) μ_X := by
        refine Integrable.of_bound ?_ 2 (Filter.Eventually.of_forall fun x ↦ ?_)
        · exact (measurable_const.mul (measurable_const.indicator
            ((measurable_id.pow_const n) measurableSet_Ioi))).aestronglyMeasurable
        · by_cases h : ε < x ^ n <;> simp [h]
      have h2_int_prod : Integrable (fun p : ℝ × ℝ ↦
          (Ioi p.2).indicator (fun _ ↦ (1 : ℝ)) (p.1 ^ n))
          (μ_X.prod (volume.restrict (Ioo (0 : ℝ) ε))) := by
        have hm : Measurable (fun p : ℝ × ℝ ↦
            (Ioi p.2).indicator (fun _ ↦ (1 : ℝ)) (p.1 ^ n)) := by
          have hs : MeasurableSet {p : ℝ × ℝ | p.2 < p.1 ^ n} :=
            measurableSet_lt measurable_snd (measurable_fst.pow_const n)
          have heq : (fun p : ℝ × ℝ ↦ (Ioi p.2).indicator (fun _ ↦ (1 : ℝ)) (p.1 ^ n)) =
              {p : ℝ × ℝ | p.2 < p.1 ^ n}.indicator (fun _ ↦ (1 : ℝ)) := by
            ext ⟨a, b⟩; by_cases h : b < a ^ n <;> simp [h]
          rw [heq]
          exact measurable_const.indicator hs
        refine Integrable.of_bound hm.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun p ↦ ?_)
        by_cases h : p.2 < p.1 ^ n <;> simp [h]
      have h2_int : Integrable (fun x : ℝ ↦
          2 * M * ∫ r in Ioo (0 : ℝ) ε, (Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x ^ n)) μ_X :=
        (h2_int_prod.integral_prod_left).const_mul (2 * M)
      have hmono : ∫ x, ‖Complex.exp (((y * x ^ n : ℝ) : ℂ) * Complex.I) - 1‖ ∂μ_X ≤
          ∫ x, (2 * (Ioi ε).indicator (fun _ ↦ (1 : ℝ)) (x ^ n) +
            2 * M * ∫ r in Ioo (0 : ℝ) ε, (Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x ^ n)) ∂μ_X := by
        refine integral_mono_ae hLHS_int (h1_int.add h2_int) ?_
        filter_upwards [hsupp] with x hx
        exact hpow_le x hx ε hε
      have hswap : (∫ x, (∫ r in Ioo (0 : ℝ) ε,
            (Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x ^ n)) ∂μ_X) =
          ∫ r in Ioo (0 : ℝ) ε, ∫ x, (Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x ^ n) ∂μ_X :=
        integral_integral_swap (f := fun x r ↦ (Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x ^ n))
          h2_int_prod
      have hfirst : ∫ x, (Ioi ε).indicator (fun _ ↦ (1 : ℝ)) (x ^ n) ∂μ_X =
          μ_X.real (Ioi (ε ^ ((n : ℝ)⁻¹))) := by
        have hae : (fun x : ℝ ↦ (Ioi ε).indicator (fun _ ↦ (1 : ℝ)) (x ^ n)) =ᵐ[μ_X]
            (Ioi (ε ^ ((n : ℝ)⁻¹))).indicator (fun _ ↦ (1 : ℝ)) := by
          filter_upwards [hsupp] with x hx
          by_cases hxr : ε ^ ((n : ℝ)⁻¹) < x
          · have hxn : ε < x ^ n := (rpow_nat_inv_lt_iff hε.1 hx.1 hn).mpr hxr
            rw [Set.indicator_of_mem (mem_Ioi.mpr hxn), Set.indicator_of_mem (mem_Ioi.mpr hxr)]
          · have hxn : ¬ ε < x ^ n := fun h ↦ hxr ((rpow_nat_inv_lt_iff hε.1 hx.1 hn).mp h)
            rw [Set.indicator_of_notMem (mem_Ioi.not.mpr hxn),
              Set.indicator_of_notMem (mem_Ioi.not.mpr hxr)]
        rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi, setIntegral_const,
          smul_eq_mul, mul_one]
      have hsecond : (∫ r in Ioo (0 : ℝ) ε,
          ∫ x, (Ioi r).indicator (fun _ ↦ (1 : ℝ)) (x ^ n) ∂μ_X) =
          ∫ r in Ioo (0 : ℝ) ε, μ_X.real (Ioi (r ^ ((n : ℝ)⁻¹))) :=
        setIntegral_congr_fun measurableSet_Ioo fun r hr ↦
          htail_prob r ⟨hr.1, hr.2.trans_le hε.2⟩
      rw [integral_add h1_int h2_int, integral_const_mul, integral_const_mul, hfirst, hswap,
        hsecond] at hmono
      calc (N n : ℝ) * ∫ x, ‖Complex.exp (((y * x ^ n : ℝ) : ℂ) * Complex.I) - 1‖ ∂μ_X
          ≤ (N n : ℝ) * (2 * μ_X.real (Ioi (ε ^ ((n : ℝ)⁻¹))) +
              2 * M * ∫ r in Ioo (0 : ℝ) ε, μ_X.real (Ioi (r ^ ((n : ℝ)⁻¹)))) :=
            mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
        _ = 2 * (N n : ℝ) * μ_X.real (Ioi (ε ^ ((n : ℝ)⁻¹))) +
            2 * M * ∫ r in Ioo (0 : ℝ) ε, (N n : ℝ) * μ_X.real (Ioi (r ^ ((n : ℝ)⁻¹))) := by
            rw [mul_add, mul_left_comm (N n : ℝ) (2 * M), ← integral_const_mul (N n : ℝ)]; ring
    have h_int_tail : ∀ a ∈ Ioc (0 : ℝ) 1,
        IntegrableOn (fun r ↦ (N n : ℝ) * μ_X.real (Ioi (r ^ ((n : ℝ)⁻¹))))
          (Ioo (0 : ℝ) a) volume := by
      intro a _
      have hanti : Antitone (fun x : ℝ ↦ μ_X.real (Ioi x)) := fun x y hxy ↦
        measureReal_mono (Ioi_subset_Ioi hxy)
      have hm : Measurable (fun r : ℝ ↦ (N n : ℝ) * μ_X.real (Ioi (r ^ ((n : ℝ)⁻¹)))) :=
        measurable_const.mul (hanti.measurable.comp (measurable_id.pow_const _))
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) a)) :=
        ⟨by simp [Real.volume_Ioo]⟩
      refine Integrable.of_bound hm.aestronglyMeasurable (N n : ℝ) ?_
      refine Filter.Eventually.of_forall fun r ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (measureReal_le_one (μ := μ_X))
    rcases le_or_gt M 1 with hM1 | hM1
    · have h0_int :
          (N n : ℝ) * ∫ x, ‖Complex.exp (((y * x ^ n : ℝ) : ℂ) * Complex.I) - 1‖ ∂μ_X ≤
            2 * M * ∫ r in Ioo (0 : ℝ) 1, (N n : ℝ) * μ_X.real (Ioi (r ^ ((n : ℝ)⁻¹))) := by
        have h1 := hint_bound 1 ⟨zero_lt_one, le_rfl⟩
        have hm1 : μ_X.real (Ioi 1) = 0 := by
          have := hμ_X_tail 1 ⟨zero_le_one, le_rfl⟩
          rw [sub_self, Real.zero_rpow hα.ne', zero_mul] at this
          exact this
        rw [Real.one_rpow, hm1, mul_zero, zero_add] at h1
        exact h1
      have hint_pot : ∫ r in Ioo (0 : ℝ) 1, (N n : ℝ) * μ_X.real (Ioi (r ^ ((n : ℝ)⁻¹))) ≤
          C * I₁ := by
        calc ∫ r in Ioo (0 : ℝ) 1, (N n : ℝ) * μ_X.real (Ioi (r ^ ((n : ℝ)⁻¹)))
            ≤ ∫ r in Ioo (0 : ℝ) 1,
                C * ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) :=
              setIntegral_mono_on (h_int_tail 1 ⟨zero_lt_one, le_rfl⟩) (hint1.const_mul C)
                measurableSet_Ioo fun r hr ↦ hpot r hr
          _ = C * I₁ := integral_const_mul C _
      have hM_le : M ≤ M ^ γ := by
        rcases eq_or_lt_of_le hM with rfl | hM0
        · simp [Real.zero_rpow hγ0.ne']
        · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hM0 hM1 hγ1.le
      calc (N n : ℝ) * ∫ x, ‖Complex.exp (((y * x ^ n : ℝ) : ℂ) * Complex.I) - 1‖ ∂μ_X
          ≤ 2 * M * (C * I₁) :=
            h0_int.trans (mul_le_mul_of_nonneg_left hint_pot (by positivity))
        _ = (2 * C * I₁) * M := by ring
        _ ≤ (2 * C * I₁) * M ^ γ := mul_le_mul_of_nonneg_left hM_le (by positivity)
        _ ≤ K_dom * M ^ γ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hM _)
            dsimp [K_dom]
            nlinarith [mul_nonneg hC_pos.le (by positivity : 0 ≤ K_log),
              mul_nonneg hC_pos.le hI₂_nn]
    · let ε : ℝ := M⁻¹
      have hM_pos : 0 < M := zero_lt_one.trans hM1
      have hε_mem : ε ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hM_pos, inv_lt_one_of_one_lt₀ hM1⟩
      have h1 := hint_bound ε ⟨hε_mem.1, hε_mem.2.le⟩
      have hfirst : 2 * (N n : ℝ) * μ_X.real (Ioi (ε ^ ((n : ℝ)⁻¹))) ≤ 2 * C * K_log * M ^ γ := by
        have hp := hpot ε hε_mem
        have hneg_log : -Real.log ε = Real.log M := by simp [ε]
        rw [hneg_log] at hp
        have hr1 : (Real.log M) ^ (α / 2) ≤ (α / 2 / γ) ^ (α / 2) * M ^ γ :=
          rpow_log_le_mul_rpow (by positivity) hγ0 hM1
        have hr2 : (Real.log M) ^ (3 * α / 2) ≤ (3 * α / 2 / γ) ^ (3 * α / 2) * M ^ γ :=
          rpow_log_le_mul_rpow (by positivity) hγ0 hM1
        calc 2 * (N n : ℝ) * μ_X.real (Ioi (ε ^ ((n : ℝ)⁻¹)))
            ≤ 2 * (C * ((Real.log M) ^ (α / 2) + (Real.log M) ^ (3 * α / 2))) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp (by norm_num)
          _ ≤ 2 * (C * (K_log * M ^ γ)) := by
              gcongr; dsimp [K_log]; linarith
          _ = 2 * C * K_log * M ^ γ := by ring
      have hsecond : 2 * M * ∫ r in Ioo (0 : ℝ) ε, (N n : ℝ) * μ_X.real (Ioi (r ^ ((n : ℝ)⁻¹))) ≤
          2 * C * I₂ * M ^ γ := by
        have hdom_on : IntegrableOn (fun r ↦
            C * ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2))) (Ioo 0 ε) volume :=
          (hint1.mono_set (Ioo_subset_Ioo_right hε_mem.2.le)).const_mul C
        have hint_pot_eps :
            ∫ r in Ioo (0 : ℝ) ε, (N n : ℝ) * μ_X.real (Ioi (r ^ ((n : ℝ)⁻¹))) ≤
              ∫ r in Ioo (0 : ℝ) ε, C * ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) :=
          setIntegral_mono_on (h_int_tail ε ⟨hε_mem.1, hε_mem.2.le⟩) hdom_on measurableSet_Ioo
            fun r hr ↦ hpot r ⟨hr.1, hr.2.trans hε_mem.2⟩
        have hM_mul : M * ∫ r in Ioo (0 : ℝ) ε,
              ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) ≤ M ^ γ * I₂ := by
          rw [← integral_const_mul M, ← integral_const_mul (M ^ γ)]
          calc ∫ r in Ioo (0 : ℝ) ε,
                M * ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2))
              ≤ ∫ r in Ioo (0 : ℝ) ε, M ^ γ *
                  (((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) * r ^ (γ - 1)) := by
                refine setIntegral_mono_on
                  ((hint1.mono_set (Ioo_subset_Ioo_right hε_mem.2.le)).const_mul M)
                  ((hint2.mono_set (Ioo_subset_Ioo_right hε_mem.2.le)).const_mul (M ^ γ))
                  measurableSet_Ioo fun r hr ↦ ?_
                have hr_pos : 0 < r := hr.1
                have hr_le : r ≤ ε := hr.2.le
                have hpow_le : r ^ (1 - γ) ≤ ε ^ (1 - γ) :=
                  Real.rpow_le_rpow hr_pos.le hr_le (sub_nonneg.mpr hγ1.le)
                have hε_pow : M * ε ^ (1 - γ) = M ^ γ := by
                  dsimp [ε]
                  rw [Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]
                  conv_lhs => lhs; rw [← Real.rpow_one M]
                  rw [← Real.rpow_add hM_pos]
                  congr 1; ring
                have hMr : M ≤ M ^ γ * r ^ (γ - 1) := by
                  calc M = M * (r ^ (1 - γ) * r ^ (γ - 1)) := by
                        rw [← Real.rpow_add hr_pos, show (1 - γ) + (γ - 1) = 0 by ring,
                          Real.rpow_zero, mul_one]
                    _ ≤ M * (ε ^ (1 - γ) * r ^ (γ - 1)) := by gcongr
                    _ = M ^ γ * r ^ (γ - 1) := by rw [← mul_assoc, hε_pow]
                have hr1 : r ≤ 1 := (hr.2.trans hε_mem.2).le
                have hsum_nn : 0 ≤ (-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2) :=
                  add_nonneg (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hr_pos.le hr1)) _)
                    (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hr_pos.le hr1)) _)
                calc M * ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2))
                    ≤ (M ^ γ * r ^ (γ - 1)) *
                        ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) :=
                      mul_le_mul_of_nonneg_right hMr hsum_nn
                  _ = M ^ γ * (((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) *
                        r ^ (γ - 1)) := by ring
            _ ≤ ∫ r in Ioo (0 : ℝ) 1, M ^ γ *
                  (((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) * r ^ (γ - 1)) := by
                refine setIntegral_mono_set (hint2.const_mul (M ^ γ))
                  (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
                    have hlog_nn := neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)
                    have hsum_nn : 0 ≤ (-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2) :=
                      add_nonneg (Real.rpow_nonneg hlog_nn _) (Real.rpow_nonneg hlog_nn _)
                    exact mul_nonneg (Real.rpow_nonneg hM_pos.le _)
                      (mul_nonneg hsum_nn (Real.rpow_nonneg hr.1.le _)))
                  (Filter.Eventually.of_forall fun _ hx ↦
                    (Ioo_subset_Ioo_right hε_mem.2.le) hx)
        calc 2 * M * ∫ r in Ioo (0 : ℝ) ε, (N n : ℝ) * μ_X.real (Ioi (r ^ ((n : ℝ)⁻¹)))
            ≤ 2 * M * ∫ r in Ioo (0 : ℝ) ε,
                C * ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2)) :=
              mul_le_mul_of_nonneg_left hint_pot_eps (by positivity)
          _ = 2 * C * (M * ∫ r in Ioo (0 : ℝ) ε,
                ((-Real.log r) ^ (α / 2) + (-Real.log r) ^ (3 * α / 2))) := by
              rw [integral_const_mul]; ring
          _ ≤ 2 * C * (M ^ γ * I₂) := mul_le_mul_of_nonneg_left hM_mul (by positivity)
          _ = 2 * C * I₂ * M ^ γ := by ring
      calc (N n : ℝ) * ∫ x, ‖Complex.exp (((y * x ^ n : ℝ) : ℂ) * Complex.I) - 1‖ ∂μ_X
          ≤ 2 * C * K_log * M ^ γ + 2 * C * I₂ * M ^ γ := h1.trans (add_le_add hfirst hsecond)
        _ = (2 * C * (K_log + I₂)) * M ^ γ := by ring
        _ ≤ K_dom * M ^ γ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hM _)
            dsimp [K_dom]; nlinarith [mul_nonneg hC_pos.le hI₁_nn]

end

end Papers.arxiv_2305_18634
