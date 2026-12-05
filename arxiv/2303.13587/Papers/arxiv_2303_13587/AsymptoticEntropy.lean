module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruge Lin, "Entanglement Trajectory and its
   Boundary", arXiv:2303.13587v5, https://arxiv.org/abs/2303.13587, DOI:
   https://doi.org/10.22331/q-2024-03-14-1282. Original paper copyright (c) 2023 Ruge Lin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.ComplexMarchenkoPastur
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import Papers.arxiv_2303_13587.Defs
public import Papers.arxiv_2303_13587.SemicircleIntegrals

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Asymptotic Entanglement Entropy, Gap, and Rényi Moments (`arXiv:2303.13587v5`, Secs. 4–5)

Formalizes the asymptotic Marchenko–Pastur entropy, entanglement gap, monotonicity, boundary
limits, and Rényi moment identities for Ruge Lin's *Entanglement Trajectory and its Boundary*
(`arXiv:2303.13587v5`, Secs. 4.1–4.3, 5.2, 5.3) under standard Lean axioms in
`Papers.«arxiv-2303.13587»`:

* **Section 4.1 (`eq_S_alpha_beta`, `eq_E_alpha_beta_2`, `eq_S_alpha_beta_3`)**: recovers Don Page's
  asymptotic formula `asymptoticEntropyMP α β = ln α - α / (2β)` from both the interval integral
  and `scaledMarchenkoPasturMeasure (α / β) α⁻¹`, plus the `α = 1` finite-size comparison.
* **Section 4.2 (`eq_sum1`, `eq_variance`, `eq_E_alpha_beta_lambda_2`,
  `eq_E_alpha_beta_lambda_3`)**: normalizes `σ_γ² = (1 - λ₀) / α`, evaluates
  `asymptoticEntropy α β lam₀` via interval and measure integrals, and proves its `λ₀ → 0⁺`
  (`asymptoticEntropyMP`) and `β → ∞` (`f₃`) limits.
* **Section 4.3 (`eq_l0.5`, Shor `2n+3`)**: evaluates `asymptoticEntropy` at `λ₀ = 1 / 2` and at
  `α = 2 ^ n`, `β = 2 ^ (n + 3)` yielding `((n + 2) / 2) * ln 2 - 1 / 32`.
* **Section 5.2 (`eq_gap`, monotonicity)**: matches `asymptoticGap` to `marchenkoPasturUpperEdge`,
  proves `β → ∞` convergence to `gapUpperApprox`, strict monotonicity of `asymptoticGap` on
  `(0, 1)`, strict antitonicity of `asymptoticEntropy` on `[ (1 + √(α/β))² / α, 1 )` for
  `0 < α ≤ β`, and an explicit `α = β = 128` witness showing increase on `[1/128, 1/100]`.
* **Section 5.3 (`eq_renyi_1`, `E_2`, `Table theory`)**: proves the `d → 1` Rényi identity, the
  `d = 2` `asymptoticCollisionEntropy` interval and `scaledMarchenkoPasturMeasure 1 σSq` formulas,
  and all higher integer-degree (`d ≥ 1`) Marchenko–Pastur Catalan moment identities.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_13587

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### Section 1: Scaled Marchenko–Pastur Bulk Integral Bridge -/

private lemma scaledMarchenkoPasturMeasure_eq_withDensity_of_le_one {c σSq : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hσ : 0 < σSq) :
    scaledMarchenkoPasturMeasure c σSq =
      volume.withDensity (fun x ↦ ENNReal.ofReal (scaledMarchenkoPasturDensity c σSq x)) := by
  rw [scaledMarchenkoPasturMeasure_eq_add_withDensity hc0 hσ,
    max_eq_left (sub_nonpos.mpr ((one_le_inv₀ hc0).mpr hc1)),
    ENNReal.ofReal_zero, zero_smul, zero_add]

private lemma integral_scaledMarchenkoPasturMeasure_eq_interval {c σSq : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hσ : 0 < σSq) (f : ℝ → ℝ) :
    ∫ x, f x ∂scaledMarchenkoPasturMeasure c σSq =
      ∫ x in (σSq * marchenkoPasturLowerEdge c)..(σSq * marchenkoPasturUpperEdge c),
        scaledMarchenkoPasturDensity c σSq x * f x := by
  have hle : σSq * marchenkoPasturLowerEdge c ≤ σSq * marchenkoPasturUpperEdge c :=
    mul_le_mul_of_nonneg_left (marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge c) hσ.le
  rw [scaledMarchenkoPasturMeasure_eq_withDensity_of_le_one hc0 hc1 hσ,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew : (fun x ↦
      (ENNReal.ofReal (scaledMarchenkoPasturDensity c σSq x)).toReal • f x) =
      (fun x ↦ scaledMarchenkoPasturDensity c σSq x * f x) := by
    funext x
    rw [smul_eq_mul, ENNReal.toReal_ofReal (scaledMarchenkoPasturDensity_nonneg _ _ _)]
  rw [hrew, intervalIntegral.integral_of_le hle,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  have hnot : x ∉ Set.Ioo (σSq * marchenkoPasturLowerEdge c)
      (σSq * marchenkoPasturUpperEdge c) :=
    fun h ↦ hx (Set.Ioo_subset_Ioc_self h)
  rw [scaledMarchenkoPasturDensity_of_notMem_Ioo hnot, zero_mul]

/-- First moment of `scaledMarchenkoPasturMeasure c σSq` for `0 ≤ c` (`Sec. 4.2`, `L399`). -/
theorem integral_id_scaledMarchenkoPasturMeasure {c : ℝ} (hc : 0 ≤ c) (σSq : ℝ) :
    ∫ x, x ∂scaledMarchenkoPasturMeasure c σSq = σSq := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ x) (scaledMarchenkoPasturMeasure c σSq) :=
    (measurable_id : Measurable (fun x : ℝ ↦ x)).aestronglyMeasurable
  rw [integral_scaledMarchenkoPasturMeasure c σSq hm,
    integral_const_mul, integral_id_marchenkoPasturMeasure hc, mul_one]

/-- Second moment of `scaledMarchenkoPasturMeasure 1 σSq` equals `2 * σSq ^ 2` (`Sec. 5.3`). -/
theorem integral_sq_scaledMarchenkoPasturMeasure_one (σSq : ℝ) :
    ∫ x, x ^ 2 ∂scaledMarchenkoPasturMeasure 1 σSq = 2 * σSq ^ 2 := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (scaledMarchenkoPasturMeasure 1 σSq) :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable
  rw [integral_scaledMarchenkoPasturMeasure 1 σSq hm]
  simp_rw [mul_pow]
  rw [integral_const_mul, integral_sq_marchenkoPasturMeasure zero_le_one]
  ring

private lemma bulk_log_integral_eq {lam σSq : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hσ : 0 < σSq) :
    -(2 * Real.pi * σSq * lam)⁻¹ *
        ∫ x in (σSq * marchenkoPasturLowerEdge lam)..(σSq * marchenkoPasturUpperEdge lam),
          Real.log x * Real.sqrt ((σSq * marchenkoPasturUpperEdge lam - x) *
            (x - σSq * marchenkoPasturLowerEdge lam)) =
      σSq * (-Real.log σSq - lam / 2) := by
  set a : ℝ := σSq * marchenkoPasturLowerEdge lam
  set b : ℝ := σSq * marchenkoPasturUpperEdge lam
  have ha0 : 0 ≤ a := mul_nonneg hσ.le (marchenkoPasturLowerEdge_nonneg lam)
  have hab : a ≤ b :=
    mul_le_mul_of_nonneg_left (marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge lam) hσ.le
  rw [integral_log_mul_sqrt_mul_sub ha0 hab]
  set u : ℝ := Real.sqrt lam
  have hu_sq : u ^ 2 = lam := Real.sq_sqrt hlam0.le
  have ha_u : a = σSq * (1 - u) ^ 2 := by dsimp [a, u]; rw [marchenkoPasturLowerEdge_def]
  have hb_u : b = σSq * (1 + u) ^ 2 := by dsimp [b, u]; rw [marchenkoPasturUpperEdge_def]
  have hab_sqrt : Real.sqrt (a * b) = σSq * (1 - lam) := by
    have hprod : a * b = (σSq * (1 - lam)) ^ 2 := by
      rw [ha_u, hb_u, ← hu_sq]; ring
    rw [hprod, Real.sqrt_sq (mul_nonneg hσ.le (sub_nonneg.mpr hlam1))]
  have hsum_eq : a + b + 2 * Real.sqrt (a * b) = 4 * σSq := by
    rw [hab_sqrt, ha_u, hb_u, ← hu_sq]; ring
  have hdiff_sq : (a - b) ^ 2 = 16 * σSq ^ 2 * lam := by
    rw [ha_u, hb_u]
    calc (σSq * (1 - u) ^ 2 - σSq * (1 + u) ^ 2) ^ 2
        = 16 * σSq ^ 2 * u ^ 2 := by ring
      _ = 16 * σSq ^ 2 * lam := by rw [hu_sq]
  have hpoly : a ^ 2 + 6 * a * b + b ^ 2 - 4 * Real.sqrt (a * b) * (a + b) =
      16 * σSq ^ 2 * lam ^ 2 := by
    rw [hab_sqrt, ha_u, hb_u, ← hu_sq]; ring
  have hlog : -4 * (a - b) ^ 2 * Real.log 2 + 2 * (a - b) ^ 2 * Real.log (4 * σSq) =
      32 * σSq ^ 2 * lam * Real.log σSq := by
    rw [hdiff_sq, Real.log_mul (by norm_num) hσ.ne',
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  rw [hsum_eq, hpoly]
  calc -(2 * Real.pi * σSq * lam)⁻¹ *
        (Real.pi / 16 * (16 * σSq ^ 2 * lam ^ 2 -
          4 * (a - b) ^ 2 * Real.log 2 + 2 * (a - b) ^ 2 * Real.log (4 * σSq)))
      = -(2 * Real.pi * σSq * lam)⁻¹ *
          (Real.pi / 16 * (16 * σSq ^ 2 * lam ^ 2 +
            (-4 * (a - b) ^ 2 * Real.log 2 + 2 * (a - b) ^ 2 * Real.log (4 * σSq)))) := by ring
    _ = -(2 * Real.pi * σSq * lam)⁻¹ *
          (Real.pi / 16 * (16 * σSq ^ 2 * lam ^ 2 + 32 * σSq ^ 2 * lam * Real.log σSq)) := by
        rw [hlog]
    _ = σSq * (-Real.log σSq - lam / 2) := by
        field_simp [Real.pi_ne_zero, hσ.ne', hlam0.ne']; ring

private lemma bulk_log_measure_eq_interval {lam σSq : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hσ : 0 < σSq) :
    -∫ x, x * Real.log x ∂scaledMarchenkoPasturMeasure lam σSq =
      -(2 * Real.pi * σSq * lam)⁻¹ *
        ∫ x in (σSq * marchenkoPasturLowerEdge lam)..(σSq * marchenkoPasturUpperEdge lam),
          Real.log x * Real.sqrt ((σSq * marchenkoPasturUpperEdge lam - x) *
            (x - σSq * marchenkoPasturLowerEdge lam)) := by
  set a : ℝ := σSq * marchenkoPasturLowerEdge lam
  set b : ℝ := σSq * marchenkoPasturUpperEdge lam
  have ha0 : 0 ≤ a := mul_nonneg hσ.le (marchenkoPasturLowerEdge_nonneg lam)
  have hab : a ≤ b :=
    mul_le_mul_of_nonneg_left (marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge lam) hσ.le
  rw [integral_scaledMarchenkoPasturMeasure_eq_interval hlam0 hlam1 hσ (fun x ↦ x * Real.log x),
    neg_mul, neg_inj]
  change ∫ x in a..b, scaledMarchenkoPasturDensity lam σSq x * (x * Real.log x) =
    (2 * Real.pi * σSq * lam)⁻¹ * ∫ x in a..b, Real.log x * Real.sqrt ((b - x) * (x - a))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  refine ae_of_all _ fun x hx ↦ ?_
  rw [Set.uIoc_of_le hab] at hx
  have hx0 : 0 < x := lt_of_le_of_lt ha0 hx.1
  rcases lt_or_eq_of_le hx.2 with hxb | rfl
  · rw [scaledMarchenkoPasturDensity_of_mem_Ioo ⟨hx.1, hxb⟩]
    field_simp [Real.pi_ne_zero, hσ.ne', hlam0.ne', hx0.ne']
    ring
  · have hnot : b ∉ Set.Ioo a b := fun h ↦ lt_irrefl b h.2
    rw [scaledMarchenkoPasturDensity_of_notMem_Ioo hnot]
    simp

/-- Bulk entropy integral for `scaledMarchenkoPasturMeasure lam σSq` when `0 < lam ≤ 1` and
`0 < σSq`. -/
theorem integral_mul_log_scaledMarchenkoPasturMeasure {lam σSq : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hσ : 0 < σSq) :
    -∫ x, x * Real.log x ∂scaledMarchenkoPasturMeasure lam σSq =
      σSq * (-Real.log σSq - lam / 2) :=
  (bulk_log_measure_eq_interval hlam0 hlam1 hσ).trans (bulk_log_integral_eq hlam0 hlam1 hσ)

/-! ### Section 2: Page & Decentralized Asymptotic Entropy (`Secs. 4.1–4.3`) -/

/-- Page entropy integral identity `eq_E_alpha_beta_2 = eq_S_alpha_beta_3` (`L366`, `L373`) for
`0 < α ≤ β`. -/
theorem asymptoticEntropyMP_eq_interval_integral {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    -(α / (2 * Real.pi * α⁻¹ * (α / β))) *
        ∫ x in (α⁻¹ * marchenkoPasturLowerEdge (α / β))..(α⁻¹ * marchenkoPasturUpperEdge (α / β)),
          Real.log x * Real.sqrt ((α⁻¹ * marchenkoPasturUpperEdge (α / β) - x) *
            (x - α⁻¹ * marchenkoPasturLowerEdge (α / β))) =
      asymptoticEntropyMP α β := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hlam0 : 0 < α / β := div_pos hα hβ
  have hlam1 : α / β ≤ 1 := (div_le_one hβ).mpr hαβ
  have hσ : 0 < α⁻¹ := inv_pos.mpr hα
  have hbulk := bulk_log_integral_eq hlam0 hlam1 hσ
  set I :=
    ∫ x in (α⁻¹ * marchenkoPasturLowerEdge (α / β))..(α⁻¹ * marchenkoPasturUpperEdge (α / β)),
      Real.log x * Real.sqrt ((α⁻¹ * marchenkoPasturUpperEdge (α / β) - x) *
        (x - α⁻¹ * marchenkoPasturLowerEdge (α / β)))
  have h1 : -(α / (2 * Real.pi * α⁻¹ * (α / β))) * I =
      α * (-(2 * Real.pi * α⁻¹ * (α / β))⁻¹ * I) := by ring
  rw [h1, hbulk, asymptoticEntropyMP_apply, Real.log_inv]
  field_simp [hα.ne', hβ.ne']

/-- Measure-theoretic Page entropy identity `eq_S_alpha_beta` (`L345`, `L373`) against
`scaledMarchenkoPasturMeasure (α / β) α⁻¹` for `0 < α ≤ β`. -/
theorem asymptoticEntropyMP_eq_measure_integral {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    -α * ∫ x, x * Real.log x ∂scaledMarchenkoPasturMeasure (α / β) α⁻¹ =
      asymptoticEntropyMP α β := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hlam0 : 0 < α / β := div_pos hα hβ
  have hlam1 : α / β ≤ 1 := (div_le_one hβ).mpr hαβ
  have hσ : 0 < α⁻¹ := inv_pos.mpr hα
  rw [show -α * ∫ x, x * Real.log x ∂scaledMarchenkoPasturMeasure (α / β) α⁻¹ =
      α * (-∫ x, x * Real.log x ∂scaledMarchenkoPasturMeasure (α / β) α⁻¹) by ring,
    integral_mul_log_scaledMarchenkoPasturMeasure hlam0 hlam1 hσ,
    asymptoticEntropyMP_apply, Real.log_inv]
  field_simp [hα.ne', hβ.ne']

/-- Boundary nuance at `α = 1 ≤ β` (`L332`): `asymptoticEntropyMP 1 β = -(2 * β)⁻¹ < 0`, whereas
any `1 × 1` density matrix has exact von Neumann entropy `0`. -/
theorem asymptoticEntropyMP_one_lt_zero {β : ℝ} (hβ : 0 < β) (ρ : Matrix (Fin 1) (Fin 1) ℂ)
    (hρ : ρ.IsDensityMatrix) :
    asymptoticEntropyMP 1 β = -(2 * β)⁻¹ ∧ asymptoticEntropyMP 1 β < ρ.vonNeumannEntropy := by
  have hS : ρ.vonNeumannEntropy = 0 := by
    have htr : ρ.trace = 1 := hρ.trace
    have h1 : ρ = 1 := by
      ext i j; fin_cases i; fin_cases j
      simpa [Matrix.trace] using htr
    rw [h1, Matrix.vonNeumannEntropy_one]
  rw [asymptoticEntropyMP_apply, Real.log_one, zero_sub, div_eq_mul_inv, one_mul, hS]
  exact ⟨rfl, neg_lt_zero.mpr (inv_pos.mpr (by linarith))⟩

/-- Bulk spectral mass integral via `eq_A1` (`L399`):
`(α / (2π λ σSq)) ∫_{λ_-}^{λ_+} √((λ_+ - x)(x - λ_-)) dx = α σSq`. -/
theorem bulk_trace_interval_integral_eq {α β σSq : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σSq) :
    (α / (2 * Real.pi * (α / β) * σSq)) *
        ∫ x in (σSq * marchenkoPasturLowerEdge (α / β))..(σSq * marchenkoPasturUpperEdge (α / β)),
          Real.sqrt ((σSq * marchenkoPasturUpperEdge (α / β) - x) *
            (x - σSq * marchenkoPasturLowerEdge (α / β))) =
      α * σSq := by
  have hle : σSq * marchenkoPasturLowerEdge (α / β) ≤
      σSq * marchenkoPasturUpperEdge (α / β) :=
    mul_le_mul_of_nonneg_left
      (marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge (α / β)) hσ.le
  rw [integral_sqrt_mul_sub hle]
  have hdiff : σSq * marchenkoPasturUpperEdge (α / β) -
      σSq * marchenkoPasturLowerEdge (α / β) = 4 * σSq * Real.sqrt (α / β) := by
    rw [marchenkoPasturUpperEdge_def, marchenkoPasturLowerEdge_def]; ring
  rw [hdiff, mul_pow, Real.sq_sqrt (div_pos hα hβ).le]
  field_simp [Real.pi_ne_zero, hα.ne', hβ.ne', hσ.ne']
  ring

/-- Normalization equivalence `eq_sum1 ↔ eq_variance` (`L412`, `L416`, `L421`). -/
theorem variance_balance_iff {α : ℝ} (hα : α ≠ 0) (γ : ℂ) (σSq : ℝ) :
    (α * (‖γ‖ ^ 2 + σSq) = 1 ↔ σSq = (1 - α * ‖γ‖ ^ 2) / α) ∧
      (α * ‖γ‖ ^ 2 + α * σSq = 1 ↔ σSq = (1 - α * ‖γ‖ ^ 2) / α) := by
  constructor
  · constructor <;> intro h
    · field_simp [hα]; linarith
    · rw [h]; field_simp [hα]; ring
  · constructor <;> intro h
    · field_simp [hα]; linarith
    · rw [h]; field_simp [hα]; ring

/-- General asymptotic entropy integral `eq_E_alpha_beta_lambda_2 = eq_E_alpha_beta_lambda_3`
(`L428`, `L443`) for `0 < α ≤ β` and `lam₀ < 1`. -/
theorem asymptoticEntropy_eq_interval_integral {α β lam₀ : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hlam1 : lam₀ < 1) :
    let σSq := (1 - lam₀) / α;
    -(α / (2 * Real.pi * σSq * (α / β))) *
        (∫ x in (σSq * marchenkoPasturLowerEdge (α / β))..(σSq * marchenkoPasturUpperEdge (α / β)),
          Real.log x * Real.sqrt ((σSq * marchenkoPasturUpperEdge (α / β) - x) *
            (x - σSq * marchenkoPasturLowerEdge (α / β)))) -
        lam₀ * Real.log lam₀ =
      asymptoticEntropy α β lam₀ := by
  intro σSq
  have hβ : 0 < β := hα.trans_le hαβ
  have hσ : 0 < σSq := div_pos (sub_pos.mpr hlam1) hα
  have hlam_pos : 0 < α / β := div_pos hα hβ
  have hlam_le : α / β ≤ 1 := (div_le_one hβ).mpr hαβ
  have hbulk := bulk_log_integral_eq hlam_pos hlam_le hσ
  have h1l : 1 - lam₀ ≠ 0 := (sub_pos.mpr hlam1).ne'
  set I :=
    ∫ x in (σSq * marchenkoPasturLowerEdge (α / β))..(σSq * marchenkoPasturUpperEdge (α / β)),
      Real.log x * Real.sqrt ((σSq * marchenkoPasturUpperEdge (α / β) - x) *
        (x - σSq * marchenkoPasturLowerEdge (α / β)))
  have h1 : -(α / (2 * Real.pi * σSq * (α / β))) * I =
      α * (-(2 * Real.pi * σSq * (α / β))⁻¹ * I) := by ring
  change -(α / (2 * Real.pi * σSq * (α / β))) * I - lam₀ * Real.log lam₀ = _
  rw [h1, hbulk]
  dsimp [σSq]
  rw [asymptoticEntropy_apply, Real.log_div h1l hα.ne']
  field_simp [hα.ne', hβ.ne']
  ring

/-- Measure-theoretic decentralized asymptotic entropy identity (`0 < α ≤ β`, `lam₀ < 1`). -/
theorem asymptoticEntropy_eq_measure_integral {α β lam₀ : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hlam1 : lam₀ < 1) :
    let σSq := (1 - lam₀) / α;
    -α * (∫ x, x * Real.log x ∂scaledMarchenkoPasturMeasure (α / β) σSq) -
        lam₀ * Real.log lam₀ =
      asymptoticEntropy α β lam₀ := by
  intro σSq
  have hβ : 0 < β := hα.trans_le hαβ
  have hσ : 0 < σSq := div_pos (sub_pos.mpr hlam1) hα
  have hlam_pos : 0 < α / β := div_pos hα hβ
  have hlam_le : α / β ≤ 1 := (div_le_one hβ).mpr hαβ
  rw [show -α * (∫ x, x * Real.log x ∂scaledMarchenkoPasturMeasure (α / β) σSq) -
        lam₀ * Real.log lam₀ =
      α * (-∫ x, x * Real.log x ∂scaledMarchenkoPasturMeasure (α / β) σSq) -
        lam₀ * Real.log lam₀ by ring,
    integral_mul_log_scaledMarchenkoPasturMeasure hlam_pos hlam_le hσ]
  have h1l : 1 - lam₀ ≠ 0 := (sub_pos.mpr hlam1).ne'
  dsimp [σSq]
  rw [asymptoticEntropy_apply, Real.log_div h1l hα.ne']
  field_simp [hα.ne', hβ.ne']
  ring

/-- Exact recovery of Page entropy (`L448`) at `λ₀ = 0` and right limit `λ₀ → 0⁺`. -/
theorem asymptoticEntropy_zero_right (α β : ℝ) :
    asymptoticEntropy α β 0 = asymptoticEntropyMP α β := by
  simp [asymptoticEntropy_apply, asymptoticEntropyMP_apply]

/-- Right-hand limit `lim_{λ₀ → 0⁺} E_{λ₀}(α, β, λ₀) = E_MP(α, β)` (`L448`). -/
theorem tendsto_asymptoticEntropy_zero_right (α β : ℝ) :
    Tendsto (fun lam₀ ↦ asymptoticEntropy α β lam₀) (𝓝[>] 0) (𝓝 (asymptoticEntropyMP α β)) := by
  rw [← asymptoticEntropy_zero_right α β]
  have hsub : ContinuousAt (fun lam₀ : ℝ ↦ (1 : ℝ) - lam₀) 0 :=
    (continuousAt_const (y := (1 : ℝ))).sub continuousAt_id
  have hlog1 : ContinuousAt (fun lam₀ : ℝ ↦ Real.log ((1 : ℝ) - lam₀)) 0 :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp hsub
  have h1 : ContinuousAt (fun lam₀ : ℝ ↦
      (1 - lam₀) * (Real.log α - Real.log (1 - lam₀) - α / (2 * β))) 0 :=
    hsub.mul ((continuousAt_const.sub hlog1).sub continuousAt_const)
  have h2 : ContinuousAt (fun lam₀ : ℝ ↦ lam₀ * Real.log lam₀) 0 := by
    have hneg := (Real.continuous_negMulLog.continuousAt (x := (0 : ℝ))).neg
    refine hneg.congr (Eventually.of_forall fun lam₀ ↦ ?_)
    simp [Real.negMulLog]
  have hlim : Tendsto (fun lam₀ : ℝ ↦
      (1 - lam₀) * (Real.log α - Real.log (1 - lam₀) - α / (2 * β)) -
        lam₀ * Real.log lam₀) (𝓝 0) (𝓝 (asymptoticEntropy α β 0)) := by
    rw [asymptoticEntropy_apply]
    exact (h1.sub h2).tendsto
  exact (hlim.mono_left nhdsWithin_le_nhds).congr fun lam₀ ↦ (asymptoticEntropy_apply α β lam₀).symm

/-- Exact relation between `asymptoticEntropy` and `tightUpperApprox` (`f₃`, `L451`). -/
theorem asymptoticEntropy_eq_tightUpperApprox_sub (α : ℕ) (β lam₀ : ℝ) :
    asymptoticEntropy (α : ℝ) β lam₀ =
      tightUpperApprox α lam₀ - (1 - lam₀) * (α : ℝ) / (2 * β) := by
  rw [asymptoticEntropy_apply, tightUpperApprox_apply]; ring

/-- Infinite-environment limit `lim_{β → ∞} E_{λ₀}(α, β, λ₀) = f₃(α, λ₀)` (`L451`). -/
theorem tendsto_asymptoticEntropy_atTop (α : ℕ) (lam₀ : ℝ) :
    Tendsto (fun β : ℝ ↦ asymptoticEntropy (α : ℝ) β lam₀) atTop
      (𝓝 (tightUpperApprox α lam₀)) := by
  simp_rw [asymptoticEntropy_eq_tightUpperApprox_sub α _ lam₀]
  have hrew : (fun β : ℝ ↦ (1 - lam₀) * (α : ℝ) / (2 * β)) =
      fun β ↦ ((1 - lam₀) * (α : ℝ) / 2) * β⁻¹ := by
    ext β; ring
  have hinv : Tendsto (fun β : ℝ ↦ (1 - lam₀) * (α : ℝ) / (2 * β)) atTop (𝓝 0) := by
    rw [hrew]
    simpa using (tendsto_const_nhds (x := (1 - lam₀) * (α : ℝ) / 2)).mul tendsto_inv_atTop_zero
  simpa using tendsto_const_nhds.sub hinv

/-- Specialization at `λ₀ = 1 / 2` (`eq_l0.5`, `L500`):
`E_{1/2}(α, β) = (1 / 2) ln α - α / (4β) + ln 2`. -/
theorem asymptoticEntropy_half {α β : ℝ} (hβ : β ≠ 0) :
    asymptoticEntropy α β (1 / 2) = (1 / 2) * Real.log α - α / (4 * β) + Real.log 2 := by
  rw [asymptoticEntropy_apply]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
  field_simp [hβ]; ring

/-- Semi-classical Shor asymptotic boundary at `α = 2 ^ n`, `β = 2 ^ (n + 3)` (`L504`):
`E_{1/2}(2^n, 2^(n+3)) = ((n + 2) / 2) * ln 2 - 1 / 32`. -/
theorem asymptoticEntropy_shor (n : ℕ) :
    asymptoticEntropy ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 3)) (1 / 2) =
      ((n + 2 : ℝ) / 2) * Real.log 2 - 1 / 32 := by
  have hβ : ((2 : ℝ) ^ (n + 3)) ≠ 0 := by positivity
  rw [asymptoticEntropy_half hβ, Real.log_pow,
    show (2 : ℝ) ^ (n + 3) = (2 : ℝ) ^ n * 8 by rw [pow_add]; norm_num]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]; ring

/-! ### Section 3: Asymptotic Entanglement Gap & Monotonicity (`Sec. 5.2`) -/

/-- Asymptotic entanglement gap expressed via `mpBulkVariance` and `marchenkoPasturUpperEdge`
(`eq_gap`, `L667`). -/
theorem asymptoticGap_eq_log_sub_log_upperEdge (α : ℕ) (β lam₀ : ℝ) :
    Real.log lam₀ -
        Real.log (mpBulkVariance α lam₀ * marchenkoPasturUpperEdge ((α : ℝ) / β)) =
      asymptoticGap (α : ℝ) β lam₀ := by
  rw [mpBulkVariance_apply, marchenkoPasturUpperEdge_def, asymptoticGap_apply]

/-- Infinite-environment gap limit `lim_{β → ∞} δξ_{MP}(α, β, λ₀) = g₃(α, λ₀)` (`L674`). -/
theorem tendsto_asymptoticGap_atTop {α : ℕ} (hα : 0 < α) {lam₀ : ℝ} (hlam1 : lam₀ < 1) :
    Tendsto (fun β : ℝ ↦ asymptoticGap (α : ℝ) β lam₀) atTop
      (𝓝 (gapUpperApprox α lam₀)) := by
  have hα_pos : (0 : ℝ) < α := Nat.cast_pos.mpr hα
  have hvar_pos : 0 < (1 - lam₀) / (α : ℝ) := div_pos (sub_pos.mpr hlam1) hα_pos
  have hsqrt : Tendsto (fun β : ℝ ↦ Real.sqrt ((α : ℝ) / β)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun β : ℝ ↦ (α : ℝ) / β) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hdiv
  have hedge : Tendsto (fun β : ℝ ↦
      (1 - lam₀) / (α : ℝ) * (1 + Real.sqrt ((α : ℝ) / β)) ^ 2)
      atTop (𝓝 ((1 - lam₀) / (α : ℝ))) := by
    simpa using (tendsto_const_nhds (x := (1 - lam₀) / (α : ℝ))).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).add hsqrt).pow 2)
  simp_rw [asymptoticGap_apply, gapUpperApprox_apply]
  exact tendsto_const_nhds.sub ((Real.continuousAt_log hvar_pos.ne').tendsto.comp hedge)

/-- Derivative of `asymptoticGap α β` on `(0, 1)` (`Sec. 5.2`). -/
theorem hasDerivAt_asymptoticGap {α β lam₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (h0 : 0 < lam₀) (h1 : lam₀ < 1) :
    HasDerivAt (fun t ↦ asymptoticGap α β t) (lam₀⁻¹ + (1 - lam₀)⁻¹) lam₀ := by
  set K : ℝ := (1 + Real.sqrt (α / β)) ^ 2 / α
  have hK : 0 < K := div_pos (sq_pos_of_pos (by positivity)) hα
  have h1l : 0 < 1 - lam₀ := sub_pos.mpr h1
  have hd1 : HasDerivAt Real.log lam₀⁻¹ lam₀ := Real.hasDerivAt_log h0.ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ K * (1 - t)) (-K) lam₀ := by
    simpa using ((hasDerivAt_const lam₀ (1 : ℝ)).fun_sub (hasDerivAt_id lam₀)).const_mul K
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (K * (1 - t))) (-K / (K * (1 - lam₀))) lam₀ :=
    hlin.log (mul_pos hK h1l).ne'
  have hsub := hd1.fun_sub hd2
  refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [asymptoticGap_apply]; congr 2; dsimp [K]; ring
  · change lam₀⁻¹ - -K / (K * (1 - lam₀)) = lam₀⁻¹ + (1 - lam₀)⁻¹
    field_simp [hK.ne', h0.ne', h1l.ne']; ring

/-- Strict monotonicity of `asymptoticGap α β` on `(0, 1)` for `0 < α`, `0 < β` (`L684`). -/
theorem strictMonoOn_asymptoticGap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (fun lam₀ ↦ asymptoticGap α β lam₀) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  set K : ℝ := (1 + Real.sqrt (α / β)) ^ 2 / α
  have hK : 0 < K := div_pos (sq_pos_of_pos (by positivity)) hα
  have hlog1 : Real.log x < Real.log y := Real.log_lt_log hx.1 hxy
  have hlog2 : Real.log (K * (1 - y)) < Real.log (K * (1 - x)) :=
    Real.log_lt_log (mul_pos hK (sub_pos.mpr hy.2)) (mul_lt_mul_of_pos_left (by linarith) hK)
  dsimp only
  rw [asymptoticGap_apply, asymptoticGap_apply,
    show (1 - x) / α * (1 + Real.sqrt (α / β)) ^ 2 = K * (1 - x) by dsimp [K]; ring,
    show (1 - y) / α * (1 + Real.sqrt (α / β)) ^ 2 = K * (1 - y) by dsimp [K]; ring]
  linarith

/-- Exact derivative of `asymptoticEntropy α β` on `(0, 1)` (`Sec. 5.2`). -/
theorem hasDerivAt_asymptoticEntropy {α β lam₀ : ℝ}
    (hα : 0 < α) (h0 : 0 < lam₀) (h1 : lam₀ < 1) :
    HasDerivAt (fun t ↦ asymptoticEntropy α β t)
      (Real.log ((1 - lam₀) / (α * lam₀)) + α / (2 * β)) lam₀ := by
  have h1l : 0 < 1 - lam₀ := sub_pos.mpr h1
  have hone : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) lam₀ := by
    simpa using (hasDerivAt_const lam₀ (1 : ℝ)).fun_sub (hasDerivAt_id lam₀)
  have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-(1 - lam₀)⁻¹) lam₀ := by
    simpa [div_eq_mul_inv] using hone.log h1l.ne'
  have hinner : HasDerivAt (fun t : ℝ ↦ Real.log α - Real.log (1 - t) - α / (2 * β))
      (1 - lam₀)⁻¹ lam₀ := by
    have hc := ((hasDerivAt_const lam₀ (Real.log α)).fun_sub hlog1).sub_const (α / (2 * β))
    simpa using hc
  have hterm1 := hone.fun_mul hinner
  have hterm2 := (hasDerivAt_id lam₀).fun_mul (Real.hasDerivAt_log h0.ne')
  refine ((hterm1.fun_sub hterm2).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [asymptoticEntropy_apply]; rfl
  · change (-1 * (Real.log α - Real.log (1 - lam₀) - α / (2 * β)) + (1 - lam₀) * (1 - lam₀)⁻¹) -
        (1 * Real.log lam₀ + lam₀ * lam₀⁻¹) =
      Real.log ((1 - lam₀) / (α * lam₀)) + α / (2 * β)
    rw [mul_inv_cancel₀ h1l.ne', mul_inv_cancel₀ h0.ne',
      Real.log_div h1l.ne' (mul_pos hα h0).ne', Real.log_mul hα.ne' h0.ne']
    ring

private lemma half_sq_lt_two_mul_log_one_add {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u ^ 2 / 2 < 2 * Real.log (1 + u) := by
  let h : ℝ → ℝ := fun v ↦ v ^ 2 / 2 - 2 * Real.log (1 + v)
  let h' : ℝ → ℝ := fun v ↦ v - 2 / (1 + v)
  have h0 : h 0 = 0 := by simp [h]
  have hderiv : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (h' v) v := fun v hv ↦ by
    have hv1 : 0 < 1 + v := by linarith [hv.1]
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) v v := by
      simpa using ((hasDerivAt_pow 2 v).div_const 2).congr_deriv (by ring)
    have hln : HasDerivAt (fun t : ℝ ↦ 2 * Real.log (1 + t)) (2 / (1 + v)) v := by
      have hl : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 v := by
        simpa using (hasDerivAt_const v (1 : ℝ)).fun_add (hasDerivAt_id v)
      exact ((hl.log hv1.ne').const_mul 2).congr_deriv (by ring)
    exact (hsq.fun_sub hln).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hcont : ContinuousOn h (Set.Icc 0 u) :=
    ContinuousOn.sub (by fun_prop)
      (ContinuousOn.mul continuousOn_const
        (ContinuousOn.log (by fun_prop) fun v hv ↦ by linarith [hv.1]))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hu0 hcont
    (fun v hv ↦ hderiv v ⟨hv.1, hv.2.trans_le hu1⟩)
  have hneg : h' c < 0 := by
    dsimp [h']
    have hc1 : 0 < 1 + c := by linarith [hc.1]
    have hnum : c * (1 + c) - 2 < 0 := by
      nlinarith [hc.1, show c < 1 from hc.2.trans_le hu1]
    rw [sub_lt_zero, lt_div_iff₀ hc1]
    linarith
  have hdiff : (h u - h 0) / (u - 0) < 0 := hslope.symm ▸ hneg
  have hlt : h u < 0 := by
    by_contra hge
    have hnn : 0 ≤ (h u - h 0) / (u - 0) :=
      div_nonneg (by linarith [h0, not_lt.mp hge]) (by linarith [hu0])
    linarith
  dsimp [h] at hlt; linarith

/-- Strict decreasing monotonicity of `asymptoticEntropy α β` on the flexible region
`[(1 + √(α/β))² / α, 1)` for `0 < α ≤ β` (`L684`). -/
theorem strictAntiOn_asymptoticEntropy_Ico {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    StrictAntiOn (fun lam₀ ↦ asymptoticEntropy α β lam₀)
      (Set.Ico ((1 + Real.sqrt (α / β)) ^ 2 / α) 1) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hu0 : 0 < Real.sqrt (α / β) := Real.sqrt_pos.mpr (div_pos hα hβ)
  have hu1 : Real.sqrt (α / β) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hβ).mpr hαβ)
  have hkey := half_sq_lt_two_mul_log_one_add hu0 hu1
  have hlam_sq : Real.sqrt (α / β) ^ 2 = α / β := Real.sq_sqrt (div_pos hα hβ).le
  intro x hx y hy hxy
  dsimp only
  have hx0 : 0 < x := lt_of_lt_of_le (div_pos (sq_pos_of_pos (by positivity)) hα) hx.1
  let E' : ℝ → ℝ := fun t ↦ Real.log ((1 - t) / (α * t)) + α / (2 * β)
  have hcont : ContinuousOn (fun t ↦ asymptoticEntropy α β t) (Set.Icc x y) := fun t ht ↦
    (hasDerivAt_asymptoticEntropy hα (hx0.trans_le ht.1)
      (ht.2.trans_lt hy.2)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ asymptoticEntropy α β t) E'
    hxy hcont fun t ht ↦
      hasDerivAt_asymptoticEntropy hα (hx0.trans ht.1) (ht.2.trans hy.2)
  have hc_ge : (1 + Real.sqrt (α / β)) ^ 2 / α < c := hx.1.trans_lt hc.1
  have hc_lt1 : c < 1 := hc.2.trans hy.2
  have hc_pos : 0 < c := hx0.trans hc.1
  have hratio : (1 - c) / (α * c) < ((1 + Real.sqrt (α / β)) ^ 2)⁻¹ := by
    rw [← one_div, div_lt_div_iff₀ (mul_pos hα hc_pos) (sq_pos_of_pos (by positivity)), one_mul]
    have hmul : (1 + Real.sqrt (α / β)) ^ 2 < α * c :=
      ((div_lt_iff₀ hα).mp hc_ge).trans_eq (mul_comm c α)
    nlinarith
  have hderiv_neg : E' c < 0 := by
    dsimp [E']
    have hlog_lt : Real.log ((1 - c) / (α * c)) < -2 * Real.log (1 + Real.sqrt (α / β)) := by
      calc Real.log ((1 - c) / (α * c))
          < Real.log (((1 + Real.sqrt (α / β)) ^ 2)⁻¹) :=
            Real.log_lt_log (div_pos (sub_pos.mpr hc_lt1) (mul_pos hα hc_pos)) hratio
        _ = -2 * Real.log (1 + Real.sqrt (α / β)) := by
            rw [Real.log_inv, Real.log_pow]; ring
    linarith [hkey, hlam_sq, show α / (2 * β) = (α / β) / 2 by ring]
  have hdiff : (asymptoticEntropy α β y - asymptoticEntropy α β x) / (y - x) < 0 :=
    hslope.symm ▸ hderiv_neg
  by_contra hle
  have hge : 0 ≤ (asymptoticEntropy α β y - asymptoticEntropy α β x) / (y - x) :=
    div_nonneg (sub_nonneg.mpr (not_lt.mp hle)) (sub_pos.mpr hxy).le
  linarith

/-- Near the lower boundary `1 / α`, `E_{λ₀}` increases before reaching `[λ_+, 1)` (`L684`
boundary witness at `α = β = 128`): `asymptoticEntropy 128 128 (1 / 128) < ... (1 / 100)`. -/
theorem asymptoticEntropy_128_increase_below_upperEdge :
    asymptoticEntropy 128 128 (1 / 128) < asymptoticEntropy 128 128 (1 / 100) := by
  let E' : ℝ → ℝ := fun t ↦ Real.log ((1 - t) / (128 * t)) + 128 / (2 * 128)
  have hcont : ContinuousOn (fun t ↦ asymptoticEntropy 128 128 t)
      (Set.Icc (1 / 128 : ℝ) (1 / 100)) := fun t ht ↦
    (hasDerivAt_asymptoticEntropy (by norm_num) (by linarith [ht.1])
      (by linarith [ht.2])).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ asymptoticEntropy 128 128 t) E'
    (by norm_num : (1 / 128 : ℝ) < 1 / 100) hcont fun t ht ↦
      hasDerivAt_asymptoticEntropy (by norm_num) (by linarith [ht.1]) (by linarith [ht.2])
  have hexp : Real.exp (-1 : ℝ) < (99 / 128 : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    rw [Real.exp_neg]
    calc (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr h2
      _ < (99 / 128 : ℝ) ^ 2 := by norm_num
  have hlog_pos : 0 < Real.log (99 / 128 : ℝ) + 1 / 2 := by
    have hl := Real.log_lt_log (Real.exp_pos (-1)) hexp
    rw [Real.log_exp, Real.log_pow] at hl
    linarith
  have hratio : (99 / 128 : ℝ) < (1 - c) / (128 * c) := by
    have hc1 : c < 1 / 100 := hc.2
    have h0 : 0 < 128 * c := by linarith [hc.1]
    rw [lt_div_iff₀ h0]
    nlinarith
  have hderiv_pos : 0 < E' c := by
    dsimp [E']
    have hll := Real.log_lt_log (by norm_num : (0 : ℝ) < 99 / 128) hratio
    linarith [show (128 / (2 * 128) : ℝ) = 1 / 2 by norm_num]
  have hdiff : 0 < (asymptoticEntropy 128 128 (1 / 100) -
      asymptoticEntropy 128 128 (1 / 128)) / (1 / 100 - 1 / 128) := hslope.symm ▸ hderiv_pos
  rw [lt_div_iff₀ (by norm_num)] at hdiff
  linarith

/-! ### Section 4: Asymptotic Rényi Entropies & Table Moments (`Sec. 5.3`) -/

/-- Asymptotic `d → 1` Rényi entropy formula for `α = β` (`eq_renyi_1`, `L764–768`) via
`eq_A4` (`integral_log_mul_sqrt_mul_zero`). -/
theorem asymptoticEntropy_self_eq_renyi_one_interval {α lam₀ : ℝ}
    (hα : 0 < α) (hlam1 : lam₀ < 1) :
    let σSq := (1 - lam₀) / α;
    -(α / (2 * Real.pi * σSq)) *
        (∫ x in (0 : ℝ)..(4 * σSq), Real.log x * Real.sqrt ((4 * σSq - x) * x)) -
        lam₀ * Real.log lam₀ =
      (1 - lam₀) * (Real.log α - Real.log (1 - lam₀) - 1 / 2) - lam₀ * Real.log lam₀ := by
  intro σSq
  have hσ : 0 < σSq := div_pos (sub_pos.mpr hlam1) hα
  have hA4 := integral_log_mul_sqrt_mul_zero (b := 4 * σSq) (by positivity)
  have hsqrt : (∫ x in (0 : ℝ)..(4 * σSq), Real.log x * Real.sqrt ((4 * σSq - x) * x)) =
      ∫ x in (0 : ℝ)..(4 * σSq), Real.log x * Real.sqrt (x * (4 * σSq - x)) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [mul_comm (4 * σSq - x) x]
  have hlog4 : Real.log (4 * σSq) = 2 * Real.log 2 + Real.log σSq := by
    rw [Real.log_mul (by norm_num) hσ.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hsqrt, hA4, hlog4]
  have h1l : 1 - lam₀ ≠ 0 := (sub_pos.mpr hlam1).ne'
  have hstep : -(α / (2 * Real.pi * σSq)) * ((Real.pi / 16) *
        (2 * (4 * σSq) ^ 2 * (2 * Real.log 2 + Real.log σSq) -
          (4 * σSq) ^ 2 * (4 * Real.log 2 - 1))) - lam₀ * Real.log lam₀ =
      α * σSq * (-Real.log σSq - 1 / 2) - lam₀ * Real.log lam₀ := by
    field_simp [Real.pi_ne_zero, hσ.ne']; ring
  rw [hstep]
  dsimp [σSq]
  rw [Real.log_div h1l hα.ne']
  field_simp [hα.ne']
  ring

/-- Exact recovery of `eq_renyi_1` from `asymptoticEntropy` at `α = β` (`L779`). -/
theorem asymptoticEntropy_self_eq (α lam₀ : ℝ) (hα : α ≠ 0) :
    asymptoticEntropy α α lam₀ =
      (1 - lam₀) * (Real.log α - Real.log (1 - lam₀) - 1 / 2) - lam₀ * Real.log lam₀ := by
  rw [asymptoticEntropy_apply, show α / (2 * α) = 1 / 2 by field_simp [hα]]

/-- Asymptotic Rényi collision entropy (`d = 2`, `α = β`, `L775`) via the interval moment
`integral_one_mul_sqrt_sub_mul`. -/
theorem asymptoticCollisionEntropy_eq_interval_integral {α lam₀ : ℝ}
    (hα : 0 < α) (hlam1 : lam₀ < 1) :
    let σSq := (1 - lam₀) / α;
    -Real.log ((α / (2 * Real.pi * σSq)) *
        (∫ x in (0 : ℝ)..(4 * σSq), x * Real.sqrt ((4 * σSq - x) * x)) + lam₀ ^ 2) =
      asymptoticCollisionEntropy α lam₀ := by
  intro σSq
  have hσ : 0 < σSq := div_pos (sub_pos.mpr hlam1) hα
  rw [integral_one_mul_sqrt_sub_mul (by positivity), asymptoticCollisionEntropy_apply]
  congr 1
  dsimp [σSq]
  field_simp [Real.pi_ne_zero, hα.ne', hσ.ne']
  ring_nf

/-- Asymptotic Rényi collision entropy (`d = 2`, `α = β`, `L775`) via
`scaledMarchenkoPasturMeasure 1 σSq`. -/
theorem asymptoticCollisionEntropy_eq_measure_integral {α : ℝ} (hα : 0 < α) (lam₀ : ℝ) :
    let σSq := (1 - lam₀) / α;
    -Real.log (α * (∫ x, x ^ 2 ∂scaledMarchenkoPasturMeasure 1 σSq) + lam₀ ^ 2) =
      asymptoticCollisionEntropy α lam₀ := by
  intro σSq
  rw [integral_sq_scaledMarchenkoPasturMeasure_one, asymptoticCollisionEntropy_apply]
  congr 1
  dsimp [σSq]
  field_simp [hα.ne']
  ring_nf

/-- General higher integer-degree (`1 ≤ d`) `scaledMarchenkoPasturMeasure 1 σSq` moment equals
the Catalan semicircle moment `σSq ^ d * C_d` (`Table theory`, `L779`, `L791–798`). -/
theorem integral_pow_scaledMarchenkoPasturMeasure_one {d : ℕ} (hd : 1 ≤ d)
    {σSq : ℝ} (hσ : 0 ≤ σSq) :
    ∫ x, x ^ d ∂scaledMarchenkoPasturMeasure 1 σSq = σSq ^ d * (catalan d : ℝ) := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hm : StronglyMeasurable (fun x : ℝ ↦ x ^ d) :=
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ d).stronglyMeasurable
    rw [scaledMarchenkoPasturMeasure_zero_right zero_le_one,
      integral_dirac' _ 0 hm, zero_pow (by omega), zero_mul]
  · have hlo : σSq * marchenkoPasturLowerEdge 1 = 0 := by
      rw [marchenkoPasturLowerEdge_def, Real.sqrt_one]; ring
    have hhi : σSq * marchenkoPasturUpperEdge 1 = 4 * σSq := by
      rw [marchenkoPasturUpperEdge_def, Real.sqrt_one]; ring
    rw [integral_scaledMarchenkoPasturMeasure_eq_interval zero_lt_one le_rfl hσ_pos, hlo, hhi]
    have hcong : ∫ x in (0 : ℝ)..(4 * σSq), scaledMarchenkoPasturDensity 1 σSq x * x ^ d =
        (2 * Real.pi * σSq)⁻¹ *
          ∫ x in (0 : ℝ)..(4 * σSq), x ^ (d - 1) * Real.sqrt ((4 * σSq - x) * x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
      rw [Set.uIoc_of_le (by positivity)] at hx
      rcases lt_or_eq_of_le hx.2 with hxb | rfl
      · have hxmem : x ∈ Set.Ioo (σSq * marchenkoPasturLowerEdge 1)
            (σSq * marchenkoPasturUpperEdge 1) := by
          rw [hlo, hhi]; exact ⟨hx.1, hxb⟩
        rw [scaledMarchenkoPasturDensity_of_mem_Ioo hxmem, hlo, hhi, mul_one, sub_zero,
          mul_comm (4 * σSq - x) x]
        have hpow : x ^ d = x * x ^ (d - 1) := by
          conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
        rw [hpow]
        field_simp [Real.pi_ne_zero, hσ_pos.ne', hx.1.ne']
      · have hnot : 4 * σSq ∉ Set.Ioo (σSq * marchenkoPasturLowerEdge 1)
            (σSq * marchenkoPasturUpperEdge 1) := by
          rw [hlo, hhi]; exact fun h ↦ lt_irrefl _ h.2
        rw [scaledMarchenkoPasturDensity_of_notMem_Ioo hnot]; simp
    rw [hcong, integral_pow_sub_one_mul_sqrt_sub_mul (d := d) (t := 4 * σSq) hd (by positivity)]
    have hpow2 : (4 * σSq) ^ (d + 1) = (2 : ℝ) ^ (2 * d + 2) * σSq ^ (d + 1) := by
      rw [mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    rw [hpow2, show (2 : ℝ) ^ (2 * d + 2) = 2 * (2 : ℝ) ^ (2 * d + 1) by
      rw [show 2 * d + 2 = 1 + (2 * d + 1) by omega, pow_add, pow_one]]
    field_simp [Real.pi_ne_zero, hσ_pos.ne',
      (pow_ne_zero (2 * d + 1) (two_ne_zero : (2 : ℝ) ≠ 0))]
    rw [show σSq ^ (d + 1) = σSq * σSq ^ d by ring]
    ring

/-- General integer-degree (`d ≥ 2`) asymptotic Rényi entropy formula for `α = β`
(`Table theory`, `L779`): equates the Marchenko–Pastur bulk integral expression with the closed-form
Catalan expression `(1 - d)⁻¹ ln (α σ_γ^(2d) C_d + λ₀^d)`. -/
theorem asymptoticRenyi_moment_interval_eq {d : ℕ} (hd : 2 ≤ d)
    {α lam₀ : ℝ} (hα : 0 < α) (hlam1 : lam₀ < 1) :
    let σSq := (1 - lam₀) / α;
    (1 - (d : ℝ))⁻¹ * Real.log ((α / (2 * Real.pi * σSq)) *
        (∫ x in (0 : ℝ)..(4 * σSq), x ^ (d - 1) * Real.sqrt ((4 * σSq - x) * x)) +
        lam₀ ^ d) =
      (1 - (d : ℝ))⁻¹ * Real.log (α * σSq ^ d * (catalan d : ℝ) + lam₀ ^ d) := by
  intro σSq
  have hσ : 0 < σSq := div_pos (sub_pos.mpr hlam1) hα
  rw [integral_pow_sub_one_mul_sqrt_sub_mul (d := d) (t := 4 * σSq) (by omega) (by positivity)]
  have hpow2 : (4 * σSq) ^ (d + 1) = (2 : ℝ) ^ (2 * d + 2) * σSq ^ (d + 1) := by
    rw [mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  rw [hpow2, show (2 : ℝ) ^ (2 * d + 2) = 2 * (2 : ℝ) ^ (2 * d + 1) by
    rw [show 2 * d + 2 = 1 + (2 * d + 1) by omega, pow_add, pow_one]]
  have hterm : (α / (2 * Real.pi * σSq)) *
      (Real.pi * (2 * 2 ^ (2 * d + 1) * σSq ^ (d + 1)) * (catalan d : ℝ) / 2 ^ (2 * d + 1)) =
      α * σSq ^ d * (catalan d : ℝ) := by
    field_simp [Real.pi_ne_zero, hσ.ne', (pow_ne_zero (2 * d + 1) (two_ne_zero : (2 : ℝ) ≠ 0))]
    rw [show σSq ^ (d + 1) = σSq * σSq ^ d by ring]
    ring
  rw [hterm]

end Papers.arxiv_2303_13587
