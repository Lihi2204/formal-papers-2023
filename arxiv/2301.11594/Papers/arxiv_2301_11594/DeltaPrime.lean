/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On Orlicz classes defined
   in terms of associated weight functions", arXiv:2301.11594, https://arxiv.org/abs/2301.11594,
   DOI: https://doi.org/10.1007/s00605-024-01991-x. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11594.GrowthConditions
public import Papers.arxiv_2301_11594.WeightExamples

import Mathlib.Analysis.Real.Cardinality

/-!
# The $\Delta'$-Condition for Associated $N$-Functions

Formalization of Section 7.5 of Gerhard Schindl, *On Orlicz classes
defined in terms of associated weight functions* (`arXiv:2301.11594`,
`Orlicz.tex`, lines 1832–1913): the weight-sequence formulation of
the $\Delta'$-condition, the Krasnosel'skii–Rutickii derivative sufficiency criterion
$(\Delta'_f)$, its failure for every log-convex proper weight sequence with strictly increasing
quotients, and the resulting separation between $\Delta'$ and $(\Delta'_f)$ witnessed by the
$q$-Gevrey power sequences $M^{q,n}$.

## Main declarations

* **Derivative condition $(\Delta'_f)$**: `HasDeltaPrimeDerivCond`, `hasDeltaPrimeDerivCond_def`,
  `hasDeltaPrimeDerivCond_iff`, `hasDeltaPrimeDerivCond_of_eventually_eq`,
  `hasDeltaPrimeDerivCond_rpow`, `hasDeltaPrimeDerivCond_nRightDeriv_assocNFunction_iff`.
* **Weight-sequence formulation of $\Delta'$**:
  `satisfiesDeltaPrimeCond_assocNFunction_iff_phiAssocWeight`,
  `satisfiesDeltaPrimeCond_phiAssocWeight_iff_omega`,
  `satisfiesDeltaPrimeCond_assocNFunction_iff_omega`.
* **Sufficiency criterion**: `satisfiesDeltaPrimeCond_of_hasDeltaPrimeDerivCond`,
  `satisfiesDeltaPrimeCond_nFunctionOfRightDensity`,
  `satisfiesDeltaPrimeCond_assocNFunction_of_quotCount_exp`.
* **Failure for strictly increasing quotients**:
  `not_hasDeltaPrimeDerivCond_quotCount_exp_of_strictMono`,
  `not_hasDeltaPrimeDerivCond_nRightDeriv_assocNFunction_of_strictMono`.
* **Separation of $\Delta'$ from $(\Delta'_f)$**: `phiOfWeight_powerLogWeight_of_nonneg`,
  `satisfiesDeltaPrimeCond_rpow`, `orliczEquiv_rpow_phiAssocWeight_qPowSeq`,
  `satisfiesDeltaPrimeCond_phiAssocWeight_qPowSeq`,
  `satisfiesDeltaPrimeCond_assocNFunction_qPowSeq`,
  `exists_isNFunction_deltaPrime_not_deltaPrimeDeriv`.

## Source correspondence

* `\eqref{Deltaprimeweighsequ}` (lines 1837–1840):
  `satisfiesDeltaPrimeCond_assocNFunction_iff_phiAssocWeight`,
  `satisfiesDeltaPrimeCond_phiAssocWeight_iff_omega`,
  `satisfiesDeltaPrimeCond_assocNFunction_iff_omega`.
* `Theorem \ref{Thm51orliczbook}` (lines 1847–1851): `HasDeltaPrimeDerivCond`,
  `satisfiesDeltaPrimeCond_of_hasDeltaPrimeDerivCond`,
  `satisfiesDeltaPrimeCond_nFunctionOfRightDensity`.
* `Corollary \ref{Thm51orliczbookcor}` (lines 1855–1861):
  `hasDeltaPrimeDerivCond_nRightDeriv_assocNFunction_iff`,
  `satisfiesDeltaPrimeCond_assocNFunction_of_quotCount_exp`.
* `Proposition \ref{Deltaprimefails}` (lines 1865–1902):
  `not_hasDeltaPrimeDerivCond_quotCount_exp_of_strictMono`,
  `not_hasDeltaPrimeDerivCond_nRightDeriv_assocNFunction_of_strictMono`.
* Unlabelled Corollary (lines 1906–1912): `orliczEquiv_rpow_phiAssocWeight_qPowSeq`,
  `satisfiesDeltaPrimeCond_phiAssocWeight_qPowSeq`,
  `satisfiesDeltaPrimeCond_assocNFunction_qPowSeq`,
  `exists_isNFunction_deltaPrime_not_deltaPrimeDeriv`.

## Formalization Notes

None.
-/

open Filter MeasureTheory Set Topology intervalIntegral

namespace Papers.arxiv_2301_11594

public noncomputable section

/-! ### The derivative growth condition $(\Delta'_f)$ -/

section DeltaPrimeDeriv

/-- The derivative growth condition $(\Delta'_f)$: there exists `t₀ > 1` such that for every
fixed `t ≥ t₀`, the quotient `s ↦ f (s * t) / f s` is nonincreasing on `[t₀, ∞)`. -/
def HasDeltaPrimeDerivCond (f : ℝ → ℝ) : Prop :=
  ∃ t₀ > (1 : ℝ), ∀ t ≥ t₀, AntitoneOn (fun s ↦ f (s * t) / f s) (Set.Ici t₀)

theorem hasDeltaPrimeDerivCond_def (f : ℝ → ℝ) :
    HasDeltaPrimeDerivCond f =
      (∃ t₀ > (1 : ℝ), ∀ t ≥ t₀, AntitoneOn (fun s ↦ f (s * t) / f s) (Set.Ici t₀)) := by
  rfl

@[simp, grind =]
theorem hasDeltaPrimeDerivCond_iff {f : ℝ → ℝ} :
    HasDeltaPrimeDerivCond f ↔
      ∃ t₀ > (1 : ℝ), ∀ t ≥ t₀, AntitoneOn (fun s ↦ f (s * t) / f s) (Set.Ici t₀) := by
  rfl

private lemma hasDeltaPrimeDerivCond_imp_of_eventually_eq {f g : ℝ → ℝ}
    (h : ∃ T > (0 : ℝ), ∀ t ≥ T, f t = g t) (hf : HasDeltaPrimeDerivCond f) :
    HasDeltaPrimeDerivCond g := by
  obtain ⟨T, _, hfg⟩ := h
  obtain ⟨t₀, ht₀, hanti⟩ := hasDeltaPrimeDerivCond_iff.mp hf
  let T₁ : ℝ := max t₀ T
  have hT₁_gt1 : 1 < T₁ := lt_of_lt_of_le ht₀ (le_max_left t₀ T)
  refine hasDeltaPrimeDerivCond_iff.mpr ⟨T₁, hT₁_gt1, fun t ht s₁ hs₁ s₂ hs₂ hs₁₂ ↦ ?_⟩
  have hT : ∀ s ≥ T₁, T ≤ s ∧ T ≤ s * t := fun s hs ↦
    ⟨(le_max_right t₀ T).trans hs,
      ((le_max_right t₀ T).trans hs).trans
        (le_mul_of_one_le_right (by linarith) (hT₁_gt1.le.trans ht))⟩
  dsimp only
  rw [← hfg (s₂ * t) (hT s₂ hs₂).2, ← hfg s₂ (hT s₂ hs₂).1,
    ← hfg (s₁ * t) (hT s₁ hs₁).2, ← hfg s₁ (hT s₁ hs₁).1]
  exact hanti t ((le_max_left t₀ T).trans ht)
    ((le_max_left t₀ T).trans hs₁) ((le_max_left t₀ T).trans hs₂) hs₁₂

/-- Invariance of `HasDeltaPrimeDerivCond` under eventual equality for large arguments. -/
theorem hasDeltaPrimeDerivCond_of_eventually_eq {f g : ℝ → ℝ}
    (h : ∃ T > (0 : ℝ), ∀ t ≥ T, f t = g t) :
    HasDeltaPrimeDerivCond f ↔ HasDeltaPrimeDerivCond g :=
  ⟨hasDeltaPrimeDerivCond_imp_of_eventually_eq h,
    hasDeltaPrimeDerivCond_imp_of_eventually_eq
      (let ⟨T, hT, hfg⟩ := h; ⟨T, hT, fun t ht ↦ (hfg t ht).symm⟩)⟩

/-- Positive witness: every power function `t ↦ t ^ p` satisfies `HasDeltaPrimeDerivCond`. -/
theorem hasDeltaPrimeDerivCond_rpow (p : ℝ) :
    HasDeltaPrimeDerivCond (fun t : ℝ ↦ t ^ p) := by
  refine hasDeltaPrimeDerivCond_iff.mpr ⟨2, one_lt_two, fun t ht s₁ hs₁ s₂ hs₂ _ ↦ ?_⟩
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le two_pos hs₁
  have hs₂_pos : 0 < s₂ := lt_of_lt_of_le two_pos hs₂
  dsimp only
  rw [Real.mul_rpow hs₂_pos.le (two_pos.le.trans ht),
    Real.mul_rpow hs₁_pos.le (two_pos.le.trans ht),
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hs₂_pos p).ne',
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hs₁_pos p).ne']

/-- For any log-convex proper weight sequence `M`, the derivative condition $(\Delta'_{f_M})$
for `assocNFunction M` is equivalent to $(\Delta'_{\Sigma_M \circ \exp})$. -/
theorem hasDeltaPrimeDerivCond_nRightDeriv_assocNFunction_iff {M : ℕ → ℝ} (hM : IsLCWeight M) :
    HasDeltaPrimeDerivCond (nRightDeriv (assocNFunction M)) ↔
      HasDeltaPrimeDerivCond (fun t ↦ (Ultradifferentiable.quotCount M (Real.exp t) : ℝ)) :=
  hasDeltaPrimeDerivCond_of_eventually_eq (assocNFunction_rightDeriv_eq_quotCount hM)

end DeltaPrimeDeriv

/-! ### Weight-sequence formulation of the $\Delta'$-condition -/

section WeightSequenceDeltaPrime

/-- For any log-convex proper weight sequence `M`, `assocNFunction M` satisfies the
$\Delta'$-condition if and only if `phiAssocWeight M` does. -/
theorem satisfiesDeltaPrimeCond_assocNFunction_iff_phiAssocWeight {M : ℕ → ℝ}
    (hM : IsLCWeight M) :
    SatisfiesDeltaPrimeCond (assocNFunction M) ↔ SatisfiesDeltaPrimeCond (phiAssocWeight M) :=
  ⟨SatisfiesDeltaPrimeCond.of_isPrincipalPart
      (isPrincipalPart_phiAssocWeight_assocNFunction hM).symm,
    SatisfiesDeltaPrimeCond.of_isPrincipalPart (isPrincipalPart_phiAssocWeight_assocNFunction hM)⟩

/-- Exponential reparametrization of the $\Delta'$-condition for `phiAssocWeight M` in terms of
`Ultradifferentiable.assocWeight M`. -/
theorem satisfiesDeltaPrimeCond_phiAssocWeight_iff_omega (M : ℕ → ℝ) :
    SatisfiesDeltaPrimeCond (phiAssocWeight M) ↔
      ∃ k > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ t ≥ u₀, ∀ s ≥ u₀,
        Ultradifferentiable.assocWeight M (t ^ Real.log s) ≤
          k * Ultradifferentiable.assocWeight M s * Ultradifferentiable.assocWeight M t := by
  rw [satisfiesDeltaPrimeCond_iff]
  constructor
  · rintro ⟨k, hk, v₀, hv₀, hle⟩
    refine ⟨k, hk, Real.exp v₀, Real.exp_pos v₀, fun t ht s hs ↦ ?_⟩
    have ht_pos : 0 < t := (Real.exp_pos v₀).trans_le ht
    have hs_pos : 0 < s := (Real.exp_pos v₀).trans_le hs
    have hlog_t : v₀ ≤ Real.log t := (Real.le_log_iff_exp_le ht_pos).mpr ht
    have hlog_s : v₀ ≤ Real.log s := (Real.le_log_iff_exp_le hs_pos).mpr hs
    have hbound := hle (Real.log s) hlog_s (Real.log t) hlog_t
    rw [phiAssocWeight_of_nonneg M (mul_nonneg (hv₀.le.trans hlog_s) (hv₀.le.trans hlog_t)),
      phiAssocWeight_of_nonneg M (hv₀.le.trans hlog_s),
      phiAssocWeight_of_nonneg M (hv₀.le.trans hlog_t),
      Real.exp_log hs_pos, Real.exp_log ht_pos] at hbound
    rwa [Real.rpow_def_of_pos ht_pos, mul_comm (Real.log t) (Real.log s)]
  · rintro ⟨k, hk, u₀, hu₀, hle⟩
    let v₀ : ℝ := max (Real.log u₀) 1
    have hv₀_pos : 0 < v₀ := zero_lt_one.trans_le (le_max_right _ _)
    refine ⟨k, hk, v₀, hv₀_pos, fun a ha b hb ↦ ?_⟩
    have hexp_a : u₀ ≤ Real.exp a := (Real.log_le_iff_le_exp hu₀).mp ((le_max_left _ _).trans ha)
    have hexp_b : u₀ ≤ Real.exp b := (Real.log_le_iff_le_exp hu₀).mp ((le_max_left _ _).trans hb)
    have hbound := hle (Real.exp b) hexp_b (Real.exp a) hexp_a
    rw [Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos b), Real.log_exp, mul_comm b a] at hbound
    rw [phiAssocWeight_of_nonneg M (mul_nonneg (hv₀_pos.le.trans ha) (hv₀_pos.le.trans hb)),
      phiAssocWeight_of_nonneg M (hv₀_pos.le.trans ha),
      phiAssocWeight_of_nonneg M (hv₀_pos.le.trans hb)]
    exact hbound

/-- Weight-sequence form of the $\Delta'$-condition for `assocNFunction M`:
`assocNFunction M` satisfies $\Delta'$ if and only if
`ω_M (t ^ log s) ≤ k * ω_M s * ω_M t` for all large `t, s`. -/
theorem satisfiesDeltaPrimeCond_assocNFunction_iff_omega {M : ℕ → ℝ} (hM : IsLCWeight M) :
    SatisfiesDeltaPrimeCond (assocNFunction M) ↔
      ∃ k > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ t ≥ u₀, ∀ s ≥ u₀,
        Ultradifferentiable.assocWeight M (t ^ Real.log s) ≤
          k * Ultradifferentiable.assocWeight M s * Ultradifferentiable.assocWeight M t :=
  (satisfiesDeltaPrimeCond_assocNFunction_iff_phiAssocWeight hM).trans
    (satisfiesDeltaPrimeCond_phiAssocWeight_iff_omega M)

end WeightSequenceDeltaPrime

/-! ### Sufficiency criterion for $\Delta'$ via $(\Delta'_f)$ -/

section SufficiencyCriterion

private lemma nFunction_le_mul_nRightDeriv {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F)
    {x : ℝ} (hx : 0 ≤ x) : F x ≤ x * nRightDeriv F x := by
  have hf := IsNFunction.isNFunctionRightDensity_nRightDeriv hF
  rw [IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv hF x,
    nFunctionOfRightDensity_of_nonneg _ hx]
  exact (intervalIntegral.integral_mono_on hx (hf.intervalIntegrable le_rfl hx)
    intervalIntegrable_const fun _ ht ↦ hf.monotoneOn ht.1 hx ht.2).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero])

private lemma half_mul_nRightDeriv_le_nFunction {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F)
    {x : ℝ} (hx : 0 ≤ x) : (x / 2) * nRightDeriv F (x / 2) ≤ F x := by
  have hf := IsNFunction.isNFunctionRightDensity_nRightDeriv hF
  have hx2_nn : 0 ≤ x / 2 := div_nonneg hx zero_le_two
  rw [IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv hF x,
    nFunctionOfRightDensity_of_nonneg _ hx,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable le_rfl hx2_nn) (hf.intervalIntegrable hx2_nn hx)]
  have hfirst : 0 ≤ ∫ t in (0 : ℝ)..(x / 2), nRightDeriv F t :=
    intervalIntegral.integral_nonneg hx2_nn fun _ ht ↦ hf.nonneg ht.1
  have hsecond : (x / 2) * nRightDeriv F (x / 2) ≤ ∫ t in (x / 2)..x, nRightDeriv F t :=
    (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring :
      (x / 2) * nRightDeriv F (x / 2) = ∫ _ in (x / 2)..x, nRightDeriv F (x / 2)).trans_le
      (intervalIntegral.integral_mono_on (half_le_self hx) intervalIntegrable_const
        (hf.intervalIntegrable hx2_nn hx) fun _ ht ↦
        hf.monotoneOn hx2_nn (hx2_nn.trans ht.1) ht.1)
  linarith

/-- Krasnosel'skii–Rutickii sufficiency criterion for the $\Delta'$-condition: if the right
derivative `nRightDeriv F` of an $N$-function `F` satisfies `HasDeltaPrimeDerivCond`, then `F`
satisfies `SatisfiesDeltaPrimeCond`. -/
theorem satisfiesDeltaPrimeCond_of_hasDeltaPrimeDerivCond {F : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) (hΔ : HasDeltaPrimeDerivCond (nRightDeriv F)) :
    SatisfiesDeltaPrimeCond F := by
  let f : ℝ → ℝ := nRightDeriv F
  have hf : IsNFunctionRightDensity f := IsNFunction.isNFunctionRightDensity_nRightDeriv hF
  obtain ⟨t₀, ht₀, hanti⟩ := hasDeltaPrimeDerivCond_iff.mp hΔ
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans ht₀
  have hft₀_pos : 0 < f t₀ := hf.pos ht₀_pos
  let C : ℝ := f (t₀ * t₀) / (f t₀) ^ 2
  have hC_pos : 0 < C := div_pos (hf.pos (mul_pos ht₀_pos ht₀_pos)) (sq_pos_of_pos hft₀_pos)
  have hf_submul : ∀ {s t : ℝ}, t₀ ≤ s → t₀ ≤ t → f (s * t) ≤ C * f s * f t := by
    intro s t hs ht
    have hfs_pos : 0 < f s := hf.pos (ht₀_pos.trans_le hs)
    have hft_pos : 0 < f t := hf.pos (ht₀_pos.trans_le ht)
    have h1 : f (s * t) ≤ f (t₀ * t) / f t₀ * f s :=
      (div_le_iff₀ hfs_pos).mp (hanti t ht (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs)
    have h2 : f (t₀ * t) ≤ f (t₀ * t₀) / f t₀ * f t := by
      rw [mul_comm t₀ t]
      exact (div_le_iff₀ hft_pos).mp
        (hanti t₀ le_rfl (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht)
    have h3 : f (t₀ * t) / f t₀ ≤ C * f t :=
      (div_le_div_of_nonneg_right h2 hft₀_pos.le).trans_eq (by dsimp only [C]; ring)
    exact h1.trans ((mul_le_mul_of_nonneg_right h3 hfs_pos.le).trans_eq (by ring))
  have hf4t₀_pos : 0 < f (4 * t₀) := hf.pos (by linarith)
  refine satisfiesDeltaPrimeCond_iff.mpr
    ⟨4 * C ^ 2 * f (4 * t₀), by positivity, 2 * t₀, by linarith, fun x hx y hy ↦ ?_⟩
  have hx_nn : 0 ≤ x := by linarith
  have hy_nn : 0 ≤ y := by linarith
  have hxy_nn : 0 ≤ x * y := mul_nonneg hx_nn hy_nn
  have hxy_le : x * y ≤ 4 * t₀ * (x / 2) * (y / 2) := by
    rw [show 4 * t₀ * (x / 2) * (y / 2) = t₀ * (x * y) by ring]
    exact le_mul_of_one_le_left hxy_nn ht₀.le
  have hf_xy : f (x * y) ≤ C ^ 2 * f (4 * t₀) * f (x / 2) * f (y / 2) := by
    have hfy2_nn : 0 ≤ f (y / 2) := hf.nonneg (by linarith)
    have hstep1 := hf_submul (by nlinarith : t₀ ≤ 4 * t₀ * (x / 2)) (by linarith : t₀ ≤ y / 2)
    have hstep2 := hf_submul (by linarith : t₀ ≤ 4 * t₀) (by linarith : t₀ ≤ x / 2)
    calc
      f (x * y) ≤ f (4 * t₀ * (x / 2) * (y / 2)) :=
        hf.monotoneOn hxy_nn (hxy_nn.trans hxy_le) hxy_le
      _ ≤ C * f (4 * t₀ * (x / 2)) * f (y / 2) := hstep1
      _ ≤ C * (C * f (4 * t₀) * f (x / 2)) * f (y / 2) := by gcongr
      _ = C ^ 2 * f (4 * t₀) * f (x / 2) * f (y / 2) := by ring
  have hFx_lo : (x / 2) * f (x / 2) ≤ F x := half_mul_nRightDeriv_le_nFunction hF hx_nn
  have hFy_lo : (y / 2) * f (y / 2) ≤ F y := half_mul_nRightDeriv_le_nFunction hF hy_nn
  have hFx_nn : 0 ≤ (x / 2) * f (x / 2) := mul_nonneg (by linarith) (hf.nonneg (by linarith))
  have hFy_nn : 0 ≤ (y / 2) * f (y / 2) := mul_nonneg (by linarith) (hf.nonneg (by linarith))
  calc
    F (x * y) ≤ (x * y) * f (x * y) := nFunction_le_mul_nRightDeriv hF hxy_nn
    _ ≤ (x * y) * (C ^ 2 * f (4 * t₀) * f (x / 2) * f (y / 2)) :=
      mul_le_mul_of_nonneg_left hf_xy hxy_nn
    _ = (4 * C ^ 2 * f (4 * t₀)) * ((x / 2) * f (x / 2) * ((y / 2) * f (y / 2))) := by ring
    _ ≤ (4 * C ^ 2 * f (4 * t₀)) * (F x * F y) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hFx_lo hFy_lo hFy_nn (hFx_nn.trans hFx_lo)) (by positivity)
    _ = 4 * C ^ 2 * f (4 * t₀) * F x * F y := by ring

/-- Density form of the sufficiency criterion: if `f` is a right-continuous $N$-function density
satisfying `HasDeltaPrimeDerivCond f`, then `nFunctionOfRightDensity f` satisfies
`SatisfiesDeltaPrimeCond`. -/
theorem satisfiesDeltaPrimeCond_nFunctionOfRightDensity {f : ℝ → ℝ}
    (hf : IsNFunctionRightDensity f) (hΔ : HasDeltaPrimeDerivCond f) :
    SatisfiesDeltaPrimeCond (nFunctionOfRightDensity f) :=
  satisfiesDeltaPrimeCond_of_hasDeltaPrimeDerivCond hf.isNFunction
    ((hasDeltaPrimeDerivCond_of_eventually_eq
      ⟨1, zero_lt_one, fun _ ht ↦ hf.nRightDeriv_eq (zero_le_one.trans ht)⟩).mpr hΔ)

/-- Weight-sequence form of the sufficiency criterion: for any log-convex proper weight sequence
`M`, if `t ↦ (quotCount M (Real.exp t) : ℝ)` satisfies `HasDeltaPrimeDerivCond`, then both
`assocNFunction M` and `phiAssocWeight M` satisfy `SatisfiesDeltaPrimeCond`. -/
theorem satisfiesDeltaPrimeCond_assocNFunction_of_quotCount_exp {M : ℕ → ℝ} (hM : IsLCWeight M)
    (hΔ : HasDeltaPrimeDerivCond (fun t ↦ (Ultradifferentiable.quotCount M (Real.exp t) : ℝ))) :
    SatisfiesDeltaPrimeCond (assocNFunction M) ∧ SatisfiesDeltaPrimeCond (phiAssocWeight M) := by
  have hF : SatisfiesDeltaPrimeCond (assocNFunction M) :=
    satisfiesDeltaPrimeCond_of_hasDeltaPrimeDerivCond (assocNFunction_isNFunction hM)
      ((hasDeltaPrimeDerivCond_nRightDeriv_assocNFunction_iff hM).mpr hΔ)
  exact ⟨hF, (satisfiesDeltaPrimeCond_assocNFunction_iff_phiAssocWeight hM).mp hF⟩

end SufficiencyCriterion

/-! ### Failure of $(\Delta'_{\Sigma_M \circ \exp})$ for strictly increasing quotients -/

section FailureForStrictMono

private lemma quotCount_mono_of_isLCWeight {M : ℕ → ℝ} (hM : IsLCWeight M) {u v : ℝ}
    (huv : u ≤ v) : Ultradifferentiable.quotCount M u ≤ Ultradifferentiable.quotCount M v := by
  rcases Nat.eq_zero_or_pos (Ultradifferentiable.quotCount M u) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · exact (hM.1.le_quotCount_iff hM.2 v hpos).mpr
      (((hM.1.le_quotCount_iff hM.2 u hpos).mp le_rfl).trans huv)

private lemma lt_weightQuot_quotCount_succ_of_isLCWeight {M : ℕ → ℝ} (hM : IsLCWeight M) (t : ℝ) :
    t < Ultradifferentiable.weightQuot M (Ultradifferentiable.quotCount M t + 1) := by
  by_contra h
  push Not at h
  have := (hM.1.le_quotCount_iff hM.2 t (Nat.succ_pos _)).mpr h
  omega

private lemma not_countable_Ici_real (a : ℝ) : ¬ (Set.Ici a).Countable := fun hc ↦ by
  have hle : Cardinal.mk (Set.Ici a) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr hc.to_subtype
  rw [Cardinal.mk_Ici_real] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- For any log-convex proper weight sequence `M` whose quotient sequence `weightQuot M` is
strictly increasing on `Set.Ici 1`, the derivative condition $(\Delta'_{\Sigma_M \circ \exp})$
fails. -/
theorem not_hasDeltaPrimeDerivCond_quotCount_exp_of_strictMono {M : ℕ → ℝ} (hM : IsLCWeight M)
    (hstrict : StrictMonoOn (Ultradifferentiable.weightQuot M) (Set.Ici 1)) :
    ¬ HasDeltaPrimeDerivCond (fun t ↦ (Ultradifferentiable.quotCount M (Real.exp t) : ℝ)) := by
  intro hΔ
  obtain ⟨t₀, ht₀, hanti⟩ := hasDeltaPrimeDerivCond_iff.mp hΔ
  let t₁ : ℝ := max t₀ (Real.log (Ultradifferentiable.weightQuot M 1) + 1)
  have ht₀_le : t₀ ≤ t₁ := le_max_left _ _
  have ht₁_gt1 : 1 < t₁ := lt_of_lt_of_le ht₀ ht₀_le
  let u₁ : ℝ := Real.exp t₁
  have hu₁_pos : 0 < u₁ := Real.exp_pos t₁
  have hu₁_gt1 : 1 < u₁ := Real.one_lt_exp_iff.mpr (zero_lt_one.trans ht₁_gt1)
  have hq1_lt_u₁ : Ultradifferentiable.weightQuot M 1 < u₁ := by
    have hlog_lt : Real.log (Ultradifferentiable.weightQuot M 1) < t₁ := by
      linarith [le_max_right t₀ (Real.log (Ultradifferentiable.weightQuot M 1) + 1)]
    exact (Real.exp_log (hM.weightQuot_pos 1)).symm.trans_lt (Real.exp_lt_exp.mpr hlog_lt)
  have hj₀_ge1 : 1 ≤ Ultradifferentiable.quotCount M u₁ :=
    (hM.1.le_quotCount_iff hM.2 u₁ le_rfl).mpr hq1_lt_u₁.le
  have hanti_u : ∀ {t u v : ℝ}, t₁ ≤ t → u₁ ≤ u → u ≤ v →
      (Ultradifferentiable.quotCount M (v ^ t) : ℝ) / (Ultradifferentiable.quotCount M v : ℝ) ≤
        (Ultradifferentiable.quotCount M (u ^ t) : ℝ) /
          (Ultradifferentiable.quotCount M u : ℝ) := by
    intro t u v ht hu huv
    have hu_pos : 0 < u := hu₁_pos.trans_le hu
    have hv_pos : 0 < v := hu_pos.trans_le huv
    have hs₁ : t₀ ≤ Real.log u := ht₀_le.trans ((Real.le_log_iff_exp_le hu_pos).mpr hu)
    have hstep := hanti t (ht₀_le.trans ht) (Set.mem_Ici.mpr hs₁)
      (Set.mem_Ici.mpr (hs₁.trans (Real.log_le_log hu_pos huv))) (Real.log_le_log hu_pos huv)
    dsimp only at hstep
    rwa [Real.exp_log hv_pos, Real.exp_log hu_pos,
      ← Real.rpow_def_of_pos hv_pos t, ← Real.rpow_def_of_pos hu_pos t] at hstep
  have hsub : Set.Ici t₁ ⊆
      Set.range (fun p : ℕ × ℕ ↦
        Real.log (Ultradifferentiable.weightQuot M p.1) /
          Real.log (Ultradifferentiable.weightQuot M p.2)) := by
    intro t ht
    have ht_gt1 : 1 < t := ht₁_gt1.trans_le ht
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt1
    have hu₁_le_pow : u₁ ≤ u₁ ^ t := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu₁_gt1.le ht_gt1.le
    let k : ℕ := Ultradifferentiable.quotCount M (u₁ ^ t)
    have hk_ge1 : 1 ≤ k := hj₀_ge1.trans (quotCount_mono_of_isLCWeight hM hu₁_le_pow)
    have hqk_le : Ultradifferentiable.weightQuot M k ≤ u₁ ^ t :=
      (hM.1.le_quotCount_iff hM.2 (u₁ ^ t) hk_ge1).mp le_rfl
    have hpow_lt : u₁ ^ t < Ultradifferentiable.weightQuot M (k + 1) :=
      lt_weightQuot_quotCount_succ_of_isLCWeight hM (u₁ ^ t)
    let u : ℝ := (Ultradifferentiable.weightQuot M (k + 1)) ^ t⁻¹
    have hu₁_lt_u : u₁ < u := by
      have h1 :=
        Real.rpow_lt_rpow (Real.rpow_pos_of_pos hu₁_pos t).le hpow_lt (inv_pos.mpr ht_pos)
      rwa [← Real.rpow_mul hu₁_pos.le, mul_inv_cancel₀ ht_pos.ne', Real.rpow_one] at h1
    have hut_eq : u ^ t = Ultradifferentiable.weightQuot M (k + 1) := by
      dsimp only [u]
      rw [← Real.rpow_mul (hM.weightQuot_pos (k + 1)).le, inv_mul_cancel₀ ht_pos.ne',
        Real.rpow_one]
    have hqc_ut : Ultradifferentiable.quotCount M (u ^ t) = k + 1 :=
      hut_eq ▸ quotCount_eq_of_mem_Ico hM (Nat.succ_pos k) le_rfl
        (hstrict (Set.mem_Ici.mpr (Nat.succ_pos k)) (Set.mem_Ici.mpr (by omega))
          (Nat.lt_succ_self _))
    let m : ℕ := Ultradifferentiable.quotCount M u
    have hm_ge1 : 1 ≤ m := hj₀_ge1.trans (quotCount_mono_of_isLCWeight hM hu₁_lt_u.le)
    have hqm_le : Ultradifferentiable.weightQuot M m ≤ u :=
      (hM.1.le_quotCount_iff hM.2 u hm_ge1).mp le_rfl
    have hu_lt_qm1 : u < Ultradifferentiable.weightQuot M (m + 1) :=
      lt_weightQuot_quotCount_succ_of_isLCWeight hM u
    have hqm_eq_u : Ultradifferentiable.weightQuot M m = u := by
      by_contra hne
      let u' : ℝ := (max u₁ (Ultradifferentiable.weightQuot M m) + u) / 2
      have hmax_lt : max u₁ (Ultradifferentiable.weightQuot M m) < u :=
        max_lt hu₁_lt_u (lt_of_le_of_ne hqm_le hne)
      have hu₁_lt_u' : u₁ < u' := by
        dsimp only [u']; linarith [le_max_left u₁ (Ultradifferentiable.weightQuot M m)]
      have hqm_lt_u' : Ultradifferentiable.weightQuot M m < u' := by
        dsimp only [u']; linarith [le_max_right u₁ (Ultradifferentiable.weightQuot M m)]
      have hu'_lt_u : u' < u := by dsimp only [u']; linarith
      have hqc_u' : Ultradifferentiable.quotCount M u' = m :=
        quotCount_eq_of_mem_Ico hM hm_ge1 hqm_lt_u'.le (hu'_lt_u.trans hu_lt_qm1)
      have hqc_u't : Ultradifferentiable.quotCount M (u' ^ t) = k :=
        quotCount_eq_of_mem_Ico hM hk_ge1
          (hqk_le.trans (Real.rpow_lt_rpow hu₁_pos.le hu₁_lt_u' ht_pos).le)
          (hut_eq ▸ Real.rpow_lt_rpow (hu₁_pos.trans hu₁_lt_u').le hu'_lt_u ht_pos)
      have hcomp := hanti_u ht hu₁_lt_u'.le hu'_lt_u.le
      rw [hqc_ut, hqc_u't, hqc_u'] at hcomp
      change ((k + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (k : ℝ) / (m : ℝ) at hcomp
      have hcast : ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) :=
        (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hm_ge1)).mp hcomp
      push_cast at hcast
      linarith
    have hlog_qm_pos : 0 < Real.log (Ultradifferentiable.weightQuot M m) := by
      rw [hqm_eq_u]; exact Real.log_pos (hu₁_gt1.trans hu₁_lt_u)
    refine ⟨(k + 1, m), ?_⟩
    dsimp only
    rw [← hut_eq, ← hqm_eq_u, Real.log_rpow (hM.weightQuot_pos m),
      mul_div_cancel_right₀ t hlog_qm_pos.ne']
  exact not_countable_Ici_real t₁ ((Set.countable_range _).mono hsub)

/-- Equivalent failure statement for the right derivative of `assocNFunction M`: when `M` is a
log-convex proper weight sequence with strictly increasing quotients,
`HasDeltaPrimeDerivCond (nRightDeriv (assocNFunction M))` fails. -/
theorem not_hasDeltaPrimeDerivCond_nRightDeriv_assocNFunction_of_strictMono {M : ℕ → ℝ}
    (hM : IsLCWeight M)
    (hstrict : StrictMonoOn (Ultradifferentiable.weightQuot M) (Set.Ici 1)) :
    ¬ HasDeltaPrimeDerivCond (nRightDeriv (assocNFunction M)) := by
  rw [hasDeltaPrimeDerivCond_nRightDeriv_assocNFunction_iff hM]
  exact not_hasDeltaPrimeDerivCond_quotCount_exp_of_strictMono hM hstrict

end FailureForStrictMono

/-! ### Separation between $\Delta'$ and $(\Delta'_f)$ -/

section SeparationCorollary

/-- On `[0, ∞)`, the exponential reparametrization `phiOfWeight (powerLogWeight s)` equals
`t ↦ t ^ s` for every nonzero exponent `s`. -/
theorem phiOfWeight_powerLogWeight_of_nonneg {s t : ℝ} (hs : s ≠ 0) (ht : 0 ≤ t) :
    phiOfWeight (powerLogWeight s) t = t ^ s := by
  rw [phiOfWeight_apply, powerLogWeight_apply]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow hs]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Real.one_lt_exp_iff.mpr ht_pos)),
      Real.log_exp]

/-- Every power function `t ↦ t ^ s` satisfies the $\Delta'$-condition. -/
theorem satisfiesDeltaPrimeCond_rpow (s : ℝ) :
    SatisfiesDeltaPrimeCond (fun t : ℝ ↦ t ^ s) := by
  refine satisfiesDeltaPrimeCond_iff.mpr ⟨1, zero_lt_one, 1, zero_lt_one, fun t ht u hu ↦ ?_⟩
  rw [one_mul, Real.mul_rpow (zero_le_one.trans ht) (zero_le_one.trans hu)]

/-- For all `q > 1` and `n > 1`, `phiAssocWeight (qPowSeq q n)` is `OrliczEquiv`-equivalent to
the power function `t ↦ t ^ (n / (n - 1))`. -/
theorem orliczEquiv_rpow_phiAssocWeight_qPowSeq {q n : ℝ} (hq : 1 < q) (hn : 1 < n) :
    OrliczEquiv (fun t : ℝ ↦ t ^ (n / (n - 1))) (phiAssocWeight (qPowSeq q n)) := by
  obtain ⟨C, hC1, hC⟩ := assocWeight_qPowSeq_asymp hq hn
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  have hs_gt1 : 1 < n / (n - 1) := (one_lt_div (sub_pos.mpr hn)).mpr (by linarith)
  have hbounds : ∀ x ≥ (0 : ℝ),
      C⁻¹ * x ^ (n / (n - 1)) - C ≤ phiAssocWeight (qPowSeq q n) x ∧
        phiAssocWeight (qPowSeq q n) x ≤ C * x ^ (n / (n - 1)) := fun x hx ↦ by
    have h1 := hC (Real.exp x) (Real.one_le_exp hx)
    rw [← phiAssocWeight_of_nonneg (qPowSeq q n) hx,
      show powerLogWeight (n / (n - 1)) (Real.exp x) = x ^ (n / (n - 1)) from by
        simpa [phiOfWeight_apply] using
          phiOfWeight_powerLogWeight_of_nonneg (zero_lt_one.trans hs_gt1).ne' hx] at h1
    exact h1
  rw [orliczEquiv_iff]
  refine ⟨⟨1, zero_lt_one, C, hC1, fun x hx ↦ (hbounds x (zero_le_one.trans hx)).2⟩,
    ⟨2 * C ^ 2 + 1, by positivity, 2 * C, by linarith, fun x hx ↦ ?_⟩⟩
  have hx_ge1 : 1 ≤ x := by nlinarith [sq_nonneg C]
  have hx_le_pow : x ≤ x ^ (n / (n - 1)) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx_ge1 hs_gt1.le
  have hmul : 2 * C * (C⁻¹ * x ^ (n / (n - 1)) - C) ≤ 2 * C * phiAssocWeight (qPowSeq q n) x :=
    mul_le_mul_of_nonneg_left (hbounds x (zero_le_one.trans hx_ge1)).1 (by positivity)
  have hcalc : 2 * C * (C⁻¹ * x ^ (n / (n - 1)) - C) = 2 * x ^ (n / (n - 1)) - 2 * C ^ 2 := by
    field_simp [hC_pos.ne']
  linarith

/-- For all `q > 1` and `n > 1`, `phiAssocWeight (qPowSeq q n)` satisfies the
$\Delta'$-condition. -/
theorem satisfiesDeltaPrimeCond_phiAssocWeight_qPowSeq {q n : ℝ} (hq : 1 < q) (hn : 1 < n) :
    SatisfiesDeltaPrimeCond (phiAssocWeight (qPowSeq q n)) :=
  (satisfiesDeltaPrimeCond_rpow (n / (n - 1))).of_orliczEquiv
    (fun _ ht ↦ Real.rpow_nonneg ht _)
    (fun t _ ↦ phiAssocWeight_nonneg (isLCWeight_qPowSeq hq hn) t)
    (orliczEquiv_rpow_phiAssocWeight_qPowSeq hq hn)

/-- For all `q > 1` and `n > 1`, the associated $N$-function `assocNFunction (qPowSeq q n)`
satisfies the $\Delta'$-condition. -/
theorem satisfiesDeltaPrimeCond_assocNFunction_qPowSeq {q n : ℝ} (hq : 1 < q) (hn : 1 < n) :
    SatisfiesDeltaPrimeCond (assocNFunction (qPowSeq q n)) :=
  (satisfiesDeltaPrimeCond_assocNFunction_iff_phiAssocWeight (isLCWeight_qPowSeq hq hn)).mpr
    (satisfiesDeltaPrimeCond_phiAssocWeight_qPowSeq hq hn)

/-- Separation between $\Delta'$ and $(\Delta'_f)$: there exists an $N$-function `F` satisfying
the $\Delta'$-condition whose right derivative `nRightDeriv F` violates
`HasDeltaPrimeDerivCond`. -/
theorem exists_isNFunction_deltaPrime_not_deltaPrimeDeriv :
    ∃ F : ℝ → ℝ, MeasureTheory.IsNFunction F ∧ SatisfiesDeltaPrimeCond F ∧
      ¬ HasDeltaPrimeDerivCond (nRightDeriv F) :=
  ⟨assocNFunction (qPowSeq 2 2),
    assocNFunction_isNFunction (isLCWeight_qPowSeq one_lt_two one_lt_two),
    satisfiesDeltaPrimeCond_assocNFunction_qPowSeq one_lt_two one_lt_two,
    not_hasDeltaPrimeDerivCond_nRightDeriv_assocNFunction_of_strictMono
      (isLCWeight_qPowSeq one_lt_two one_lt_two)
      (strictMonoOn_weightQuot_qPowSeq one_lt_two one_lt_two)⟩

end SeparationCorollary

end
end Papers.arxiv_2301_11594
