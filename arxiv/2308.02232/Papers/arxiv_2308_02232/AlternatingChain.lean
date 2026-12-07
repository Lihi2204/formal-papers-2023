module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xu, Xiuwu Zhu, "Error term in the
   Cohen-Lenstra heuristic via random matrix approach", arXiv:2308.02232,
   https://arxiv.org/abs/2308.02232. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02232.QSeriesHelpers
public import Papers.arxiv_2308_02232.SpecialCorank
public import Papers.arxiv_2308_02232.SpectralMarkov
public import Papers.arxiv_2308_02232.UniformAsymptotics
public import Papers.arxiv_2308_02232.UniformChain
public import Papers.arxiv_2308_02232.WeightedL2

/-!
# Alternating Random Matrix Markov Chains, Spectra, and Convergence Rates

This module formalizes Section 4.4 (Alternating case) and Part (2) of the Section 1.3 spectral
theorem of Xu and Zhu (*Error term in the Cohen-Lenstra heuristic via random matrix approach*,
`arXiv:2308.02232`) under standard Lean axioms.

## Main declarations

* **Bridge to `transUniform (q ^ 2) (±1 / 2)` and native Markov operators**:
  `transAlt_eq_transUniform_sq_half`, `piAlt_zero`, `thetaM_sq_half`, `piAlt_eq_piUniform_sq_half`,
  `transAltEven_eq_transUniform_sq_neg_half`, `thetaM_sq_neg_half`,
  `piAltEven_eq_piUniform_sq_neg_half`, `altOp`, `altEvenOp`, `altToUniformEquiv`,
  `altEvenToUniformEquiv`.
* **Spectral theorem (`thm_alt_spec`, §4.4 lines 1103–1117)**:
  `altEigenbasis`, `altEvenEigenbasis`, `isHilbertSchmidtOp_altOp`,
  `altOp_hilbertSchmidtNorm_sq_eq`, `altOp_isCompactOperator`, `hasEigenvalue_altOp_iff`,
  `pointSpectrum_altOp_eq`, `isHilbertSchmidtOp_altEvenOp`, `altEvenOp_hilbertSchmidtNorm_sq_eq`,
  `altEvenOp_isCompactOperator`, `hasEigenvalue_altEvenOp_iff`, `pointSpectrum_altEvenOp_eq`.
* **Moments, eigenvectors, projections, and convergence**:
  `altMoment`, `altLeadVec`, `altSecondVec`, `norm_sq_altLeadVec`, `tvNorm_altLeadVec`,
  `proj_delta_zero_alt`, `tvNorm_proj_delta_zero_alt`, `altEvenMoment`, `altEvenLeadVec`,
  `altEvenSecondVec`, `norm_sq_altEvenLeadVec`, `tvNorm_altEvenLeadVec`,
  `proj_delta_zero_altEven`, `tvNorm_proj_delta_zero_altEven`, `alt_odd_tv_convergence_lt`,
  `alt_even_tv_convergence_lt`, `cor_alt_odd_converg`, `cor_alt_even_converg`.
* **Source discrepancy counterexamples**:
  `cor_alt_even_missing_two_counterexample` (refuting the omitted factor `2` in `‖ν'‖_{tv}` and
  the `Q_alt` leading term on lines 1125, 1177, 1182 over `ZMod 2` at `n = 3`) and
  `alt_spec_proof_k_ge_one_counterexample` (line 1114 uniqueness sub-claim without `k = 0`).
-/

public section

namespace Papers.arxiv_2308_02232

open Filter Function Module.End
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section

section Helpers
private lemma sq_rpow {q : ℝ} (hq0 : 0 ≤ q) (x : ℝ) : (q ^ 2) ^ x = q ^ (2 * x) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hq0]
private lemma sq_rpow_eq_zpow {q : ℝ} (hq0 : 0 ≤ q) (x : ℝ) (z : ℤ) (hz : 2 * x = (z : ℝ)) :
    (q ^ 2) ^ x = q ^ z := by rw [sq_rpow hq0, hz, Real.rpow_intCast]
private lemma sq_zpow (q : ℝ) (z : ℤ) : (q ^ 2) ^ z = q ^ (2 * z) := by
  rw [← zpow_natCast q 2, ← zpow_mul]; rfl
private lemma etaFin_succ_zpow (k : ℕ) (q : ℝ) :
    etaFin (k + 1) q = etaFin k q * (1 - q ^ (-((k + 1 : ℕ) : ℤ))) := by rw [etaFin_succ]; congr 3
private lemma tvNorm_smul_weightedL2 {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    (c : ℂ) (μ : WeightedL2 hπ) : tvNorm (c • μ) = ‖c‖ * tvNorm μ := by
  rw [show (⇑(c • μ) : I → ℂ) = fun i ↦ c * μ i from funext (WeightedL2.smul_apply c μ)]
  exact tvNorm_smul c (⇑μ)
private lemma sqrt_inv_sub_one_lt_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.sqrt (x⁻¹ - 1) < Real.sqrt (x⁻¹ ^ 2 - 1) := by
  have hinv : 1 < x⁻¹ := one_lt_inv₀ hx0 |>.mpr hx1
  exact Real.sqrt_lt_sqrt (by linarith) (by nlinarith)

private def weightedL2Congr {I : Type*} {π₁ π₂ : I → ℝ}
    (hπ₁ : ∀ i, 0 < π₁ i) (hπ₂ : ∀ i, 0 < π₂ i) : WeightedL2 hπ₁ ≃ₗᵢ[ℂ] WeightedL2 hπ₂ :=
  (WeightedL2.toLpEquiv (hπ := hπ₁)).trans (WeightedL2.toLpEquiv (hπ := hπ₂)).symm
private lemma weightedL2Congr_apply {I : Type*} {π₁ π₂ : I → ℝ}
    {hπ₁ : ∀ i, 0 < π₁ i} {hπ₂ : ∀ i, 0 < π₂ i} (hπ_eq : ∀ i, π₁ i = π₂ i)
    (μ : WeightedL2 hπ₁) (i : I) : weightedL2Congr hπ₁ hπ₂ μ i = μ i := by
  change (Real.sqrt (π₂ i) : ℂ) * μ.toLp i = (Real.sqrt (π₁ i) : ℂ) * μ.toLp i; rw [hπ_eq i]
private lemma weightedL2Congr_symm_apply {I : Type*} {π₁ π₂ : I → ℝ}
    {hπ₁ : ∀ i, 0 < π₁ i} {hπ₂ : ∀ i, 0 < π₂ i} (hπ_eq : ∀ i, π₁ i = π₂ i)
    (ν : WeightedL2 hπ₂) (i : I) : (weightedL2Congr hπ₁ hπ₂).symm ν i = ν i := by
  change (Real.sqrt (π₁ i) : ℂ) * ν.toLp i = (Real.sqrt (π₂ i) : ℂ) * ν.toLp i; rw [hπ_eq i]
private lemma weightedL2Congr_markovOp {I : Type*} {π₁ π₂ : I → ℝ}
    {hπ₁ : ∀ i, 0 < π₁ i} {hπ₂ : ∀ i, 0 < π₂ i} (hπ_eq : ∀ i, π₁ i = π₂ i)
    {P₁ P₂ : I → I → ℝ} (hP₁ : IsMarkovMatrix P₁) (hrev₁ : IsReversible P₁ π₁)
    (hP₂ : IsMarkovMatrix P₂) (hrev₂ : IsReversible P₂ π₂)
    (hP_eq : ∀ i j, P₁ i j = P₂ i j) (μ : WeightedL2 hπ₁) :
    weightedL2Congr hπ₁ hπ₂ (markovOp hπ₁ hP₁ hrev₁ μ) =
      markovOp hπ₂ hP₂ hrev₂ (weightedL2Congr hπ₁ hπ₂ μ) := by
  ext j; rw [weightedL2Congr_apply hπ_eq, markovOp_apply, markovOp_apply]
  exact tsum_congr fun i ↦ by rw [weightedL2Congr_apply hπ_eq, hP_eq i j]

private def hilbertBasisMapSymm {ι X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) (b : HilbertBasis ι ℂ Y) : HilbertBasis ι ℂ X :=
  HilbertBasis.mkOfOrthogonalEqBot
    (e.symm.toLinearIsometry.orthonormal_comp_iff.mpr b.orthonormal)
    (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℂ).mpr <| e.injective <| b.repr.injective <| by
      ext i
      rw [b.repr_apply_apply, b.repr_apply_apply, map_zero, inner_zero_right,
        ← e.symm.inner_map_map, e.symm_apply_apply]
      exact hx (e.symm (b i)) (Submodule.subset_span ⟨i, rfl⟩))
private lemma hilbertBasisMapSymm_apply {ι X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) (b : HilbertBasis ι ℂ Y) (i : ι) :
    hilbertBasisMapSymm e b i = e.symm (b i) := by
  rw [hilbertBasisMapSymm, HilbertBasis.coe_mkOfOrthogonalEqBot]; rfl
private lemma mem_eigenspace_of_intertwine {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) {T₁ : X →L[ℂ] X} {T₂ : Y →L[ℂ] Y}
    (hT : ∀ x, e (T₁ x) = T₂ (e x)) {μ : ℂ} {x : X} :
    x ∈ eigenspace (T₁ : Module.End ℂ X) μ ↔ e x ∈ eigenspace (T₂ : Module.End ℂ Y) μ := by
  rw [mem_eigenspace_iff, mem_eigenspace_iff, ← e.injective.eq_iff, map_smul]
  change e (T₁ x) = μ • e x ↔ T₂ (e x) = μ • e x; rw [hT x]

private lemma hasSum_geom_q_inv_four {q : ℝ} (hq : 1 < q) :
    HasSum (fun k : ℕ ↦ ‖(q ^ (-2 * (k : ℤ)) : ℂ)‖ ^ 2) (1 - q ^ (-4 : ℤ))⁻¹ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlt : q ^ (-4 : ℤ) < 1 := by
    rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by omega))
  refine (hasSum_geometric_of_lt_one (zpow_nonneg hq0.le _) hlt).congr_fun fun k ↦ ?_
  rw [← Complex.ofReal_zpow, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hq0.le _),
    sq, ← zpow_add₀ hq0.ne', ← zpow_natCast _ k, ← zpow_mul]; congr 2; omega

private lemma alt_chain_tv_le {q : ℝ} (hq1 : 1 < q) {π : ℕ → ℝ} (hπ : ∀ i, 0 < π i)
    (hπ_one : HasSum π 1) {P : ℕ → ℕ → ℝ} (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (hirr : IsIrreducible P) (hP_up : ∀ i j, i + 1 < j → P i j = 0)
    (b : HilbertBasis ℕ ℂ (WeightedL2 hπ))
    (hb : ∀ k, markovOp hπ hP hrev (b k) = ((q ^ (-2 * (k : ℤ)) : ℝ) : ℂ) • b k) (n : ℕ) :
    |(∑' j : ℕ, |markovDist P n j - π j|) -
        tvNorm ((eigenspace (markovOp hπ hP hrev : Module.End ℂ (WeightedL2 hπ))
          ((q ^ (-2 : ℤ) : ℝ) : ℂ)).starProjection (delta hπ 0)) * q ^ (-2 * (n : ℤ))| ≤
      Real.sqrt ((π 0)⁻¹ - 1) * q ^ (-4 * (n : ℤ)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hhs : Summable fun k : ℕ ↦ (q ^ (-2 * (k : ℤ))) ^ 2 :=
    (hasSum_geom_q_inv_four hq1).summable.congr fun k ↦ by
      rw [← Complex.ofReal_zpow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 : q ^ (-2 : ℤ) ≠ 1 := by
    rw [zpow_neg, zpow_two, ← sq]; exact (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 two_ne_zero)).ne
  have hbound : ∀ k : ℕ, q ^ (-2 * (k : ℤ)) ≠ 1 → q ^ (-2 * (k : ℤ)) ≠ q ^ (-2 : ℤ) →
      |q ^ (-2 * (k : ℤ))| ≤ q ^ (-4 : ℤ) := fun k hk0 hk1 ↦ by
    have hk_ne0 : k ≠ 0 := fun h ↦ hk0 (by simp [h])
    have hk_ne1 : k ≠ 1 := fun h ↦ hk1 (by simp [h])
    rw [abs_of_nonneg (zpow_nonneg hq0.le _)]; exact zpow_le_zpow_right₀ hq1.le (by omega)
  have hspec := abs_tvNorm_pow_sub_pi_sub_proj_le_of_hilbertBasis hπ hπ_one hP hrev hirr b hb
    hhs h1 (zpow_nonneg hq0.le (-4)) hbound (delta hπ 0) n
  dsimp only at hspec
  rwa [dotOne_delta, one_smul, tvNorm_markovOp_pow_delta_sub_piVec hπ hπ_one.summable hP hrev hP_up,
    abs_of_nonneg (zpow_nonneg hq0.le (-2)), delta_norm_sq, norm_one, one_pow,
    ← zpow_natCast (q ^ (-2 : ℤ)) n, ← zpow_mul, ← zpow_natCast (q ^ (-4 : ℤ)) n,
    ← zpow_mul] at hspec
end Helpers

/-! ### Section 1: Exact Bridge to `transUniform (q ^ 2) (±1 / 2)` and Native Markov Operators -/

section UniformBridgeAndOperators

/-- Value of `piAlt q` at `0`: `piAlt q 0 = alphaQ q / etaFin 1 q`. -/
@[simp, grind =]
theorem piAlt_zero (q : ℝ) : piAlt q 0 = alphaQ q / etaFin 1 q := by simp [piAlt_def]

/-- Pointwise identity `transAlt q i j = transUniform (q ^ 2) (1 / 2) i j` for `1 < q`. -/
theorem transAlt_eq_transUniform_sq_half {q : ℝ} (hq : 1 < q) (i j : ℕ) :
    transAlt q i j = transUniform (q ^ 2) (1 / 2) i j := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  rw [transAlt_def, transUniform_def,
    sq_rpow_eq_zpow hq0 (-(1 : ℝ) - 2 * (i : ℝ) - (1 / 2 : ℝ)) (-4 * (i : ℤ) - 3)
      (by push_cast; ring),
    sq_rpow_eq_zpow hq0 (-(i : ℝ)) (-2 * (i : ℤ)) (by push_cast; ring),
    sq_rpow_eq_zpow hq0 (-(1 / 2 : ℝ) - (i : ℝ)) (-2 * (i : ℤ) - 1) (by push_cast; ring)]
  split_ifs <;> ring

/-- Normalization constant identity `thetaM (q ^ 2) (1 / 2) = alphaQ q / etaFin 1 q` (`1 < q`). -/
theorem thetaM_sq_half {q : ℝ} (hq : 1 < q) :
    thetaM (q ^ 2) (1 / 2) = alphaQ q / etaFin 1 q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr : ‖q⁻¹ ^ 2‖ < 1 := by
    rw [norm_pow, Real.norm_of_nonneg (by positivity)]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) two_ne_zero
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hr q⁻¹ 1
  rw [← alphaQ_def, TauCeti.qPochhammer_one, ← etaFin_one] at hfac
  have harg : (q ^ 2) ^ (-(1 / 2 : ℝ) - 1) = q⁻¹ * (q⁻¹ ^ 2) ^ 1 := by
    rw [sq_rpow hq0.le, show (2 : ℝ) * (-(1 / 2 : ℝ) - 1) = -((3 : ℕ) : ℝ) by ring,
      Real.rpow_neg hq0.le, Real.rpow_natCast]; field_simp [hq0.ne']
  rw [← show thetaM (q ^ 2) (1 / 2) = TauCeti.qPochhammerInf (q⁻¹ * (q⁻¹ ^ 2) ^ 1) (q⁻¹ ^ 2) by
    rw [thetaM_def, harg, inv_pow]] at hfac
  exact eq_div_of_mul_eq (etaFin_ne_zero hq 1) (by linarith)

private lemma etaFin_odd_eq_mul_sq {q : ℝ} (hq0 : 0 ≤ q) (j : ℕ) :
    etaFin (2 * j + 1) q = etaFin 1 q * etaFin j (q ^ 2) *
      ∏ r ∈ Finset.range j, (1 - (q ^ 2) ^ (-(1 / 2 : ℝ) - ((r + 1 : ℕ) : ℝ))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega, etaFin_succ_zpow, etaFin_succ_zpow, ih,
      etaFin_succ_zpow j (q ^ 2), Finset.prod_range_succ, sq_zpow,
      sq_rpow_eq_zpow hq0 _ (-((2 * j + 1 + 1 + 1 : ℕ) : ℤ)) (by push_cast; ring),
      show (2 : ℤ) * -((j + 1 : ℕ) : ℤ) = -((2 * j + 1 + 1 : ℕ) : ℤ) by push_cast; ring]; ring

/-- Pointwise stationary distribution identity `piAlt q j = piUniform (q ^ 2) (1 / 2) j`. -/
theorem piAlt_eq_piUniform_sq_half {q : ℝ} (hq : 1 < q) (j : ℕ) :
    piAlt q j = piUniform (q ^ 2) (1 / 2) j := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hpow : (q ^ 2) ^ ((j : ℝ) * ((j : ℝ) + 1 / 2)) = q ^ (2 * j ^ 2 + j) := by
    rw [sq_rpow hq0, show (2 : ℝ) * ((j : ℝ) * ((j : ℝ) + 1 / 2)) =
      ((2 * j ^ 2 + j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [piUniform_def, thetaM_sq_half hq, hpow, piAlt_def, etaFin_odd_eq_mul_sq hq0 j, div_div]
  congr 1; ring

/-- Pointwise identity `transAltEven q i j = transUniform (q ^ 2) (-1 / 2) i j` for `1 < q`. -/
theorem transAltEven_eq_transUniform_sq_neg_half {q : ℝ} (hq : 1 < q) (i j : ℕ) :
    transAltEven q i j = transUniform (q ^ 2) (-1 / 2) i j := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  rw [transAltEven_def, transUniform_def,
    sq_rpow_eq_zpow hq0 (-(1 : ℝ) - 2 * (i : ℝ) - (-1 / 2 : ℝ)) (-4 * (i : ℤ) - 1)
      (by push_cast; ring),
    sq_rpow_eq_zpow hq0 (-(i : ℝ)) (-2 * (i : ℤ)) (by push_cast; ring),
    sq_rpow_eq_zpow hq0 (-(-1 / 2 : ℝ) - (i : ℝ)) (-2 * (i : ℤ) + 1) (by push_cast; ring)]
  split_ifs <;> ring

/-- Normalization constant identity `thetaM (q ^ 2) (-1 / 2) = alphaQ q` (`1 < q`). -/
theorem thetaM_sq_neg_half {q : ℝ} (hq : 1 < q) : thetaM (q ^ 2) (-1 / 2) = alphaQ q := by
  rw [thetaM_def, alphaQ_def, inv_pow]; congr 1
  rw [sq_rpow (zero_lt_one.trans hq).le, show (2 : ℝ) * (-(-1 / 2 : ℝ) - 1) = -1 by ring,
    Real.rpow_neg_one]

private lemma etaFin_even_eq_mul_sq {q : ℝ} (hq0 : 0 ≤ q) (j : ℕ) :
    etaFin (2 * j) q = etaFin j (q ^ 2) *
      ∏ r ∈ Finset.range j, (1 - (q ^ 2) ^ (-(-1 / 2 : ℝ) - ((r + 1 : ℕ) : ℝ))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, etaFin_succ_zpow, etaFin_succ_zpow, ih,
      etaFin_succ_zpow j (q ^ 2), Finset.prod_range_succ, sq_zpow,
      sq_rpow_eq_zpow hq0 _ (-((2 * j + 1 : ℕ) : ℤ)) (by push_cast; ring),
      show (2 : ℤ) * -((j + 1 : ℕ) : ℤ) = -((2 * j + 1 + 1 : ℕ) : ℤ) by push_cast; ring]; ring

/-- Pointwise stationary distribution identity `piAltEven q j = piUniform (q ^ 2) (-1 / 2) j`. -/
theorem piAltEven_eq_piUniform_sq_neg_half {q : ℝ} (hq : 1 < q) (j : ℕ) :
    piAltEven q j = piUniform (q ^ 2) (-1 / 2) j := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hj_le : j ≤ 2 * j ^ 2 := by nlinarith
  have hpow : (q ^ 2) ^ ((j : ℝ) * ((j : ℝ) + (-1 / 2 : ℝ))) = q ^ (2 * j ^ 2 - j) := by
    rw [sq_rpow hq0, show (2 : ℝ) * ((j : ℝ) * ((j : ℝ) + (-1 / 2 : ℝ))) =
      ((2 * j ^ 2 - j : ℕ) : ℝ) by rw [Nat.cast_sub hj_le]; push_cast; ring, Real.rpow_natCast]
  rw [piUniform_def, thetaM_sq_neg_half hq, hpow, piAltEven_def, etaFin_even_eq_mul_sq hq0 j,
    mul_assoc]

/-- Markov chain properties of `transAlt q` (`1 < q`). -/
theorem transAlt_isAperiodicDiag {q : ℝ} (hq : 1 < q) : IsAperiodicDiag (transAlt q) :=
  transAlt_self_pos hq
theorem transAlt_isMarkovMatrix {q : ℝ} (hq : 1 < q) : IsMarkovMatrix (transAlt q) :=
  ⟨transAlt_nonneg hq, hasSum_transAlt q⟩
theorem transAlt_isIrreducible {q : ℝ} (hq : 1 < q) : IsIrreducible (transAlt q) := by
  rw [funext fun i ↦ funext fun j ↦ transAlt_eq_transUniform_sq_half hq i j]
  exact transUniform_isIrreducible (one_lt_pow₀ hq two_ne_zero) (by norm_num)
theorem transAlt_isReversible {q : ℝ} (hq : 1 < q) : IsReversible (transAlt q) (piAlt q) :=
  fun i j ↦ by
    rw [piAlt_eq_piUniform_sq_half hq i, piAlt_eq_piUniform_sq_half hq j,
      transAlt_eq_transUniform_sq_half hq i j, transAlt_eq_transUniform_sq_half hq j i]
    exact transUniform_isReversible (one_lt_pow₀ hq two_ne_zero) (by norm_num) i j

/-- The bounded self-adjoint Markov operator `P_alt` acting on `WeightedL2 (piAlt_pos hq)`. -/
def altOp {q : ℝ} (hq : 1 < q) : WeightedL2 (piAlt_pos hq) →L[ℂ] WeightedL2 (piAlt_pos hq) :=
  markovOp (piAlt_pos hq) (transAlt_isMarkovMatrix hq) (transAlt_isReversible hq)
theorem altOp_def {q : ℝ} (hq : 1 < q) : altOp hq =
    markovOp (piAlt_pos hq) (transAlt_isMarkovMatrix hq) (transAlt_isReversible hq) := by rfl
@[simp, grind =]
theorem altOp_apply {q : ℝ} (hq : 1 < q) (μ : WeightedL2 (piAlt_pos hq)) (j : ℕ) :
    altOp hq μ j = ∑' i, μ i * (transAlt q i j : ℂ) := markovOp_apply (piAlt_pos hq) _ _ μ j
theorem altOp_isSymmetric {q : ℝ} (hq : 1 < q) :
    (altOp hq : WeightedL2 (piAlt_pos hq) →ₗ[ℂ] _).IsSymmetric :=
  isSymmetric_markovOp (piAlt_pos hq) _ _
theorem altOp_isSelfAdjoint {q : ℝ} (hq : 1 < q) : IsSelfAdjoint (altOp hq) :=
  isSelfAdjoint_markovOp (piAlt_pos hq) _ _
theorem norm_altOp_le_one {q : ℝ} (hq : 1 < q) : ‖altOp hq‖ ≤ 1 :=
  norm_markovOp_le_one (piAlt_pos hq) _ _

/-- Markov chain properties of `transAltEven q` (`1 < q`). -/
theorem transAltEven_isAperiodicDiag {q : ℝ} (hq : 1 < q) : IsAperiodicDiag (transAltEven q) :=
  transAltEven_self_pos hq
theorem transAltEven_isMarkovMatrix {q : ℝ} (hq : 1 < q) : IsMarkovMatrix (transAltEven q) :=
  ⟨transAltEven_nonneg hq, hasSum_transAltEven q⟩
theorem transAltEven_isIrreducible {q : ℝ} (hq : 1 < q) : IsIrreducible (transAltEven q) := by
  rw [funext fun i ↦ funext fun j ↦ transAltEven_eq_transUniform_sq_neg_half hq i j]
  exact transUniform_isIrreducible (one_lt_pow₀ hq two_ne_zero) (by norm_num)
theorem transAltEven_isReversible {q : ℝ} (hq : 1 < q) :
    IsReversible (transAltEven q) (piAltEven q) := fun i j ↦ by
  rw [piAltEven_eq_piUniform_sq_neg_half hq i, piAltEven_eq_piUniform_sq_neg_half hq j,
    transAltEven_eq_transUniform_sq_neg_half hq i j,
    transAltEven_eq_transUniform_sq_neg_half hq j i]
  exact transUniform_isReversible (one_lt_pow₀ hq two_ne_zero) (by norm_num) i j

/-- The bounded self-adjoint Markov operator `Q_alt` acting on `WeightedL2 (piAltEven_pos hq)`. -/
def altEvenOp {q : ℝ} (hq : 1 < q) :
    WeightedL2 (piAltEven_pos hq) →L[ℂ] WeightedL2 (piAltEven_pos hq) :=
  markovOp (piAltEven_pos hq) (transAltEven_isMarkovMatrix hq) (transAltEven_isReversible hq)
theorem altEvenOp_def {q : ℝ} (hq : 1 < q) : altEvenOp hq = markovOp (piAltEven_pos hq)
    (transAltEven_isMarkovMatrix hq) (transAltEven_isReversible hq) := by rfl
@[simp, grind =]
theorem altEvenOp_apply {q : ℝ} (hq : 1 < q) (μ : WeightedL2 (piAltEven_pos hq)) (j : ℕ) :
    altEvenOp hq μ j = ∑' i, μ i * (transAltEven q i j : ℂ) :=
  markovOp_apply (piAltEven_pos hq) _ _ μ j
theorem altEvenOp_isSymmetric {q : ℝ} (hq : 1 < q) :
    (altEvenOp hq : WeightedL2 (piAltEven_pos hq) →ₗ[ℂ] _).IsSymmetric :=
  isSymmetric_markovOp (piAltEven_pos hq) _ _
theorem altEvenOp_isSelfAdjoint {q : ℝ} (hq : 1 < q) : IsSelfAdjoint (altEvenOp hq) :=
  isSelfAdjoint_markovOp (piAltEven_pos hq) _ _
theorem norm_altEvenOp_le_one {q : ℝ} (hq : 1 < q) : ‖altEvenOp hq‖ ≤ 1 :=
  norm_markovOp_le_one (piAltEven_pos hq) _ _

/-- Unitary equivalence `WeightedL2 (piAlt_pos hq) ≃ₗᵢ[ℂ] WeightedL2 (piUniform_pos ...)` acting as
the identity on underlying sequences `ℕ → ℂ` and intertwining `altOp` with `uniformOp`. -/
def altToUniformEquiv {q : ℝ} (hq : 1 < q) : WeightedL2 (piAlt_pos hq) ≃ₗᵢ[ℂ]
    WeightedL2 (piUniform_pos (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2)) :=
  weightedL2Congr (piAlt_pos hq)
    (piUniform_pos (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2))
@[simp, grind =]
theorem altToUniformEquiv_apply {q : ℝ} (hq : 1 < q) (μ : WeightedL2 (piAlt_pos hq)) (i : ℕ) :
    altToUniformEquiv hq μ i = μ i := weightedL2Congr_apply (piAlt_eq_piUniform_sq_half hq) μ i
@[simp, grind =]
theorem altToUniformEquiv_symm_apply {q : ℝ} (hq : 1 < q)
    (ν : WeightedL2 (piUniform_pos (one_lt_pow₀ hq two_ne_zero)
      (by norm_num : (-1 : ℝ) < 1 / 2))) (i : ℕ) : (altToUniformEquiv hq).symm ν i = ν i :=
  weightedL2Congr_symm_apply (piAlt_eq_piUniform_sq_half hq) ν i
theorem altToUniformEquiv_altOp {q : ℝ} (hq : 1 < q) (μ : WeightedL2 (piAlt_pos hq)) :
    altToUniformEquiv hq (altOp hq μ) = uniformOp (one_lt_pow₀ hq two_ne_zero)
      (by norm_num : (-1 : ℝ) < 1 / 2) (altToUniformEquiv hq μ) :=
  weightedL2Congr_markovOp (piAlt_eq_piUniform_sq_half hq) (transAlt_isMarkovMatrix hq)
    (transAlt_isReversible hq) _ _ (transAlt_eq_transUniform_sq_half hq) μ
theorem altToUniformEquiv_symm_uniformOp {q : ℝ} (hq : 1 < q)
    (ν : WeightedL2 (piUniform_pos (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2))) :
    (altToUniformEquiv hq).symm
        (uniformOp (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2) ν) =
      altOp hq ((altToUniformEquiv hq).symm ν) :=
  (altToUniformEquiv hq).injective <| by
    rw [LinearIsometryEquiv.apply_symm_apply, altToUniformEquiv_altOp,
      LinearIsometryEquiv.apply_symm_apply]

/-- Unitary equivalence `WeightedL2 (piAltEven_pos hq) ≃ₗᵢ[ℂ] WeightedL2 (piUniform_pos ...)`
acting as the identity on underlying sequences `ℕ → ℂ` and intertwining `altEvenOp`. -/
def altEvenToUniformEquiv {q : ℝ} (hq : 1 < q) : WeightedL2 (piAltEven_pos hq) ≃ₗᵢ[ℂ]
    WeightedL2 (piUniform_pos (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < -1 / 2)) :=
  weightedL2Congr (piAltEven_pos hq)
    (piUniform_pos (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < -1 / 2))
@[simp, grind =]
theorem altEvenToUniformEquiv_apply {q : ℝ} (hq : 1 < q) (μ : WeightedL2 (piAltEven_pos hq))
    (i : ℕ) : altEvenToUniformEquiv hq μ i = μ i :=
  weightedL2Congr_apply (piAltEven_eq_piUniform_sq_neg_half hq) μ i
@[simp, grind =]
theorem altEvenToUniformEquiv_symm_apply {q : ℝ} (hq : 1 < q)
    (ν : WeightedL2 (piUniform_pos (one_lt_pow₀ hq two_ne_zero)
      (by norm_num : (-1 : ℝ) < -1 / 2))) (i : ℕ) : (altEvenToUniformEquiv hq).symm ν i = ν i :=
  weightedL2Congr_symm_apply (piAltEven_eq_piUniform_sq_neg_half hq) ν i
theorem altEvenToUniformEquiv_altEvenOp {q : ℝ} (hq : 1 < q) (μ : WeightedL2 (piAltEven_pos hq)) :
    altEvenToUniformEquiv hq (altEvenOp hq μ) = uniformOp (one_lt_pow₀ hq two_ne_zero)
      (by norm_num : (-1 : ℝ) < -1 / 2) (altEvenToUniformEquiv hq μ) :=
  weightedL2Congr_markovOp (piAltEven_eq_piUniform_sq_neg_half hq) (transAltEven_isMarkovMatrix hq)
    (transAltEven_isReversible hq) _ _ (transAltEven_eq_transUniform_sq_neg_half hq) μ
theorem altEvenToUniformEquiv_symm_uniformOp {q : ℝ} (hq : 1 < q)
    (ν : WeightedL2 (piUniform_pos (one_lt_pow₀ hq two_ne_zero)
      (by norm_num : (-1 : ℝ) < -1 / 2))) :
    (altEvenToUniformEquiv hq).symm
        (uniformOp (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < -1 / 2) ν) =
      altEvenOp hq ((altEvenToUniformEquiv hq).symm ν) :=
  (altEvenToUniformEquiv hq).injective <| by
    rw [LinearIsometryEquiv.apply_symm_apply, altEvenToUniformEquiv_altEvenOp,
      LinearIsometryEquiv.apply_symm_apply]
end UniformBridgeAndOperators

/-! ### Section 2: Spectral Theorem for `P_alt` and `Q_alt` (§4.4, lines 1103–1117) -/

section SpectralTheorem
/-- Scaling vector `(π_alt ∘ q^{2k})(i) = π_alt(i) * q^{2ki}` in `WeightedL2 (piAlt_pos hq)`. -/
def altScaleVec {q : ℝ} (hq : 1 < q) (k : ℕ) : WeightedL2 (piAlt_pos hq) :=
  (altToUniformEquiv hq).symm
    (uniformScaleVec (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2) k)
theorem altScaleVec_def {q : ℝ} (hq : 1 < q) (k : ℕ) :
    altScaleVec hq k = (altToUniformEquiv hq).symm
      (uniformScaleVec (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2) k) := by rfl
@[simp, grind =]
theorem altToUniformEquiv_altScaleVec {q : ℝ} (hq : 1 < q) (k : ℕ) :
    altToUniformEquiv hq (altScaleVec hq k) =
      uniformScaleVec (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2) k :=
  LinearIsometryEquiv.apply_symm_apply _ _
@[simp, grind =]
theorem altScaleVec_apply {q : ℝ} (hq : 1 < q) (k i : ℕ) :
    altScaleVec hq k i = (piAlt q i : ℂ) * (q : ℂ) ^ (2 * k * i) := by
  rw [altScaleVec_def, altToUniformEquiv_symm_apply, uniformScaleVec_apply,
    ← piAlt_eq_piUniform_sq_half hq i, Complex.ofReal_pow, ← pow_mul, ← mul_assoc]
private lemma altScaleVec_zero {q : ℝ} (hq : 1 < q) :
    altScaleVec hq 0 = piVec (piAlt_pos hq) (summable_piAlt hq) := by ext i; simp

/-- Polynomial eigenvector of `altOp hq` in `span {π_alt ∘ q^{2i} | 0 ≤ i ≤ k}` for `q^{-2k}`. -/
def altEigenvector {q : ℝ} (hq : 1 < q) (k : ℕ) : WeightedL2 (piAlt_pos hq) :=
  ∑ i ∈ Finset.range (k + 1), (eigenCoeff (q ^ 2) (1 / 2) k i : ℂ) • altScaleVec hq i
theorem altOp_apply_altEigenvector {q : ℝ} (hq : 1 < q) (k : ℕ) :
    altOp hq (altEigenvector hq k) = (q ^ (-2 * (k : ℤ)) : ℂ) • altEigenvector hq k := by
  have heq : altToUniformEquiv hq (altEigenvector hq k) =
      uniformEigenvector (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2) k := by
    rw [altEigenvector, map_sum, uniformEigenvector_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, altToUniformEquiv_altScaleVec]
  apply (altToUniformEquiv hq).injective
  rw [altToUniformEquiv_altOp, map_smul, heq, uniformOp_apply_eigenvector,
    ← Complex.ofReal_zpow, sq_zpow, Complex.ofReal_zpow]; congr 2; ring

/-- Scaling vector `(π'_alt ∘ q^{2k})(i) = π'_alt(i) * q^{2ki}` in `WeightedL2 (piAltEven_pos hq)`.
-/
def altEvenScaleVec {q : ℝ} (hq : 1 < q) (k : ℕ) : WeightedL2 (piAltEven_pos hq) :=
  (altEvenToUniformEquiv hq).symm
    (uniformScaleVec (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < -1 / 2) k)
theorem altEvenScaleVec_def {q : ℝ} (hq : 1 < q) (k : ℕ) :
    altEvenScaleVec hq k = (altEvenToUniformEquiv hq).symm
      (uniformScaleVec (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < -1 / 2) k) := by rfl
@[simp, grind =]
theorem altEvenToUniformEquiv_altEvenScaleVec {q : ℝ} (hq : 1 < q) (k : ℕ) :
    altEvenToUniformEquiv hq (altEvenScaleVec hq k) =
      uniformScaleVec (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < -1 / 2) k :=
  LinearIsometryEquiv.apply_symm_apply _ _
@[simp, grind =]
theorem altEvenScaleVec_apply {q : ℝ} (hq : 1 < q) (k i : ℕ) :
    altEvenScaleVec hq k i = (piAltEven q i : ℂ) * (q : ℂ) ^ (2 * k * i) := by
  rw [altEvenScaleVec_def, altEvenToUniformEquiv_symm_apply, uniformScaleVec_apply,
    ← piAltEven_eq_piUniform_sq_neg_half hq i, Complex.ofReal_pow, ← pow_mul, ← mul_assoc]
private lemma altEvenScaleVec_zero {q : ℝ} (hq : 1 < q) :
    altEvenScaleVec hq 0 = piVec (piAltEven_pos hq) (summable_piAltEven hq) := by ext i; simp

/-- Polynomial eigenvector of `altEvenOp hq` in `span {π'_alt ∘ q^{2i} | 0 ≤ i ≤ k}` for `q^{-2k}`.
-/
def altEvenEigenvector {q : ℝ} (hq : 1 < q) (k : ℕ) : WeightedL2 (piAltEven_pos hq) :=
  ∑ i ∈ Finset.range (k + 1), (eigenCoeff (q ^ 2) (-1 / 2) k i : ℂ) • altEvenScaleVec hq i
theorem altEvenOp_apply_altEvenEigenvector {q : ℝ} (hq : 1 < q) (k : ℕ) :
    altEvenOp hq (altEvenEigenvector hq k) =
      (q ^ (-2 * (k : ℤ)) : ℂ) • altEvenEigenvector hq k := by
  have heq : altEvenToUniformEquiv hq (altEvenEigenvector hq k) =
      uniformEigenvector (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < -1 / 2) k := by
    rw [altEvenEigenvector, map_sum, uniformEigenvector_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, altEvenToUniformEquiv_altEvenScaleVec]
  apply (altEvenToUniformEquiv hq).injective
  rw [altEvenToUniformEquiv_altEvenOp, map_smul, heq, uniformOp_apply_eigenvector,
    ← Complex.ofReal_zpow, sq_zpow, Complex.ofReal_zpow]; congr 2; ring

/-- Uniqueness steps in the Section 4.4 spectral proof for `P_alt` and `Q_alt` (lines 1112–1116). -/
theorem alt_key_lemma_seq {q : ℝ} (hq : 1 < q) {μ : ℕ → ℂ}
    (hμ : Summable fun i : ℕ ↦ ‖μ i‖ ^ 2 * (q ^ 2) ^ ((i : ℝ) ^ 2 + (1 / 2 : ℝ) * (i : ℝ)))
    (hzero : ∀ k : ℕ, ∑' i : ℕ, μ i * ((q ^ 2) ^ k : ℂ) ^ i = 0) : ∀ i : ℕ, μ i = 0 :=
  key_lemma_seq (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2) hμ fun k ↦ by
    simpa only [Complex.ofReal_pow] using hzero k
theorem altEven_key_lemma_seq {q : ℝ} (hq : 1 < q) {μ : ℕ → ℂ}
    (hμ : Summable fun i : ℕ ↦ ‖μ i‖ ^ 2 * (q ^ 2) ^ ((i : ℝ) ^ 2 + (-1 / 2 : ℝ) * (i : ℝ)))
    (hzero : ∀ k : ℕ, ∑' i : ℕ, μ i * ((q ^ 2) ^ k : ℂ) ^ i = 0) : ∀ i : ℕ, μ i = 0 :=
  key_lemma_seq (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < -1 / 2) hμ fun k ↦ by
    simpa only [Complex.ofReal_pow] using hzero k

/-- Orthonormal Hilbert basis of `WeightedL2 (piAlt_pos hq)` of `altOp hq`-eigenvectors. -/
def altEigenbasis {q : ℝ} (hq : 1 < q) : HilbertBasis ℕ ℂ (WeightedL2 (piAlt_pos hq)) :=
  hilbertBasisMapSymm (altToUniformEquiv hq)
    (uniformEigenbasis (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2))
theorem altEigenbasis_apply {q : ℝ} (hq : 1 < q) (k : ℕ) :
    altEigenbasis hq k = (altToUniformEquiv hq).symm
      (uniformEigenbasis (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2) k) :=
  hilbertBasisMapSymm_apply _ _ k
theorem altOp_apply_altEigenbasis {q : ℝ} (hq : 1 < q) (k : ℕ) :
    altOp hq (altEigenbasis hq k) = (q ^ (-2 * (k : ℤ)) : ℂ) • altEigenbasis hq k := by
  rw [altEigenbasis_apply, ← altToUniformEquiv_symm_uniformOp, uniformOp_apply_uniformEigenbasis,
    map_smul, ← Complex.ofReal_zpow, sq_zpow, Complex.ofReal_zpow]; congr 2; ring

/-- Hilbert–Schmidt, compactness, and point-spectrum theorems for `altOp hq`. -/
theorem isHilbertSchmidtOp_altOp {q : ℝ} (hq : 1 < q) : IsHilbertSchmidtOp (altOp hq) :=
  isHilbertSchmidtOp_of_eigenvectors (altEigenbasis hq) (altOp_apply_altEigenbasis hq)
    (hasSum_geom_q_inv_four hq).summable
theorem isHilbertSchmidtMarkov_transAlt {q : ℝ} (hq : 1 < q) :
    IsHilbertSchmidtMarkov (piAlt_pos hq) (transAlt q) (transAlt_isMarkovMatrix hq)
      (transAlt_isReversible hq) :=
  ⟨transAlt_isIrreducible hq, (transAlt_isAperiodicDiag hq).isAperiodic,
    isHilbertSchmidtOp_altOp hq⟩
theorem altOp_hilbertSchmidtNorm_sq_eq {q : ℝ} (hq : 1 < q) :
    (altOp hq).hilbertSchmidtNorm ^ 2 = (1 - q ^ (-4 : ℤ))⁻¹ := by
  rw [sq_hilbertSchmidtNorm_eq_tsum_eigenvectors (altEigenbasis hq) (altOp_apply_altEigenbasis hq)
    (hasSum_geom_q_inv_four hq).summable, (hasSum_geom_q_inv_four hq).tsum_eq]
theorem altOp_isCompactOperator {q : ℝ} (hq : 1 < q) : IsCompactOperator (altOp hq) :=
  isCompactOperator_of_isHilbertSchmidt (isHilbertSchmidtOp_altOp hq)
theorem hasEigenvalue_altOp_iff {q : ℝ} (hq : 1 < q) (μ : ℂ) :
    HasEigenvalue (altOp hq : Module.End ℂ (WeightedL2 (piAlt_pos hq))) μ ↔
      ∃ k : ℕ, μ = (q ^ (-2 * (k : ℤ)) : ℂ) := by
  rw [hasEigenvalue_iff_mem_range_of_hilbertBasis (altOp_isSelfAdjoint hq) (altEigenbasis hq)
    (altOp_apply_altEigenbasis hq), Set.mem_range]; exact exists_congr fun _ ↦ eq_comm
theorem pointSpectrum_altOp_eq {q : ℝ} (hq : 1 < q) :
    pointSpectrum (altOp hq) = {μ : ℂ | ∃ k : ℕ, μ = (q ^ (-2 * (k : ℤ)) : ℂ)} := by
  ext μ; rw [mem_pointSpectrum_iff_hasEigenvalue, hasEigenvalue_altOp_iff, Set.mem_ofPred]

/-- Orthonormal Hilbert basis of `WeightedL2 (piAltEven_pos hq)` of `altEvenOp hq`-eigenvectors. -/
def altEvenEigenbasis {q : ℝ} (hq : 1 < q) : HilbertBasis ℕ ℂ (WeightedL2 (piAltEven_pos hq)) :=
  hilbertBasisMapSymm (altEvenToUniformEquiv hq)
    (uniformEigenbasis (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < -1 / 2))
theorem altEvenEigenbasis_apply {q : ℝ} (hq : 1 < q) (k : ℕ) :
    altEvenEigenbasis hq k = (altEvenToUniformEquiv hq).symm
      (uniformEigenbasis (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < -1 / 2) k) :=
  hilbertBasisMapSymm_apply _ _ k
theorem altEvenOp_apply_altEvenEigenbasis {q : ℝ} (hq : 1 < q) (k : ℕ) :
    altEvenOp hq (altEvenEigenbasis hq k) = (q ^ (-2 * (k : ℤ)) : ℂ) • altEvenEigenbasis hq k := by
  rw [altEvenEigenbasis_apply, ← altEvenToUniformEquiv_symm_uniformOp,
    uniformOp_apply_uniformEigenbasis, map_smul, ← Complex.ofReal_zpow, sq_zpow,
    Complex.ofReal_zpow]; congr 2; ring

/-- Hilbert–Schmidt, compactness, and point-spectrum theorems for `altEvenOp hq`. -/
theorem isHilbertSchmidtOp_altEvenOp {q : ℝ} (hq : 1 < q) : IsHilbertSchmidtOp (altEvenOp hq) :=
  isHilbertSchmidtOp_of_eigenvectors (altEvenEigenbasis hq) (altEvenOp_apply_altEvenEigenbasis hq)
    (hasSum_geom_q_inv_four hq).summable
theorem isHilbertSchmidtMarkov_transAltEven {q : ℝ} (hq : 1 < q) :
    IsHilbertSchmidtMarkov (piAltEven_pos hq) (transAltEven q) (transAltEven_isMarkovMatrix hq)
      (transAltEven_isReversible hq) :=
  ⟨transAltEven_isIrreducible hq, (transAltEven_isAperiodicDiag hq).isAperiodic,
    isHilbertSchmidtOp_altEvenOp hq⟩
theorem altEvenOp_hilbertSchmidtNorm_sq_eq {q : ℝ} (hq : 1 < q) :
    (altEvenOp hq).hilbertSchmidtNorm ^ 2 = (1 - q ^ (-4 : ℤ))⁻¹ := by
  rw [sq_hilbertSchmidtNorm_eq_tsum_eigenvectors (altEvenEigenbasis hq)
    (altEvenOp_apply_altEvenEigenbasis hq) (hasSum_geom_q_inv_four hq).summable,
    (hasSum_geom_q_inv_four hq).tsum_eq]
theorem altEvenOp_isCompactOperator {q : ℝ} (hq : 1 < q) : IsCompactOperator (altEvenOp hq) :=
  isCompactOperator_of_isHilbertSchmidt (isHilbertSchmidtOp_altEvenOp hq)
theorem hasEigenvalue_altEvenOp_iff {q : ℝ} (hq : 1 < q) (μ : ℂ) :
    HasEigenvalue (altEvenOp hq : Module.End ℂ (WeightedL2 (piAltEven_pos hq))) μ ↔
      ∃ k : ℕ, μ = (q ^ (-2 * (k : ℤ)) : ℂ) := by
  rw [hasEigenvalue_iff_mem_range_of_hilbertBasis (altEvenOp_isSelfAdjoint hq)
    (altEvenEigenbasis hq) (altEvenOp_apply_altEvenEigenbasis hq), Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm
theorem pointSpectrum_altEvenOp_eq {q : ℝ} (hq : 1 < q) :
    pointSpectrum (altEvenOp hq) = {μ : ℂ | ∃ k : ℕ, μ = (q ^ (-2 * (k : ℤ)) : ℂ)} := by
  ext μ; rw [mem_pointSpectrum_iff_hasEigenvalue, hasEigenvalue_altEvenOp_iff, Set.mem_ofPred]

/-- **Section 4.4 Spectral Theorem** (lines 1103–1108): for every `1 < q`, `P_alt` (`altOp hq`) on
`ℓ²(π_alt)` and `Q_alt` (`altEvenOp hq`) on `ℓ²(π'_alt)` are Hilbert–Schmidt (hence compact) with
Hilbert–Schmidt norm squared `(1 - q ^ (-4 : ℤ))⁻¹` and common point spectrum `{q^{-2k} : k ≥ 0}`.
-/
theorem thm_alt_spec {q : ℝ} (hq : 1 < q) :
    IsHilbertSchmidtOp (altOp hq) ∧ IsHilbertSchmidtOp (altEvenOp hq) ∧
      IsCompactOperator (altOp hq) ∧ IsCompactOperator (altEvenOp hq) ∧
      (altOp hq).hilbertSchmidtNorm ^ 2 = (1 - q ^ (-4 : ℤ))⁻¹ ∧
      (altEvenOp hq).hilbertSchmidtNorm ^ 2 = (1 - q ^ (-4 : ℤ))⁻¹ ∧
      pointSpectrum (altOp hq) = {μ : ℂ | ∃ k : ℕ, μ = (q ^ (-2 * (k : ℤ)) : ℂ)} ∧
      pointSpectrum (altEvenOp hq) = {μ : ℂ | ∃ k : ℕ, μ = (q ^ (-2 * (k : ℤ)) : ℂ)} :=
  ⟨isHilbertSchmidtOp_altOp hq, isHilbertSchmidtOp_altEvenOp hq, altOp_isCompactOperator hq,
    altEvenOp_isCompactOperator hq, altOp_hilbertSchmidtNorm_sq_eq hq,
    altEvenOp_hilbertSchmidtNorm_sq_eq hq, pointSpectrum_altOp_eq hq,
    pointSpectrum_altEvenOp_eq hq⟩

end SpectralTheorem

/-! ### Section 3: Moments, Explicit Eigenvectors, and Spectral Projections (§4.4) -/

section MomentsAndEigenvectors

private lemma eq_one_of_q_zpow_eq {q : ℝ} (hq : 1 < q) {i : ℕ}
    (hi : (q ^ (-2 * (i : ℤ)) : ℂ) = (q ^ (-2 * ((1 : ℕ) : ℤ)) : ℂ)) : i = 1 := by
  rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow] at hi
  have := StrictMono.injective (fun _ _ (h : _ < _) ↦ zpow_lt_zpow_right₀ hq h)
    (Complex.ofReal_injective hi)
  omega

/-- The `k`-th `q`-power moment `M(π_alt, k) = ∑' i : ℕ, piAlt q i * q ^ (k * i)` and values at
`k = 0, 2, 4` (line 1142). -/
def altMoment (q : ℝ) (k : ℕ) : ℝ := ∑' i : ℕ, piAlt q i * q ^ (k * i)
theorem altMoment_def (q : ℝ) (k : ℕ) : altMoment q k = ∑' i : ℕ, piAlt q i * q ^ (k * i) := by rfl
theorem altMoment_two_mul_eq_uniformMoment {q : ℝ} (hq : 1 < q) (k : ℕ) :
    altMoment q (2 * k) = uniformMoment (q ^ 2) (1 / 2) k := by
  rw [altMoment_def, uniformMoment_def]
  exact tsum_congr fun i ↦ by rw [piAlt_eq_piUniform_sq_half hq i, mul_assoc, pow_mul]
theorem altMoment_zero {q : ℝ} (hq : 1 < q) : altMoment q 0 = 1 := by
  simpa using (altMoment_two_mul_eq_uniformMoment hq 0).trans
    (uniformMoment_zero (one_lt_pow₀ hq two_ne_zero) (by norm_num))
theorem altMoment_two {q : ℝ} (hq : 1 < q) : altMoment q 2 = 1 + q⁻¹ := by
  rw [show (2 : ℕ) = 2 * 1 by rfl, altMoment_two_mul_eq_uniformMoment hq 1,
    uniformMoment_one (one_lt_pow₀ hq two_ne_zero) (by norm_num),
    sq_rpow (zero_lt_one.trans hq).le, show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
theorem altMoment_four {q : ℝ} (hq : 1 < q) :
    altMoment q 4 = (1 + q ^ 2) * (1 + q⁻¹) * q⁻¹ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [show (4 : ℕ) = 2 * 2 by rfl, altMoment_two_mul_eq_uniformMoment hq 2,
    uniformMoment_two (one_lt_pow₀ hq two_ne_zero) (by norm_num), sq_rpow hq0.le, sq_rpow hq0.le,
    show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one,
    show (2 : ℝ) * (-2 * (1 / 2 : ℝ)) = -((2 : ℕ) : ℝ) by ring, Real.rpow_neg hq0.le,
    Real.rpow_natCast]; field_simp [hq0.ne']; ring

/-- Leading `q^{-2}`-eigenvector `ν = π_alt - (q / (q + 1)) • (π_alt ∘ q^2)` of `altOp hq`. -/
def altLeadVec {q : ℝ} (hq : 1 < q) : WeightedL2 (piAlt_pos hq) :=
  piVec (piAlt_pos hq) (summable_piAlt hq) - ((q / (q + 1) : ℝ) : ℂ) • altScaleVec hq 1
theorem altLeadVec_def {q : ℝ} (hq : 1 < q) :
    altLeadVec hq =
      piVec (piAlt_pos hq) (summable_piAlt hq) - ((q / (q + 1) : ℝ) : ℂ) • altScaleVec hq 1 := by
  rfl
@[simp, grind =]
theorem altLeadVec_apply {q : ℝ} (hq : 1 < q) (i : ℕ) :
    altLeadVec hq i = ((piAlt q i * (1 - q / (q + 1) * q ^ (2 * i)) : ℝ) : ℂ) := by
  simp [altLeadVec_def, altScaleVec_apply]; ring
theorem altToUniformEquiv_altLeadVec {q : ℝ} (hq : 1 < q) :
    altToUniformEquiv hq (altLeadVec hq) =
      uniformLeadVec (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [altLeadVec_def, ← altScaleVec_zero hq, map_sub, map_smul, altToUniformEquiv_altScaleVec,
    altToUniformEquiv_altScaleVec, uniformLeadVec_def]; congr 2; congr 1
  rw [sq_rpow hq0.le, show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
  field_simp [hq0.ne', (show q + 1 ≠ 0 by positivity)]
theorem mem_eigenspace_altLeadVec {q : ℝ} (hq : 1 < q) :
    altLeadVec hq ∈
      eigenspace (altOp hq : Module.End ℂ (WeightedL2 (piAlt_pos hq))) (q ^ (-2 : ℤ) : ℂ) := by
  rw [mem_eigenspace_of_intertwine (altToUniformEquiv hq) (altToUniformEquiv_altOp hq),
    altToUniformEquiv_altLeadVec, show (q ^ (-2 : ℤ) : ℂ) = ((q ^ 2 : ℝ) ^ (-1 : ℤ) : ℂ) by
      rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, sq_zpow]; ring_nf]
  exact mem_eigenspace_uniformLeadVec (one_lt_pow₀ hq two_ne_zero) (by norm_num)
theorem altLeadVec_ne_zero {q : ℝ} (hq : 1 < q) : altLeadVec hq ≠ 0 := fun h0 ↦
  uniformLeadVec_ne_zero (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2) <| by
    rw [← altToUniformEquiv_altLeadVec hq, h0, map_zero]
theorem eigenspace_altOp_q_inv_two_eq_span {q : ℝ} (hq : 1 < q) :
    eigenspace (altOp hq : Module.End ℂ (WeightedL2 (piAlt_pos hq))) (q ^ (-2 : ℤ) : ℂ) =
      ℂ ∙ altLeadVec hq :=
  eigenspace_eq_span_of_mem_unique (altOp_isSelfAdjoint hq) (altEigenbasis hq)
    (altOp_apply_altEigenbasis hq) (i₀ := 1)
    (fun _ ↦ ⟨eq_one_of_q_zpow_eq hq, fun hi ↦ by subst hi; simp⟩)
    (mem_eigenspace_altLeadVec hq) (altLeadVec_ne_zero hq)

/-- Explicit `q^{-4}`-eigenvector `(1 + q^2)(1 + q⁻¹)(π_alt - π_alt ∘ q^2) + π_alt ∘ q^4` of
`altOp hq` (line 1137). -/
def altSecondVec {q : ℝ} (hq : 1 < q) : WeightedL2 (piAlt_pos hq) :=
  (((1 + q ^ 2) * (1 + q⁻¹) : ℝ) : ℂ) •
    (piVec (piAlt_pos hq) (summable_piAlt hq) - altScaleVec hq 1) + altScaleVec hq 2
theorem altSecondVec_def {q : ℝ} (hq : 1 < q) :
    altSecondVec hq = (((1 + q ^ 2) * (1 + q⁻¹) : ℝ) : ℂ) •
      (piVec (piAlt_pos hq) (summable_piAlt hq) - altScaleVec hq 1) + altScaleVec hq 2 := by rfl
@[simp, grind =]
theorem altSecondVec_apply {q : ℝ} (hq : 1 < q) (i : ℕ) :
    altSecondVec hq i =
      ((piAlt q i * ((1 + q ^ 2) * (1 + q⁻¹) * (1 - q ^ (2 * i)) + q ^ (4 * i)) : ℝ) : ℂ) := by
  simp [altSecondVec_def, altScaleVec_apply]; ring
theorem altToUniformEquiv_altSecondVec {q : ℝ} (hq : 1 < q) :
    altToUniformEquiv hq (altSecondVec hq) =
      uniformEigenvector (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2) 2 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq2 := one_lt_pow₀ hq two_ne_zero
  rw [altSecondVec_def, ← altScaleVec_zero hq, map_add, map_smul, map_sub,
    altToUniformEquiv_altScaleVec, altToUniformEquiv_altScaleVec, altToUniformEquiv_altScaleVec,
    uniformEigenvector_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    eigenCoeff_two_zero hq2 (1 / 2), eigenCoeff_two_one hq2 (1 / 2), eigenCoeff_self,
    Complex.ofReal_one, one_smul, smul_sub, sub_eq_add_neg, ← neg_smul]
  have hr1 : (q ^ 2) ^ (-(1 / 2 : ℝ)) = q⁻¹ := by
    rw [sq_rpow hq0.le, show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
  have hr2 : (q ^ 2) ^ (-2 * (1 / 2 : ℝ)) = q⁻¹ ^ 2 := by
    rw [sq_rpow hq0.le, show (2 : ℝ) * (-2 * (1 / 2 : ℝ)) = -((2 : ℕ) : ℝ) by ring,
      Real.rpow_neg hq0.le, Real.rpow_natCast, inv_pow]
  rw [hr1, hr2, show -(((1 + q ^ 2) * (1 + q⁻¹) : ℝ) : ℂ) =
      ((-(1 + q⁻¹) * (q ^ 2 + 1) : ℝ) : ℂ) by push_cast; ring,
    show (1 + q ^ 2) * (1 + q⁻¹) = q ^ 2 + (q ^ 2 + 1) * q⁻¹ + q ^ 2 * q⁻¹ ^ 2 by
      field_simp [hq0.ne']; ring]
theorem mem_eigenspace_altSecondVec {q : ℝ} (hq : 1 < q) :
    altSecondVec hq ∈
      eigenspace (altOp hq : Module.End ℂ (WeightedL2 (piAlt_pos hq))) (q ^ (-4 : ℤ) : ℂ) := by
  rw [mem_eigenspace_of_intertwine (altToUniformEquiv hq) (altToUniformEquiv_altOp hq),
    altToUniformEquiv_altSecondVec, show (q ^ (-4 : ℤ) : ℂ) = ((q ^ 2 : ℝ) ^ (-2 : ℤ) : ℂ) by
      rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, sq_zpow]; ring_nf]
  exact (hasEigenvector_uniformEigenvector (one_lt_pow₀ hq two_ne_zero) (by norm_num) 2).1
theorem altSecondVec_ne_zero {q : ℝ} (hq : 1 < q) : altSecondVec hq ≠ 0 := fun h0 ↦
  uniformEigenvector_ne_zero (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2) 2 <| by
    rw [← altToUniformEquiv_altSecondVec hq, h0, map_zero]

/-- Norm, TV norm, and `δ₀`-projection formulas for `altLeadVec hq` (lines 1146–1159). -/
theorem norm_sq_altLeadVec {q : ℝ} (hq : 1 < q) :
    ‖altLeadVec hq‖ ^ 2 = q * (q - 1) / (q + 1) := by
  rw [← (altToUniformEquiv hq).norm_map, altToUniformEquiv_altLeadVec,
    norm_sq_uniformLeadVec (one_lt_pow₀ hq two_ne_zero) (by norm_num),
    sq_rpow (zero_lt_one.trans hq).le, show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one]
  field_simp [(show q + 1 ≠ 0 by linarith)]; ring
theorem tvNorm_altLeadVec {q : ℝ} {hq : 1 < q} (hq2 : 2 ≤ q) :
    tvNorm (altLeadVec hq) = 2 * alphaQ q / ((q + 1) * etaFin 1 q) := by
  have htv : tvNorm (altLeadVec hq) =
      tvNorm (uniformLeadVec (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2)) := by
    rw [← altToUniformEquiv_altLeadVec hq, tvNorm_def, tvNorm_def]
    exact tsum_congr fun i ↦ by rw [altToUniformEquiv_apply]
  rw [htv, tvNorm_uniformLeadVec (by nlinarith : 2 ≤ q ^ 2) (by norm_num),
    ← piAlt_eq_piUniform_sq_half hq 0, piAlt_zero, sq_rpow (zero_lt_one.trans hq).le,
    show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one]
  field_simp [etaFin_ne_zero hq 1, (show q + 1 ≠ 0 by linarith)]
theorem inner_altLeadVec_delta_zero {q : ℝ} (hq : 1 < q) :
    ⟪altLeadVec hq, delta (piAlt_pos hq) 0⟫_ℂ = (((q + 1)⁻¹ : ℝ) : ℂ) := by
  have hdel : altToUniformEquiv hq (delta (piAlt_pos hq) 0) =
      delta (piUniform_pos (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < 1 / 2)) 0 := by
    ext i; rw [altToUniformEquiv_apply, delta_apply, delta_apply]
  rw [← (altToUniformEquiv hq).inner_map_map, altToUniformEquiv_altLeadVec, hdel,
    inner_uniformLeadVec_delta_zero, sq_rpow (zero_lt_one.trans hq).le,
    show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one]
theorem proj_delta_zero_alt {q : ℝ} (hq : 1 < q) :
    (eigenspace (altOp hq : Module.End ℂ (WeightedL2 (piAlt_pos hq)))
        (q ^ (-2 : ℤ) : ℂ)).starProjection (delta (piAlt_pos hq) 0) =
      ((q⁻¹ * (q - 1)⁻¹ : ℝ) : ℂ) • altLeadVec hq := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [starProjection_eigenspace_eq_smul_of_span (eigenspace_altOp_q_inv_two_eq_span hq),
    inner_altLeadVec_delta_zero, norm_sq_altLeadVec, ← Complex.ofReal_div]
  congr 2; field_simp [hq0.ne', (sub_pos.mpr hq).ne', (show q + 1 ≠ 0 by positivity)]
theorem tvNorm_proj_delta_zero_alt {q : ℝ} {hq : 1 < q} (hq2 : 2 ≤ q) :
    tvNorm ((eigenspace (altOp hq : Module.End ℂ (WeightedL2 (piAlt_pos hq)))
        (q ^ (-2 : ℤ) : ℂ)).starProjection (delta (piAlt_pos hq) 0)) =
      2 * alphaQ q / ((q - 1) ^ 2 * (q + 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  rw [proj_delta_zero_alt, tvNorm_smul_weightedL2, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), tvNorm_altLeadVec hq2, etaFin_one]
  have h1q : 1 - q⁻¹ ≠ 0 := by rw [← etaFin_one]; exact etaFin_ne_zero hq 1
  field_simp [hq0.ne', hqm1.ne', (show q + 1 ≠ 0 by positivity), h1q]

/-- The `k`-th `q`-power moment `M(π'_alt, k) = ∑' i : ℕ, piAltEven q i * q ^ (k * i)` and values
at `k = 0, 2, 4` (line 1173). -/
def altEvenMoment (q : ℝ) (k : ℕ) : ℝ := ∑' i : ℕ, piAltEven q i * q ^ (k * i)
theorem altEvenMoment_def (q : ℝ) (k : ℕ) :
    altEvenMoment q k = ∑' i : ℕ, piAltEven q i * q ^ (k * i) := by rfl
theorem altEvenMoment_two_mul_eq_uniformMoment {q : ℝ} (hq : 1 < q) (k : ℕ) :
    altEvenMoment q (2 * k) = uniformMoment (q ^ 2) (-1 / 2) k := by
  rw [altEvenMoment_def, uniformMoment_def]
  exact tsum_congr fun i ↦ by rw [piAltEven_eq_piUniform_sq_neg_half hq i, mul_assoc, pow_mul]
theorem altEvenMoment_zero {q : ℝ} (hq : 1 < q) : altEvenMoment q 0 = 1 := by
  simpa using (altEvenMoment_two_mul_eq_uniformMoment hq 0).trans
    (uniformMoment_zero (one_lt_pow₀ hq two_ne_zero) (by norm_num))
theorem altEvenMoment_two {q : ℝ} (hq : 1 < q) : altEvenMoment q 2 = q + 1 := by
  rw [show (2 : ℕ) = 2 * 1 by rfl, altEvenMoment_two_mul_eq_uniformMoment hq 1,
    uniformMoment_one (one_lt_pow₀ hq two_ne_zero) (by norm_num),
    sq_rpow (zero_lt_one.trans hq).le, show (2 : ℝ) * -(-1 / 2 : ℝ) = 1 by ring, Real.rpow_one,
    add_comm]
theorem altEvenMoment_four {q : ℝ} (hq : 1 < q) :
    altEvenMoment q 4 = (q + 1) * (q ^ 2 + 1) := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  rw [show (4 : ℕ) = 2 * 2 by rfl, altEvenMoment_two_mul_eq_uniformMoment hq 2,
    uniformMoment_two (one_lt_pow₀ hq two_ne_zero) (by norm_num), sq_rpow hq0, sq_rpow hq0,
    show (2 : ℝ) * -(-1 / 2 : ℝ) = 1 by ring, Real.rpow_one,
    show (2 : ℝ) * (-2 * (-1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by ring, Real.rpow_natCast]; ring

/-- Leading `q^{-2}`-eigenvector `ν' = π'_alt - (1 / (q + 1)) • (π'_alt ∘ q^2)` of `altEvenOp hq`
(line 1164). -/
def altEvenLeadVec {q : ℝ} (hq : 1 < q) : WeightedL2 (piAltEven_pos hq) :=
  piVec (piAltEven_pos hq) (summable_piAltEven hq) -
    ((1 / (q + 1) : ℝ) : ℂ) • altEvenScaleVec hq 1
theorem altEvenLeadVec_def {q : ℝ} (hq : 1 < q) :
    altEvenLeadVec hq = piVec (piAltEven_pos hq) (summable_piAltEven hq) -
      ((1 / (q + 1) : ℝ) : ℂ) • altEvenScaleVec hq 1 := by rfl
@[simp, grind =]
theorem altEvenLeadVec_apply {q : ℝ} (hq : 1 < q) (i : ℕ) :
    altEvenLeadVec hq i = ((piAltEven q i * (1 - 1 / (q + 1) * q ^ (2 * i)) : ℝ) : ℂ) := by
  simp [altEvenLeadVec_def, altEvenScaleVec_apply]; ring
private lemma altEvenLeadVec_re {q : ℝ} (hq : 1 < q) (i : ℕ) :
    (altEvenLeadVec hq i).re = piAltEven q i * (1 - 1 / (q + 1) * q ^ (2 * i)) := by
  rw [altEvenLeadVec_apply, Complex.ofReal_re]
theorem altEvenToUniformEquiv_altEvenLeadVec {q : ℝ} (hq : 1 < q) :
    altEvenToUniformEquiv hq (altEvenLeadVec hq) =
      uniformLeadVec (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < -1 / 2) := by
  rw [altEvenLeadVec_def, ← altEvenScaleVec_zero hq, map_sub, map_smul,
    altEvenToUniformEquiv_altEvenScaleVec, altEvenToUniformEquiv_altEvenScaleVec,
    uniformLeadVec_def]; congr 2; congr 1
  rw [sq_rpow (zero_lt_one.trans hq).le, show (2 : ℝ) * -(-1 / 2 : ℝ) = 1 by ring, Real.rpow_one,
    one_div, add_comm]
theorem mem_eigenspace_altEvenLeadVec {q : ℝ} (hq : 1 < q) :
    altEvenLeadVec hq ∈
      eigenspace (altEvenOp hq : Module.End ℂ (WeightedL2 (piAltEven_pos hq)))
        (q ^ (-2 : ℤ) : ℂ) := by
  rw [mem_eigenspace_of_intertwine (altEvenToUniformEquiv hq) (altEvenToUniformEquiv_altEvenOp hq),
    altEvenToUniformEquiv_altEvenLeadVec,
    show (q ^ (-2 : ℤ) : ℂ) = ((q ^ 2 : ℝ) ^ (-1 : ℤ) : ℂ) by
      rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, sq_zpow]; ring_nf]
  exact mem_eigenspace_uniformLeadVec (one_lt_pow₀ hq two_ne_zero) (by norm_num)
theorem altEvenLeadVec_ne_zero {q : ℝ} (hq : 1 < q) : altEvenLeadVec hq ≠ 0 := fun h0 ↦
  uniformLeadVec_ne_zero (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < -1 / 2) <| by
    rw [← altEvenToUniformEquiv_altEvenLeadVec hq, h0, map_zero]
theorem eigenspace_altEvenOp_q_inv_two_eq_span {q : ℝ} (hq : 1 < q) :
    eigenspace (altEvenOp hq : Module.End ℂ (WeightedL2 (piAltEven_pos hq)))
        (q ^ (-2 : ℤ) : ℂ) = ℂ ∙ altEvenLeadVec hq :=
  eigenspace_eq_span_of_mem_unique (altEvenOp_isSelfAdjoint hq) (altEvenEigenbasis hq)
    (altEvenOp_apply_altEvenEigenbasis hq) (i₀ := 1)
    (fun _ ↦ ⟨eq_one_of_q_zpow_eq hq, fun hi ↦ by subst hi; simp⟩)
    (mem_eigenspace_altEvenLeadVec hq) (altEvenLeadVec_ne_zero hq)

/-- Explicit `q^{-4}`-eigenvector
`π'_alt - q⁻¹ • (π'_alt ∘ q^2) + (q * (q + 1) * (q^2 + 1))⁻¹ • (π'_alt ∘ q^4)` of `altEvenOp hq`
(line 1168). -/
def altEvenSecondVec {q : ℝ} (hq : 1 < q) : WeightedL2 (piAltEven_pos hq) :=
  piVec (piAltEven_pos hq) (summable_piAltEven hq) - (q⁻¹ : ℂ) • altEvenScaleVec hq 1 +
    (((q * (q + 1) * (q ^ 2 + 1))⁻¹ : ℝ) : ℂ) • altEvenScaleVec hq 2
theorem altEvenSecondVec_def {q : ℝ} (hq : 1 < q) :
    altEvenSecondVec hq = piVec (piAltEven_pos hq) (summable_piAltEven hq) -
      (q⁻¹ : ℂ) • altEvenScaleVec hq 1 +
      (((q * (q + 1) * (q ^ 2 + 1))⁻¹ : ℝ) : ℂ) • altEvenScaleVec hq 2 := by rfl
@[simp, grind =]
theorem altEvenSecondVec_apply {q : ℝ} (hq : 1 < q) (i : ℕ) :
    altEvenSecondVec hq i = ((piAltEven q i *
      (1 - q⁻¹ * q ^ (2 * i) + (q * (q + 1) * (q ^ 2 + 1))⁻¹ * q ^ (4 * i)) : ℝ) : ℂ) := by
  simp [altEvenSecondVec_def, altEvenScaleVec_apply]; ring
theorem altEvenToUniformEquiv_altEvenSecondVec {q : ℝ} (hq : 1 < q) :
    altEvenToUniformEquiv hq (altEvenSecondVec hq) =
      (((q * (q + 1) * (q ^ 2 + 1))⁻¹ : ℝ) : ℂ) •
        uniformEigenvector (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < -1 / 2) 2 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq2 := one_lt_pow₀ hq two_ne_zero
  have hden : q * (q + 1) * (q ^ 2 + 1) ≠ 0 := by positivity
  rw [altEvenSecondVec_def, ← altEvenScaleVec_zero hq, map_add, map_sub, map_smul, map_smul,
    altEvenToUniformEquiv_altEvenScaleVec, altEvenToUniformEquiv_altEvenScaleVec,
    altEvenToUniformEquiv_altEvenScaleVec, uniformEigenvector_def, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, eigenCoeff_two_zero hq2 (-1 / 2),
    eigenCoeff_two_one hq2 (-1 / 2), eigenCoeff_self, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul]
  have hr1 : (q ^ 2) ^ (-(-1 / 2 : ℝ)) = q := by
    rw [sq_rpow hq0.le, show (2 : ℝ) * -(-1 / 2 : ℝ) = 1 by ring, Real.rpow_one]
  have hr2 : (q ^ 2) ^ (-2 * (-1 / 2 : ℝ)) = q ^ 2 := by
    rw [sq_rpow hq0.le, show (2 : ℝ) * (-2 * (-1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by ring,
      Real.rpow_natCast]
  rw [hr1, hr2]
  have hc0 : (((q * (q + 1) * (q ^ 2 + 1))⁻¹ : ℝ) : ℂ) *
      ((q ^ 2 + (q ^ 2 + 1) * q + q ^ 2 * q ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]; norm_cast
    rw [show q ^ 2 + (q ^ 2 + 1) * q + q ^ 2 * q ^ 2 = q * (q + 1) * (q ^ 2 + 1) by ring,
      inv_mul_cancel₀ hden]
  have hc1 : (((q * (q + 1) * (q ^ 2 + 1))⁻¹ : ℝ) : ℂ) *
      ((-(1 + q) * (q ^ 2 + 1) : ℝ) : ℂ) = -(q⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_mul]; congr 1
    field_simp [hq0.ne', (show q + 1 ≠ 0 by positivity), (show q ^ 2 + 1 ≠ 0 by positivity)]; ring
  rw [hc0, one_smul, hc1, neg_smul, ← sub_eq_add_neg, Complex.ofReal_one, mul_one]
theorem mem_eigenspace_altEvenSecondVec {q : ℝ} (hq : 1 < q) :
    altEvenSecondVec hq ∈
      eigenspace (altEvenOp hq : Module.End ℂ (WeightedL2 (piAltEven_pos hq)))
        (q ^ (-4 : ℤ) : ℂ) := by
  rw [mem_eigenspace_of_intertwine (altEvenToUniformEquiv hq) (altEvenToUniformEquiv_altEvenOp hq),
    altEvenToUniformEquiv_altEvenSecondVec,
    show (q ^ (-4 : ℤ) : ℂ) = ((q ^ 2 : ℝ) ^ (-2 : ℤ) : ℂ) by
      rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, sq_zpow]; ring_nf]
  exact Submodule.smul_mem _ _
    (hasEigenvector_uniformEigenvector (one_lt_pow₀ hq two_ne_zero) (by norm_num) 2).1
theorem altEvenSecondVec_ne_zero {q : ℝ} (hq : 1 < q) : altEvenSecondVec hq ≠ 0 := fun h0 ↦ by
  have hden : (0 : ℝ) < q * (q + 1) * (q ^ 2 + 1) := by
    have : 0 < q := zero_lt_one.trans hq; positivity
  exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hden.ne'))
    (uniformEigenvector_ne_zero (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < -1 / 2) 2)
    (by rw [← altEvenToUniformEquiv_altEvenSecondVec hq, h0, map_zero])

/-- Exact squared norm `‖altEvenLeadVec hq‖ ^ 2 = q * (q - 1) / (q + 1)` (line 1177). -/
theorem norm_sq_altEvenLeadVec {q : ℝ} (hq : 1 < q) :
    ‖altEvenLeadVec hq‖ ^ 2 = q * (q - 1) / (q + 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [← (altEvenToUniformEquiv hq).norm_map, altEvenToUniformEquiv_altEvenLeadVec,
    norm_sq_uniformLeadVec (one_lt_pow₀ hq two_ne_zero) (by norm_num), sq_rpow hq0.le,
    show (2 : ℝ) * (-1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
  field_simp [hq0.ne', (show q + 1 ≠ 0 by positivity), (show q⁻¹ + 1 ≠ 0 by positivity)]; ring

/-- **Repaired** modified total variation norm `tvNorm (altEvenLeadVec hq) = 2 * α(q) * q / (q + 1)`
for `2 ≤ q` (repairing the missing factor `2` in `Error_term.tex` line 1177). -/
theorem tvNorm_altEvenLeadVec {q : ℝ} {hq : 1 < q} (hq2 : 2 ≤ q) :
    tvNorm (altEvenLeadVec hq) = 2 * alphaQ q * q / (q + 1) := by
  have hne : (q ^ (-2 : ℤ) : ℂ) ≠ 1 := fun h ↦ by
    have hre : q ^ (-2 : ℤ) = 1 := by exact_mod_cast h
    rw [zpow_neg, zpow_two, ← sq] at hre
    linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq two_ne_zero)]
  have hdot := dotOne_eq_zero_of_mem_eigenspace_ne_one (piAltEven_pos hq) (hasSum_piAltEven hq)
    (transAltEven_isMarkovMatrix hq) (transAltEven_isReversible hq) hne
    (mem_eigenspace_altEvenLeadVec hq)
  have hwc := summable_of_weightedL2 (summable_piAltEven hq) (altEvenLeadVec hq)
  have hsum_re : Summable fun i : ℕ ↦ (altEvenLeadVec hq i).re := Complex.reCLM.summable hwc
  have h0_re : ∑' i : ℕ, (altEvenLeadVec hq i).re = 0 := by
    have h0 := congrArg Complex.reCLM hdot
    rw [dotOne_def, Complex.reCLM.map_tsum hwc] at h0; simpa [Complex.reCLM_apply] using h0
  have htail_re : ∑' k : ℕ, (altEvenLeadVec hq (k + 1)).re = -(altEvenLeadVec hq 0).re := by
    linarith [hsum_re.tsum_eq_zero_add]
  have hnorm_eq : ∀ i : ℕ, ‖altEvenLeadVec hq i‖ = |(altEvenLeadVec hq i).re| := fun i ↦ by
    rw [altEvenLeadVec_apply, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  have h0_val : (altEvenLeadVec hq 0).re = alphaQ q * q / (q + 1) := by
    rw [altEvenLeadVec_re, mul_zero, pow_zero, mul_one, piAltEven_zero]
    field_simp [(show q + 1 ≠ 0 by linarith)]; ring
  have hsucc_np : ∀ k : ℕ, (altEvenLeadVec hq (k + 1)).re ≤ 0 := fun k ↦ by
    rw [altEvenLeadVec_re]
    have hpow : q + 1 ≤ q ^ (2 * (k + 1)) := (by nlinarith : q + 1 ≤ q ^ 2).trans <| by
      rw [pow_mul]; exact le_self_pow₀ (by nlinarith : 1 ≤ q ^ 2) (Nat.succ_ne_zero k)
    exact mul_nonpos_of_nonneg_of_nonpos (piAltEven_pos hq (k + 1)).le
      (by rw [one_div, inv_mul_eq_div, sub_nonpos, one_le_div (by linarith)]; exact hpow)
  have h0nn : 0 ≤ (altEvenLeadVec hq 0).re := by
    rw [h0_val]; exact div_nonneg (mul_nonneg (alphaQ_pos hq).le (by linarith)) (by linarith)
  rw [tvNorm_def, (summable_norm_of_weightedL2 (summable_piAltEven hq)
      (altEvenLeadVec hq)).tsum_eq_zero_add, hnorm_eq 0, abs_of_nonneg h0nn,
    show ∑' k : ℕ, ‖altEvenLeadVec hq (k + 1)‖ = -∑' k : ℕ, (altEvenLeadVec hq (k + 1)).re from by
      rw [← tsum_neg]
      exact tsum_congr fun k ↦ by rw [hnorm_eq (k + 1), abs_of_nonpos (hsucc_np k)],
    htail_re, neg_neg, h0_val]; ring

/-- Spectral projection of `δ₀` onto `V_{q^{-2}}` for `altEvenOp hq` and its **repaired** TV norm
(`2 ≤ q`, repairing the missing factor `2` in `Error_term.tex` line 1182). -/
theorem inner_altEvenLeadVec_delta_zero {q : ℝ} (hq : 1 < q) :
    ⟪altEvenLeadVec hq, delta (piAltEven_pos hq) 0⟫_ℂ = ((q / (q + 1) : ℝ) : ℂ) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hdel : altEvenToUniformEquiv hq (delta (piAltEven_pos hq) 0) =
      delta (piUniform_pos (one_lt_pow₀ hq two_ne_zero) (by norm_num : (-1 : ℝ) < -1 / 2)) 0 := by
    ext i; rw [altEvenToUniformEquiv_apply, delta_apply, delta_apply]
  rw [← (altEvenToUniformEquiv hq).inner_map_map, altEvenToUniformEquiv_altEvenLeadVec, hdel,
    inner_uniformLeadVec_delta_zero, sq_rpow hq0.le, show (2 : ℝ) * (-1 / 2 : ℝ) = -1 by ring,
    Real.rpow_neg_one]
  congr 1; field_simp [hq0.ne', (show q + 1 ≠ 0 by positivity), (show q⁻¹ + 1 ≠ 0 by positivity)]
  ring
theorem proj_delta_zero_altEven {q : ℝ} (hq : 1 < q) :
    (eigenspace (altEvenOp hq : Module.End ℂ (WeightedL2 (piAltEven_pos hq)))
        (q ^ (-2 : ℤ) : ℂ)).starProjection (delta (piAltEven_pos hq) 0) =
      (((q - 1)⁻¹ : ℝ) : ℂ) • altEvenLeadVec hq := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [starProjection_eigenspace_eq_smul_of_span (eigenspace_altEvenOp_q_inv_two_eq_span hq),
    inner_altEvenLeadVec_delta_zero, norm_sq_altEvenLeadVec, ← Complex.ofReal_div]
  congr 2; field_simp [hq0.ne', (sub_pos.mpr hq).ne', (show q + 1 ≠ 0 by positivity)]
theorem tvNorm_proj_delta_zero_altEven {q : ℝ} {hq : 1 < q} (hq2 : 2 ≤ q) :
    tvNorm ((eigenspace (altEvenOp hq : Module.End ℂ (WeightedL2 (piAltEven_pos hq)))
        (q ^ (-2 : ℤ) : ℂ)).starProjection (delta (piAltEven_pos hq) 0)) =
      2 * alphaQ q * q / ((q - 1) * (q + 1)) := by
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  rw [proj_delta_zero_altEven, tvNorm_smul_weightedL2, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hqm1.le), tvNorm_altEvenLeadVec hq2]
  field_simp [hqm1.ne', (show q + 1 ≠ 0 by positivity)]

end MomentsAndEigenvectors

/-! ### Section 4: Convergence Rates and Finite-Field Corollaries -/

section ConvergenceRates

/-- Sharp and paper-constant total variation asymptotics for `transAlt q` (`2 ≤ q`). -/
theorem alt_odd_tv_convergence_le {q : ℝ} (hq : 2 ≤ q) (n : ℕ) :
    |(∑' j : ℕ, |markovDist (transAlt q) n j - piAlt q j|) -
        (2 * alphaQ q / ((q - 1) ^ 2 * (q + 1))) * q ^ (-2 * (n : ℤ))| ≤
      Real.sqrt (etaFin 1 q * (alphaQ q)⁻¹ - 1) * q ^ (-4 * (n : ℤ)) := by
  have hq1 : 1 < q := by linarith
  have h := alt_chain_tv_le hq1 (piAlt_pos hq1) (hasSum_piAlt hq1) (transAlt_isMarkovMatrix hq1)
    (transAlt_isReversible hq1) (transAlt_isIrreducible hq1)
    (fun i j ↦ transAlt_eq_zero_of_lt_succ q) (altEigenbasis hq1)
    (fun k ↦ by simpa only [altOp_def, Complex.ofReal_zpow] using altOp_apply_altEigenbasis hq1 k) n
  have hproj := tvNorm_proj_delta_zero_alt (hq := hq1) hq
  rw [altOp_def, ← Complex.ofReal_zpow] at hproj
  rwa [hproj, piAlt_zero, inv_div, div_eq_mul_inv] at h

theorem alt_odd_tv_convergence_lt {q : ℝ} (hq : 2 ≤ q) (n : ℕ) :
    |(∑' j : ℕ, |markovDist (transAlt q) n j - piAlt q j|) -
        (2 * alphaQ q / ((q - 1) ^ 2 * (q + 1))) * q ^ (-2 * (n : ℤ))| <
      Real.sqrt (etaFin 1 q ^ 2 * (alphaQ q)⁻¹ ^ 2 - 1) * q ^ (-4 * (n : ℤ)) := by
  have hq1 : 1 < q := by linarith
  have hlt1 : piAlt q 0 < 1 := by
    rw [piAlt_eq_piUniform_sq_half hq1 0, piUniform_zero]
    exact thetaM_lt_one (one_lt_pow₀ hq1 two_ne_zero) (by norm_num)
  have hsqrt := sqrt_inv_sub_one_lt_sq (piAlt_pos hq1 0) hlt1
  rw [piAlt_zero, inv_div, div_eq_mul_inv, mul_pow] at hsqrt
  exact (alt_odd_tv_convergence_le hq n).trans_lt
    (mul_lt_mul_of_pos_right hsqrt (zpow_pos (zero_lt_one.trans hq1) _))

/-- **Repaired** sharp and paper-constant total variation asymptotics for `transAltEven q`
(`2 ≤ q`, with leading factor `2`). -/
theorem alt_even_tv_convergence_le {q : ℝ} (hq : 2 ≤ q) (n : ℕ) :
    |(∑' j : ℕ, |markovDist (transAltEven q) n j - piAltEven q j|) -
        (2 * alphaQ q * q / ((q - 1) * (q + 1))) * q ^ (-2 * (n : ℤ))| ≤
      Real.sqrt ((alphaQ q)⁻¹ - 1) * q ^ (-4 * (n : ℤ)) := by
  have hq1 : 1 < q := by linarith
  have h := alt_chain_tv_le hq1 (piAltEven_pos hq1) (hasSum_piAltEven hq1)
    (transAltEven_isMarkovMatrix hq1) (transAltEven_isReversible hq1)
    (transAltEven_isIrreducible hq1) (fun i j ↦ transAltEven_eq_zero_of_lt_succ q)
    (altEvenEigenbasis hq1)
    (fun k ↦ by simpa only [altEvenOp_def, Complex.ofReal_zpow] using
      altEvenOp_apply_altEvenEigenbasis hq1 k) n
  have hproj := tvNorm_proj_delta_zero_altEven (hq := hq1) hq
  rw [altEvenOp_def, ← Complex.ofReal_zpow] at hproj
  rwa [hproj, piAltEven_zero] at h

theorem alt_even_tv_convergence_lt {q : ℝ} (hq : 2 ≤ q) (n : ℕ) :
    |(∑' j : ℕ, |markovDist (transAltEven q) n j - piAltEven q j|) -
        (2 * alphaQ q * q / ((q - 1) * (q + 1))) * q ^ (-2 * (n : ℤ))| <
      Real.sqrt ((alphaQ q)⁻¹ ^ 2 - 1) * q ^ (-4 * (n : ℤ)) := by
  have hq1 : 1 < q := by linarith
  exact (alt_even_tv_convergence_le hq n).trans_lt
    (mul_lt_mul_of_pos_right (sqrt_inv_sub_one_lt_sq (alphaQ_pos hq1) (alphaQ_lt_one hq1))
      (zpow_pos (zero_lt_one.trans hq1) _))

private lemma summable_altCorankProb_odd_sub_piAlt (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    Summable fun j : ℕ ↦ |altCorankProb (2 * n + 1) (2 * j + 1) F - piAlt (Fintype.card F) j| := by
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  let hπ := piAlt_pos hq1
  refine (summable_norm_of_weightedL2 (summable_piAlt hq1)
    ((altOp hq1 ^ n) (delta hπ 0) - piVec hπ (summable_piAlt hq1))).congr fun j ↦ ?_
  rw [WeightedL2.sub_apply, altOp_def, markovOp_pow_delta_zero_eq_markovDist hπ
      (transAlt_isMarkovMatrix hq1) (transAlt_isReversible hq1)
      (fun i k ↦ transAlt_eq_zero_of_lt_succ _) n j,
    piVec_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← gerth_alt_odd_corank n j F]

private lemma summable_altCorankProb_even_sub_piAltEven (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    Summable fun j : ℕ ↦ |altCorankProb (2 * n) (2 * j) F - piAltEven (Fintype.card F) j| := by
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  let hπ := piAltEven_pos hq1
  refine (summable_norm_of_weightedL2 (summable_piAltEven hq1)
    ((altEvenOp hq1 ^ n) (delta hπ 0) - piVec hπ (summable_piAltEven hq1))).congr fun j ↦ ?_
  rw [WeightedL2.sub_apply, altEvenOp_def, markovOp_pow_delta_zero_eq_markovDist hπ
      (transAltEven_isMarkovMatrix hq1) (transAltEven_isReversible hq1)
      (fun i k ↦ transAltEven_eq_zero_of_lt_succ _) n j,
    piVec_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← gerth_alt_even_corank n j F]

/-- Over any finite field `F` (including characteristic `2`), the full `r`-indexed total variation
distances for alternating matrices equal the parity-supported `j`-indexed sums. -/
theorem tsum_altCorankProb_odd_sub_eq (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    (∑' r : ℕ, |altCorankProb (2 * n + 1) r F -
        (if Odd r then piAlt (Fintype.card F) (r / 2) else 0)|) =
      ∑' j : ℕ, |altCorankProb (2 * n + 1) (2 * j + 1) F - piAlt (Fintype.card F) j| := by
  let f : ℕ → ℝ := fun r ↦
    |altCorankProb (2 * n + 1) r F - (if Odd r then piAlt (Fintype.card F) (r / 2) else 0)|
  have hf_even : ∀ r : ℕ, r ∉ Set.range (fun j : ℕ ↦ 2 * j + 1) → f r = 0 := fun r hr ↦ by
    rcases Nat.even_or_odd' r with ⟨j, rfl | rfl⟩
    · simp [f, Nat.not_odd_iff_even.mpr (even_two_mul j), altCorankProb_odd_even_eq_zero n j F]
    · exact (hr ⟨j, rfl⟩).elim
  have hcomp : f ∘ (fun j : ℕ ↦ 2 * j + 1) =
      fun j ↦ |altCorankProb (2 * n + 1) (2 * j + 1) F - piAlt (Fintype.card F) j| := by
    ext j; simp [f, odd_two_mul_add_one j, show (2 * j + 1) / 2 = j by omega]
  have hs : Summable (f ∘ fun j : ℕ ↦ 2 * j + 1) :=
    hcomp ▸ summable_altCorankProb_odd_sub_piAlt n F
  rw [((Function.Injective.hasSum_iff (g := fun j : ℕ ↦ 2 * j + 1)
    (fun _ _ h ↦ by dsimp at h; omega) hf_even).mp hs.hasSum).tsum_eq, hcomp]

theorem tsum_altCorankProb_even_sub_eq (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    (∑' r : ℕ, |altCorankProb (2 * n) r F -
        (if Even r then piAltEven (Fintype.card F) (r / 2) else 0)|) =
      ∑' j : ℕ, |altCorankProb (2 * n) (2 * j) F - piAltEven (Fintype.card F) j| := by
  let f : ℕ → ℝ := fun r ↦
    |altCorankProb (2 * n) r F - (if Even r then piAltEven (Fintype.card F) (r / 2) else 0)|
  have hf_odd : ∀ r : ℕ, r ∉ Set.range (fun j : ℕ ↦ 2 * j) → f r = 0 := fun r hr ↦ by
    rcases Nat.even_or_odd' r with ⟨j, rfl | rfl⟩
    · exact (hr ⟨j, rfl⟩).elim
    · simp [f, Nat.not_even_iff_odd.mpr (odd_two_mul_add_one j),
        altCorankProb_even_odd_eq_zero n j F]
  have hcomp : f ∘ (fun j : ℕ ↦ 2 * j) =
      fun j ↦ |altCorankProb (2 * n) (2 * j) F - piAltEven (Fintype.card F) j| := by
    ext j; simp [f, Nat.mul_div_right j two_pos]
  have hs : Summable (f ∘ fun j : ℕ ↦ 2 * j) :=
    hcomp ▸ summable_altCorankProb_even_sub_piAltEven n F
  rw [((Function.Injective.hasSum_iff (g := fun j : ℕ ↦ 2 * j)
    (fun _ _ h ↦ by dsimp at h; omega) hf_odd).mp hs.hasSum).tsum_eq, hcomp]

/-- Finite-field odd-order alternating corank asymptotics (`cor:alt_converg`, eq. (1)). -/
theorem cor_alt_odd_converg_le (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    let q : ℝ := (Fintype.card F : ℝ)
    |(∑' j : ℕ, |altCorankProb (2 * n + 1) (2 * j + 1) F - piAlt q j|) -
        (2 * alphaQ q / ((q - 1) ^ 2 * (q + 1))) * q ^ (-2 * (n : ℤ))| ≤
      Real.sqrt (etaFin 1 q * (alphaQ q)⁻¹ - 1) * q ^ (-4 * (n : ℤ)) := by
  intro q; simpa only [q, gerth_alt_odd_corank n _ F] using
    alt_odd_tv_convergence_le (Nat.ofNat_le_cast.mpr Fintype.one_lt_card) n
theorem cor_alt_odd_converg (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    let q : ℝ := (Fintype.card F : ℝ)
    |(∑' j : ℕ, |altCorankProb (2 * n + 1) (2 * j + 1) F - piAlt q j|) -
        (2 * alphaQ q / ((q - 1) ^ 2 * (q + 1))) * q ^ (-2 * (n : ℤ))| <
      Real.sqrt (etaFin 1 q ^ 2 * (alphaQ q)⁻¹ ^ 2 - 1) * q ^ (-4 * (n : ℤ)) := by
  intro q; simpa only [q, gerth_alt_odd_corank n _ F] using
    alt_odd_tv_convergence_lt (Nat.ofNat_le_cast.mpr Fintype.one_lt_card) n
theorem cor_alt_odd_full_converg (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    let q : ℝ := (Fintype.card F : ℝ)
    |(∑' r : ℕ, |altCorankProb (2 * n + 1) r F -
        (if Odd r then piAlt q (r / 2) else 0)|) -
        (2 * alphaQ q / ((q - 1) ^ 2 * (q + 1))) * q ^ (-2 * (n : ℤ))| <
      Real.sqrt (etaFin 1 q ^ 2 * (alphaQ q)⁻¹ ^ 2 - 1) * q ^ (-4 * (n : ℤ)) := by
  intro q; rw [tsum_altCorankProb_odd_sub_eq n F]; exact cor_alt_odd_converg n F

/-- **Repaired** finite-field even-order alternating corank asymptotics (`cor:alt_converg`,
eq. (2), with leading factor `2`). -/
theorem cor_alt_even_converg_le (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    let q : ℝ := (Fintype.card F : ℝ)
    |(∑' j : ℕ, |altCorankProb (2 * n) (2 * j) F - piAltEven q j|) -
        (2 * alphaQ q * q / ((q - 1) * (q + 1))) * q ^ (-2 * (n : ℤ))| ≤
      Real.sqrt ((alphaQ q)⁻¹ - 1) * q ^ (-4 * (n : ℤ)) := by
  intro q; simpa only [q, gerth_alt_even_corank n _ F] using
    alt_even_tv_convergence_le (Nat.ofNat_le_cast.mpr Fintype.one_lt_card) n
theorem cor_alt_even_converg (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    let q : ℝ := (Fintype.card F : ℝ)
    |(∑' j : ℕ, |altCorankProb (2 * n) (2 * j) F - piAltEven q j|) -
        (2 * alphaQ q * q / ((q - 1) * (q + 1))) * q ^ (-2 * (n : ℤ))| <
      Real.sqrt ((alphaQ q)⁻¹ ^ 2 - 1) * q ^ (-4 * (n : ℤ)) := by
  intro q; simpa only [q, gerth_alt_even_corank n _ F] using
    alt_even_tv_convergence_lt (Nat.ofNat_le_cast.mpr Fintype.one_lt_card) n
theorem cor_alt_even_full_converg (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    let q : ℝ := (Fintype.card F : ℝ)
    |(∑' r : ℕ, |altCorankProb (2 * n) r F -
        (if Even r then piAltEven q (r / 2) else 0)|) -
        (2 * alphaQ q * q / ((q - 1) * (q + 1))) * q ^ (-2 * (n : ℤ))| <
      Real.sqrt ((alphaQ q)⁻¹ ^ 2 - 1) * q ^ (-4 * (n : ℤ)) := by
  intro q; rw [tsum_altCorankProb_even_sub_eq n F]; exact cor_alt_even_converg n F
end ConvergenceRates

/-! ### Section 5: Source Erratum Counterexamples for Section 4.4 -/

section ErratumCounterexamples
private lemma etaFin_two_mul_eq_etaFin_sq_mul_qPochhammer {q : ℝ} (n : ℕ) :
    etaFin (2 * n) q = etaFin n (q ^ 2) * TauCeti.qPochhammer q⁻¹ (q⁻¹ ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : q⁻¹ * (q⁻¹ ^ 2) ^ n = q ^ (-((2 * n + 1 : ℕ) : ℤ)) := by
      rw [← pow_mul, ← pow_succ', inv_pow, ← zpow_natCast, ← zpow_neg]
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, etaFin_succ_zpow, etaFin_succ_zpow, ih,
      etaFin_succ_zpow n (q ^ 2), TauCeti.qPochhammer_succ, sq_zpow, h1,
      show (2 : ℤ) * -((n + 1 : ℕ) : ℤ) = -((2 * n + 1 + 1 : ℕ) : ℤ) by push_cast; ring]; ring

/-- Exact factorization `etaInf q = etaInf (q ^ 2) * alphaQ q` and bound `etaInf q < alphaQ q`. -/
theorem etaInf_eq_etaInf_sq_mul_alphaQ {q : ℝ} (hq : 1 < q) :
    etaInf q = etaInf (q ^ 2) * alphaQ q := by
  have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
  have hr : ‖q⁻¹ ^ 2‖ < 1 := by
    rw [norm_pow, Real.norm_of_nonneg (by positivity)]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) two_ne_zero
  have hsub : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ ↦ show id n ≤ 2 * n by dsimp; omega) tendsto_id
  exact tendsto_nhds_unique ((tendsto_etaFin hq).comp hsub)
    (((tendsto_etaFin hq2).mul (TauCeti.tendsto_qPochhammer hr q⁻¹)).congr
      fun n ↦ (etaFin_two_mul_eq_etaFin_sq_mul_qPochhammer n).symm)
theorem etaInf_lt_alphaQ {q : ℝ} (hq : 1 < q) : etaInf q < alphaQ q := by
  rw [etaInf_eq_etaInf_sq_mul_alphaQ hq]
  exact mul_lt_of_lt_one_left (alphaQ_pos hq) (etaInf_lt_one (one_lt_pow₀ hq two_ne_zero))
theorem etaInf_le_alphaQ {q : ℝ} (hq : 1 < q) : etaInf q ≤ alphaQ q := (etaInf_lt_alphaQ hq).le

/-- **Source erratum counterexample for `Q_alt` (`cor:alt_converg`, lines 1125 & 1177)**:
over `F = ZMod 2` (`q = 2`), `tvNorm (altEvenLeadVec one_lt_two)` is unequal to the un-doubled
`alphaQ 2 * 2 / (2 + 1)`, and at `n = 3` (`6 × 6` alternating matrices over `𝔽₂`) the un-doubled
leading term violates the stated remainder bound on lines 1125 & 1127. -/
theorem cor_alt_even_missing_two_counterexample :
    tvNorm (altEvenLeadVec one_lt_two) ≠ alphaQ 2 * 2 / (2 + 1) ∧
      ¬ (|(∑' j : ℕ, |altCorankProb (2 * 3) (2 * j) (ZMod 2) - piAltEven 2 j|) -
            (alphaQ 2 * 2 / ((2 - 1) * (2 + 1))) * (2 : ℝ) ^ (-2 * (3 : ℤ))| <
          Real.sqrt ((alphaQ 2)⁻¹ ^ 2 - 1) * (2 : ℝ) ^ (-4 * (3 : ℤ))) := by
  have ha_pos : 0 < alphaQ 2 := alphaQ_pos one_lt_two
  have ha_qtr : (1 / 4 : ℝ) < alphaQ 2 :=
    etaInf_two_gt_quarter.trans_le (etaInf_le_alphaQ one_lt_two)
  refine ⟨by rw [tvNorm_altEvenLeadVec (le_refl (2 : ℝ))]; linarith, fun hfalse ↦ ?_⟩
  have hcard : ((Fintype.card (ZMod 2) : ℕ) : ℝ) = 2 := by rw [ZMod.card 2]; norm_num
  have htrue := cor_alt_even_converg_le 3 (ZMod 2); dsimp only at htrue; rw [hcard] at htrue
  have hinv_lt : (alphaQ 2)⁻¹ < 4 := by rw [inv_lt_iff_one_lt_mul₀ ha_pos]; linarith
  have hs1 : Real.sqrt ((alphaQ 2)⁻¹ - 1) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hs2 : Real.sqrt ((alphaQ 2)⁻¹ ^ 2 - 1) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [inv_pos.mpr ha_pos]⟩
  rw [show (2 : ℝ) ^ (-2 * (3 : ℤ)) = 1 / 64 by norm_num,
    show (2 : ℝ) ^ (-4 * (3 : ℤ)) = 1 / 4096 by norm_num] at hfalse
  rw [show (2 : ℝ) ^ (-2 * ((3 : ℕ) : ℤ)) = 1 / 64 by norm_num,
    show (2 : ℝ) ^ (-4 * ((3 : ℕ) : ℤ)) = 1 / 4096 by norm_num] at htrue
  have h1 := (abs_le.mp htrue).1; have h2 := (abs_lt.mp hfalse).2; nlinarith

/-- Counterexample showing that `k = 0` cannot be omitted from the uniqueness sub-claim on proof
line 1114: for `1 < q`, `μ i := eulerB (q ^ 2) i` lies in `WeightedL2 (piAlt_pos hq)` and satisfies
`∑' i, μ i * ((q^2)^k)^i = 0` for all `k ≥ 1`, yet `μ 0 = 1 ≠ 0`. -/
theorem alt_spec_proof_k_ge_one_counterexample {q : ℝ} (hq : 1 < q) :
    let μ : ℕ → ℂ := fun i ↦ (eulerB (q ^ 2) i : ℂ)
    (Summable fun i : ℕ ↦ ‖μ i‖ ^ 2 / piAlt q i) ∧
      (Summable fun i : ℕ ↦ ‖μ i‖ ^ 2 * (q ^ 2) ^ ((i : ℝ) ^ 2 + (1 / 2 : ℝ) * (i : ℝ))) ∧
      (∀ k : ℕ, 1 ≤ k → ∑' i : ℕ, μ i * ((q ^ 2) ^ k : ℂ) ^ i = 0) ∧
      μ 0 = 1 ∧ μ 0 ≠ 0 := by
  intro μ
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
  have hsum_wt : Summable fun i : ℕ ↦
      ‖μ i‖ ^ 2 * (q ^ 2) ^ ((i : ℝ) ^ 2 + (1 / 2 : ℝ) * (i : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
      ((summable_geometric_of_lt_one (inv_nonneg.mpr hq0.le)
        (inv_lt_one_of_one_lt₀ hq)).mul_left (etaInf (q ^ 2) ^ 2)⁻¹)
    dsimp [μ]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine (mul_le_mul_of_nonneg_right (eulerB_sq_le hq2 i) (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv, ← Real.rpow_natCast (q ^ 2) (i * (i + 1)),
      ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ q ^ 2), mul_assoc,
      ← Real.rpow_add (by positivity : (0 : ℝ) < q ^ 2), sq_rpow hq0.le,
      show (2 : ℝ) * (-((i * (i + 1) : ℕ) : ℝ) + ((i : ℝ) ^ 2 + (1 / 2 : ℝ) * (i : ℝ))) =
        -(i : ℝ) by push_cast; ring,
      Real.rpow_neg hq0.le, Real.rpow_natCast, inv_pow]
  have hsum_pi : Summable fun i : ℕ ↦ ‖μ i‖ ^ 2 / piAlt q i := by
    refine Summable.of_nonneg_of_le (fun i ↦ div_nonneg (sq_nonneg _) (piAlt_pos hq i).le)
      (fun i ↦ ?_) (hsum_wt.mul_left (alphaQ q)⁻¹)
    have hinv : (piAlt q i)⁻¹ ≤ q ^ (2 * i ^ 2 + i) / alphaQ q := by
      simpa only [inv_div] using inv_anti₀ (div_pos (alphaQ_pos hq) (pow_pos hq0 _)) (le_piAlt hq i)
    have hpow : (q ^ 2) ^ ((i : ℝ) ^ 2 + (1 / 2 : ℝ) * (i : ℝ)) = q ^ (2 * i ^ 2 + i) := by
      rw [sq_rpow hq0.le, show (2 : ℝ) * ((i : ℝ) ^ 2 + (1 / 2 : ℝ) * (i : ℝ)) =
        ((2 * i ^ 2 + i : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [div_eq_mul_inv, hpow]
    exact (mul_le_mul_of_nonneg_left hinv (sq_nonneg _)).trans_eq (by rw [div_eq_mul_inv]; ring)
  refine ⟨hsum_pi, hsum_wt, fun k hk ↦ ?_, by simp [μ], by simp [μ]⟩
  have hs := Complex.hasSum_ofReal.mpr (hasSum_eulerB_mul_pow hq2 hk)
  rw [Complex.ofReal_zero] at hs
  exact (hs.congr_fun fun i ↦ by dsimp [μ]; push_cast; rfl).tsum_eq

end ErratumCounterexamples

end

end Papers.arxiv_2308_02232
