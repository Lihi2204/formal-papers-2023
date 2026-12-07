module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banghua Zhu, Ziao Wang, Nadim Ghaddar,
   Jiantao Jiao, Lele Wang, "Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions",
   arXiv:2309.03986 (v1), https://arxiv.org/abs/2309.03986. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03986.NoisyMaxKnockout
public import Papers.arxiv_2309_03986.NoisyMaxSmallPLower

/-!
# Uniform Theorem 2.4 Corollary and Section 5 Varying-$p$ $\mathsf{MAX}$ Extensions

Formalizes the uniform $(1 + \varepsilon)$ Theorem 2.4 corollary (line 263), Section 5 varying-$p$
achievability and converse bounds (lines 696–718) from Banghua Zhu, Ziao Wang, Nadim Ghaddar,
Jiantao Jiao, and Lele Wang,
*"Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions"* (`arXiv:2309.03986v1`), and
the joint intended-domain witness (`exists_naiveKnockout_and_varyingP_intended_domain_witness`),
under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2309_03986

/-! ### Part C: Uniform Theorem 2.4 Corollary and Section 5 Varying-$p$ Extensions -/

private lemma tendsto_log_one_div_atTop_extMax {u : ℕ → ℝ} (hu0 : ∀ᶠ k in atTop, 0 < u k)
    (hu_lim : Tendsto u atTop (nhds 0)) :
    Tendsto (fun k ↦ Real.log (1 / u k)) atTop atTop := by
  have hpos : Tendsto u atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_lim, hu0⟩
  have hinv : Tendsto (fun k ↦ (u k)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hpos
  exact Real.tendsto_log_atTop.comp (by simpa [Function.comp_def, one_div] using hinv)

private lemma extMax_tendsto_log_four_div {δ : ℕ → ℝ} (hδ0 : ∀ᶠ k in atTop, 0 < δ k)
    (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k ↦ Real.log (1 / (4 * δ k)) / Real.log (1 / δ k)) atTop (nhds 1) := by
  have hlog_top := tendsto_log_one_div_atTop_extMax hδ0 hδ_lim
  have h1 : Tendsto (fun k ↦ 1 - Real.log 4 / Real.log (1 / δ k)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hlog_top)
  refine h1.congr' ?_
  filter_upwards [hδ0, hlog_top.eventually_gt_atTop 0] with k hk0 hlog_pos
  rw [show 1 / (4 * δ k) = (1 / δ k) / 4 by ring,
    Real.log_div (one_div_pos.mpr hk0).ne' (by norm_num), sub_div, div_self hlog_pos.ne']

/-- **Uniform $(1 + \varepsilon)$ Theorem 2.4 Corollary (line 263)**:
for any fixed $p \in (0, 1/2)$, $n_k \to \infty$, $\delta_k \to 0^+$ (eventually positive), and any
$\varepsilon > 0$, eventually `noisyMaxRescaledPolicy` achieves success probability
$\ge 1 - \delta_k$ (error $\le \delta_k$ on injective inputs), finite expected queries, and
expected query complexity at most
$(1 + \varepsilon) \frac{n_k \log(1 / \delta_k)}{D_{\mathsf{KL}}(p \| 1-p)}$ uniformly
over all inputs $x : \mathrm{Fin}\ (n_k) \to \mathbb{R}$. -/
theorem thm_max_upper_policy_uniform {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    {n : ℕ → ℕ} (hn_tendsto : Tendsto n atTop atTop)
    {δ : ℕ → ℝ} (hδ_pos : ∀ᶠ k in atTop, 0 < δ k)
    (hδ_tendsto : Tendsto δ atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      ∃ (pol : RandSeqPolicy (Fin (n k) → Bool) (Fin (n k) × Fin (n k)) (Fin (n k))),
        (∃ hk3 : 3 ≤ n k, pol = noisyMaxRescaledPolicy (n k) hk3 (δ k) p) ∧
        ∀ x : Fin (n k) → ℝ,
          1 - δ k ≤ ∑ a ∈ maxIndices x, pol.outputProb (maxQueryEnv p x) a ∧
          (∀ [NeZero (n k)], Function.Injective x →
            pol.errorProb (maxQueryEnv p x) (maxIndex x) ≤ δ k) ∧
          pol.ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
          pol.expectedTotalQueries (maxQueryEnv p x) ≤
            (1 + ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p) := by
  obtain ⟨hq_ev, hratio⟩ := thm_max_upper_summary hp0 hp12 hn_tendsto hδ_pos hδ_tendsto
  filter_upwards [hn_tendsto.eventually_ge_atTop 1, hδ_pos,
    hδ_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hq_ev,
    hratio.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))] with
    k hnk1 hk0 hk12 hqk hratk
  obtain ⟨pol, hpol_eq, hx⟩ := hqk
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk1
  have hlog_pos : 0 < Real.log (1 / δ k) := Real.log_pos ((one_lt_div hk0).mpr (by linarith))
  have hden_pos : 0 < (n k : ℝ) * Real.log (1 / δ k) / bscKL p :=
    div_pos (mul_pos hn_pos hlog_pos) (bscKL_pos hp0 hp12)
  have hbd : noisyMaxTotalExpectedQueriesBound (n k) (δ k / 3) p ≤
      (1 + ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL p) := ((div_lt_iff₀ hden_pos).mp hratk).le
  exact ⟨pol, hpol_eq, fun x ↦ by
    obtain ⟨hx1, hx2, hx3, _, hx5⟩ := hx x
    exact ⟨hx1, hx2, hx3, hx5.trans hbd⟩⟩

private lemma extMax_bscKL_sandwich_near_half {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    2 * (1 - 2 * p) ^ 2 ≤ bscKL p ∧
    bscKL p ≤ ((1 + 2 * p) / (4 * p)) * (2 * (1 - 2 * p) ^ 2) := by
  have hp1 : p < 1 := by linarith
  have h1p0 : 0 < 1 - p := by linarith
  have h12 : 0 < 1 - 2 * p := by linarith
  refine ⟨?_, ?_⟩
  · let pui : unitInterval := ⟨p, hp0.le, hp1.le⟩
    let qui : unitInterval := ⟨1 - p, h1p0.le, by linarith⟩
    have hkl := InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL pui qui
    rw [InformationTheory.binaryKL_of_pos_of_lt_one pui h1p0 (by dsimp only [qui]; linarith)] at hkl
    have hrhs : (pui : ℝ) * Real.log ((pui : ℝ) / (qui : ℝ)) +
        (1 - (pui : ℝ)) * Real.log ((1 - (pui : ℝ)) / (1 - (qui : ℝ))) = bscKL p := by
      rw [bscKL_eq_binaryKLDiv hp0 hp1, InformationTheory.binaryKLDiv_def]
    rw [hrhs, show 2 * ((pui : ℝ) - (qui : ℝ)) ^ 2 = 2 * (1 - 2 * p) ^ 2 by
      dsimp only [pui, qui]; ring] at hkl
    exact (ENNReal.ofReal_le_ofReal_iff (bscKL_pos hp0 hp12).le).mp hkl
  · set u : ℝ := 1 - 2 * p
    have h1u : 0 < 1 + u := by dsimp only [u]; linarith
    have h1sub : 0 < 1 - u := by dsimp only [u]; linarith
    have hlog_eq : Real.log ((1 - p) / p) = Real.log (1 + u) + Real.log (1 / (1 - u)) := by
      rw [show (1 - p) / p = (1 + u) * (1 / (1 - u)) by dsimp only [u]; field_simp [hp0.ne']; ring,
        Real.log_mul h1u.ne' (one_div_pos.mpr h1sub).ne']
    have hlog1 : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos h1u]
    have hlog2 : Real.log (1 / (1 - u)) ≤ u / (1 - u) := by
      linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr h1sub),
        show 1 / (1 - u) - 1 = u / (1 - u) by field_simp [h1sub.ne']; ring]
    have hlog_le : Real.log ((1 - p) / p) ≤ u * (1 + 2 * p) / (2 * p) := by
      linarith [show u + u / (1 - u) = u * (1 + 2 * p) / (2 * p) by
        dsimp only [u]; field_simp [hp0.ne']; ring]
    calc bscKL p = (1 - 2 * p) * Real.log ((1 - p) / p) := bscKL_def p
      _ ≤ (1 - 2 * p) * (u * (1 + 2 * p) / (2 * p)) := mul_le_mul_of_nonneg_left hlog_le h12.le
      _ = ((1 + 2 * p) / (4 * p)) * (2 * (1 - 2 * p) ^ 2) := by
          dsimp only [u]; field_simp [hp0.ne']; ring

private lemma extMax_bscKL_ratio_near_half_tendsto_one {p : ℕ → ℝ}
    (hp0 : ∀ᶠ k in atTop, 0 < p k) (hp12 : ∀ᶠ k in atTop, p k < 1 / 2)
    (hp_lim : Tendsto p atTop (nhds (1 / 2))) :
    Tendsto (fun k ↦ bscKL (p k) / (2 * (1 - 2 * p k) ^ 2)) atTop (nhds 1) := by
  have hhigh : Tendsto (fun k ↦ (1 + 2 * p k) / (4 * p k)) atTop (nhds 1) := by
    have hq := ((tendsto_const_nhds (x := (1 : ℝ))).add (hp_lim.const_mul 2)).div
      (hp_lim.const_mul 4) (by norm_num)
    rwa [show ((1 : ℝ) + 2 * (1 / 2)) / (4 * (1 / 2)) = 1 by norm_num] at hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhigh ?_ ?_
  · filter_upwards [hp0, hp12] with k hk0 hk12
    have h12 : 0 < 1 - 2 * p k := by linarith
    exact (one_le_div (by positivity)).mpr (extMax_bscKL_sandwich_near_half hk0 hk12).left
  · filter_upwards [hp0, hp12] with k hk0 hk12
    have h12 : 0 < 1 - 2 * p k := by linarith
    exact (div_le_iff₀ (by positivity)).mpr (extMax_bscKL_sandwich_near_half hk0 hk12).right

private lemma extMax_bscKL_ratio_near_zero_tendsto_one {p : ℕ → ℝ}
    (hp0 : ∀ᶠ k in atTop, 0 < p k) (hp12 : ∀ᶠ k in atTop, p k < 1 / 2)
    (hp_lim : Tendsto p atTop (nhds 0)) :
    Tendsto (fun k ↦ bscKL (p k) / Real.log (1 / p k)) atTop (nhds 1) := by
  have hlog_top := tendsto_log_one_div_atTop_extMax hp0 hp_lim
  have h12 : Tendsto (fun k ↦ 1 - 2 * p k) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hp_lim.const_mul 2)
  have h1p : Tendsto (fun k ↦ Real.log (1 - p k)) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim)
  have hprod : Tendsto (fun k ↦ (1 - 2 * p k) * (1 + Real.log (1 - p k) / Real.log (1 / p k)))
      atTop (nhds 1) := by
    simpa using h12.mul ((tendsto_const_nhds (x := (1 : ℝ))).add (h1p.div_atTop hlog_top))
  refine hprod.congr' ?_
  filter_upwards [hp0, hp12] with k hk0 hk12
  have hlog_p : Real.log (1 / p k) ≠ 0 := (Real.log_pos ((one_lt_div hk0).mpr (by linarith))).ne'
  rw [bscKL_def, show (1 - p k) / p k = (1 - p k) * (1 / p k) by ring,
    Real.log_mul (by linarith) (one_div_pos.mpr hk0).ne']
  field_simp [hlog_p]; ring

private lemma extMax_eventually_log_le_rpow_one_fourth :
    ∀ᶠ m : ℕ in atTop, Real.log (m : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
  have hrpow18 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hrpow18.eventually_ge_atTop 8] with m hm1 hm8
  dsimp only [Function.comp_apply] at hm8
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hrpow_pos : 0 < (m : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hlog : Real.log ((m : ℝ) ^ (1 / 8 : ℝ)) ≤ (m : ℝ) ^ (1 / 8 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hrpow_pos]
  rw [Real.log_rpow hm_pos] at hlog
  have hprod : (m : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ) = (m : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hm_pos]; norm_num
  linarith [mul_le_mul_of_nonneg_right hm8 hrpow_pos.le]

private lemma extMax_noisyMaxPolicy_varyingP_error_and_queries {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_tendsto : Tendsto n atTop atTop)
    (hδ0 : ∀ᶠ k in atTop, 0 < δ k) (hδ12 : ∀ᶠ k in atTop, δ k < 1 / 2)
    (hp0 : ∀ᶠ k in atTop, 0 < p k) (hp12 : ∀ᶠ k in atTop, p k < 1 / 2) :
    ∀ᶠ k in atTop,
      ∃ (pol : RandSeqPolicy (Fin (n k) → Bool) (Fin (n k) × Fin (n k)) (Fin (n k))),
        (∃ hk3 : 3 ≤ n k, pol = noisyMaxRescaledPolicy (n k) hk3 (δ k) (p k)) ∧
        ∀ x : Fin (n k) → ℝ,
          1 - δ k ≤ ∑ a ∈ maxIndices x, pol.outputProb (maxQueryEnv (p k) x) a ∧
          (∀ [NeZero (n k)], Function.Injective x →
            pol.errorProb (maxQueryEnv (p k) x) (maxIndex x) ≤ δ k) ∧
          pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ≠ ⊤ ∧
          pol.expectedTotalQueries (maxQueryEnv (p k) x) ≤
            noisyMaxSharpExpectedQueriesBound (n k) (δ k / 3) (p k) ∧
          pol.expectedTotalQueries (maxQueryEnv (p k) x) ≤
            noisyMaxTotalExpectedQueriesBound (n k) (δ k / 3) (p k) := by
  have hrpow : Tendsto (fun k ↦ (n k : ℝ) ^ (-1 / 4 : ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def, show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop.comp hn_tendsto)
  filter_upwards [hn_tendsto.eventually_ge_atTop 3, hδ0, hδ12, hp0, hp12,
    hn_tendsto.eventually extMax_eventually_log_le_rpow_one_fourth,
    (hrpow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ h ↦ h.le] with
    k hk3 hk0 hk12 hpk0 hpk12 hlogk hrpowk
  have hδ3_0 : 0 < δ k / 3 := div_pos hk0 (by norm_num)
  have hδ3_12 : δ k / 3 < 1 / 2 := by linarith
  refine ⟨noisyMaxRescaledPolicy (n k) hk3 (δ k) (p k), ⟨hk3, rfl⟩, fun x ↦ ?_⟩
  obtain ⟨hq1, hq2⟩ := noisyMaxPolicy_expectedTotalQueries_sharp_le hk3 hlogk hδ3_0 hδ3_12
    (by linarith) hpk0 hpk12 x
  have hqt := hq2.trans (noisyMaxSharpExpectedQueriesBound_le (n k) hδ3_0 hδ3_12 hpk0 hpk12)
  rw [noisyMaxRescaledPolicy_def]
  refine ⟨?_, fun [NeZero (n k)] hinj ↦ ?_, hq1, hq2, hqt⟩
  · linarith [noisyMaxPolicy_successProb_isMaxIndex_ge hk3 hδ3_0 hδ3_12 hpk0 hpk12 x]
  · linarith [noisyMaxPolicy_errorProb_le hk3 hδ3_0 hδ3_12 hpk0 hpk12 hinj]

private lemma extMax_one_sub_log_two_pos : 0 < 1 - Real.log 2 := by
  linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]

private lemma extMax_cutoff_and_ent_bounds {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ) (p : ℝ) :
    (1 - Real.binEntropy p)⁻¹ ≤ (1 - Real.log 2)⁻¹ ∧
    0 ≤ noisyMaxEventACutoff n ∧ 0 ≤ noisyMaxEventBCutoff n δ ∧
    0 ≤ noisyMaxBadEventProbBound n δ := by
  have hA : 0 ≤ noisyMaxEventACutoff n := by
    rw [noisyMaxEventACutoff_def]
    exact add_nonneg (div_nonneg (Nat.cast_nonneg _)
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hB : 0 ≤ noisyMaxEventBCutoff n δ := by rw [noisyMaxEventBCutoff_def]; positivity
  have hbp : 0 ≤ noisyMaxBadEventProbBound n δ := by rw [noisyMaxBadEventProbBound_def]; positivity
  exact ⟨inv_anti₀ extMax_one_sub_log_two_pos (sub_le_sub_left Real.binEntropy_le_log_two 1),
    hA, hB, hbp⟩

private lemma extMax_noisyMaxBound_div_n {n : ℕ} {δ p : ℝ} (hn : (n : ℝ) ≠ 0) :
    noisyMaxTotalExpectedQueriesBound n δ p / (n : ℝ) =
      (Real.log (1 / δ) / bscKL p + 1 / (1 - 2 * p) +
        tournamentConst * (noisyMaxEventACutoff n / n + noisyMaxEventBCutoff n δ / n) *
          ((1 - Real.binEntropy p)⁻¹ + Real.log (1 / δ) / bscKL p)) +
      (Real.log (1 / δ) / bscKL p + 1 / (1 - 2 * p) +
        2 * tournamentConst * ((1 - Real.binEntropy p)⁻¹ + Real.log (1 / δ) / bscKL p)) *
        noisyMaxBadEventProbBound n δ := by
  rw [noisyMaxTotalExpectedQueriesBound_def, noisyMaxGoodEventBound_def, noisyMaxBadEventBound_def]
  simp only [div_eq_mul_inv, add_mul, mul_add]
  have hc1 : ∀ a : ℝ, (n : ℝ) * a * (n : ℝ)⁻¹ = a := fun a ↦ by
    rw [mul_right_comm, mul_inv_cancel₀ hn, one_mul]
  simp only [mul_assoc, hc1]; ring

private lemma extMax_noisyMaxSharpBound_div_n {n : ℕ} {δ p : ℝ} (hn : (n : ℝ) ≠ 0)
    (hent : 1 - Real.binEntropy p ≠ 0) (hkl : bscKL p ≠ 0) :
    noisyMaxSharpExpectedQueriesBound n δ p / (n : ℝ) =
      (checkBitExpectedQueries δ p +
        tournamentConst * (noisyMaxEventACutoff n / n + noisyMaxEventBCutoff n δ / n) *
          ((1 - Real.binEntropy p)⁻¹ + Real.log (1 / δ) / bscKL p)) +
      (checkBitExpectedQueries δ p +
        2 * tournamentConst * ((1 - Real.binEntropy p)⁻¹ + Real.log (1 / δ) / bscKL p)) *
        noisyMaxBadEventProbBound n δ := by
  rw [noisyMaxSharpExpectedQueriesBound_def]; field_simp [hn, hent, hkl]

private lemma extMax_tendsto_AB_and_badProb_zero {n : ℕ → ℕ} {δ : ℕ → ℝ}
    (hn_tendsto : Tendsto n atTop atTop) (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k ↦ noisyMaxEventACutoff (n k) / (n k : ℝ) +
        noisyMaxEventBCutoff (n k) (δ k / 3) / (n k : ℝ)) atTop (nhds 0) ∧
    Tendsto (fun k ↦ noisyMaxBadEventProbBound (n k) (δ k / 3)) atTop (nhds 0) := by
  have hn_real : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn_tendsto
  have hδ3 : Tendsto (fun k ↦ δ k / 3) atTop (nhds 0) := by simpa using hδ_lim.div_const (3 : ℝ)
  have hA : Tendsto (fun k ↦ noisyMaxEventACutoff (n k) / (n k : ℝ)) atTop (nhds 0) := by
    have hlim := (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hn_real)).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hn_real)
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 1)] with k hnk
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk
    dsimp only [Pi.add_apply, Function.comp_apply]
    rw [noisyMaxEventACutoff_def, add_div, div_right_comm, div_self hn_pos.ne',
      one_div (Real.log (n k : ℝ)), show (-(1 / 4 : ℝ)) = 3 / 4 - 1 by norm_num,
      Real.rpow_sub hn_pos, Real.rpow_one]
  have hB : Tendsto (fun k ↦ noisyMaxEventBCutoff (n k) (δ k / 3) / (n k : ℝ)) atTop (nhds 0) := by
    have hlim : Tendsto (fun k ↦ (n k : ℝ) ^ (-(1 / 2 : ℝ)) + δ k / 3 + (n k : ℝ) ^ (-(1 / 4 : ℝ)))
        atTop (nhds 0) := by
      simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hn_real).add
        hδ3).add ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hn_real)
    refine hlim.congr' ?_
    filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 1)] with k hnk
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk
    rw [noisyMaxEventBCutoff_def, add_div, add_div, mul_div_cancel_right₀ _ hn_pos.ne',
      Real.sqrt_eq_rpow, show (-(1 / 2 : ℝ)) = 1 / 2 - 1 by norm_num,
      show (-(1 / 4 : ℝ)) = 3 / 4 - 1 by norm_num,
      Real.rpow_sub hn_pos, Real.rpow_sub hn_pos, Real.rpow_one]
  have hbad : Tendsto (fun k ↦ noisyMaxBadEventProbBound (n k) (δ k / 3)) atTop (nhds 0) := by
    have h := ((tendsto_noisyMaxBadEventProbBound_zero (tendsto_const_nhds (x := (0 : ℝ)))).comp
      hn_tendsto).add hδ3
    simpa [noisyMaxBadEventProbBound_def] using h
  exact ⟨by simpa using hA.add hB, hbad⟩

/-- **Unified Section 5 Varying-$p$ Ratio Limit for `noisyMaxTotalExpectedQueriesBound`**
(covering both $p_k \to 1/2^-$ and $p_k \to 0^+$ with
$\frac{\log(1/\delta_k)}{\log(1/p_k)} \to \infty$, Section 5 lines 701–705). -/
theorem tendsto_noisyMax_rescaled_varyingP_ratio_one {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_tendsto : Tendsto n atTop atTop)
    (hδ0 : ∀ᶠ k in atTop, 0 < δ k) (hδ12 : ∀ᶠ k in atTop, δ k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0))
    (hp0 : ∀ᶠ k in atTop, 0 < p k) (hp12 : ∀ᶠ k in atTop, p k < 1 / 2)
    (hratio_zero : Tendsto (fun k ↦ Real.log ((1 - p k) / p k) / Real.log (1 / δ k))
      atTop (nhds 0)) :
    Tendsto
      (fun k ↦ noisyMaxTotalExpectedQueriesBound (n k) (δ k / 3) (p k) /
        ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)))
      atTop (nhds 1) := by
  have hlog3_rat : Tendsto (fun k ↦ Real.log (1 / (δ k / 3)) / Real.log (1 / δ k))
      atTop (nhds 1) := by
    have h1 : Tendsto (fun k ↦ 1 + Real.log 3 * (Real.log (1 / δ k))⁻¹) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_inv_log_one_div_zero hδ0 hδ_lim).const_mul (Real.log 3))
    refine h1.congr' ?_
    filter_upwards [hδ0, hδ12] with k hk0 hk12
    have hlog_ne : Real.log (1 / δ k) ≠ 0 := (Real.log_pos ((one_lt_div hk0).mpr (by linarith))).ne'
    rw [show 1 / (δ k / 3) = (1 / δ k) * 3 by ring,
      Real.log_mul (div_pos one_pos hk0).ne' (by norm_num)]
    field_simp [hlog_ne]
  have h1log2 := extMax_one_sub_log_two_pos
  have hkl_ent_zero : Tendsto
      (fun k ↦ bscKL (p k) / ((1 - Real.binEntropy (p k)) * Real.log (1 / δ k)))
      atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_
      (by simpa only [mul_zero] using hratio_zero.const_mul (1 - Real.log 2)⁻¹)
    · filter_upwards [hδ0, hδ12, hp0, hp12] with k hk0 hk12 hpk0 hpk12
      exact div_nonneg (bscKL_pos hpk0 hpk12).le
        (mul_nonneg (one_sub_binEntropy_pos (p k)).le
          (Real.log_pos ((one_lt_div hk0).mpr (by linarith))).le)
    · filter_upwards [hδ0, hδ12, hp0, hp12] with k hk0 hk12 hpk0 hpk12
      have hlogδ : 0 < Real.log (1 / δ k) := Real.log_pos ((one_lt_div hk0).mpr (by linarith))
      have hlogp : 0 < Real.log ((1 - p k) / p k) :=
        Real.log_pos ((one_lt_div hpk0).mpr (by linarith))
      have hkl_le : bscKL (p k) ≤ Real.log ((1 - p k) / p k) := by
        rw [bscKL_def]; exact mul_le_of_le_one_left hlogp.le (by linarith)
      calc bscKL (p k) / ((1 - Real.binEntropy (p k)) * Real.log (1 / δ k))
        _ ≤ Real.log ((1 - p k) / p k) / ((1 - Real.log 2) * Real.log (1 / δ k)) :=
            div_le_div₀ hlogp.le hkl_le (mul_pos h1log2 hlogδ)
              (mul_le_mul_of_nonneg_right (sub_le_sub_left Real.binEntropy_le_log_two 1) hlogδ.le)
        _ = (1 - Real.log 2)⁻¹ * (Real.log ((1 - p k) / p k) / Real.log (1 / δ k)) := by
            field_simp [h1log2.ne', hlogδ.ne']
  obtain ⟨hAB_zero, hbad_prob⟩ := extMax_tendsto_AB_and_badProb_zero hn_tendsto hδ_lim
  let c : ℕ → ℝ := fun k ↦ bscKL (p k) / ((1 - Real.binEntropy (p k)) * Real.log (1 / δ k)) +
    Real.log (1 / (δ k / 3)) / Real.log (1 / δ k)
  let g : ℕ → ℝ := fun k ↦ Real.log (1 / (δ k / 3)) / Real.log (1 / δ k) +
    Real.log ((1 - p k) / p k) / Real.log (1 / δ k) +
    tournamentConst * (noisyMaxEventACutoff (n k) / (n k : ℝ) +
      noisyMaxEventBCutoff (n k) (δ k / 3) / (n k : ℝ)) * c k
  let b : ℕ → ℝ := fun k ↦ Real.log (1 / (δ k / 3)) / Real.log (1 / δ k) +
    Real.log ((1 - p k) / p k) / Real.log (1 / δ k) + 2 * tournamentConst * c k
  have hc : Tendsto c atTop (nhds 1) := by
    simpa only [zero_add] using hkl_ent_zero.add hlog3_rat
  have hg : Tendsto g atTop (nhds 1) := by
    simpa only [add_zero, mul_zero, zero_mul] using
      (hlog3_rat.add hratio_zero).add ((hAB_zero.const_mul tournamentConst).mul hc)
  have hb : Tendsto b atTop (nhds (1 + 2 * tournamentConst)) := by
    simpa only [add_zero, mul_one] using
      (hlog3_rat.add hratio_zero).add (hc.const_mul (2 * tournamentConst))
  have hcomb : Tendsto (fun k ↦ g k + b k * noisyMaxBadEventProbBound (n k) (δ k / 3))
      atTop (nhds 1) := by
    simpa only [mul_zero, add_zero] using hg.add (hb.mul hbad_prob)
  refine hcomb.congr' ?_
  filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 1), hδ0, hδ12, hp0, hp12] with
    k hnk hk0 hk12 hpk0 hpk12
  have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogδ : Real.log (1 / δ k) ≠ 0 := (Real.log_pos ((one_lt_div hk0).mpr (by linarith))).ne'
  have h12 : 1 - 2 * p k ≠ 0 := by linarith
  have hent : 1 - Real.binEntropy (p k) ≠ 0 := (one_sub_binEntropy_pos (p k)).ne'
  have hkl : bscKL (p k) ≠ 0 := (bscKL_pos hpk0 hpk12).ne'
  have h_kl : (Real.log (1 / (δ k / 3)) / bscKL (p k)) * (bscKL (p k) / Real.log (1 / δ k)) =
      Real.log (1 / (δ k / 3)) / Real.log (1 / δ k) := by
    field_simp [hkl, hlogδ]
  have h_12 : (1 / (1 - 2 * p k)) * (bscKL (p k) / Real.log (1 / δ k)) =
      Real.log ((1 - p k) / p k) / Real.log (1 / δ k) := by
    rw [bscKL_def]; field_simp [h12, hlogδ]
  have h_ent : (1 - Real.binEntropy (p k))⁻¹ * (bscKL (p k) / Real.log (1 / δ k)) =
      bscKL (p k) / ((1 - Real.binEntropy (p k)) * Real.log (1 / δ k)) := by
    field_simp [hent, hlogδ]
  rw [div_div_eq_mul_div, ← div_mul_div_comm, extMax_noisyMaxBound_div_n hn_ne]
  dsimp only [g, b, c]
  calc
    _ = ((Real.log (1 / (δ k / 3)) / bscKL (p k)) * (bscKL (p k) / Real.log (1 / δ k)) +
          (1 / (1 - 2 * p k)) * (bscKL (p k) / Real.log (1 / δ k)) +
          tournamentConst * (noisyMaxEventACutoff (n k) / ↑(n k) +
            noisyMaxEventBCutoff (n k) (δ k / 3) / ↑(n k)) *
            ((1 - Real.binEntropy (p k))⁻¹ * (bscKL (p k) / Real.log (1 / δ k)) +
              (Real.log (1 / (δ k / 3)) / bscKL (p k)) * (bscKL (p k) / Real.log (1 / δ k)))) +
        ((Real.log (1 / (δ k / 3)) / bscKL (p k)) * (bscKL (p k) / Real.log (1 / δ k)) +
          (1 / (1 - 2 * p k)) * (bscKL (p k) / Real.log (1 / δ k)) +
          2 * tournamentConst *
            ((1 - Real.binEntropy (p k))⁻¹ * (bscKL (p k) / Real.log (1 / δ k)) +
              (Real.log (1 / (δ k / 3)) / bscKL (p k)) * (bscKL (p k) / Real.log (1 / δ k)))) *
          noisyMaxBadEventProbBound (n k) (δ k / 3) := by
      rw [h_kl, h_12, h_ent]
    _ = _ := by ring

private lemma noisyMax_varyingP_omega_upper_of_ratio_and_kl {n : ℕ → ℕ} {δ p g : ℕ → ℝ}
    (hn_tendsto : Tendsto n atTop atTop)
    (hδ0 : ∀ᶠ k in atTop, 0 < δ k) (hδ12 : ∀ᶠ k in atTop, δ k < 1 / 2)
    (hp0 : ∀ᶠ k in atTop, 0 < p k) (hp12 : ∀ᶠ k in atTop, p k < 1 / 2)
    (hg_pos : ∀ᶠ k in atTop, 0 < g k)
    (hratio : Tendsto (fun k ↦ noisyMaxTotalExpectedQueriesBound (n k) (δ k / 3) (p k) /
        ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k))) atTop (nhds 1))
    (hkl_g : Tendsto (fun k ↦ bscKL (p k) / g k) atTop (nhds 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      ∃ (pol : RandSeqPolicy (Fin (n k) → Bool) (Fin (n k) × Fin (n k)) (Fin (n k))),
        (∃ hk3 : 3 ≤ n k, pol = noisyMaxRescaledPolicy (n k) hk3 (δ k) (p k)) ∧
        ∀ x : Fin (n k) → ℝ,
          1 - δ k ≤ ∑ a ∈ maxIndices x, pol.outputProb (maxQueryEnv (p k) x) a ∧
          (∀ [NeZero (n k)], Function.Injective x →
            pol.errorProb (maxQueryEnv (p k) x) (maxIndex x) ≤ δ k) ∧
          pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ≠ ⊤ ∧
          pol.expectedTotalQueries (maxQueryEnv (p k) x) ≤
            (1 + ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) ∧
          pol.expectedTotalQueries (maxQueryEnv (p k) x) ≤
            (1 + ε) * ((n k : ℝ) * Real.log (1 / δ k) / g k) := by
  have hrat_g : Tendsto (fun k ↦ noisyMaxTotalExpectedQueriesBound (n k) (δ k / 3) (p k) /
      ((n k : ℝ) * Real.log (1 / δ k) / g k)) atTop (nhds 1) := by
    have hdiv := hratio.div hkl_g one_ne_zero; rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 1), hδ0, hδ12, hp0, hp12, hg_pos]
      with k hnk hk0 hk12 hpk0 hpk12 hgk
    have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog_ne : Real.log (1 / δ k) ≠ 0 := (Real.log_pos ((one_lt_div hk0).mpr (by linarith))).ne'
    have hkl_ne : bscKL (p k) ≠ 0 := (bscKL_pos hpk0 hpk12).ne'
    rw [Pi.div_apply]; field_simp [hn_ne, hlog_ne, hkl_ne, hgk.ne']
  filter_upwards [hn_tendsto.eventually_ge_atTop 1,
    extMax_noisyMaxPolicy_varyingP_error_and_queries hn_tendsto hδ0 hδ12 hp0 hp12,
    hδ0, hδ12, hp0, hp12, hg_pos, hratio.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)),
    hrat_g.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))] with
    k hnk1 hpol_k hk0 hk12 hpk0 hpk12 hgk h1 h2
  obtain ⟨pol, hpol_eq, hpol⟩ := hpol_k
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk1
  have hlog_pos : 0 < Real.log (1 / δ k) := Real.log_pos ((one_lt_div hk0).mpr (by linarith))
  have hkl_pos : 0 < bscKL (p k) := bscKL_pos hpk0 hpk12
  exact ⟨pol, hpol_eq, fun x ↦ by
    obtain ⟨hx1, hx2, hx3, _, hx5⟩ := hpol x
    exact ⟨hx1, hx2, hx3,
      hx5.trans ((div_lt_iff₀ (by positivity)).mp h1).le,
      hx5.trans ((div_lt_iff₀ (by positivity)).mp h2).le⟩⟩

/-- **Section 5, Case 1 ($p \to 1/2^-$) Achievability for `noisyMaxRescaledPolicy`**
(line 701 of `.tex`). -/
theorem noisyMax_varyingP_half_upper {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_tendsto : Tendsto n atTop atTop)
    (hδ0 : ∀ᶠ k in atTop, 0 < δ k) (hδ12 : ∀ᶠ k in atTop, δ k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0))
    (hp0 : ∀ᶠ k in atTop, 0 < p k) (hp12 : ∀ᶠ k in atTop, p k < 1 / 2)
    (hp_lim : Tendsto p atTop (nhds (1 / 2))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      ∃ pol : RandSeqPolicy (Fin (n k) → Bool) (Fin (n k) × Fin (n k)) (Fin (n k)),
        (∃ hk3 : 3 ≤ n k, pol = noisyMaxRescaledPolicy (n k) hk3 (δ k) (p k)) ∧
        ∀ x : Fin (n k) → ℝ,
          1 - δ k ≤ ∑ a ∈ maxIndices x, pol.outputProb (maxQueryEnv (p k) x) a ∧
          (∀ [NeZero (n k)], Function.Injective x →
            pol.errorProb (maxQueryEnv (p k) x) (maxIndex x) ≤ δ k) ∧
          pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ≠ ⊤ ∧
          pol.expectedTotalQueries (maxQueryEnv (p k) x) ≤
            (1 + ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) ∧
          pol.expectedTotalQueries (maxQueryEnv (p k) x) ≤
            (1 + ε) * ((n k : ℝ) * Real.log (1 / δ k) / (2 * (1 - 2 * p k) ^ 2)) := by
  have hlogp_lim : Tendsto (fun k ↦ Real.log ((1 - p k) / p k)) atTop (nhds 0) := by
    have hq := ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim).div hp_lim (by norm_num)
    rw [show (1 - (1 : ℝ) / 2) / (1 / 2) = 1 by norm_num] at hq
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hq
  exact noisyMax_varyingP_omega_upper_of_ratio_and_kl hn_tendsto hδ0 hδ12 hp0 hp12
    (hp12.mono fun _ h ↦ mul_pos two_pos (sq_pos_of_pos (by linarith)))
    (tendsto_noisyMax_rescaled_varyingP_ratio_one hn_tendsto hδ0 hδ12 hδ_lim hp0 hp12
      (hlogp_lim.div_atTop (tendsto_log_one_div_atTop_extMax hδ0 hδ_lim)))
    (extMax_bscKL_ratio_near_half_tendsto_one hp0 hp12 hp_lim) hε

/-- **Section 5, Case 2a ($p \to 0^+$ with $\frac{\log(1/\delta)}{\log(1/p)} = \omega(1)$)
Achievability for `noisyMaxRescaledPolicy`** (line 705 of `.tex`). -/
theorem noisyMax_varyingP_small_p_omega_upper {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_tendsto : Tendsto n atTop atTop)
    (hδ0 : ∀ᶠ k in atTop, 0 < δ k) (hδ12 : ∀ᶠ k in atTop, δ k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0))
    (hp0 : ∀ᶠ k in atTop, 0 < p k) (hp12 : ∀ᶠ k in atTop, p k < 1 / 2)
    (hp_lim : Tendsto p atTop (nhds 0))
    (homega : Tendsto (fun k ↦ Real.log (1 / δ k) / Real.log (1 / p k)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      ∃ pol : RandSeqPolicy (Fin (n k) → Bool) (Fin (n k) × Fin (n k)) (Fin (n k)),
        (∃ hk3 : 3 ≤ n k, pol = noisyMaxRescaledPolicy (n k) hk3 (δ k) (p k)) ∧
        ∀ x : Fin (n k) → ℝ,
          1 - δ k ≤ ∑ a ∈ maxIndices x, pol.outputProb (maxQueryEnv (p k) x) a ∧
          (∀ [NeZero (n k)], Function.Injective x →
            pol.errorProb (maxQueryEnv (p k) x) (maxIndex x) ≤ δ k) ∧
          pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ≠ ⊤ ∧
          pol.expectedTotalQueries (maxQueryEnv (p k) x) ≤
            (1 + ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) ∧
          pol.expectedTotalQueries (maxQueryEnv (p k) x) ≤
            (1 + ε) * ((n k : ℝ) * Real.log (1 / δ k) / Real.log (1 / p k)) := by
  have hinv_omega : Tendsto (fun k ↦ Real.log (1 / p k) / Real.log (1 / δ k)) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp homega).congr fun k ↦ inv_div _ _
  have hratio_zero : Tendsto (fun k ↦ Real.log ((1 - p k) / p k) / Real.log (1 / δ k))
      atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hinv_omega
    · filter_upwards [hδ0, hδ12, hp0, hp12] with k hk0 hk12 hpk0 hpk12
      exact div_nonneg (Real.log_pos ((one_lt_div hpk0).mpr (by linarith))).le
        (Real.log_pos ((one_lt_div hk0).mpr (by linarith))).le
    · filter_upwards [hδ0, hδ12, hp0, hp12] with k hk0 hk12 hpk0 hpk12
      exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos (by linarith) hpk0)
        (div_le_div_of_nonneg_right (by linarith) hpk0.le))
        (Real.log_pos ((one_lt_div hk0).mpr (by linarith))).le
  exact noisyMax_varyingP_omega_upper_of_ratio_and_kl hn_tendsto hδ0 hδ12 hp0 hp12
    (by filter_upwards [hp0, hp12] with k hpk0 hpk12
        exact Real.log_pos ((one_lt_div hpk0).mpr (by linarith)))
    (tendsto_noisyMax_rescaled_varyingP_ratio_one hn_tendsto hδ0 hδ12 hδ_lim hp0 hp12 hratio_zero)
    (extMax_bscKL_ratio_near_zero_tendsto_one hp0 hp12 hp_lim) hε

/-- **Section 5 Varying-$p$ KL Converse Lower Bound for Arbitrary `RandSeqPolicy`**
(covering $p_k \to 1/2^-$ and $p_k \to 0^+$ with
$\frac{\log(1/\delta_k)}{\log(1/p_k)} = \omega(1)$). -/
theorem noisyMax_varyingP_kl_lower {Ω : Type*} {n : ℕ → ℕ} {δ p g : ℕ → ℝ}
    (hn_tendsto : Tendsto n atTop atTop)
    (hδ0 : ∀ᶠ k in atTop, 0 < δ k) (hδ12 : ∀ᶠ k in atTop, δ k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0))
    (hp0 : ∀ᶠ k in atTop, 0 < p k) (hp12 : ∀ᶠ k in atTop, p k < 1 / 2)
    (hg_pos : ∀ᶠ k in atTop, 0 < g k)
    (hkl_g : Tendsto (fun k ↦ bscKL (p k) / g k) atTop (nhds 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ [NeZero (n k)] [MeasurableSpace Ω]
      (pol : RandSeqPolicy Ω (Fin (n k) × Fin (n k)) (Fin (n k))),
      (∀ y : Fin (n k) → ℝ, Function.Injective y →
        pol.errorProb (maxQueryEnv (p k) y) (maxIndex y) ≤ δ k) →
      ∀ x : Fin (n k) → ℝ, Function.Injective x →
        ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k))) ≤
            pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ∧
        ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / g k)) ≤
            pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ∧
        (pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ≠ ⊤ →
          (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) ≤
              pol.expectedTotalQueries (maxQueryEnv (p k) x) ∧
          (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / g k) ≤
              pol.expectedTotalQueries (maxQueryEnv (p k) x)) := by
  have hn_inv : Tendsto (fun k ↦ 1 - ((n k : ℝ))⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn_tendsto))
  have hlog4 := extMax_tendsto_log_four_div hδ0 hδ_lim
  have hrat1 : Tendsto (fun k ↦ (1 - ((n k : ℝ))⁻¹) *
      (Real.log (1 / (4 * δ k)) / Real.log (1 / δ k))) atTop (nhds 1) := by
    simpa using hn_inv.mul hlog4
  have hrat2 := hrat1.div hkl_g one_ne_zero; rw [div_one] at hrat2
  filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 2), hδ0, hδ12, hp0, hp12, hg_pos,
    hrat1.eventually (lt_mem_nhds (by linarith : 1 - ε < (1 : ℝ))),
    hrat2.eventually (lt_mem_nhds (by linarith : 1 - ε < (1 : ℝ)))] with
    k hnk hk0 hk12 hpk0 hpk12 hgk h1 h2 _ _ pol herr x hx
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkl_pos : 0 < bscKL (p k) := bscKL_pos hpk0 hpk12
  have hlog_pos : 0 < Real.log (1 / δ k) := Real.log_pos ((one_lt_div hk0).mpr (by linarith))
  have hlow := pol.thm_max_lower_ennrealQueries_of_injective hnk hpk0 hpk12 hk0 herr hx
  have hmul1 : (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) ≤
      ((n k : ℝ) - 1) * Real.log (1 / (4 * δ k)) / bscKL (p k) := by
    have hm := mul_le_mul_of_nonneg_right h1.le
      (div_nonneg (mul_nonneg hn_pos.le hlog_pos.le) hkl_pos.le)
    refine hm.trans_eq ?_; field_simp [hn_pos.ne', hlog_pos.ne', hkl_pos.ne']
  have hmul2 : (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / g k) ≤
      ((n k : ℝ) - 1) * Real.log (1 / (4 * δ k)) / bscKL (p k) := by
    rw [Pi.div_apply] at h2
    have hle := (lt_div_iff₀ (div_pos hkl_pos hgk)).mp h2
    have hm := mul_le_mul_of_nonneg_right hle.le
      (div_nonneg (mul_nonneg hn_pos.le hlog_pos.le) hkl_pos.le)
    refine (le_trans (le_of_eq ?_) hm).trans_eq ?_ <;>
      field_simp [hn_pos.ne', hlog_pos.ne', hkl_pos.ne', hgk.ne']
  have he1 := (ENNReal.ofReal_le_ofReal hmul1).trans hlow
  have he2 := (ENNReal.ofReal_le_ofReal hmul2).trans hlow
  refine ⟨he1, he2, fun hfin ↦ ⟨?_, ?_⟩⟩
  · rw [RandSeqPolicy.expectedTotalQueries_def]; exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp he1
  · rw [RandSeqPolicy.expectedTotalQueries_def]; exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp he2

/-- **Section 5, Case 1 ($p \to 1/2^-$) Converse Lower Bound for `RandSeqPolicy`**
(line 701 of `.tex`). -/
theorem noisyMax_varyingP_half_lower {Ω : Type*} {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_tendsto : Tendsto n atTop atTop)
    (hδ0 : ∀ᶠ k in atTop, 0 < δ k) (hδ12 : ∀ᶠ k in atTop, δ k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0))
    (hp0 : ∀ᶠ k in atTop, 0 < p k) (hp12 : ∀ᶠ k in atTop, p k < 1 / 2)
    (hp_lim : Tendsto p atTop (nhds (1 / 2))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ [NeZero (n k)] [MeasurableSpace Ω]
      (pol : RandSeqPolicy Ω (Fin (n k) × Fin (n k)) (Fin (n k))),
      (∀ y : Fin (n k) → ℝ, Function.Injective y →
        pol.errorProb (maxQueryEnv (p k) y) (maxIndex y) ≤ δ k) →
      ∀ x : Fin (n k) → ℝ, Function.Injective x →
        ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k))) ≤
            pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ∧
        ENNReal.ofReal
            ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / (2 * (1 - 2 * p k) ^ 2))) ≤
            pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ∧
        (pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ≠ ⊤ →
          (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) ≤
              pol.expectedTotalQueries (maxQueryEnv (p k) x) ∧
          (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / (2 * (1 - 2 * p k) ^ 2)) ≤
              pol.expectedTotalQueries (maxQueryEnv (p k) x)) := by
  filter_upwards [noisyMax_varyingP_kl_lower hn_tendsto hδ0 hδ12 hδ_lim hp0 hp12
    (hp12.mono fun _ h ↦ mul_pos two_pos (sq_pos_of_pos (by linarith)))
    (extMax_bscKL_ratio_near_half_tendsto_one hp0 hp12 hp_lim) hε] with k hk
  intro _ _ pol hpol x hx
  exact hk pol hpol x hx

/-- **Section 5, Case 2a ($p \to 0^+$ with $\frac{\log(1/\delta)}{\log(1/p)} = \omega(1)$)
Converse Lower Bound for `RandSeqPolicy`** (line 705 of `.tex`). -/
theorem noisyMax_varyingP_small_p_omega_lower {Ω : Type*} {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_tendsto : Tendsto n atTop atTop)
    (hδ0 : ∀ᶠ k in atTop, 0 < δ k) (hδ12 : ∀ᶠ k in atTop, δ k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0))
    (hp0 : ∀ᶠ k in atTop, 0 < p k) (hp12 : ∀ᶠ k in atTop, p k < 1 / 2)
    (hp_lim : Tendsto p atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ [NeZero (n k)] [MeasurableSpace Ω]
      (pol : RandSeqPolicy Ω (Fin (n k) × Fin (n k)) (Fin (n k))),
      (∀ y : Fin (n k) → ℝ, Function.Injective y →
        pol.errorProb (maxQueryEnv (p k) y) (maxIndex y) ≤ δ k) →
      ∀ x : Fin (n k) → ℝ, Function.Injective x →
        ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k))) ≤
            pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ∧
        ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / Real.log (1 / p k))) ≤
            pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ∧
        (pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ≠ ⊤ →
          (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) ≤
              pol.expectedTotalQueries (maxQueryEnv (p k) x) ∧
          (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / Real.log (1 / p k)) ≤
              pol.expectedTotalQueries (maxQueryEnv (p k) x)) := by
  filter_upwards [noisyMax_varyingP_kl_lower hn_tendsto hδ0 hδ12 hδ_lim hp0 hp12
    (by filter_upwards [hp0, hp12] with k hpk0 hpk12
        exact Real.log_pos ((one_lt_div hpk0).mpr (by linarith)))
    (extMax_bscKL_ratio_near_zero_tendsto_one hp0 hp12 hp_lim) hε] with k hk
  intro _ _ pol hpol x hx
  exact hk pol hpol x hx

/-- **Section 5, Case 2b ($p \to 0^+$ with $\frac{\log(1/\delta)}{\log(1/p)} = o(1)$)
Query-Bound Ratio Limit** (lines 707–715 of `.tex`):
$\mathrm{noisyMaxTotalExpectedQueriesBound}(n_k, \delta_k / 3, p_k) / n_k \to 1$. -/
theorem tendsto_noisyMax_rescaled_small_p_ratio_one {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_tendsto : Tendsto n atTop atTop)
    (hδ0 : ∀ᶠ k in atTop, 0 < δ k) (_ : ∀ᶠ k in atTop, δ k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0))
    (hp0 : ∀ᶠ k in atTop, 0 < p k) (hp12 : ∀ᶠ k in atTop, p k < 1 / 2)
    (hp_lim : Tendsto p atTop (nhds 0))
    (ho_one : Tendsto (fun k ↦ Real.log (1 / δ k) / Real.log (1 / p k)) atTop (nhds 0)) :
    Tendsto (fun k ↦ noisyMaxTotalExpectedQueriesBound (n k) (δ k / 3) (p k) / (n k : ℝ))
      atTop (nhds 1) := by
  have hlogp_top := tendsto_log_one_div_atTop_extMax hp0 hp_lim
  have hkl_rat := extMax_bscKL_ratio_near_zero_tendsto_one hp0 hp12 hp_lim
  have hlog3_kl : Tendsto (fun k ↦ Real.log (1 / (δ k / 3)) / bscKL (p k)) atTop (nhds 0) := by
    have h3p : Tendsto (fun k ↦ Real.log (1 / (δ k / 3)) / Real.log (1 / p k)) atTop (nhds 0) := by
      have hadd := ho_one.add ((tendsto_const_nhds (x := Real.log 3)).div_atTop hlogp_top)
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [hδ0, hlogp_top.eventually_gt_atTop 0] with k hk0 _
      rw [show 1 / (δ k / 3) = (1 / δ k) * 3 by ring,
        Real.log_mul (one_div_pos.mpr hk0).ne' (by norm_num), add_div]
    have hdiv := h3p.div hkl_rat one_ne_zero; rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hp0, hp12, hlogp_top.eventually_gt_atTop 0] with k hpk0 hpk12 hlogp
    rw [Pi.div_apply]; field_simp [hlogp.ne', (bscKL_pos hpk0 hpk12).ne']
  have h12 : Tendsto (fun k ↦ 1 / (1 - 2 * p k)) atTop (nhds 1) := by
    have hd := (tendsto_const_nhds (x := (1 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hp_lim.const_mul 2)) (by norm_num)
    rw [mul_zero, sub_zero, div_one] at hd
    exact hd
  obtain ⟨hAB_zero, hbad_prob⟩ := extMax_tendsto_AB_and_badProb_zero hn_tendsto hδ_lim
  have hAB_ent : Tendsto (fun k ↦ (noisyMaxEventACutoff (n k) / (n k : ℝ) +
      noisyMaxEventBCutoff (n k) (δ k / 3) / (n k : ℝ)) * (1 - Real.binEntropy (p k))⁻¹)
      atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hAB_zero.mul_const (1 - Real.log 2)⁻¹)
    · filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 2), hδ0] with k hnk hk0
      obtain ⟨_, hA, hB, _⟩ := extMax_cutoff_and_ent_bounds (δ := δ k / 3) hnk
        (div_nonneg hk0.le (by norm_num)) (p k)
      exact mul_nonneg (add_nonneg (div_nonneg hA (Nat.cast_nonneg _))
        (div_nonneg hB (Nat.cast_nonneg _))) (inv_pos.mpr (one_sub_binEntropy_pos _)).le
    · filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 2), hδ0] with k hnk hk0
      obtain ⟨hinv, hA, hB, _⟩ := extMax_cutoff_and_ent_bounds (δ := δ k / 3) hnk
        (div_nonneg hk0.le (by norm_num)) (p k)
      exact mul_le_mul_of_nonneg_left hinv (add_nonneg (div_nonneg hA (Nat.cast_nonneg _))
        (div_nonneg hB (Nat.cast_nonneg _)))
  have hbad_ent : Tendsto (fun k ↦ (1 - Real.binEntropy (p k))⁻¹ *
      noisyMaxBadEventProbBound (n k) (δ k / 3)) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hbad_prob.const_mul (1 - Real.log 2)⁻¹)
    · filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 2), hδ0] with k hnk hk0
      obtain ⟨_, _, _, hbp⟩ := extMax_cutoff_and_ent_bounds (δ := δ k / 3) hnk
        (div_nonneg hk0.le (by norm_num)) (p k)
      exact mul_nonneg (inv_pos.mpr (one_sub_binEntropy_pos _)).le hbp
    · filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 2), hδ0] with k hnk hk0
      obtain ⟨hinv, _, _, hbp⟩ := extMax_cutoff_and_ent_bounds (δ := δ k / 3) hnk
        (div_nonneg hk0.le (by norm_num)) (p k)
      exact mul_le_mul_of_nonneg_right hinv hbp
  have hg := (hlog3_kl.add h12).add
    ((hAB_ent.add (hAB_zero.mul hlog3_kl)).const_mul tournamentConst)
  have hb := ((hlog3_kl.add h12).mul hbad_prob).add
    ((hbad_ent.add (hlog3_kl.mul hbad_prob)).const_mul (2 * tournamentConst))
  have hlim := hg.add hb
  simp only [zero_add, add_zero, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 1)] with k hnk
  rw [extMax_noisyMaxBound_div_n (Nat.cast_ne_zero.mpr (by omega))]; ring

/-- **Section 5, Case 2b ($p \to 0^+$ with $\frac{\log(1/\delta)}{\log(1/p)} = o(1)$)
Achievability for `noisyMaxRescaledPolicy`** (lines 707–715 of `.tex`):
expected queries are at most $(1 + \varepsilon) n_k$ uniformly across all inputs. -/
theorem noisyMax_varyingP_small_p_o_one_upper {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_tendsto : Tendsto n atTop atTop)
    (hδ0 : ∀ᶠ k in atTop, 0 < δ k) (hδ12 : ∀ᶠ k in atTop, δ k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0))
    (hp0 : ∀ᶠ k in atTop, 0 < p k) (hp12 : ∀ᶠ k in atTop, p k < 1 / 2)
    (hp_lim : Tendsto p atTop (nhds 0))
    (ho_one : Tendsto (fun k ↦ Real.log (1 / δ k) / Real.log (1 / p k)) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      ∃ (pol : RandSeqPolicy (Fin (n k) → Bool) (Fin (n k) × Fin (n k)) (Fin (n k))),
        (∃ hk3 : 3 ≤ n k, pol = noisyMaxRescaledPolicy (n k) hk3 (δ k) (p k)) ∧
        ∀ x : Fin (n k) → ℝ,
          1 - δ k ≤ ∑ a ∈ maxIndices x, pol.outputProb (maxQueryEnv (p k) x) a ∧
          (∀ [NeZero (n k)], Function.Injective x →
            pol.errorProb (maxQueryEnv (p k) x) (maxIndex x) ≤ δ k) ∧
          pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ≠ ⊤ ∧
          pol.expectedTotalQueries (maxQueryEnv (p k) x) ≤ (1 + ε) * (n k : ℝ) := by
  have hrat := tendsto_noisyMax_rescaled_small_p_ratio_one hn_tendsto hδ0 hδ12 hδ_lim
    hp0 hp12 hp_lim ho_one
  filter_upwards [hn_tendsto.eventually_ge_atTop 1,
    extMax_noisyMaxPolicy_varyingP_error_and_queries hn_tendsto hδ0 hδ12 hp0 hp12,
    hrat.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))] with k hnk1 hpol_k hrat_k
  obtain ⟨pol, hpol_eq, hpol⟩ := hpol_k
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk1
  refine ⟨pol, hpol_eq, fun x ↦ ?_⟩
  obtain ⟨h1, h2, h3, _, h5⟩ := hpol x
  exact ⟨h1, h2, h3, h5.trans ((div_lt_iff₀ hn_pos).mp hrat_k).le⟩

/-- **Section 5, Case 2b ($p \to 0^+$ with $\frac{\log(1/\delta)}{\log(1/p)} = o(1)$)
Tight Converse $(1 - o(1)) n_k$ Lower Bound for Arbitrary `RandSeqPolicy`**
(lines 699 & 707 of `.tex`): eventually every `pol` with error $\le \delta_k$ on injective inputs
requires at least $(1 - \varepsilon) n_k$ expected queries on every injective input $x$. -/
theorem noisyMax_varyingP_small_p_o_one_lower {Ω : Type*} {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_tendsto : Tendsto n atTop atTop)
    (hp0 : ∀ᶠ k in atTop, 0 ≤ p k) (hp1 : ∀ᶠ k in atTop, p k ≤ 1)
    (hδ_lim : Tendsto δ atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ [NeZero (n k)] [MeasurableSpace Ω]
      (pol : RandSeqPolicy Ω (Fin (n k) × Fin (n k)) (Fin (n k))),
      (∀ y : Fin (n k) → ℝ, Function.Injective y →
        pol.errorProb (maxQueryEnv (p k) y) (maxIndex y) ≤ δ k) →
      ∀ x : Fin (n k) → ℝ, Function.Injective x →
        ENNReal.ofReal ((1 - ε) * (n k : ℝ)) ≤
            pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ∧
        (pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ≠ ⊤ →
          (1 - ε) * (n k : ℝ) ≤ pol.expectedTotalQueries (maxQueryEnv (p k) x)) := by
  have hn_inv : Tendsto (fun k ↦ 1 - ((n k : ℝ))⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn_tendsto))
  have hlim : Tendsto (fun k ↦ (1 - ((n k : ℝ))⁻¹) * (1 - 2 * δ k)) atTop (nhds 1) := by
    simpa using hn_inv.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hδ_lim.const_mul 2))
  filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 2), hp0, hp1,
    hlim.eventually (lt_mem_nhds (by linarith : 1 - ε < (1 : ℝ)))] with
    k hnk hpk0 hpk1 hk_lt _ _ pol herr x hx
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlow := pol.noisyMax_small_p_ennrealExpectedTotalQueries_lower_bound hnk hpk0 hpk1 herr hx
  have hmul : (1 - ε) * (n k : ℝ) ≤ ((n k : ℝ) - 1) * (1 - 2 * δ k) := by
    have hm := mul_le_mul_of_nonneg_right hk_lt.le hn_pos.le
    refine hm.trans_eq ?_; field_simp [hn_pos.ne']
  have he := (ENNReal.ofReal_le_ofReal hmul).trans hlow
  refine ⟨he, fun hfin ↦ ?_⟩
  rw [RandSeqPolicy.expectedTotalQueries_def]; exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp he

/-- **Section 5, Case 2c ($p \to 0^+$ with $\frac{\log(1/\delta)}{\log(1/p)} = \Theta(1)$)
Non-Asymptotic Two-Sided Sandwich Bound for Arbitrary `RandSeqPolicy` and
`noisyMaxRescaledPolicy`** (line 717 of `.tex`). -/
theorem noisyMax_varyingP_theta_one_sandwich {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (hlog_le : Real.log n ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n)) {p δ : ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (hδ_add : δ / 3 + (n : ℝ) ^ (-1 / 4 : ℝ) ≤ 1)
    (herr : ∀ y : Fin n → ℝ, Function.Injective y →
      pol.errorProb (maxQueryEnv p y) (maxIndex y) ≤ δ) :
    (∀ x : Fin n → ℝ, Function.Injective x →
      ENNReal.ofReal (max (((n : ℝ) - 1) * (1 - 2 * δ))
          (((n : ℝ) - 1) * Real.log (1 / (4 * δ)) / bscKL p)) ≤
        pol.ennrealExpectedTotalQueries (maxQueryEnv p x)) ∧
    (∀ x : Fin n → ℝ,
      1 - δ ≤ ∑ a ∈ maxIndices x,
        (noisyMaxRescaledPolicy n hn δ p).outputProb (maxQueryEnv p x) a ∧
      (Function.Injective x →
        (noisyMaxRescaledPolicy n hn δ p).errorProb (maxQueryEnv p x) (maxIndex x) ≤ δ) ∧
      (noisyMaxRescaledPolicy n hn δ p).ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤ ∧
      (noisyMaxRescaledPolicy n hn δ p).expectedTotalQueries (maxQueryEnv p x) ≤
        noisyMaxSharpExpectedQueriesBound n (δ / 3) p ∧
      (noisyMaxRescaledPolicy n hn δ p).expectedTotalQueries (maxQueryEnv p x) ≤
        noisyMaxTotalExpectedQueriesBound n (δ / 3) p) := by
  have hn2 : 2 ≤ n := by omega
  have hδ3_0 : 0 < δ / 3 := div_pos hδ0 (by norm_num)
  have hδ3_12 : δ / 3 < 1 / 2 := by linarith
  refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have h1 := pol.noisyMax_small_p_ennrealExpectedTotalQueries_lower_bound hn2 hp0.le (by linarith)
      herr hx
    have h2 := pol.thm_max_lower_ennrealQueries_of_injective hn2 hp0 hp12 hδ0 herr hx
    by_cases hle : ((n : ℝ) - 1) * (1 - 2 * δ) ≤
        ((n : ℝ) - 1) * Real.log (1 / (4 * δ)) / bscKL p
    · rwa [max_eq_right hle]
    · push Not at hle; rwa [max_eq_left hle.le]
  · obtain ⟨hq_fin, hq_sharp⟩ := noisyMaxPolicy_expectedTotalQueries_sharp_le hn hlog_le hδ3_0
      hδ3_12 hδ_add hp0 hp12 x
    have hqt := hq_sharp.trans (noisyMaxSharpExpectedQueriesBound_le n hδ3_0 hδ3_12 hp0 hp12)
    rw [noisyMaxRescaledPolicy_def]
    refine ⟨?_, fun hinj ↦ ?_, hq_fin, hq_sharp, hqt⟩
    · linarith [noisyMaxPolicy_successProb_isMaxIndex_ge hn hδ3_0 hδ3_12 hp0 hp12 x]
    · linarith [noisyMaxPolicy_errorProb_le hn hδ3_0 hδ3_12 hp0 hp12 hinj]

/-- **Section 5, Case 2c ($p \to 0^+$ with $\frac{\log(1/\delta)}{\log(1/p)} = \Theta(1)$)
Asymptotic $\Theta(n)$ Two-Sided Bounds for Arbitrary `RandSeqPolicy` and
`noisyMaxRescaledPolicy`** (line 717 of `.tex`): includes the sharp Stage-1 ceiling bound
$(1 + \varepsilon)\frac{n_k \lceil \log((1-\delta_k/3)/(\delta_k/3)) /
\log((1-p_k)/p_k) \rceil_+}{1 - 2 p_k}$ alongside the KL + $1/(1-2p_k)$ and $c_{\mathrm{high}} n_k$
upper bounds. -/
theorem noisyMax_varyingP_theta_one_asymptotic {Ω : Type*} {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_tendsto : Tendsto n atTop atTop)
    (hδ0 : ∀ᶠ k in atTop, 0 < δ k) (hδ12 : ∀ᶠ k in atTop, δ k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0))
    (hp0 : ∀ᶠ k in atTop, 0 < p k) (hp12 : ∀ᶠ k in atTop, p k < 1 / 2)
    (hp_lim : Tendsto p atTop (nhds 0))
    {c₁ c₂ : ℝ} (hc₁_pos : 0 < c₁)
    (hc₁ : ∀ᶠ k in atTop, c₁ ≤ Real.log (1 / δ k) / Real.log (1 / p k))
    (hc₂ : ∀ᶠ k in atTop, Real.log (1 / δ k) / Real.log (1 / p k) ≤ c₂)
    {ε : ℝ} (hε : 0 < ε) :
    let c_low : ℝ := max (1 / 2) (c₁ / 2)
    let c_high : ℝ := 2 * c₂ + 3
    0 < c_low ∧ 0 < c_high ∧
    ∀ᶠ k in atTop,
      (∀ [NeZero (n k)] [MeasurableSpace Ω]
        (pol : RandSeqPolicy Ω (Fin (n k) × Fin (n k)) (Fin (n k))),
        (∀ y : Fin (n k) → ℝ, Function.Injective y →
          pol.errorProb (maxQueryEnv (p k) y) (maxIndex y) ≤ δ k) →
        ∀ x : Fin (n k) → ℝ, Function.Injective x →
          ENNReal.ofReal (c_low * (n k : ℝ)) ≤
              pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ∧
          (pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ≠ ⊤ →
            c_low * (n k : ℝ) ≤ pol.expectedTotalQueries (maxQueryEnv (p k) x))) ∧
      ∃ (pol : RandSeqPolicy (Fin (n k) → Bool) (Fin (n k) × Fin (n k)) (Fin (n k))),
        (∃ hk3 : 3 ≤ n k, pol = noisyMaxRescaledPolicy (n k) hk3 (δ k) (p k)) ∧
        ∀ x : Fin (n k) → ℝ,
          1 - δ k ≤ ∑ a ∈ maxIndices x, pol.outputProb (maxQueryEnv (p k) x) a ∧
          (∀ [NeZero (n k)], Function.Injective x →
            pol.errorProb (maxQueryEnv (p k) x) (maxIndex x) ≤ δ k) ∧
          pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ≠ ⊤ ∧
          pol.expectedTotalQueries (maxQueryEnv (p k) x) ≤
            (1 + ε) * ((n k : ℝ) * (checkBitThreshold (δ k / 3) (p k) : ℝ) / (1 - 2 * p k)) ∧
          pol.expectedTotalQueries (maxQueryEnv (p k) x) ≤
            (1 + ε) * ((n k : ℝ) * (Real.log (1 / δ k) / bscKL (p k) + 1 / (1 - 2 * p k))) ∧
          pol.expectedTotalQueries (maxQueryEnv (p k) x) ≤ c_high * (n k : ℝ) := by
  dsimp only
  have hc₂_nn : 0 ≤ c₂ := by
    obtain ⟨k, hk₁, hk₂⟩ := (hc₁.and hc₂).exists; exact hc₁_pos.le.trans (hk₁.trans hk₂)
  refine ⟨by positivity, by linarith, ?_⟩
  have hkl_rat := extMax_bscKL_ratio_near_zero_tendsto_one hp0 hp12 hp_lim
  have hlogp_top := tendsto_log_one_div_atTop_extMax hp0 hp_lim
  have hlog4 := extMax_tendsto_log_four_div hδ0 hδ_lim
  obtain ⟨hAB_zero, hbad_prob⟩ := extMax_tendsto_AB_and_badProb_zero hn_tendsto hδ_lim
  let rem : ℕ → ℝ := fun k ↦ Real.log 3 / bscKL (p k) +
    tournamentConst * (noisyMaxEventACutoff (n k) / (n k : ℝ) +
      noisyMaxEventBCutoff (n k) (δ k / 3) / (n k : ℝ)) *
      ((1 - Real.log 2)⁻¹ + (2 * c₂ + 1)) +
    (2 * c₂ + 3 + 2 * tournamentConst * ((1 - Real.log 2)⁻¹ + (2 * c₂ + 1))) *
      noisyMaxBadEventProbBound (n k) (δ k / 3)
  have hrem_lim : Tendsto rem atTop (nhds 0) := by
    have hlog3_kl : Tendsto (fun k ↦ Real.log 3 / bscKL (p k)) atTop (nhds 0) := by
      have hdiv := ((tendsto_const_nhds (x := Real.log 3)).div_atTop hlogp_top).div
        hkl_rat one_ne_zero
      rw [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hp0, hp12, hlogp_top.eventually_gt_atTop 0] with k hpk0 hpk12 hlogp
      rw [Pi.div_apply]; field_simp [hlogp.ne', (bscKL_pos hpk0 hpk12).ne']
    simpa [rem] using (hlog3_kl.add ((hAB_zero.const_mul tournamentConst).mul_const
      ((1 - Real.log 2)⁻¹ + (2 * c₂ + 1)))).add (hbad_prob.const_mul
        (2 * c₂ + 3 + 2 * tournamentConst * ((1 - Real.log 2)⁻¹ + (2 * c₂ + 1))))
  filter_upwards [hn_tendsto.eventually (eventually_ge_atTop 4),
    extMax_noisyMaxPolicy_varyingP_error_and_queries hn_tendsto hδ0 hδ12 hp0 hp12,
    hδ0, hδ12, hp0, hp12, hc₁, hc₂,
    (hδ_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))).mono fun _ h ↦ h.le,
    hp_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    hlogp_top.eventually_gt_atTop (4 * Real.log 3),
    hlog4.eventually (lt_mem_nhds (by norm_num : (4 / 5 : ℝ) < 1)),
    hkl_rat.eventually (lt_mem_nhds (by norm_num : (2 / 3 : ℝ) < 1)),
    hkl_rat.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 6 / 5)),
    hrem_lim.eventually (gt_mem_nhds (lt_min hε (by norm_num : (0 : ℝ) < 1 / 6)))] with
    k hnk4 hpol hk0 hk12 hpk0 hpk12 hc₁k hc₂k hδ16 hp18 hlogp4 h4k hkl_low hkl_hi hremk
  obtain ⟨pol₀, hpol_eq, hpol_x⟩ := hpol
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkl_pos : 0 < bscKL (p k) := bscKL_pos hpk0 hpk12
  have hlogp_pos : 0 < Real.log (1 / p k) := Real.log_pos ((one_lt_div hpk0).mpr (by linarith))
  have hlogδ_pos : 0 < Real.log (1 / δ k) := Real.log_pos ((one_lt_div hk0).mpr (by linarith))
  have h12 : 0 < 1 - 2 * p k := by linarith
  have hkl_ge : (2 / 3 : ℝ) * Real.log (1 / p k) ≤ bscKL (p k) :=
    (lt_div_iff₀ hlogp_pos).mp hkl_low |>.le
  have hkl_le : bscKL (p k) ≤ (6 / 5 : ℝ) * Real.log (1 / p k) :=
    (div_lt_iff₀ hlogp_pos).mp hkl_hi |>.le
  refine ⟨fun pol herr x hx ↦ ?_, pol₀, hpol_eq, fun x ↦ ?_⟩
  · have hn34 : (3 / 4 : ℝ) * (n k : ℝ) ≤ (n k : ℝ) - 1 := by
      linarith [show (4 : ℝ) ≤ (n k : ℝ) from by exact_mod_cast hnk4]
    have hlow1 : (1 / 2 : ℝ) * (n k : ℝ) ≤ ((n k : ℝ) - 1) * (1 - 2 * δ k) := by nlinarith
    have hlow2 : (c₁ / 2) * (n k : ℝ) ≤
        ((n k : ℝ) - 1) * Real.log (1 / (4 * δ k)) / bscKL (p k) := by
      have hlog4_ge : (4 / 5 : ℝ) * Real.log (1 / δ k) ≤ Real.log (1 / (4 * δ k)) :=
        (lt_div_iff₀ hlogδ_pos).mp h4k |>.le
      have hc1_log : c₁ * Real.log (1 / p k) ≤ Real.log (1 / δ k) := (le_div_iff₀ hlogp_pos).mp hc₁k
      have hnum_ge : (3 / 5 : ℝ) * (n k : ℝ) * (c₁ * Real.log (1 / p k)) ≤
          ((n k : ℝ) - 1) * Real.log (1 / (4 * δ k)) :=
        (by nlinarith [mul_le_mul_of_nonneg_left hc1_log hn_pos.le] :
          (3 / 5 : ℝ) * (n k : ℝ) * (c₁ * Real.log (1 / p k)) ≤
            ((3 / 4 : ℝ) * (n k : ℝ)) * ((4 / 5 : ℝ) * Real.log (1 / δ k))).trans
          (mul_le_mul hn34 hlog4_ge (by positivity) (by linarith))
      rw [le_div_iff₀ hkl_pos]
      calc (c₁ / 2) * (n k : ℝ) * bscKL (p k)
        _ ≤ (c₁ / 2) * (n k : ℝ) * ((6 / 5 : ℝ) * Real.log (1 / p k)) :=
            mul_le_mul_of_nonneg_left hkl_le (by positivity)
        _ = (3 / 5 : ℝ) * (n k : ℝ) * (c₁ * Real.log (1 / p k)) := by ring
        _ ≤ ((n k : ℝ) - 1) * Real.log (1 / (4 * δ k)) := hnum_ge
    have hpol1 := pol.noisyMax_small_p_ennrealExpectedTotalQueries_lower_bound (by omega)
      hpk0.le (by linarith) herr hx
    have hpol2 := pol.thm_max_lower_ennrealQueries_of_injective (by omega) hpk0 hpk12 hk0 herr hx
    have hmax : max (1 / 2 : ℝ) (c₁ / 2) * (n k : ℝ) ≤
        max (((n k : ℝ) - 1) * (1 - 2 * δ k))
          (((n k : ℝ) - 1) * Real.log (1 / (4 * δ k)) / bscKL (p k)) := by
      rw [max_mul_of_nonneg _ _ hn_pos.le]; exact max_le_max hlow1 hlow2
    have hbot : ENNReal.ofReal (max (1 / 2 : ℝ) (c₁ / 2) * (n k : ℝ)) ≤
        pol.ennrealExpectedTotalQueries (maxQueryEnv (p k) x) := by
      rcases le_total (((n k : ℝ) - 1) * (1 - 2 * δ k))
          (((n k : ℝ) - 1) * Real.log (1 / (4 * δ k)) / bscKL (p k)) with h | h
      · rw [max_eq_right h] at hmax; exact (ENNReal.ofReal_le_ofReal hmax).trans hpol2
      · rw [max_eq_left h] at hmax; exact (ENNReal.ofReal_le_ofReal hmax).trans hpol1
    refine ⟨hbot, fun hfin ↦ ?_⟩
    rw [RandSeqPolicy.expectedTotalQueries_def]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hbot
  · have hlog3_eq : Real.log (1 / (δ k / 3)) = Real.log (1 / δ k) + Real.log 3 := by
      rw [show 1 / (δ k / 3) = (1 / δ k) * 3 by ring,
        Real.log_mul (one_div_pos.mpr hk0).ne' (by norm_num)]
    have hlog3_kl_le : Real.log (1 / (δ k / 3)) / bscKL (p k) ≤ 2 * c₂ + 1 := by
      have h1 : Real.log (1 / δ k) ≤ c₂ * Real.log (1 / p k) := (div_le_iff₀ hlogp_pos).mp hc₂k
      have hnum : Real.log (1 / (δ k / 3)) ≤ (c₂ + 1 / 4) * Real.log (1 / p k) := by
        linarith [hlog3_eq, hlogp4]
      calc Real.log (1 / (δ k / 3)) / bscKL (p k)
        _ ≤ ((c₂ + 1 / 4) * Real.log (1 / p k)) / ((2 / 3 : ℝ) * Real.log (1 / p k)) :=
            (div_le_div_of_nonneg_right hnum hkl_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hkl_ge)
        _ = (3 / 2) * (c₂ + 1 / 4) := by field_simp [hlogp_pos.ne']
        _ ≤ 2 * c₂ + 1 := by linarith
    have h12_le : 1 / (1 - 2 * p k) ≤ 4 / 3 := by rw [div_le_iff₀ h12]; linarith
    obtain ⟨hinv_ent, hA_nn, hB_nn, hbp_nn⟩ := extMax_cutoff_and_ent_bounds (δ := δ k / 3)
      (by omega : 2 ≤ n k) (div_nonneg hk0.le (by norm_num)) (p k)
    have hAB_nn : 0 ≤ noisyMaxEventACutoff (n k) / (n k : ℝ) +
        noisyMaxEventBCutoff (n k) (δ k / 3) / (n k : ℝ) := by positivity
    have hC_nn : 0 ≤ tournamentConst := tournamentConst_pos.le
    have htot_le : noisyMaxTotalExpectedQueriesBound (n k) (δ k / 3) (p k) ≤
        (Real.log (1 / δ k) / bscKL (p k) + 1 / (1 - 2 * p k) + rem k) * (n k : ℝ) := by
      refine (div_le_iff₀ hn_pos).mp ?_
      rw [extMax_noisyMaxBound_div_n hn_pos.ne', hlog3_eq, add_div]
      dsimp only [rem]
      have hsum3 : Real.log (1 / δ k) / bscKL (p k) + Real.log 3 / bscKL (p k) =
          Real.log (1 / (δ k / 3)) / bscKL (p k) := by rw [hlog3_eq, add_div]
      have hbad_le :
          Real.log (1 / δ k) / bscKL (p k) + Real.log 3 / bscKL (p k) + 1 / (1 - 2 * p k) +
          2 * tournamentConst * ((1 - Real.binEntropy (p k))⁻¹ +
            (Real.log (1 / δ k) / bscKL (p k) + Real.log 3 / bscKL (p k))) ≤
          2 * c₂ + 3 + 2 * tournamentConst * ((1 - Real.log 2)⁻¹ + (2 * c₂ + 1)) := by
        linarith [hlog3_kl_le, h12_le, mul_le_mul_of_nonneg_left (add_le_add hinv_ent
          (hsum3 ▸ hlog3_kl_le)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC_nn)]
      have hgood_t : tournamentConst * (noisyMaxEventACutoff (n k) / (n k : ℝ) +
            noisyMaxEventBCutoff (n k) (δ k / 3) / (n k : ℝ)) *
            ((1 - Real.binEntropy (p k))⁻¹ +
              (Real.log (1 / δ k) / bscKL (p k) + Real.log 3 / bscKL (p k))) ≤
          tournamentConst * (noisyMaxEventACutoff (n k) / (n k : ℝ) +
            noisyMaxEventBCutoff (n k) (δ k / 3) / (n k : ℝ)) *
            ((1 - Real.log 2)⁻¹ + (2 * c₂ + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hinv_ent (hsum3 ▸ hlog3_kl_le))
          (mul_nonneg hC_nn hAB_nn)
      linarith [mul_le_mul_of_nonneg_right hbad_le hbp_nn]
    have h12_ge : 1 ≤ 1 / (1 - 2 * p k) := (one_le_div h12).mpr (by linarith)
    have hmain_ge1 : 1 ≤ Real.log (1 / δ k) / bscKL (p k) + 1 / (1 - 2 * p k) := by
      linarith [h12_ge, div_nonneg hlogδ_pos.le hkl_pos.le]
    have hrem_lt_eps : rem k ≤ ε * (Real.log (1 / δ k) / bscKL (p k) + 1 / (1 - 2 * p k)) :=
      ((lt_of_lt_of_le hremk (min_le_left _ _)).le).trans
        (le_mul_of_one_le_right hε.le hmain_ge1)
    have hmain_le : Real.log (1 / δ k) / bscKL (p k) + 1 / (1 - 2 * p k) ≤ 2 * c₂ + 5 / 2 := by
      have h0 : Real.log (1 / δ k) / bscKL (p k) ≤ 2 * c₂ + 1 :=
        (div_le_div_of_nonneg_right (Real.log_le_log (one_div_pos.mpr hk0)
          (div_le_div_of_nonneg_left zero_le_one (div_pos hk0 (by norm_num)) (by linarith)))
          hkl_pos.le).trans hlog3_kl_le
      linarith
    have hle1 : Real.log (1 / δ k) / bscKL (p k) + 1 / (1 - 2 * p k) + rem k ≤
        (1 + ε) * (Real.log (1 / δ k) / bscKL (p k) + 1 / (1 - 2 * p k)) := by linarith
    have htot1 : noisyMaxTotalExpectedQueriesBound (n k) (δ k / 3) (p k) ≤
        (1 + ε) * ((n k : ℝ) * (Real.log (1 / δ k) / bscKL (p k) + 1 / (1 - 2 * p k))) :=
      htot_le.trans ((mul_le_mul_of_nonneg_right hle1 hn_pos.le).trans_eq (by ring))
    have hle2 : Real.log (1 / δ k) / bscKL (p k) + 1 / (1 - 2 * p k) + rem k ≤ 2 * c₂ + 3 := by
      linarith [lt_of_lt_of_le hremk (min_le_right _ _)]
    have htot2 : noisyMaxTotalExpectedQueriesBound (n k) (δ k / 3) (p k) ≤
        (2 * c₂ + 3) * (n k : ℝ) :=
      htot_le.trans (mul_le_mul_of_nonneg_right hle2 hn_pos.le)
    have hδ3_0 : 0 < δ k / 3 := div_pos hk0 (by norm_num)
    have hδ3_12 : δ k / 3 < 1 / 2 := by linarith
    obtain ⟨_, _, _, hcb_q1, hcb_q2, _⟩ :=
      checkBit_error_and_queries_bounds hδ3_0 hδ3_12 hpk0 hpk12
    have hcb_le1 : checkBitExpectedQueries (δ k / 3) (p k) ≤
        (checkBitThreshold (δ k / 3) (p k) : ℝ) / (1 - 2 * p k) := hcb_q1
    have hK_le : (checkBitThreshold (δ k / 3) (p k) : ℝ) / (1 - 2 * p k) ≤ 2 * c₂ + 3 := by
      linarith [hcb_q2, hlog3_kl_le, h12_le]
    have hcb_le2 : checkBitExpectedQueries (δ k / 3) (p k) ≤ 2 * c₂ + 3 := hcb_le1.trans hK_le
    have hsharp_le : noisyMaxSharpExpectedQueriesBound (n k) (δ k / 3) (p k) ≤
        ((checkBitThreshold (δ k / 3) (p k) : ℝ) / (1 - 2 * p k) + rem k) * (n k : ℝ) := by
      refine (div_le_iff₀ hn_pos).mp ?_
      rw [extMax_noisyMaxSharpBound_div_n hn_pos.ne' (one_sub_binEntropy_pos (p k)).ne'
        hkl_pos.ne']
      dsimp only [rem]
      have hlog3_kl_nn : 0 ≤ Real.log 3 / bscKL (p k) :=
        div_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le hkl_pos.le
      have hbad_s : checkBitExpectedQueries (δ k / 3) (p k) +
          2 * tournamentConst * ((1 - Real.binEntropy (p k))⁻¹ +
            Real.log (1 / (δ k / 3)) / bscKL (p k)) ≤
          2 * c₂ + 3 + 2 * tournamentConst * ((1 - Real.log 2)⁻¹ + (2 * c₂ + 1)) := by
        linarith [hcb_le2, mul_le_mul_of_nonneg_left (add_le_add hinv_ent hlog3_kl_le)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC_nn)]
      have hgood_s : tournamentConst * (noisyMaxEventACutoff (n k) / (n k : ℝ) +
            noisyMaxEventBCutoff (n k) (δ k / 3) / (n k : ℝ)) *
            ((1 - Real.binEntropy (p k))⁻¹ + Real.log (1 / (δ k / 3)) / bscKL (p k)) ≤
          tournamentConst * (noisyMaxEventACutoff (n k) / (n k : ℝ) +
            noisyMaxEventBCutoff (n k) (δ k / 3) / (n k : ℝ)) *
            ((1 - Real.log 2)⁻¹ + (2 * c₂ + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hinv_ent hlog3_kl_le) (mul_nonneg hC_nn hAB_nn)
      linarith [hcb_le1, hlog3_kl_nn, hgood_s, mul_le_mul_of_nonneg_right hbad_s hbp_nn]
    have hK_ge1 : (1 : ℝ) ≤ (checkBitThreshold (δ k / 3) (p k) : ℝ) := by
      exact_mod_cast checkBitThreshold_pos hδ3_0 hδ3_12 hpk0 hpk12
    have hS1_ge1 : 1 ≤ (checkBitThreshold (δ k / 3) (p k) : ℝ) / (1 - 2 * p k) := by
      rw [one_le_div h12]; linarith
    have hrem_eps_s1 : rem k ≤ ε * ((checkBitThreshold (δ k / 3) (p k) : ℝ) / (1 - 2 * p k)) :=
      ((lt_of_lt_of_le hremk (min_le_left _ _)).le).trans (le_mul_of_one_le_right hε.le hS1_ge1)
    have hle_s1 : (checkBitThreshold (δ k / 3) (p k) : ℝ) / (1 - 2 * p k) + rem k ≤
        (1 + ε) * ((checkBitThreshold (δ k / 3) (p k) : ℝ) / (1 - 2 * p k)) := by linarith
    have hsharp1 : noisyMaxSharpExpectedQueriesBound (n k) (δ k / 3) (p k) ≤
        (1 + ε) * ((n k : ℝ) * (checkBitThreshold (δ k / 3) (p k) : ℝ) / (1 - 2 * p k)) :=
      hsharp_le.trans ((mul_le_mul_of_nonneg_right hle_s1 hn_pos.le).trans_eq (by ring))
    obtain ⟨hpx1, hpx2, hpx3, hpx4, hpx5⟩ := hpol_x x
    exact ⟨hpx1, hpx2, hpx3, hpx4.trans hsharp1, hpx5.trans htot1, hpx5.trans htot2⟩

/-- Upper tail bound on the sampled subset size $|\mathcal{S}|$ under
`(noisyMaxPolicy n hn δ p).μ`: whenever $3 \le \log n \le n^{1/4}$ and $c_1 \le 1/2$,
$\mathbb{P}(|\mathcal{S}| \ge \frac{n}{\log n} + n^{3/4}) \le \exp(-n^{c_1})$. -/
theorem noisyMaxPolicy_lemma_eventA {n : ℕ} (hn : 3 ≤ n) (δ p : ℝ) {c₁ : ℝ}
    (hlog3 : 3 ≤ Real.log n) (hlog_le : Real.log n ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    (hc₁ : c₁ ≤ 1 / 2) :
    ((noisyMaxPolicy n hn δ p).μ).real
        {v : Fin n → Bool | noisyMaxEventACutoff n ≤ ((maxActiveIndices v).length : ℝ)} ≤
      Real.exp (-(n : ℝ) ^ c₁) := by
  have hset :
      {v : Fin n → Bool | noisyMaxEventACutoff n ≤ ((maxActiveIndices v).length : ℝ)} =
        {v : Fin n → Bool |
          boolCountTrue v ∈ {k : ℕ | noisyMaxEventACutoff n ≤ (k : ℝ)}} := by
    ext v
    simp only [Set.mem_ofPred_eq, maxActiveIndices_length]
  rw [noisyMaxPolicy_μ, hset, prodBernoulliPMF_countTrue_eq_binomial]
  exact noisyMax_eventA_compl_prob_le_exp_neg_rpow hlog3 hlog_le
    (noisyMaxSampleUnit_coe n hn) hc₁

/-- **Unconditional Intended-Domain Witness for `naiveKnockoutSeq` (`n = 4, δ = 1/8, p = 1/4`)
and Section 5 Varying-$p$ `NoisyMax` (`n = 65536, δ = 1/16, p = 1/64`)**. -/
theorem exists_naiveKnockout_and_varyingP_intended_domain_witness :
    let n₀ : ℕ := 4; let δ₀ : ℝ := 1 / 8; let p₀ : ℝ := 1 / 4
    let n₁ : ℕ := 65536; let hn₁ : 3 ≤ n₁ := by decide
    let δ₁ : ℝ := 1 / 16; let p₁ : ℝ := 1 / 64
    let pol := noisyMaxRescaledPolicy n₁ hn₁ δ₁ p₁
    (2 ≤ n₀ ∧ 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ 0 < p₀ ∧ p₀ < 1 / 2 ∧
      ∀ x : Fin n₀ → ℝ, Function.Injective x →
        (naiveKnockoutSeq n₀ δ₀ p₀).errorProb (maxQueryEnv p₀ x) (maxIndex x) ≤
          naiveKnockoutErrorBound n₀ δ₀ p₀ ∧
        naiveKnockoutErrorBound n₀ δ₀ p₀ ≤ δ₀ ∧
        (naiveKnockoutSeq n₀ δ₀ p₀).expectedTotalQueries (maxQueryEnv p₀ x) =
          naiveKnockoutExpectedQueries n₀ δ₀ p₀) ∧
    (3 ≤ n₁ ∧ 0 < δ₁ ∧ δ₁ < 1 / 2 ∧ 0 < p₁ ∧ p₁ < 1 / 2 ∧
      2 * (1 - 2 * p₁) ^ 2 ≤ bscKL p₁ ∧ bscKL p₁ ≤ Real.log (1 / p₁) ∧
      (∀ x : Fin n₁ → ℝ,
        1 - δ₁ ≤ ∑ a ∈ maxIndices x, pol.outputProb (maxQueryEnv p₁ x) a ∧
        (Function.Injective x → pol.errorProb (maxQueryEnv p₁ x) (maxIndex x) ≤ δ₁) ∧
        pol.ennrealExpectedTotalQueries (maxQueryEnv p₁ x) ≠ ⊤ ∧
        pol.expectedTotalQueries (maxQueryEnv p₁ x) ≤
          noisyMaxSharpExpectedQueriesBound n₁ (δ₁ / 3) p₁ ∧
        pol.expectedTotalQueries (maxQueryEnv p₁ x) ≤
          noisyMaxTotalExpectedQueriesBound n₁ (δ₁ / 3) p₁) ∧
      (∀ x : Fin n₁ → ℝ, Function.Injective x →
        ((n₁ : ℝ) - 1) * (1 - 2 * δ₁) ≤ pol.expectedTotalQueries (maxQueryEnv p₁ x) ∧
        ((n₁ : ℝ) - 1) * Real.log (1 / (4 * δ₁)) / bscKL p₁ ≤
          pol.expectedTotalQueries (maxQueryEnv p₁ x))) := by
  dsimp only
  have hn₁ : 3 ≤ (65536 : ℕ) := by decide
  have hrpow14 : ((65536 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = 16 := by
    rw [show ((65536 : ℕ) : ℝ) = (16 : ℝ) ^ (4 : ℕ) by norm_num,
      ← Real.rpow_natCast (16 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have hrpow_neg14 : ((65536 : ℕ) : ℝ) ^ (-1 / 4 : ℝ) = 1 / 16 := by
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg (by norm_num), hrpow14, one_div]
  have hlog_le : Real.log ((65536 : ℕ) : ℝ) ≤ ((65536 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    have hlog2 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    rw [hrpow14, show ((65536 : ℕ) : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith
  have hδ3_add : (1 / 16 : ℝ) / 3 + ((65536 : ℕ) : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 := by
    rw [hrpow_neg14]; norm_num
  have hp₁0 : (0 : ℝ) < 1 / 64 := by norm_num
  have hp₁12 : (1 / 64 : ℝ) < 1 / 2 := by norm_num
  have hδ₁0 : (0 : ℝ) < 1 / 16 := by norm_num
  have hδ₁12 : (1 / 16 : ℝ) < 1 / 2 := by norm_num
  have hkl_le : bscKL (1 / 64 : ℝ) ≤ Real.log (1 / (1 / 64 : ℝ)) := by
    rw [bscKL_def]
    exact mul_le_of_le_one_left (Real.log_pos (by norm_num)).le (by norm_num) |>.trans
      (Real.log_le_log (by norm_num) (by norm_num))
  obtain ⟨hsw1, hsw2⟩ := noisyMax_varyingP_theta_one_sandwich hn₁ hlog_le
    (noisyMaxRescaledPolicy 65536 hn₁ (1 / 16) (1 / 64)) hp₁0 hp₁12 hδ₁0 hδ₁12 hδ3_add
    fun y hy ↦ by
      rw [noisyMaxRescaledPolicy_def]
      linarith [noisyMaxPolicy_errorProb_le hn₁ (by norm_num : (0 : ℝ) < 1 / 16 / 3)
        (by norm_num : (1 / 16 : ℝ) / 3 < 1 / 2) hp₁0 hp₁12 hy]
  refine ⟨⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, fun x hx ↦ ?_⟩,
    ⟨hn₁, hδ₁0, hδ₁12, hp₁0, hp₁12, (extMax_bscKL_sandwich_near_half hp₁0 hp₁12).left, hkl_le,
      hsw2, fun x hx ↦ ?_⟩⟩
  · obtain ⟨herr1, herr2⟩ := naiveKnockoutSeq_errorProb_le (n := 4) (by decide)
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2) hx
    have hq := (naiveKnockoutSeq_expectedTotalQueries_eq (n := 4) (by decide)
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2) x).right
    exact ⟨herr1, herr2, hq⟩
  · obtain ⟨_, _, hfin, _⟩ := hsw2 x
    have he := hsw1 x hx
    rw [RandSeqPolicy.expectedTotalQueries_def]
    exact ⟨(ENNReal.ofReal_le_iff_le_toReal hfin).mp
        ((ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans he),
      (ENNReal.ofReal_le_iff_le_toReal hfin).mp
        ((ENNReal.ofReal_le_ofReal (le_max_right _ _)).trans he)⟩

end Papers.arxiv_2309_03986
