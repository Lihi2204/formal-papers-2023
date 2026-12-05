module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiichi Morikuni, Koya Sakakibara, Asuka
   Takatsu, "Error estimate for regularized optimal transport problems via Bregman divergence",
   arXiv:2309.11666, https://arxiv.org/abs/2309.11666. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11666.DeformedGenerators
public import Papers.arxiv_2309_11666.DomainScaling
public import Papers.arxiv_2309_11666.NormalizationEquivalence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Kullback–Leibler Characterization Under Data Scaling and Bregman Radius Monotonicity

This module formalizes under standard Lean axioms Subsection 4.3 and Appendix E of Morikuni,
Sakakibara, and Takatsu (`arXiv:2309.11666`):

* `Papers.arxiv_2309_11666.eqOn_klUnitGen_of_vecBregman_scaled`: Proposition 4.4, showing that
  scaling covariance $D_U(\widetilde{a} z, \widetilde{a} w) = \kappa D_U(a z, a w)$ across
  $\mathcal{P}_K$ ($K \ge 3$) forces $U$ to agree with an affine transformation of $U_o$ on
  $(0, a]$.
* `Papers.arxiv_2309_11666.inv_mul_bregmanRadiusOn_eq_bregmanRadius` and
  `Papers.arxiv_2309_11666.inv_mul_bregmanRadiusOn_le`: identity
  $a^{-1} \mathfrak{D}_U(a x, a y) = \mathfrak{D}_{U_1^{a^{-1}}}(x, y)$ and monotonicity
  $\widetilde{a}^{-1} \mathfrak{D}_U(\widetilde{a} x, \widetilde{a} y) \le
  a^{-1} \mathfrak{D}_U(a x, a y)$ for $0 < \widetilde{a} \le a \le 1$.
* `Papers.arxiv_2309_11666.inv_mul_bregmanRadiusOn_eq_of_eqOn_klUnitGen` and
  `Papers.arxiv_2309_11666.inv_mul_bregmanRadiusOn_forall_eq_iff_klUnitGen`: equality sufficiency
  and full universal-in-$(x, y)$ characterization on $\mathcal{P}_I \times \mathcal{P}_J$
  ($I, J \ge 2$) when $0 < \widetilde{a} < a \le 1$.
* `Papers.arxiv_2309_11666.exists_isRegularBregmanGen_bregmanRadiusOn_eq_not_affine_klUnitGen`:
  fixed-$(x, y)$ counterexample demonstrating why the equality-characterization claim in
  Subsection 4.3 requires universal quantification over $(x, y)$ and characterizes $U$ on $(0, a]$
  rather than globally on $(0, 1)$.

## Formalization notes

* Section 4, Subsection 4.3 (`arXiv:2309.11666`, `main.tex` lines 1419–1425) asserts that
  $\widetilde{a}^{-1} \mathfrak{D}_U(\widetilde{a} x, \widetilde{a} y) \le
  a^{-1} \mathfrak{D}_U(a x, a y)$ holds for $\widetilde{a} > 0$ and $a \in (0, 1)$ with equality
  iff $U = (U_o)_{\lambda, \mu_0, \mu_1}$. This omits $0 < \widetilde{a} < a \le 1$ (if
  $\widetilde{a} = a$ equality is vacuous, and if $\widetilde{a} > a$ the inequality reverses),
  treats $(x, y)$ as fixed rather than quantified over $\mathcal{P}_I \times \mathcal{P}_J$ with
  $I, J \ge 2$, and omits the domain restriction $(0, a]$: for fixed uniform marginals
  $x = y = (1/2, 1/2)$ with $\widetilde{a} = 1/4 < a = 1/2$, the regular generator
  $U(r) = U_o(r) + \max(0, r - 1/4)^4$ achieves exact equality while failing to be affine to $U_o$
  even on $(0, 1/2]$ (`exists_isRegularBregmanGen_bregmanRadiusOn_eq_not_affine_klUnitGen`).
  With $0 < \widetilde{a} < a \le 1$ and $I, J \ge 2$, universal equality over all
  $(x, y) \in \mathcal{P}_I \times \mathcal{P}_J$ is equivalent to affine equivalence to $U_o$ on
  $[0, a]$ (`inv_mul_bregmanRadiusOn_forall_eq_iff_klUnitGen`).
-/

@[expose] public section

open Filter Function Set
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2309_11666

/-! ### 1. Calculus Helpers on $(0, 1)$ and Affine-KL Criterion -/

private lemma hasDerivAt_iteratedDeriv_Ioo_kl {U : ℝ → ℝ} {n m : ℕ}
    (hU : ContDiffOn ℝ n U (Ioo 0 1)) (hmn : m < n) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (iteratedDeriv m U) (iteratedDeriv (m + 1) U r) r := by
  have hd_at := (hU.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hmn)
    isOpen_Ioo.uniqueDiffOn r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)
  rw [iteratedDeriv_succ]
  exact (hd_at.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds hr)
    fun _ hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm)).hasDerivAt

private lemma hasDerivAt_self_Ioo_kl {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) {r : ℝ}
    (hr : r ∈ Ioo 0 1) : HasDerivAt U (deriv U r) r := by
  simpa [iteratedDeriv_zero, iteratedDeriv_one] using
    hasDerivAt_iteratedDeriv_Ioo_kl (n := 2) (m := 0) hU (by omega) hr

private lemma hasDerivAt_deriv_Ioo_kl {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioo 0 1)) {r : ℝ}
    (hr : r ∈ Ioo 0 1) : HasDerivAt (deriv U) (iteratedDeriv 2 U r) r := by
  simpa [iteratedDeriv_one] using
    hasDerivAt_iteratedDeriv_Ioo_kl (n := 2) (m := 1) hU (by omega) hr

private lemma continuousOn_iteratedDeriv_Ioo_kl {U : ℝ → ℝ} {n m : ℕ}
    (hU : ContDiffOn ℝ n U (Ioo 0 1)) (hmn : m ≤ n) :
    ContinuousOn (iteratedDeriv m U) (Ioo 0 1) :=
  (hU.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hmn) isOpen_Ioo.uniqueDiffOn).congr
    (iteratedDerivWithin_of_isOpen isOpen_Ioo).symm

private lemma hasDerivAt_mul_log_kl {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log r + 1) r := by
  simpa [id, mul_inv_cancel₀ hr.ne'] using
    (hasDerivAt_id r).fun_mul (Real.hasDerivAt_log hr.ne')

private lemma exists_affine_klUnitGen_of_mul_iteratedDeriv_two_invariant {U : ℝ → ℝ}
    (hU : IsRegularBregmanGen U) {a θ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hθ : θ ∈ Ioo 0 1)
    (hr_step : ∀ r ∈ Ioo 0 a, (θ * r) * iteratedDeriv 2 U (θ * r) = r * iteratedDeriv 2 U r) :
    ∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn U (affineGen klUnitGen l μ₀ μ₁) (Icc 0 a) := by
  have hθ_pos : 0 < θ := hθ.1
  have hθ_lt : θ < 1 := hθ.2
  have hpow_eq : ∀ r ∈ Ioo (0 : ℝ) a, ∀ n : ℕ,
      (θ ^ n * r) * iteratedDeriv 2 U (θ ^ n * r) = r * iteratedDeriv 2 U r := by
    intro r hr n
    induction n with
    | zero => simp
    | succ n ih =>
      have hmem_n : θ ^ n * r ∈ Ioo 0 a := ⟨mul_pos (pow_pos hθ_pos n) hr.1, by
        calc θ ^ n * r ≤ 1 * r := mul_le_mul_of_nonneg_right
              (pow_le_one₀ hθ_pos.le hθ_lt.le) hr.1.le
          _ < a := by linarith [hr.2]⟩
      have hmul : θ ^ (n + 1) * r = θ * (θ ^ n * r) := by ring
      rw [hmul, hr_step _ hmem_n, ih]
  have hlim_val : ∀ r ∈ Ioo (0 : ℝ) a, ∀ s ∈ Ioo (0 : ℝ) a, r < s →
      r * iteratedDeriv 2 U r ≤ s * iteratedDeriv 2 U s ∧
        s * iteratedDeriv 2 U s ≤ r * iteratedDeriv 2 U r := by
    intro r hr s hs hrs
    have h1 : r * iteratedDeriv 2 U r ≤ s * iteratedDeriv 2 U s :=
      hU.2.2.2.2.2 ⟨hr.1, hr.2.trans_le ha1⟩ ⟨hs.1, hs.2.trans_le ha1⟩ hrs.le
    have hpow_lim : Tendsto (fun n : ℕ ↦ θ ^ n * s) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).mul_const s
    obtain ⟨n, hn⟩ := (hpow_lim.eventually (Iio_mem_nhds hr.1)).exists
    have hmem_n : θ ^ n * s ∈ Ioo 0 1 := ⟨mul_pos (pow_pos hθ_pos n) hs.1, by
      calc θ ^ n * s ≤ 1 * s := mul_le_mul_of_nonneg_right
            (pow_le_one₀ hθ_pos.le hθ_lt.le) hs.1.le
        _ < 1 := by linarith [hs.2, ha1]⟩
    have h2 : (θ ^ n * s) * iteratedDeriv 2 U (θ ^ n * s) ≤ r * iteratedDeriv 2 U r :=
      hU.2.2.2.2.2 hmem_n ⟨hr.1, hr.2.trans_le ha1⟩ hn.le
    rw [hpow_eq s hs n] at h2
    exact ⟨h1, h2⟩
  have hconst : ∀ r ∈ Ioo (0 : ℝ) a,
      r * iteratedDeriv 2 U r = (a / 2) * iteratedDeriv 2 U (a / 2) := fun r hr ↦ by
    rcases lt_trichotomy r (a / 2) with hlt | rfl | hgt
    · have hpair := hlim_val r hr (a / 2) ⟨half_pos ha, half_lt_self ha⟩ hlt
      exact le_antisymm hpair.1 hpair.2
    · rfl
    · have hpair := hlim_val (a / 2) ⟨half_pos ha, half_lt_self ha⟩ r hr hgt
      exact le_antisymm hpair.2 hpair.1
  let l := (a / 2) * iteratedDeriv 2 U (a / 2)
  have hl_pos : 0 < l := mul_pos (half_pos ha)
    (hU.2.2.2.1 _ ⟨half_pos ha, (half_lt_self ha).trans_le ha1⟩)
  have h2_eq : ∀ r ∈ Ioo (0 : ℝ) a, iteratedDeriv 2 U r = l * r⁻¹ := fun r hr ↦ by
    have hc := hconst r hr
    change r * iteratedDeriv 2 U r = l at hc
    rw [← hc]
    field_simp [hr.1.ne']
  have hd_diff : DifferentiableOn ℝ (fun r ↦ deriv U r - l * Real.log r) (Ioo 0 a) := fun r hr ↦
    ((hasDerivAt_deriv_Ioo_kl hU.2.2.1 ⟨hr.1, hr.2.trans_le ha1⟩).fun_sub
      ((Real.hasDerivAt_log hr.1.ne').const_mul l)).differentiableAt.differentiableWithinAt
  have hd_zero : (Ioo (0 : ℝ) a).EqOn (deriv fun r ↦ deriv U r - l * Real.log r) 0 := by
    intro r hr
    have hd := (hasDerivAt_deriv_Ioo_kl hU.2.2.1 ⟨hr.1, hr.2.trans_le ha1⟩).fun_sub
      ((Real.hasDerivAt_log hr.1.ne').const_mul l)
    rw [hd.deriv, Pi.zero_apply, h2_eq r hr]
    ring
  obtain ⟨μ₁', hμ₁'⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo 0 a).isPreconnected hd_diff hd_zero
  let μ₁ := μ₁' - l
  have hU_diff : DifferentiableOn ℝ (fun r ↦ U r - (l * (r * Real.log r) + μ₁ * r)) (Ioo 0 a) :=
    fun r hr ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ μ₁ * t) μ₁ r := by
        simpa using (hasDerivAt_id r).const_mul μ₁
      exact ((hasDerivAt_self_Ioo_kl hU.2.2.1 ⟨hr.1, hr.2.trans_le ha1⟩).fun_sub
        (((hasDerivAt_mul_log_kl hr.1).const_mul l).fun_add
          hlin)).differentiableAt.differentiableWithinAt
  have hU_zero :
      (Ioo (0 : ℝ) a).EqOn (deriv fun r ↦ U r - (l * (r * Real.log r) + μ₁ * r)) 0 := by
    intro r hr
    have hlin : HasDerivAt (fun t : ℝ ↦ μ₁ * t) μ₁ r := by
      simpa using (hasDerivAt_id r).const_mul μ₁
    have hd := (hasDerivAt_self_Ioo_kl hU.2.2.1 ⟨hr.1, hr.2.trans_le ha1⟩).fun_sub
      (((hasDerivAt_mul_log_kl hr.1).const_mul l).fun_add hlin)
    rw [hd.deriv, Pi.zero_apply]
    have hdr := hμ₁' r hr
    dsimp only [μ₁]
    linarith
  obtain ⟨μ₀, hμ₀⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo 0 a).isPreconnected hU_diff hU_zero
  refine ⟨l, hl_pos, μ₀, μ₁, fun r hr ↦ ?_⟩
  have hsub : Icc (0 : ℝ) a ⊆ closure (Ioo 0 a) := by rw [closure_Ioo ha.ne]
  have hcl : IsClosed {t ∈ Icc 0 a | U t = affineGen klUnitGen l μ₀ μ₁ t} := by
    have hU_Icc : ContinuousOn U (Icc 0 a) :=
      hU.1.mono fun t (ht : t ∈ Icc 0 a) ↦ ⟨ht.1, ht.2.trans ha1⟩
    have hkl_Icc : ContinuousOn klUnitGen (Icc 0 a) :=
      Real.continuous_mul_log.continuousOn.congr fun t ht ↦ klUnitGen_eq_mul_log_of_nonneg ht.1
    have hG_Icc : ContinuousOn (affineGen klUnitGen l μ₀ μ₁) (Icc 0 a) :=
      ((continuousOn_const.mul hkl_Icc).add (continuousOn_const.mul continuousOn_id)).add
        continuousOn_const
    exact (hU_Icc.prodMk hG_Icc).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_eq continuous_fst continuous_snd)
  have hinc : Ioo (0 : ℝ) a ⊆ {t ∈ Icc 0 a | U t = affineGen klUnitGen l μ₀ μ₁ t} := by
    intro t ht
    refine ⟨Ioo_subset_Icc_self ht, ?_⟩
    have hval := hμ₀ t ht
    simp only [affineGen_def, klUnitGen_of_pos ht.1]
    linarith
  exact (hcl.closure_subset_iff.mpr hinc (hsub hr)).2

/-! ### 2. Proposition 4.4: KL Characterization Under Vector Bregman Scaling -/

private lemma vecBregman_scaled_eq_ofReal {U : ℝ → ℝ} (hU : IsRegularBregmanGen U)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {K : ℕ} {z w : Fin K → ℝ}
    (hz : z ∈ probSimplex K) (hw : w ∈ probSimplex K)
    (hsupp : ∀ k, w k = 0 → z k = 0) :
    vecBregman U (a • z) (a • w) =
      ENNReal.ofReal (a * vecBregmanReal (domainScaledGen U 1 a⁻¹) z w) := by
  have hz' : ∀ k, (a • z) k ∈ Icc 0 1 := fun k ↦
    ⟨mul_nonneg ha.le (mem_Icc_of_mem_probSimplex hz k).1,
      (mul_le_of_le_one_right ha.le (mem_Icc_of_mem_probSimplex hz k).2).trans ha1⟩
  have hw' : ∀ k, (a • w) k ∈ Icc 0 1 := fun k ↦
    ⟨mul_nonneg ha.le (mem_Icc_of_mem_probSimplex hw k).1,
      (mul_le_of_le_one_right ha.le (mem_Icc_of_mem_probSimplex hw k).2).trans ha1⟩
  have hsupp' : ∀ k, (a • w) k = 0 → (a • z) k = 0 := fun k hk ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, ha.ne', false_or] at hk ⊢
    exact hsupp k hk
  rw [vecBregman_eq_ofReal_vecBregmanReal hU.isBregmanGen hz' hw' hsupp']
  congr 1
  rw [vecBregmanReal_def, vecBregmanReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hwk : w k = 0
  · simp [hwk]
  · have hawk : a * w k ≠ 0 := mul_ne_zero ha.ne' hwk
    simp only [hwk, hawk, ↓reduceIte]
    exact scalarBregmanReal_scaled_eq_domainScaled hU ha ha1 (z k)
      ⟨(mem_Icc_of_mem_probSimplex hw k).1.lt_of_ne (Ne.symm hwk),
        (mem_Icc_of_mem_probSimplex hw k).2⟩

private lemma vecBregmanReal_nonneg_of_mem_probSimplex {V : ℝ → ℝ} (hV : IsBregmanGen V) {K : ℕ}
    {z w : Fin K → ℝ} (hz : z ∈ probSimplex K) (hw : w ∈ probSimplex K) :
    0 ≤ vecBregmanReal V z w :=
  Finset.sum_nonneg fun k _ ↦ by
    split_ifs with hwk
    · exact le_rfl
    · exact scalarBregmanReal_nonneg hV (mem_Icc_of_mem_probSimplex hz k)
        ⟨(mem_Icc_of_mem_probSimplex hw k).1.lt_of_ne (Ne.symm hwk),
          (mem_Icc_of_mem_probSimplex hw k).2⟩

private lemma eqOn_mul_iteratedDeriv_two_const_of_vecBregman_scaled {U : ℝ → ℝ}
    (hU : IsRegularBregmanGen U) {a_t a κ : ℝ} (ha_t : 0 < a_t) (ha : a_t < a) (ha1 : a ≤ 1)
    (hκ : 0 < κ) {K : ℕ} (hK : 3 ≤ K)
    (hscale : ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
      vecBregman U (a_t • z) (a_t • w) = ENNReal.ofReal κ * vecBregman U (a • z) (a • w)) :
    let θ := a_t * a⁻¹
    (∀ r ∈ Ioo 0 a, (θ * r) * iteratedDeriv 2 U (θ * r) =
      (κ * θ⁻¹) * (r * iteratedDeriv 2 U r)) ∧
      κ * θ⁻¹ ≤ 1 := by
  dsimp only
  have ha_pos : 0 < a := ha_t.trans ha
  have ha_t1 : a_t ≤ 1 := ha.le.trans ha1
  let U1 := domainScaledGen U 1 a_t⁻¹
  let U2 := domainScaledGen U 1 a⁻¹
  have hU1 := isRegularBregmanGen_domainScaledGen_of_one_le (isRegularBregmanGenOn_one_iff.mpr hU)
    ((one_le_inv₀ ha_t).mpr ha_t1)
  have hU2 := isRegularBregmanGen_domainScaledGen_of_one_le (isRegularBregmanGenOn_one_iff.mpr hU)
    ((one_le_inv₀ ha_pos).mpr ha1)
  let l := κ * a * a_t⁻¹
  have hl_pos : 0 < l := mul_pos (mul_pos hκ ha_pos) (inv_pos.mpr ha_t)
  have hU1_eq : ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
      vecBregman U1 z w = ENNReal.ofReal l * vecBregman U2 z w := by
    intro z hz w hw
    by_cases hsupp : ∀ k, w k = 0 → z k = 0
    · have h1 := vecBregman_scaled_eq_ofReal hU ha_t ha_t1 hz hw hsupp
      have h2 := vecBregman_scaled_eq_ofReal hU ha_pos ha1 hz hw hsupp
      have hsc := hscale z hz w hw
      rw [h1, h2, ← ENNReal.ofReal_mul hκ.le] at hsc
      have hnn1 := vecBregmanReal_nonneg_of_mem_probSimplex hU1.isBregmanGen hz hw
      have hnn2 := vecBregmanReal_nonneg_of_mem_probSimplex hU2.isBregmanGen hz hw
      have heq_real := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg ha_t.le hnn1)
        (mul_nonneg hκ.le (mul_nonneg ha_pos.le hnn2))).mp hsc
      have heq_U : vecBregmanReal U1 z w = l * vecBregmanReal U2 z w := by
        dsimp only [l]
        calc vecBregmanReal U1 z w = a_t⁻¹ * (a_t * vecBregmanReal U1 z w) := by
              field_simp [ha_t.ne']
          _ = a_t⁻¹ * (κ * (a * vecBregmanReal U2 z w)) := by rw [heq_real]
          _ = κ * a * a_t⁻¹ * vecBregmanReal U2 z w := by ring
      rw [vecBregman_eq_ofReal_vecBregmanReal hU1.isBregmanGen
          (mem_Icc_of_mem_probSimplex hz) (mem_Icc_of_mem_probSimplex hw) hsupp,
        vecBregman_eq_ofReal_vecBregmanReal hU2.isBregmanGen
          (mem_Icc_of_mem_probSimplex hz) (mem_Icc_of_mem_probSimplex hw) hsupp,
        heq_U, ENNReal.ofReal_mul hl_pos.le]
    · push Not at hsupp
      rcases hsupp with ⟨k₀, hwk₀, hzk₀⟩
      have htop_of_bot : ∀ {V : ℝ → ℝ}, unitDerivZero V = ⊥ → vecBregman V z w = ⊤ := by
        intro V hbotV
        rw [vecBregman_def, ENNReal.sum_eq_top]
        refine ⟨k₀, Finset.mem_univ k₀, ?_⟩
        simp [scalarBregman_def, hwk₀, hzk₀, hbotV]
      rw [htop_of_bot hU1.unitDerivZero_eq_bot, htop_of_bot hU2.unitDerivZero_eq_bot,
        ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hl_pos)]
  have hl_eq : EqOn (iteratedDeriv 2 U1) (fun r ↦ l * iteratedDeriv 2 U2 r) (Ioo 0 1) :=
    eqOn_iteratedDeriv_two_of_vecBregman_eq_mul hU2.isC2PosGen hU1.isC2PosGen hK hl_pos hU1_eq
  have h_id : ∀ t ∈ Ioo (0 : ℝ) 1,
      a_t ^ 2 * iteratedDeriv 2 U (a_t * t) = κ * (a ^ 2 * iteratedDeriv 2 U (a * t)) := by
    intro t ht
    have h1 := iteratedDeriv_two_domainScaledGen zero_lt_one (inv_pos.mpr ha_t) hU.2.2.1
      ⟨ht.1, ht.2.trans_le ((one_le_inv₀ ha_t).mpr ha_t1)⟩
    have h2 := iteratedDeriv_two_domainScaledGen zero_lt_one (inv_pos.mpr ha_pos) hU.2.2.1
      ⟨ht.1, ht.2.trans_le ((one_le_inv₀ ha_pos).mpr ha1)⟩
    have h_eq := hl_eq ht
    change iteratedDeriv 2 (domainScaledGen U 1 a_t⁻¹) t =
        l * iteratedDeriv 2 (domainScaledGen U 1 a⁻¹) t at h_eq
    rw [h1, h2, inv_inv, inv_inv, mul_one, mul_one] at h_eq
    dsimp only [l] at h_eq
    calc a_t ^ 2 * iteratedDeriv 2 U (a_t * t) = a_t * (a_t * iteratedDeriv 2 U (a_t * t)) := by
          ring
      _ = a_t * ((κ * a * a_t⁻¹) * (a * iteratedDeriv 2 U (a * t))) := by rw [h_eq]
      _ = κ * (a ^ 2 * iteratedDeriv 2 U (a * t)) := by field_simp [ha_t.ne']
  have h_rel : ∀ r ∈ Ioo (0 : ℝ) a,
      (a_t * a⁻¹ * r) * iteratedDeriv 2 U (a_t * a⁻¹ * r) =
        (κ * (a_t * a⁻¹)⁻¹) * (r * iteratedDeriv 2 U r) := by
    intro r hr
    have ht : a⁻¹ * r ∈ Ioo 0 1 := ⟨mul_pos (inv_pos.mpr ha_pos) hr.1, by
      calc a⁻¹ * r < a⁻¹ * a := mul_lt_mul_of_pos_left hr.2 (inv_pos.mpr ha_pos)
        _ = 1 := inv_mul_cancel₀ ha_pos.ne'⟩
    have hid := h_id (a⁻¹ * r) ht
    have harg1 : a_t * (a⁻¹ * r) = a_t * a⁻¹ * r := by ring
    have harg2 : a * (a⁻¹ * r) = r := by field_simp [ha_pos.ne']
    rw [harg1, harg2] at hid
    calc (a_t * a⁻¹ * r) * iteratedDeriv 2 U (a_t * a⁻¹ * r)
        = (r * a⁻¹ * a_t⁻¹) * (a_t ^ 2 * iteratedDeriv 2 U (a_t * a⁻¹ * r)) := by
          field_simp [ha_pos.ne', ha_t.ne']
      _ = (r * a⁻¹ * a_t⁻¹) * (κ * (a ^ 2 * iteratedDeriv 2 U r)) := by rw [hid]
      _ = κ * (a_t * a⁻¹)⁻¹ * (r * iteratedDeriv 2 U r) := by
          field_simp [ha_pos.ne', ha_t.ne']
  refine ⟨h_rel, ?_⟩
  let r0 := a / 2
  have hr0_Ioo : r0 ∈ Ioo 0 a := ⟨half_pos ha_pos, half_lt_self ha_pos⟩
  have hθ_lt_1 : a_t * a⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one ha_pos]
    exact ha
  have hθr0_Ioo : a_t * a⁻¹ * r0 ∈ Ioo 0 1 :=
    ⟨mul_pos (mul_pos ha_t (inv_pos.mpr ha_pos)) hr0_Ioo.1,
      (mul_lt_of_lt_one_left hr0_Ioo.1 hθ_lt_1).trans (hr0_Ioo.2.trans_le ha1)⟩
  have hr0_Ioo1 : r0 ∈ Ioo 0 1 := ⟨hr0_Ioo.1, hr0_Ioo.2.trans_le ha1⟩
  have hθ_lt : a_t * a⁻¹ * r0 < r0 := mul_lt_of_lt_one_left hr0_Ioo.1 hθ_lt_1
  have hmono := hU.2.2.2.2.2 hθr0_Ioo hr0_Ioo1 hθ_lt.le
  change (a_t * a⁻¹ * r0) * iteratedDeriv 2 U (a_t * a⁻¹ * r0) ≤ r0 * iteratedDeriv 2 U r0 at hmono
  rw [h_rel r0 hr0_Ioo] at hmono
  have hpos := mul_pos hr0_Ioo1.1 (hU.2.2.2.1 r0 hr0_Ioo1)
  nlinarith

/-- **Proposition 4.4 (KL Characterization under Data Scaling)**: let $U$ satisfy
`IsRegularBregmanGen U` and let $0 < \widetilde{a} < a \le 1$. If there exists $\kappa > 0$ such
that $D_U(\widetilde{a} z, \widetilde{a} w) = \kappa D_U(a z, a w)$ for all
$z, w \in \mathcal{P}_K$ with $K \ge 3$, then there exist $\lambda > 0$ and $\mu_0, \mu_1 \in
\mathbb{R}$ such that $U(r) = \lambda r \log r + \mu_1 r + \mu_0$ for all $r \in (0, a]$. -/
theorem eqOn_klUnitGen_of_vecBregman_scaled {U : ℝ → ℝ} (hU : IsRegularBregmanGen U)
    {a_t a κ : ℝ} (ha_t : 0 < a_t) (ha : a_t < a) (ha1 : a ≤ 1) (hκ : 0 < κ)
    {K : ℕ} (hK : 3 ≤ K)
    (hscale : ∀ z ∈ probSimplex K, ∀ w ∈ probSimplex K,
      vecBregman U (a_t • z) (a_t • w) = ENNReal.ofReal κ * vecBregman U (a • z) (a • w)) :
    ∃ l > 0, ∃ μ₀ μ₁ : ℝ,
      EqOn U (fun r ↦ l * (r * Real.log r) + μ₁ * r + μ₀) (Ioc 0 a) := by
  have ha_pos : 0 < a := ha_t.trans ha
  let θ := a_t * a⁻¹
  have hθ_pos : 0 < θ := mul_pos ha_t (inv_pos.mpr ha_pos)
  have hθ_lt : θ < 1 := by
    dsimp only [θ]
    rw [← div_eq_mul_inv, div_lt_one ha_pos]
    exact ha
  obtain ⟨h_rel, hc_le⟩ := eqOn_mul_iteratedDeriv_two_const_of_vecBregman_scaled hU ha_t ha ha1
    hκ hK hscale
  let c := κ * θ⁻¹
  have hc_pos : 0 < c := mul_pos hκ (inv_pos.mpr hθ_pos)
  have hc_eq_one : c = 1 := by
    by_contra hne
    have hc_lt : c < 1 := lt_of_le_of_ne hc_le hne
    have hpow_iter : ∀ n : ℕ, (a * θ ^ (n + 1)) * iteratedDeriv 2 U (a * θ ^ (n + 1)) =
        c ^ n * ((a * θ) * iteratedDeriv 2 U (a * θ)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hr_mem : a * θ ^ (n + 1) ∈ Ioo 0 a := ⟨mul_pos ha_pos (pow_pos hθ_pos _), by
          calc a * θ ^ (n + 1) < a * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ hθ_pos.le hθ_lt
              (Nat.succ_ne_zero n)) ha_pos
            _ = a := mul_one a⟩
        have hstep := h_rel (a * θ ^ (n + 1)) hr_mem
        rw [show θ * (a * θ ^ (n + 1)) = a * θ ^ (n + 2) by ring] at hstep
        rw [hstep, ih]
        ring
    have hbound_N : ∀ N : ℕ, 1 ≤ N →
        unitDeriv U (a * θ) - unitDeriv U (a * θ ^ (N + 1)) ≤
          (a * θ * iteratedDeriv 2 U (a * θ)) * (θ⁻¹ - 1) * (1 - c)⁻¹ := by
      intro N hN
      have h_ftc : ∀ n : ℕ,
          unitDeriv U (a * θ ^ (n + 1)) - unitDeriv U (a * θ ^ (n + 2)) ≤
            c ^ n * ((a * θ * iteratedDeriv 2 U (a * θ)) * (θ⁻¹ - 1)) := by
        intro n
        have ha_n1 : a * θ ^ (n + 1) ∈ Ioo 0 1 := ⟨mul_pos ha_pos (pow_pos hθ_pos _), by
          calc a * θ ^ (n + 1) < a * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ hθ_pos.le hθ_lt
              (Nat.succ_ne_zero n)) ha_pos
            _ = a := mul_one a
            _ ≤ 1 := ha1⟩
        have ha_n2 : a * θ ^ (n + 2) ∈ Ioo 0 1 := ⟨mul_pos ha_pos (pow_pos hθ_pos _), by
          calc a * θ ^ (n + 2) < a * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ hθ_pos.le hθ_lt
              (Nat.succ_ne_zero (n + 1))) ha_pos
            _ = a := mul_one a
            _ ≤ 1 := ha1⟩
        have hlt_n : a * θ ^ (n + 2) < a * θ ^ (n + 1) := by
          rw [pow_succ, ← mul_assoc]
          exact mul_lt_of_lt_one_right (mul_pos ha_pos (pow_pos hθ_pos _)) hθ_lt
        have hderiv_int : IntervalIntegrable (iteratedDeriv 2 U) MeasureTheory.volume
            (a * θ ^ (n + 2)) (a * θ ^ (n + 1)) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hlt_n.le]
          exact (continuousOn_iteratedDeriv_Ioo_kl hU.2.2.1 (by omega : 2 ≤ 2)).mono
            (fun t ht ↦ ⟨ha_n2.1.trans_le ht.1, ht.2.trans_lt ha_n1.2⟩)
        have h_eq_int : unitDeriv U (a * θ ^ (n + 1)) - unitDeriv U (a * θ ^ (n + 2)) =
            ∫ t in (a * θ ^ (n + 2))..(a * θ ^ (n + 1)), iteratedDeriv 2 U t := by
          rw [unitDeriv_eq_deriv_of_mem_Ioo ha_n1, unitDeriv_eq_deriv_of_mem_Ioo ha_n2]
          symm
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht ↦ by
              rw [Set.uIcc_of_le hlt_n.le] at ht
              exact hasDerivAt_deriv_Ioo_kl hU.2.2.1 ⟨ha_n2.1.trans_le ht.1, ht.2.trans_lt ha_n1.2⟩)
            hderiv_int
        rw [h_eq_int]
        have h_le_top : ∀ t ∈ Ioc (a * θ ^ (n + 2)) (a * θ ^ (n + 1)),
            iteratedDeriv 2 U t ≤
              (a * θ ^ (n + 1)) * iteratedDeriv 2 U (a * θ ^ (n + 1)) * (a * θ ^ (n + 2))⁻¹ := by
          intro t ht
          have ht_Ioo : t ∈ Ioo 0 1 := ⟨ha_n2.1.trans ht.1, ht.2.trans_lt ha_n1.2⟩
          have hm := hU.2.2.2.2.2 ht_Ioo ha_n1 ht.2
          have hpos_t : 0 < t := ht_Ioo.1
          have ht_ge : a * θ ^ (n + 2) ≤ t := ht.1.le
          calc iteratedDeriv 2 U t = (t * iteratedDeriv 2 U t) * t⁻¹ := by
                field_simp [hpos_t.ne']
            _ ≤ ((a * θ ^ (n + 1)) * iteratedDeriv 2 U (a * θ ^ (n + 1))) *
                (a * θ ^ (n + 2))⁻¹ := by
              refine mul_le_mul hm (inv_anti₀ (mul_pos ha_pos (pow_pos hθ_pos _)) ht_ge)
                (inv_nonneg.mpr hpos_t.le)
                (mul_nonneg (mul_pos ha_pos (pow_pos hθ_pos _)).le
                  (hU.2.2.2.1 _ ha_n1).le)
        have h_int_const : ∫ _ in (a * θ ^ (n + 2))..(a * θ ^ (n + 1)),
            ((a * θ ^ (n + 1)) * iteratedDeriv 2 U (a * θ ^ (n + 1)) *
              (a * θ ^ (n + 2))⁻¹ : ℝ) =
            c ^ n * ((a * θ * iteratedDeriv 2 U (a * θ)) * (θ⁻¹ - 1)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hpow_iter n]
          have heq_len : (a * θ ^ (n + 1) - a * θ ^ (n + 2)) * (a * θ ^ (n + 2))⁻¹ =
              θ⁻¹ - 1 := by
            have hne : a * θ ^ (n + 2) ≠ 0 := (mul_pos ha_pos (pow_pos hθ_pos _)).ne'
            rw [pow_succ _ (n + 1)]
            field_simp [ha_pos.ne', hθ_pos.ne']
          calc (a * θ ^ (n + 1) - a * θ ^ (n + 2)) *
                (c ^ n * (a * θ * iteratedDeriv 2 U (a * θ)) * (a * θ ^ (n + 2))⁻¹)
              = c ^ n * (a * θ * iteratedDeriv 2 U (a * θ)) *
                  ((a * θ ^ (n + 1) - a * θ ^ (n + 2)) * (a * θ ^ (n + 2))⁻¹) := by ring
            _ = c ^ n * ((a * θ * iteratedDeriv 2 U (a * θ)) * (θ⁻¹ - 1)) := by
              rw [heq_len]; ring
        calc ∫ t in (a * θ ^ (n + 2))..(a * θ ^ (n + 1)), iteratedDeriv 2 U t
            ≤ ∫ _ in (a * θ ^ (n + 2))..(a * θ ^ (n + 1)),
                ((a * θ ^ (n + 1)) * iteratedDeriv 2 U (a * θ ^ (n + 1)) *
                  (a * θ ^ (n + 2))⁻¹ : ℝ) := by
              refine intervalIntegral.integral_mono_on_of_le_Ioo hlt_n.le hderiv_int
                intervalIntegrable_const fun t ht ↦ h_le_top t ⟨ht.1, ht.2.le⟩
          _ = c ^ n * ((a * θ * iteratedDeriv 2 U (a * θ)) * (θ⁻¹ - 1)) := h_int_const
      have htele : unitDeriv U (a * θ) - unitDeriv U (a * θ ^ (N + 1)) =
          ∑ n ∈ Finset.range N,
            (unitDeriv U (a * θ ^ (n + 1)) - unitDeriv U (a * θ ^ (n + 2))) := by
        induction N with
        | zero => omega
        | succ k ih =>
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · rw [Finset.sum_range_succ, ← ih hk]
            ring
      have hsum_le : ∑ n ∈ Finset.range N,
            (unitDeriv U (a * θ ^ (n + 1)) - unitDeriv U (a * θ ^ (n + 2))) ≤
          ∑ n ∈ Finset.range N,
            c ^ n * ((a * θ * iteratedDeriv 2 U (a * θ)) * (θ⁻¹ - 1)) :=
        Finset.sum_le_sum fun n _ ↦ h_ftc n
      have hgeom : ∑ n ∈ Finset.range N, c ^ n ≤ (1 - c)⁻¹ := by
        rw [geom_sum_eq hc_lt.ne]
        have h1mc : 0 < 1 - c := sub_pos.mpr hc_lt
        rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ h1mc]
        calc 1 - c ^ N ≤ 1 := sub_le_self 1 (pow_nonneg hc_pos.le N)
          _ = (1 - c)⁻¹ * (1 - c) := (inv_mul_cancel₀ h1mc.ne').symm
      have hcoef_nn : 0 ≤ (a * θ * iteratedDeriv 2 U (a * θ)) * (θ⁻¹ - 1) := by
        have haθ_Ioo : a * θ ∈ Ioo 0 1 := ⟨mul_pos ha_pos hθ_pos, by
          calc a * θ < a * 1 := mul_lt_mul_of_pos_left hθ_lt ha_pos
            _ = a := mul_one a
            _ ≤ 1 := ha1⟩
        have hθ_inv_gt : 0 ≤ θ⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hθ_pos).mpr hθ_lt.le)
        exact mul_nonneg (mul_nonneg (mul_pos ha_pos hθ_pos).le (hU.2.2.2.1 _ haθ_Ioo).le)
          hθ_inv_gt
      calc unitDeriv U (a * θ) - unitDeriv U (a * θ ^ (N + 1))
          ≤ ∑ n ∈ Finset.range N,
              c ^ n * ((a * θ * iteratedDeriv 2 U (a * θ)) * (θ⁻¹ - 1)) := htele ▸ hsum_le
        _ = (∑ n ∈ Finset.range N, c ^ n) *
              ((a * θ * iteratedDeriv 2 U (a * θ)) * (θ⁻¹ - 1)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 - c)⁻¹ * ((a * θ * iteratedDeriv 2 U (a * θ)) * (θ⁻¹ - 1)) :=
            mul_le_mul_of_nonneg_right hgeom hcoef_nn
        _ = (a * θ * iteratedDeriv 2 U (a * θ)) * (θ⁻¹ - 1) * (1 - c)⁻¹ := by ring
    let B := unitDeriv U (a * θ) -
      (a * θ * iteratedDeriv 2 U (a * θ)) * (θ⁻¹ - 1) * (1 - c)⁻¹ - 1
    have hpow_lim : Tendsto (fun N : ℕ ↦ a * θ ^ (N + 1)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun N ↦
        mul_pos ha_pos (pow_pos hθ_pos _)⟩
      simpa using (tendsto_const_nhds (x := a)).mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).comp (tendsto_add_atTop_nat 1))
    obtain ⟨N, hN_le, hN1⟩ := (((hU.2.2.2.2.1.comp hpow_lim).eventually (eventually_le_atBot B)).and
      (eventually_ge_atTop 1)).exists
    have hbd := hbound_N N hN1
    dsimp only [Function.comp_def, B] at hN_le
    linarith
  have hr_step : ∀ r ∈ Ioo (0 : ℝ) a,
      (θ * r) * iteratedDeriv 2 U (θ * r) = r * iteratedDeriv 2 U r := by
    intro r hr
    have hrel := h_rel r hr
    change θ * r * iteratedDeriv 2 U (θ * r) = c * (r * iteratedDeriv 2 U r) at hrel
    rw [hrel, hc_eq_one, one_mul]
  obtain ⟨l, hl, μ₀, μ₁, hIcc⟩ :=
    exists_affine_klUnitGen_of_mul_iteratedDeriv_two_invariant hU ha_pos ha1 ⟨hθ_pos, hθ_lt⟩ hr_step
  refine ⟨l, hl, μ₀, μ₁, fun r hr ↦ ?_⟩
  simpa [affineGen_def, klUnitGen_of_pos hr.1] using hIcc (Ioc_subset_Icc_self hr)

/-! ### 3. Scaled Bregman Radius Monotonicity and Equality Characterization -/

/-- Pullback identity for the scaled Bregman radius on $[0, a]$ ($0 < a \le 1$):
$a^{-1} \mathfrak{D}_U(a x, a y) = \mathfrak{D}_{U_1^{a^{-1}}}(x, y)$. -/
theorem inv_mul_bregmanRadiusOn_eq_bregmanRadius {U : ℝ → ℝ} (hU : IsRegularBregmanGen U)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    a⁻¹ * bregmanRadiusOn a U x y = bregmanRadius (domainScaledGen U 1 a⁻¹) x y := by
  let U_a := domainScaledGen U 1 a⁻¹
  have hU_a := isRegularBregmanGen_domainScaledGen_of_one_le (isRegularBregmanGenOn_one_iff.mpr hU)
    ((one_le_inv₀ ha).mpr ha1)
  have himg : ((fun Q ↦ planBregmanOnReal a U Q (a • prodPlan x y)) ''
        transportPlans (a • x) (a • y)) =
      (fun d ↦ a * d) ''
        ((fun P ↦ planBregmanReal U_a P (prodPlan x y)) '' transportPlans x y) := by
    ext y0
    simp only [mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      rw [transportPlans_smul ha] at hQ
      obtain ⟨P, hP, rfl⟩ := hQ
      refine ⟨P, hP, ?_⟩
      have hinv := planBregmanOnReal_inv_mul_eq hU ha ha1 hx hy P
      rw [← hinv, mul_inv_cancel_left₀ ha.ne']
    · rintro ⟨P, hP, rfl⟩
      have haP : a • P ∈ transportPlans (a • x) (a • y) := by
        rw [transportPlans_smul ha]; exact Set.smul_mem_smul_set hP
      refine ⟨a • P, haP, ?_⟩
      have hinv := planBregmanOnReal_inv_mul_eq hU ha ha1 hx hy P
      rw [← hinv, mul_inv_cancel_left₀ ha.ne']
  have hne : ((fun P ↦ planBregmanReal U_a P (prodPlan x y)) '' transportPlans x y).Nonempty :=
    ⟨planBregmanReal U_a (prodPlan x y) (prodPlan x y), prodPlan x y,
      prodPlan_mem_transportPlans hx hy, rfl⟩
  have hbdd := bddAbove_planBregmanReal_image hU_a.isBregmanGen y hx
  have hbdd' : BddAbove ((fun d ↦ a * d) ''
      ((fun P ↦ planBregmanReal U_a P (prodPlan x y)) '' transportPlans x y)) := by
    rcases hbdd with ⟨M, hM⟩
    exact ⟨a * M, by rintro _ ⟨d, hd, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hd) ha.le⟩
  have h_eq_mul : bregmanRadiusOn a U x y = a * bregmanRadius U_a x y := by
    rw [bregmanRadiusOn_def, bregmanRadius_def, himg]
    refine le_antisymm (csSup_le (hne.image _) ?_) ?_
    · rintro _ ⟨d, hd, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd hd) ha.le
    · have hle : sSup ((fun P ↦ planBregmanReal U_a P (prodPlan x y)) '' transportPlans x y) ≤
          a⁻¹ * sSup ((fun d ↦ a * d) ''
            ((fun P ↦ planBregmanReal U_a P (prodPlan x y)) '' transportPlans x y)) := by
        refine csSup_le hne fun d hd ↦ ?_
        have hd' := le_csSup hbdd' (mem_image_of_mem (fun z ↦ a * z) hd)
        rw [inv_mul_eq_div, le_div_iff₀' ha]
        linarith
      rw [inv_mul_eq_div, le_div_iff₀' ha] at hle
      linarith
  rw [h_eq_mul, inv_mul_cancel_left₀ ha.ne']

private lemma iteratedDeriv_two_domainScaled_sub_nonneg {U : ℝ → ℝ} (hU : IsRegularBregmanGen U)
    {a_t a : ℝ} (ha_t : 0 < a_t) (hle : a_t ≤ a) (ha1 : a ≤ 1) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    0 ≤ iteratedDeriv 2 (domainScaledGen U 1 a⁻¹) r -
      iteratedDeriv 2 (domainScaledGen U 1 a_t⁻¹) r := by
  have ha_pos : 0 < a := ha_t.trans_le hle
  have ha_t1 : a_t ≤ 1 := hle.trans ha1
  have h1 := iteratedDeriv_two_domainScaledGen zero_lt_one (inv_pos.mpr ha_pos)
    hU.2.2.1 ⟨hr.1, hr.2.trans_le ((one_le_inv₀ ha_pos).mpr ha1)⟩
  have h2 := iteratedDeriv_two_domainScaledGen zero_lt_one (inv_pos.mpr ha_t)
    hU.2.2.1 ⟨hr.1, hr.2.trans_le ((one_le_inv₀ ha_t).mpr ha_t1)⟩
  rw [h1, h2, inv_inv, inv_inv, mul_one, mul_one]
  have ha_r_Ioo : a * r ∈ Ioo 0 1 := ⟨mul_pos ha_pos hr.1,
    (mul_lt_of_lt_one_right ha_pos hr.2).trans_le ha1⟩
  have ha_tr_Ioo : a_t * r ∈ Ioo 0 1 := ⟨mul_pos ha_t hr.1,
    (mul_lt_of_lt_one_right ha_t hr.2).trans_le ha_t1⟩
  have hmono := hU.2.2.2.2.2 ha_tr_Ioo ha_r_Ioo (mul_le_mul_of_nonneg_right hle hr.1.le)
  have hdiv_r : (a_t * r) * iteratedDeriv 2 U (a_t * r) * r⁻¹ ≤
      (a * r) * iteratedDeriv 2 U (a * r) * r⁻¹ :=
    mul_le_mul_of_nonneg_right hmono (inv_nonneg.mpr hr.1.le)
  have hr_ne : r ≠ 0 := hr.1.ne'
  have hle1 : (a_t * r) * iteratedDeriv 2 U (a_t * r) * r⁻¹ =
      a_t * iteratedDeriv 2 U (a_t * r) := by field_simp [hr_ne]
  have hle2 : (a * r) * iteratedDeriv 2 U (a * r) * r⁻¹ =
      a * iteratedDeriv 2 U (a * r) := by field_simp [hr_ne]
  linarith

private lemma isRegularBregmanGen_domainScaledGen_inv {U : ℝ → ℝ} (hU : IsRegularBregmanGen U)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    IsRegularBregmanGen (domainScaledGen U 1 c⁻¹) :=
  isRegularBregmanGen_domainScaledGen_of_one_le (isRegularBregmanGenOn_one_iff.mpr hU)
    ((one_le_inv₀ hc0).mpr hc1)

private lemma scalarBregmanReal_domainScaled_sub_nonneg_and_pos {U : ℝ → ℝ}
    (hU : IsRegularBregmanGen U) {a_t a : ℝ} (ha_t : 0 < a_t) (hle : a_t ≤ a) (ha1 : a ≤ 1)
    {r r₀ : ℝ} (hr : r ∈ Icc 0 1) (hr₀ : r₀ ∈ Ioc 0 1) :
    let U_t := domainScaledGen U 1 a_t⁻¹
    let U_a := domainScaledGen U 1 a⁻¹
    0 ≤ scalarBregmanReal U_a r r₀ - scalarBregmanReal U_t r r₀ ∧
      (∀ {u v : ℝ}, r₀ ∈ Ioo u v → Ioo u v ⊆ Ioo 0 1 →
        (∀ s ∈ Ioo u v, 0 < iteratedDeriv 2 U_a s - iteratedDeriv 2 U_t s) →
        r ≠ r₀ → 0 < scalarBregmanReal U_a r r₀ - scalarBregmanReal U_t r r₀) := by
  have ha_pos : 0 < a := ha_t.trans_le hle
  have ha_t1 : a_t ≤ 1 := hle.trans ha1
  let U_t := domainScaledGen U 1 a_t⁻¹
  let U_a := domainScaledGen U 1 a⁻¹
  have hU_t := isRegularBregmanGen_domainScaledGen_inv hU ha_t ha_t1
  have hU_a := isRegularBregmanGen_domainScaledGen_inv hU ha_pos ha1
  let G : ℝ → ℝ := fun t ↦ scalarBregmanReal U_a t r₀ - scalarBregmanReal U_t t r₀
  let G1 : ℝ → ℝ :=
    fun t ↦ (unitDeriv U_a t - unitDeriv U_a r₀) - (unitDeriv U_t t - unitDeriv U_t r₀)
  have hG0 : G r₀ = 0 := by simp [G, scalarBregmanReal_def]
  have hG10 : G1 r₀ = 0 := by simp [G1]
  have hG_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G1 t) t := fun t ht ↦ by
    have hd_a := hasDerivAt_self_Ioo_kl hU_a.2.2.1 ht
    have hd_t := hasDerivAt_self_Ioo_kl hU_t.2.2.1 ht
    have hd1 := (hd_a.sub_const (U_a r₀)).sub
      (((hasDerivAt_id t).sub_const r₀).mul_const (unitDeriv U_a r₀))
    have hd2 := (hd_t.sub_const (U_t r₀)).sub
      (((hasDerivAt_id t).sub_const r₀).mul_const (unitDeriv U_t r₀))
    have hdG := hd1.fun_sub hd2
    rw [← unitDeriv_eq_deriv_of_mem_Ioo ht, ← unitDeriv_eq_deriv_of_mem_Ioo ht] at hdG
    convert hdG using 1
    · ext x; simp [G, scalarBregmanReal_def]; rfl
    · dsimp only [G1]; ring
  have hG1_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt G1 (iteratedDeriv 2 U_a t - iteratedDeriv 2 U_t t) t := fun t ht ↦ by
    have hev_a : unitDeriv U_a =ᶠ[𝓝 t] deriv U_a :=
      Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦ unitDeriv_eq_deriv_of_mem_Ioo hs
    have hev_t : unitDeriv U_t =ᶠ[𝓝 t] deriv U_t :=
      Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦ unitDeriv_eq_deriv_of_mem_Ioo hs
    have ha2 := (hasDerivAt_deriv_Ioo_kl hU_a.2.2.1 ht).congr_of_eventuallyEq hev_a
    have ht2 := (hasDerivAt_deriv_Ioo_kl hU_t.2.2.1 ht).congr_of_eventuallyEq hev_t
    exact (ha2.sub_const _).fun_sub (ht2.sub_const _)
  have hG1_cont : ContinuousOn G1 (Ioc 0 1) :=
    ((hU_a.isBregmanGen.continuousOn_unitDeriv.sub continuousOn_const).sub
      (hU_t.isBregmanGen.continuousOn_unitDeriv.sub continuousOn_const))
  have hG1_mono : MonotoneOn G1 (Ioc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) hG1_cont
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        exact (hG1_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        rw [(hG1_deriv t ht).deriv]
        exact iteratedDeriv_two_domainScaled_sub_nonneg hU ha_t hle ha1 ht)
  have hG_cont : ContinuousOn G (Icc 0 1) :=
    (continuousOn_scalarBregmanReal_left hU_a.isBregmanGen _).sub
      (continuousOn_scalarBregmanReal_left hU_t.isBregmanGen _)
  have hG_anti_left : AntitoneOn G (Icc 0 r₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r₀)
      (hG_cont.mono fun t ht ↦ ⟨ht.1, ht.2.trans hr₀.2⟩)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hG_deriv t ⟨ht.1, ht.2.trans_le hr₀.2⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht1 : t ∈ Ioo 0 1 := ⟨ht.1, ht.2.trans_le hr₀.2⟩
        rw [(hG_deriv t ht1).deriv]
        have hm := hG1_mono ⟨ht1.1, ht1.2.le⟩ hr₀ ht.2.le
        linarith)
  have hG_mono_right : MonotoneOn G (Icc r₀ 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc r₀ 1)
      (hG_cont.mono fun t ht ↦ ⟨hr₀.1.le.trans ht.1, ht.2⟩)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hG_deriv t ⟨hr₀.1.trans ht.1, ht.2⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht1 : t ∈ Ioo 0 1 := ⟨hr₀.1.trans ht.1, ht.2⟩
        rw [(hG_deriv t ht1).deriv]
        have hm := hG1_mono hr₀ ⟨ht1.1, ht1.2.le⟩ ht.1.le
        linarith)
  refine ⟨?_, fun {u v} hr₀_uv huv_sub hpos_uv hne ↦ ?_⟩
  · rcases le_total r r₀ with hle_r | hge_r
    · rw [← hG0]
      exact hG_anti_left ⟨hr.1, hle_r⟩ ⟨hr₀.1.le, le_rfl⟩ hle_r
    · rw [← hG0]
      exact hG_mono_right ⟨le_rfl, hr₀.2⟩ ⟨hge_r, hr.2⟩ hge_r
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · let m := max r ((u + r₀) / 2)
      have hm_r : r ≤ m := le_max_left _ _
      have hm_lt : m < r₀ := max_lt hlt (by linarith [hr₀_uv.1])
      have hm_mem : m ∈ Icc 0 r₀ := ⟨hr.1.trans hm_r, hm_lt.le⟩
      have hm_uv : ∀ s ∈ Icc m r₀, s ∈ Ioo u v := fun s hs ↦
        ⟨lt_of_lt_of_le (by linarith [hr₀_uv.1]) ((le_max_right r ((u + r₀) / 2)).trans hs.1),
          hs.2.trans_lt hr₀_uv.2⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G G1 hm_lt
        (hG_cont.mono fun s hs ↦ ⟨hr.1.trans (hm_r.trans hs.1), hs.2.trans hr₀.2⟩)
        fun s hs ↦ hG_deriv s (huv_sub (hm_uv s (Ioo_subset_Icc_self hs)))
      obtain ⟨d, hd_mem, hd_eq⟩ := exists_hasDerivAt_eq_slope G1
        (fun s ↦ iteratedDeriv 2 U_a s - iteratedDeriv 2 U_t s) hc_mem.2
        (hG1_cont.mono fun s hs ↦
          ⟨(huv_sub (hm_uv s ⟨hc_mem.1.le.trans hs.1, hs.2⟩)).1,
            (huv_sub (hm_uv s ⟨hc_mem.1.le.trans hs.1, hs.2⟩)).2.le⟩)
        fun s hs ↦ hG1_deriv s
          (huv_sub (hm_uv s ⟨hc_mem.1.le.trans hs.1.le, hs.2.le⟩))
      have hd_uv : d ∈ Ioo u v := hm_uv d ⟨(hc_mem.1.trans hd_mem.1).le, hd_mem.2.le⟩
      have hd_pos := hpos_uv d hd_uv
      rw [hd_eq, hG10, zero_sub, div_pos_iff] at hd_pos
      have hG1c_neg : G1 c < 0 := by
        rcases hd_pos with ⟨hc1, _⟩ | ⟨_, hc2⟩
        · linarith
        · linarith [hc_mem.2]
      rw [hc_eq, hG0, zero_sub] at hG1c_neg
      have hGm_pos : 0 < G m := by
        have hm0 : 0 < r₀ - m := sub_pos.mpr hm_lt
        rw [div_lt_iff₀' hm0] at hG1c_neg
        linarith
      exact hGm_pos.trans_le (hG_anti_left ⟨hr.1, hlt.le⟩ hm_mem hm_r)
    · let m := min r ((r₀ + v) / 2)
      have hm_gt : r₀ < m := lt_min hgt (by linarith [hr₀_uv.2])
      have hm_r : m ≤ r := min_le_left _ _
      have hm_mem : m ∈ Icc r₀ 1 := ⟨hm_gt.le, hm_r.trans hr.2⟩
      have hm_uv : ∀ s ∈ Icc r₀ m, s ∈ Ioo u v := fun s hs ↦
        ⟨hr₀_uv.1.trans_le hs.1,
          lt_of_le_of_lt (hs.2.trans (min_le_right r ((r₀ + v) / 2))) (by linarith [hr₀_uv.2])⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G G1 hm_gt
        (hG_cont.mono fun s hs ↦ ⟨hr₀.1.le.trans hs.1, hs.2.trans (hm_r.trans hr.2)⟩)
        fun s hs ↦ hG_deriv s (huv_sub (hm_uv s (Ioo_subset_Icc_self hs)))
      obtain ⟨d, hd_mem, hd_eq⟩ := exists_hasDerivAt_eq_slope G1
        (fun s ↦ iteratedDeriv 2 U_a s - iteratedDeriv 2 U_t s) hc_mem.1
        (hG1_cont.mono fun s hs ↦
          ⟨(huv_sub (hm_uv s ⟨hs.1, hs.2.trans hc_mem.2.le⟩)).1,
            (huv_sub (hm_uv s ⟨hs.1, hs.2.trans hc_mem.2.le⟩)).2.le⟩)
        fun s hs ↦ hG1_deriv s
          (huv_sub (hm_uv s ⟨hs.1.le, hs.2.le.trans hc_mem.2.le⟩))
      have hd_uv : d ∈ Ioo u v := hm_uv d ⟨hd_mem.1.le, (hd_mem.2.trans hc_mem.2).le⟩
      have hd_pos := hpos_uv d hd_uv
      rw [hd_eq, hG10, sub_zero, div_pos_iff] at hd_pos
      have hG1c_pos : 0 < G1 c := by
        rcases hd_pos with ⟨hc1, _⟩ | ⟨_, hc2⟩
        · exact hc1
        · linarith [hc_mem.1]
      rw [hc_eq, hG0, sub_zero, div_pos_iff] at hG1c_pos
      have hGm_pos : 0 < G m := by
        rcases hG1c_pos with ⟨hg, _⟩ | ⟨_, hm0⟩
        · exact hg
        · linarith
      exact hGm_pos.trans_le (hG_mono_right hm_mem ⟨hgt.le, hr.2⟩ hm_r)

/-- **Scaled Bregman Radius Monotonicity**: for a regular Bregman generator $U$, $0 < \widetilde{a}
\le a \le 1$, $x \in \mathcal{P}_I$, and $y \in \mathcal{P}_J$,
$\widetilde{a}^{-1} \mathfrak{D}_U(\widetilde{a} x, \widetilde{a} y) \le
a^{-1} \mathfrak{D}_U(a x, a y)$. -/
theorem inv_mul_bregmanRadiusOn_le {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {a_t a : ℝ}
    (ha_t : 0 < a_t) (hle : a_t ≤ a) (ha1 : a ≤ 1) {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    a_t⁻¹ * bregmanRadiusOn a_t U x y ≤ a⁻¹ * bregmanRadiusOn a U x y := by
  have ha_pos : 0 < a := ha_t.trans_le hle
  have ha_t1 : a_t ≤ 1 := hle.trans ha1
  let U_t := domainScaledGen U 1 a_t⁻¹
  let U_a := domainScaledGen U 1 a⁻¹
  have hU_t := isRegularBregmanGen_domainScaledGen_inv hU ha_t ha_t1
  have hU_a := isRegularBregmanGen_domainScaledGen_inv hU ha_pos ha1
  rw [inv_mul_bregmanRadiusOn_eq_bregmanRadius hU ha_t ha_t1 hx hy,
    inv_mul_bregmanRadiusOn_eq_bregmanRadius hU ha_pos ha1 hx hy, bregmanRadius_def]
  have hne : ((fun P ↦ planBregmanReal U_t P (prodPlan x y)) '' transportPlans x y).Nonempty :=
    ⟨planBregmanReal U_t (prodPlan x y) (prodPlan x y), prodPlan x y,
      prodPlan_mem_transportPlans hx hy, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨P, hP, rfl⟩
  have hpt : planBregmanReal U_t P (prodPlan x y) ≤ planBregmanReal U_a P (prodPlan x y) := by
    rw [planBregmanReal_def, planBregmanReal_def]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hxy0
    · exact le_rfl
    · have hQ_Icc := entry_mem_Icc_of_mem_transportPlans hx
        (prodPlan_mem_transportPlans hx hy) i j
      have hle_sc := (scalarBregmanReal_domainScaled_sub_nonneg_and_pos hU ha_t hle ha1
        (entry_mem_Icc_of_mem_transportPlans hx hP i j)
        ⟨hQ_Icc.1.lt_of_ne (Ne.symm hxy0), hQ_Icc.2⟩).1
      change 0 ≤ scalarBregmanReal U_a (P i j) (prodPlan x y i j) -
        scalarBregmanReal U_t (P i j) (prodPlan x y i j) at hle_sc
      linarith
  exact hpt.trans (planBregmanReal_le_bregmanRadius hU_a.isBregmanGen hx hP)

/-- Equality sufficiency for `inv_mul_bregmanRadiusOn_le`: if $U$ agrees with an affine
transformation of $U_o$ on $[0, a]$, then
$\widetilde{a}^{-1} \mathfrak{D}_U(\widetilde{a} x, \widetilde{a} y) =
a^{-1} \mathfrak{D}_U(a x, a y)$ for all $0 < \widetilde{a} \le a \le 1$,
$x \in \mathcal{P}_I$, and $y \in \mathcal{P}_J$. -/
theorem inv_mul_bregmanRadiusOn_eq_of_eqOn_klUnitGen {U : ℝ → ℝ} (hU : IsRegularBregmanGen U)
    {a_t a : ℝ} (ha_t : 0 < a_t) (hle : a_t ≤ a) (ha1 : a ≤ 1)
    (hkl : ∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn U (affineGen klUnitGen l μ₀ μ₁) (Icc 0 a))
    {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    a_t⁻¹ * bregmanRadiusOn a_t U x y = a⁻¹ * bregmanRadiusOn a U x y := by
  obtain ⟨l, hl, μ₀, μ₁, hIcc⟩ := hkl
  have ha_pos : 0 < a := ha_t.trans_le hle
  have hrad_c : ∀ {c : ℝ}, 0 < c → c ≤ a →
      bregmanRadius (domainScaledGen U 1 c⁻¹) x y = l * bregmanRadius klUnitGen x y := by
    intro c hc hca
    let Uc := domainScaledGen U 1 c⁻¹
    let Vc := affineGen klUnitGen l (c⁻¹ * μ₀) (μ₁ + l * Real.log c)
    have heq_Icc : EqOn Uc Vc (Icc 0 1) := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hrpos
      · have h0 := hIcc ⟨le_rfl, ha_pos.le⟩
        simp only [Uc, Vc, domainScaledGen_def, inv_one, inv_inv, mul_zero,
          affineGen_def, klUnitGen_zero] at h0 ⊢
        rw [h0]
        ring
      · have hcr : c * r ∈ Icc 0 a := ⟨mul_nonneg hc.le hr.1,
          (mul_le_of_le_one_right hc.le hr.2).trans hca⟩
        have hcr_pos : 0 < c * r := mul_pos hc hrpos
        have hval := hIcc hcr
        simp only [Uc, Vc, domainScaledGen_def, inv_one, mul_one, inv_inv, affineGen_def,
          klUnitGen_of_pos hcr_pos, klUnitGen_of_pos hrpos] at hval ⊢
        rw [hval, Real.log_mul hc.ne' hrpos.ne']
        field_simp [hc.ne']
        ring
    have hD_eq : ∀ P ∈ transportPlans x y, planBregmanReal Uc P (prodPlan x y) =
        l * planBregmanReal klUnitGen P (prodPlan x y) := fun P hP ↦ by
      have hplan_vc : planBregmanReal Uc P (prodPlan x y) =
          planBregmanReal Vc P (prodPlan x y) := by
        rw [planBregmanReal_def, planBregmanReal_def]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hxy0
        · rfl
        · have hP_Icc := entry_mem_Icc_of_mem_transportPlans hx hP i j
          have hQ_Icc := entry_mem_Icc_of_mem_transportPlans hx
            (prodPlan_mem_transportPlans hx hy) i j
          have hr₀_Ioc : prodPlan x y i j ∈ Ioc 0 1 :=
            ⟨hQ_Icc.1.lt_of_ne (Ne.symm hxy0), hQ_Icc.2⟩
          have hd_eq : unitDeriv Uc (prodPlan x y i j) = unitDeriv Vc (prodPlan x y i j) := by
            rw [unitDeriv_def, unitDeriv_def]
            exact derivWithin_congr (fun _ ht ↦ heq_Icc (Ioc_subset_Icc_self ht))
              (heq_Icc (Ioc_subset_Icc_self hr₀_Ioc))
          rw [scalarBregmanReal_def, scalarBregmanReal_def, hd_eq,
            heq_Icc hP_Icc, heq_Icc hQ_Icc]
      rw [hplan_vc]
      exact planBregmanReal_affineGen isRegularBregmanGen_klUnitGen.isBregmanGen
        l (c⁻¹ * μ₀) (μ₁ + l * Real.log c) hx hy P
    have himg : ((fun P ↦ planBregmanReal Uc P (prodPlan x y)) '' transportPlans x y) =
        (fun t ↦ l * t) ''
          ((fun P ↦ planBregmanReal klUnitGen P (prodPlan x y)) '' transportPlans x y) := by
      ext t
      simp only [mem_image, exists_exists_and_eq_and]
      refine exists_congr fun P ↦ and_congr_right fun hP ↦ ?_
      rw [hD_eq P hP, eq_comm]
    have hne :
        ((fun P ↦ planBregmanReal klUnitGen P (prodPlan x y)) '' transportPlans x y).Nonempty :=
      ⟨_, ⟨prodPlan x y, prodPlan_mem_transportPlans hx hy, rfl⟩⟩
    have hbdd := bddAbove_planBregmanReal_image isRegularBregmanGen_klUnitGen.isBregmanGen y hx
    have hbdd' : BddAbove ((fun t ↦ l * t) ''
        ((fun P ↦ planBregmanReal klUnitGen P (prodPlan x y)) '' transportPlans x y)) := by
      rcases hbdd with ⟨M, hM⟩
      exact ⟨l * M, by rintro _ ⟨t, ht, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ht) hl.le⟩
    rw [bregmanRadius_def, bregmanRadius_def, himg]
    refine le_antisymm (csSup_le (hne.image _) ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ht) hl.le
    · have hle : sSup ((fun P ↦ planBregmanReal klUnitGen P (prodPlan x y)) '' transportPlans x y) ≤
          l⁻¹ * sSup ((fun t ↦ l * t) ''
            ((fun P ↦ planBregmanReal klUnitGen P (prodPlan x y)) '' transportPlans x y)) := by
        refine csSup_le hne fun t ht ↦ ?_
        have ht' := le_csSup hbdd' (mem_image_of_mem (fun s ↦ l * s) ht)
        rw [inv_mul_eq_div, le_div_iff₀' hl]
        linarith
      rw [inv_mul_eq_div, le_div_iff₀' hl] at hle
      linarith
  rw [inv_mul_bregmanRadiusOn_eq_bregmanRadius hU ha_t (hle.trans ha1) hx hy,
    inv_mul_bregmanRadiusOn_eq_bregmanRadius hU ha_pos ha1 hx hy,
    hrad_c ha_t hle, hrad_c ha_pos le_rfl]

private noncomputable def twoPointSimplex (I : ℕ) (p : ℝ) : Fin I → ℝ :=
  fun i ↦ if i.1 = 0 then p else if i.1 = 1 then 1 - p else 0

private lemma twoPointSimplex_mem_probSimplex {I : ℕ} (hI : 2 ≤ I) {p : ℝ} (hp : p ∈ Icc 0 1) :
    twoPointSimplex I p ∈ probSimplex I := by
  let i0 : Fin I := ⟨0, by omega⟩
  let i1 : Fin I := ⟨1, by omega⟩
  refine ⟨fun i ↦ ?_, ?_⟩
  · dsimp only [twoPointSimplex]
    split_ifs with h0 h1
    · exact hp.1
    · exact sub_nonneg.mpr hp.2
    · exact le_rfl
  · rw [Finset.sum_eq_add i0 i1
      (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)
      (fun i _ hi ↦ by
        have hv0 : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
        have hv1 : i.1 ≠ 1 := fun h ↦ hi.2 (Fin.ext h)
        simp [twoPointSimplex, hv0, hv1]) (by simp) (by simp)]
    simp [twoPointSimplex, i0, i1]

private noncomputable def twoPointPerturbedPlan (I J : ℕ) (p δ : ℝ) : Matrix (Fin I) (Fin J) ℝ :=
  fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then p ^ 2 - δ
    else if i.1 = 0 ∧ j.1 = 1 then p * (1 - p) + δ
    else if i.1 = 1 ∧ j.1 = 0 then (1 - p) * p + δ
    else if i.1 = 1 ∧ j.1 = 1 then (1 - p) ^ 2 - δ
    else 0

private lemma twoPointPerturbedPlan_mem_transportPlans {I J : ℕ} (hI : 2 ≤ I) (hJ : 2 ≤ J)
    {p δ : ℝ} (hp : p ∈ Ioo 0 1) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ p ^ 2) (hδ2 : δ ≤ (1 - p) ^ 2) :
    twoPointPerturbedPlan I J p δ ∈
      transportPlans (twoPointSimplex I p) (twoPointSimplex J p) := by
  let i0 : Fin I := ⟨0, by omega⟩
  let i1 : Fin I := ⟨1, by omega⟩
  let j0 : Fin J := ⟨0, by omega⟩
  let j1 : Fin J := ⟨1, by omega⟩
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hprod : 0 ≤ p * (1 - p) := mul_nonneg hp.1.le h1p.le
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · dsimp only [twoPointPerturbedPlan]
    split_ifs <;> linarith
  · rw [Finset.sum_eq_add j0 j1
      (by intro h; have := congrArg Fin.val h; dsimp [j0, j1] at this; omega)
      (fun j _ hj ↦ by
        have hv0 : j.1 ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
        have hv1 : j.1 ≠ 1 := fun h ↦ hj.2 (Fin.ext h)
        simp [twoPointPerturbedPlan, hv0, hv1]) (by simp) (by simp)]
    dsimp only [twoPointPerturbedPlan, twoPointSimplex, j0, j1]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, and_true, one_ne_zero, and_false, ↓reduceIte]
      ring
    · by_cases hi1 : i.1 = 1
      · simp only [hi1, one_ne_zero, false_and, and_true, and_false, ↓reduceIte]
        ring
      · simp [hi0, hi1]
  · rw [Finset.sum_eq_add i0 i1
      (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)
      (fun i _ hi ↦ by
        have hv0 : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
        have hv1 : i.1 ≠ 1 := fun h ↦ hi.2 (Fin.ext h)
        simp [twoPointPerturbedPlan, hv0, hv1]) (by simp) (by simp)]
    dsimp only [twoPointPerturbedPlan, twoPointSimplex, i0, i1]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, and_true, one_ne_zero, one_ne_zero.symm, false_and, ↓reduceIte]
      ring
    · by_cases hj1 : j.1 = 1
      · simp only [hj1, and_true, one_ne_zero, and_false, ↓reduceIte]
        ring
      · simp [hj0, hj1]

private lemma eq_prodPlan_of_twoPointSimplex_zero_zero_eq {I J : ℕ} (hI : 2 ≤ I) (hJ : 2 ≤ J)
    {p : ℝ} (_hp : p ∈ Ioo 0 1) {P : Matrix (Fin I) (Fin J) ℝ}
    (hP : P ∈ transportPlans (twoPointSimplex I p) (twoPointSimplex J p))
    (h00 : P ⟨0, by omega⟩ ⟨0, by omega⟩ =
      prodPlan (twoPointSimplex I p) (twoPointSimplex J p) ⟨0, by omega⟩ ⟨0, by omega⟩) :
    P = prodPlan (twoPointSimplex I p) (twoPointSimplex J p) := by
  let x := twoPointSimplex I p
  let y := twoPointSimplex J p
  let i0 : Fin I := ⟨0, by omega⟩
  let i1 : Fin I := ⟨1, by omega⟩
  let j0 : Fin J := ⟨0, by omega⟩
  let j1 : Fin J := ⟨1, by omega⟩
  have hzero_i : ∀ i : Fin I, i ≠ i0 → i ≠ i1 → ∀ j : Fin J, P i j = 0 := by
    intro i hi0 hi1 j
    have hv0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    have hv1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
    have hle := (entry_le_marginals_of_mem_transportPlans hP i j).1
    have hxi : x i = 0 := by simp [x, twoPointSimplex, hv0, hv1]
    linarith [hP.1 i j]
  have hzero_j : ∀ i : Fin I, ∀ j : Fin J, j ≠ j0 → j ≠ j1 → P i j = 0 := by
    intro i j hj0 hj1
    have hv0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    have hv1 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
    have hle := (entry_le_marginals_of_mem_transportPlans hP i j).2
    have hyj : y j = 0 := by simp [y, twoPointSimplex, hv0, hv1]
    linarith [hP.1 i j]
  have hrow0 : P i0 j0 + P i0 j1 = p := by
    have hr := hP.2.1 i0
    rw [Finset.sum_eq_add j0 j1
      (by intro h; have := congrArg Fin.val h; dsimp [j0, j1] at this; omega)
      (fun j _ hj ↦ hzero_j i0 j hj.1 hj.2) (by simp) (by simp)] at hr
    simpa [x, twoPointSimplex, i0] using hr
  have hcol0 : P i0 j0 + P i1 j0 = p := by
    have hc := hP.2.2 j0
    rw [Finset.sum_eq_add i0 i1
      (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega)
      (fun i _ hi ↦ hzero_i i hi.1 hi.2 j0) (by simp) (by simp)] at hc
    simpa [y, twoPointSimplex, j0] using hc
  have hrow1 : P i1 j0 + P i1 j1 = 1 - p := by
    have hr := hP.2.1 i1
    rw [Finset.sum_eq_add j0 j1
      (by intro h; have := congrArg Fin.val h; dsimp [j0, j1] at this; omega)
      (fun j _ hj ↦ hzero_j i1 j hj.1 hj.2) (by simp) (by simp)] at hr
    simpa [x, twoPointSimplex, i1] using hr
  have h00' : P i0 j0 = p * p := by
    simpa [prodPlan_def, x, y, twoPointSimplex, i0, j0] using h00
  ext i j
  by_cases hi0 : i = i0
  · subst hi0
    by_cases hj0 : j = j0
    · subst hj0; exact h00
    · by_cases hj1 : j = j1
      · subst hj1
        simp only [prodPlan_def, Matrix.of_apply, twoPointSimplex, i0, j1, ↓reduceIte, one_ne_zero]
        linarith
      · rw [hzero_j i0 j hj0 hj1]
        have hv0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have hv1 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
        simp [twoPointSimplex, hv0, hv1]
  · by_cases hi1 : i = i1
    · subst hi1
      by_cases hj0 : j = j0
      · subst hj0
        simp only [prodPlan_def, Matrix.of_apply, twoPointSimplex, i1, j0, ↓reduceIte,
          one_ne_zero]
        linarith
      · by_cases hj1 : j = j1
        · subst hj1
          simp only [prodPlan_def, Matrix.of_apply, twoPointSimplex, i1, j1, ↓reduceIte,
            one_ne_zero]
          linarith
        · rw [hzero_j i1 j hj0 hj1]
          have hv0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have hv1 : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
          simp [twoPointSimplex, hv0, hv1]
    · rw [hzero_i i hi0 hi1 j]
      have hv0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have hv1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
      simp [twoPointSimplex, hv0, hv1]

/-- **Universal Equality Characterization for Scaled Bregman Radius**: for a regular Bregman
generator $U$, $0 < \widetilde{a} < a \le 1$, and dimensions $I, J \ge 2$, the scaled Bregman
radii satisfy $\widetilde{a}^{-1} \mathfrak{D}_U(\widetilde{a} x, \widetilde{a} y) =
a^{-1} \mathfrak{D}_U(a x, a y)$ for all $(x, y) \in \mathcal{P}_I \times \mathcal{P}_J$ if and
only if $U$ agrees with an affine transformation of $U_o$ on $[0, a]$. -/
theorem inv_mul_bregmanRadiusOn_forall_eq_iff_klUnitGen {U : ℝ → ℝ} (hU : IsRegularBregmanGen U)
    {a_t a : ℝ} (ha_t : 0 < a_t) (ha : a_t < a) (ha1 : a ≤ 1) {I J : ℕ} (hI : 2 ≤ I) (hJ : 2 ≤ J) :
    (∀ {x : Fin I → ℝ} {y : Fin J → ℝ}, x ∈ probSimplex I → y ∈ probSimplex J →
      a_t⁻¹ * bregmanRadiusOn a_t U x y = a⁻¹ * bregmanRadiusOn a U x y) ↔
      ∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn U (affineGen klUnitGen l μ₀ μ₁) (Icc 0 a) := by
  refine ⟨fun hall ↦ ?_, fun hkl _ _ hx hy ↦
    inv_mul_bregmanRadiusOn_eq_of_eqOn_klUnitGen hU ha_t ha.le ha1 hkl hx hy⟩
  have ha_pos : 0 < a := ha_t.trans ha
  have ha_t1 : a_t ≤ 1 := ha.le.trans ha1
  let U_t := domainScaledGen U 1 a_t⁻¹
  let U_a := domainScaledGen U 1 a⁻¹
  have hU_t := isRegularBregmanGen_domainScaledGen_inv hU ha_t ha_t1
  have hU_a := isRegularBregmanGen_domainScaledGen_inv hU ha_pos ha1
  let θ := a_t * a⁻¹
  have hθ_pos : 0 < θ := mul_pos ha_t (inv_pos.mpr ha_pos)
  have hθ_lt : θ < 1 := by
    dsimp only [θ]
    rw [← div_eq_mul_inv, div_lt_one ha_pos]
    exact ha
  have h2_eq : ∀ s ∈ Ioo (0 : ℝ) 1, iteratedDeriv 2 U_a s = iteratedDeriv 2 U_t s := by
    intro s₀ hs₀
    by_contra hne
    have hge := iteratedDeriv_two_domainScaled_sub_nonneg hU ha_t ha.le ha1 hs₀
    have hpos0 : 0 < iteratedDeriv 2 U_a s₀ - iteratedDeriv 2 U_t s₀ :=
      lt_of_le_of_ne hge (sub_ne_zero.mpr hne).symm
    have hcont : ContinuousOn (fun s ↦ iteratedDeriv 2 U_a s - iteratedDeriv 2 U_t s) (Ioo 0 1) :=
      (continuousOn_iteratedDeriv_Ioo_kl hU_a.2.2.1 (by omega : 2 ≤ 2)).sub
        (continuousOn_iteratedDeriv_Ioo_kl hU_t.2.2.1 (by omega : 2 ≤ 2))
    have hnhds : ∀ᶠ s in 𝓝 s₀, 0 < iteratedDeriv 2 U_a s - iteratedDeriv 2 U_t s :=
      (hcont.continuousAt (isOpen_Ioo.mem_nhds hs₀)).eventually (lt_mem_nhds hpos0)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let u := max 0 (s₀ - ε / 2)
    let v := min 1 (s₀ + ε / 2)
    have hu_lt : u < s₀ := max_lt hs₀.1 (by linarith)
    have hv_gt : s₀ < v := lt_min hs₀.2 (by linarith)
    have huv_sub : Ioo u v ⊆ Ioo 0 1 := fun s hs ↦
      ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have huv_pos : ∀ s ∈ Ioo u v, 0 < iteratedDeriv 2 U_a s - iteratedDeriv 2 U_t s := fun s hs ↦
      hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 := lt_of_le_of_lt (le_max_right _ _) hs.1
        have h2 := lt_of_lt_of_le hs.2 (min_le_right _ _)
        constructor <;> linarith)
    let p := Real.sqrt s₀
    have hp_pos : 0 < p := Real.sqrt_pos.mpr hs₀.1
    have hp_lt : p < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hs₀.1.le hs₀.2
    have hp_sq : p ^ 2 = s₀ := Real.sq_sqrt hs₀.1.le
    let x := twoPointSimplex I p
    let y := twoPointSimplex J p
    have hx := twoPointSimplex_mem_probSimplex hI ⟨hp_pos.le, hp_lt.le⟩
    have hy := twoPointSimplex_mem_probSimplex hJ ⟨hp_pos.le, hp_lt.le⟩
    let δ := min (p ^ 2) ((1 - p) ^ 2) / 2
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt
    have hδ_pos : 0 < δ := half_pos (lt_min (sq_pos_of_pos hp_pos) (sq_pos_of_pos h1p_pos))
    let P0 := twoPointPerturbedPlan I J p δ
    have hP0 : P0 ∈ transportPlans x y := twoPointPerturbedPlan_mem_transportPlans hI hJ
      ⟨hp_pos, hp_lt⟩ hδ_pos.le ((half_le_self (sq_pos_of_pos hp_pos).le).trans'
        (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
      ((half_le_self (sq_pos_of_pos h1p_pos).le).trans'
        (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
    have hP0_ne : P0 ≠ prodPlan x y := by
      intro heq
      have h00 := congrFun (congrFun heq ⟨0, by omega⟩) ⟨0, by omega⟩
      simp only [P0, twoPointPerturbedPlan, and_self, ↓reduceIte, prodPlan_def, Matrix.of_apply,
        x, y, twoPointSimplex] at h00
      linarith [hp_sq]
    obtain ⟨P, hP, hP_max⟩ := (isCompact_transportPlans x y).exists_isMaxOn
      (transportPlans_nonempty hx hy) (continuousOn_planBregmanReal hU_t.isBregmanGen x y hx)
    have hrad_t_eq : bregmanRadius U_t x y = planBregmanReal U_t P (prodPlan x y) := by
      refine le_antisymm
        (csSup_le ⟨_, ⟨prodPlan x y, prodPlan_mem_transportPlans hx hy, rfl⟩⟩ ?_)
        (planBregmanReal_le_bregmanRadius hU_t.isBregmanGen hx hP)
      rintro _ ⟨Q, hQ, rfl⟩
      exact hP_max hQ
    have hrad_t_pos : 0 < bregmanRadius U_t x y := by
      have hnn := planBregmanReal_prodPlan_nonneg hU_t.isBregmanGen hx hy hP0
      have hne0 : planBregmanReal U_t P0 (prodPlan x y) ≠ 0 := fun h0 ↦
        hP0_ne ((planBregmanReal_prodPlan_eq_zero_iff hU_t.isBregmanGen hx hy hP0).mp h0)
      exact (hnn.lt_of_ne (Ne.symm hne0)).trans_le
        (planBregmanReal_le_bregmanRadius hU_t.isBregmanGen hx hP0)
    have hP_ne_prod : P ≠ prodPlan x y := by
      intro heq
      rw [heq, (planBregmanReal_prodPlan_eq_zero_iff hU_t.isBregmanGen hx hy
        (prodPlan_mem_transportPlans hx hy)).mpr rfl] at hrad_t_eq
      linarith
    have hP00_ne : P ⟨0, by omega⟩ ⟨0, by omega⟩ ≠
        prodPlan x y ⟨0, by omega⟩ ⟨0, by omega⟩ := fun h00 ↦
      hP_ne_prod (eq_prodPlan_of_twoPointSimplex_zero_zero_eq hI hJ ⟨hp_pos, hp_lt⟩ hP h00)
    have hprod00 : prodPlan x y ⟨0, by omega⟩ ⟨0, by omega⟩ = s₀ := by
      simp only [prodPlan_def, Matrix.of_apply, x, y, twoPointSimplex, ↓reduceIte]
      nlinarith [hp_sq]
    have hstrict : planBregmanReal U_t P (prodPlan x y) < planBregmanReal U_a P (prodPlan x y) := by
      rw [planBregmanReal_def, planBregmanReal_def]
      refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
        ⟨⟨0, by omega⟩, Finset.mem_univ _, Finset.sum_lt_sum (fun j _ ↦ ?_)
          ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩⟩
      · split_ifs with hxy0
        · exact le_rfl
        · have hQ_Icc := entry_mem_Icc_of_mem_transportPlans hx
            (prodPlan_mem_transportPlans hx hy) i j
          have hle_sc := (scalarBregmanReal_domainScaled_sub_nonneg_and_pos hU ha_t ha.le ha1
            (entry_mem_Icc_of_mem_transportPlans hx hP i j)
            ⟨hQ_Icc.1.lt_of_ne (Ne.symm hxy0), hQ_Icc.2⟩).1
          change 0 ≤ scalarBregmanReal U_a (P i j) (prodPlan x y i j) -
            scalarBregmanReal U_t (P i j) (prodPlan x y i j) at hle_sc
          linarith
      · split_ifs with hxy0
        · exact le_rfl
        · have hQ_Icc := entry_mem_Icc_of_mem_transportPlans hx
            (prodPlan_mem_transportPlans hx hy) ⟨0, by omega⟩ j
          have hle_sc := (scalarBregmanReal_domainScaled_sub_nonneg_and_pos hU ha_t ha.le ha1
            (entry_mem_Icc_of_mem_transportPlans hx hP ⟨0, by omega⟩ j)
            ⟨hQ_Icc.1.lt_of_ne (Ne.symm hxy0), hQ_Icc.2⟩).1
          change 0 ≤ scalarBregmanReal U_a (P ⟨0, by omega⟩ j) (prodPlan x y ⟨0, by omega⟩ j) -
            scalarBregmanReal U_t (P ⟨0, by omega⟩ j) (prodPlan x y ⟨0, by omega⟩ j) at hle_sc
          linarith
      · have hxy0 : prodPlan x y ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
          rw [hprod00]; exact hs₀.1.ne'
        split_ifs with h0
        · exact absurd h0 hxy0
        · have hQ_Icc := entry_mem_Icc_of_mem_transportPlans hx
            (prodPlan_mem_transportPlans hx hy) ⟨0, by omega⟩ ⟨0, by omega⟩
          have hpos_sc := (scalarBregmanReal_domainScaled_sub_nonneg_and_pos hU ha_t ha.le ha1
            (entry_mem_Icc_of_mem_transportPlans hx hP ⟨0, by omega⟩ ⟨0, by omega⟩)
            ⟨hQ_Icc.1.lt_of_ne (Ne.symm hxy0), hQ_Icc.2⟩).2
            (hprod00 ▸ ⟨hu_lt, hv_gt⟩) huv_sub huv_pos hP00_ne
          change 0 < scalarBregmanReal U_a (P ⟨0, by omega⟩ ⟨0, by omega⟩)
            (prodPlan x y ⟨0, by omega⟩ ⟨0, by omega⟩) -
            scalarBregmanReal U_t (P ⟨0, by omega⟩ ⟨0, by omega⟩)
            (prodPlan x y ⟨0, by omega⟩ ⟨0, by omega⟩) at hpos_sc
          linarith
    have heq_rad := hall hx hy
    rw [inv_mul_bregmanRadiusOn_eq_bregmanRadius hU ha_t ha_t1 hx hy,
      inv_mul_bregmanRadiusOn_eq_bregmanRadius hU ha_pos ha1 hx hy] at heq_rad
    have hle_rad := planBregmanReal_le_bregmanRadius hU_a.isBregmanGen hx hP
    linarith
  refine exists_affine_klUnitGen_of_mul_iteratedDeriv_two_invariant hU ha_pos ha1
    ⟨hθ_pos, hθ_lt⟩ fun r hr ↦ ?_
  have hs : a⁻¹ * r ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos (inv_pos.mpr ha_pos) hr.1, by
    calc a⁻¹ * r < a⁻¹ * a := mul_lt_mul_of_pos_left hr.2 (inv_pos.mpr ha_pos)
      _ = 1 := inv_mul_cancel₀ ha_pos.ne'⟩
  have h1 := iteratedDeriv_two_domainScaledGen zero_lt_one (inv_pos.mpr ha_pos) hU.2.2.1
    ⟨hs.1, hs.2.trans_le ((one_le_inv₀ ha_pos).mpr ha1)⟩
  have h2 := iteratedDeriv_two_domainScaledGen zero_lt_one (inv_pos.mpr ha_t) hU.2.2.1
    ⟨hs.1, hs.2.trans_le ((one_le_inv₀ ha_t).mpr ha_t1)⟩
  have heq := h2_eq (a⁻¹ * r) hs
  change iteratedDeriv 2 (domainScaledGen U 1 a⁻¹) (a⁻¹ * r) =
    iteratedDeriv 2 (domainScaledGen U 1 a_t⁻¹) (a⁻¹ * r) at heq
  rw [h1, h2, inv_inv, inv_inv, mul_one, mul_one] at heq
  have ha_arg : a * (a⁻¹ * r) = r := by field_simp [ha_pos.ne']
  have hat_arg : a_t * (a⁻¹ * r) = θ * r := by dsimp only [θ]; ring
  rw [ha_arg, hat_arg] at heq
  have hmul_r : r * (a_t * iteratedDeriv 2 U (θ * r)) = r * (a * iteratedDeriv 2 U r) :=
    congrArg (r * ·) heq.symm
  have hdiv_a : (r * (a_t * iteratedDeriv 2 U (θ * r))) * a⁻¹ =
      (r * (a * iteratedDeriv 2 U r)) * a⁻¹ := congrArg (· * a⁻¹) hmul_r
  have hlhs : (r * (a_t * iteratedDeriv 2 U (θ * r))) * a⁻¹ =
      (θ * r) * iteratedDeriv 2 U (θ * r) := by dsimp only [θ]; ring
  have hrhs : (r * (a * iteratedDeriv 2 U r)) * a⁻¹ = r * iteratedDeriv 2 U r := by
    field_simp [ha_pos.ne']
  linarith

private noncomputable def quarticTail (r : ℝ) : ℝ := (max 0 (r - 1 / 4)) ^ 4

private lemma hasDerivAt_quarticTail (r : ℝ) :
    HasDerivAt quarticTail (4 * (max 0 (r - 1 / 4)) ^ 3) r := by
  rcases lt_trichotomy r (1 / 4 : ℝ) with hlt | rfl | hgt
  · have hev : quarticTail =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
      Eventually.mono (Iio_mem_nhds hlt) fun x (hx : x < 1 / 4) ↦ by
        rw [quarticTail, max_eq_left (by linarith), zero_pow (by decide)]
    have hval : 4 * (max 0 (r - 1 / 4)) ^ 3 = 0 := by
      rw [max_eq_left (by linarith), zero_pow (by decide), mul_zero]
    rw [hval]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · refine hasDerivAt_iff_tendsto_slope_zero.mpr ?_
    have h0 : quarticTail (1 / 4) = 0 := by
      rw [quarticTail, sub_self, max_self, zero_pow (by decide)]
    have hval0 : 4 * (max 0 ((1 / 4 : ℝ) - 1 / 4)) ^ 3 = 0 := by norm_num
    simp only [h0, sub_zero, hval0]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : Tendsto (fun t : ℝ ↦ |t| ^ 3) (𝓝[≠] 0) (𝓝 0) := by
      convert ((continuous_abs.pow 3).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds using 1
      norm_num
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) h3
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv, inv_mul_eq_div]
    have hnum : |quarticTail (1 / 4 + t)| ≤ |t| ^ 4 := by
      dsimp only [quarticTail]
      rw [add_sub_cancel_left, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
      rcases le_total t 0 with ht0 | ht0
      · simp [max_eq_left ht0]
      · rw [max_eq_right ht0, abs_of_nonneg ht0]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · calc |quarticTail (1 / 4 + t)| / |t| ≤ |t| ^ 4 / |t| :=
            div_le_div_of_nonneg_right hnum (abs_nonneg t)
        _ = |t| ^ 3 := by
            rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ]
            exact mul_div_cancel_right₀ _ (abs_ne_zero.mpr ht)
  · have hev : quarticTail =ᶠ[𝓝 r] fun x ↦ (x - 1 / 4) ^ 4 :=
      Eventually.mono (Ioi_mem_nhds hgt) fun x (hx : 1 / 4 < x) ↦ by
        rw [quarticTail, max_eq_right (by linarith)]
    have hd : HasDerivAt (fun x : ℝ ↦ (x - 1 / 4) ^ 4) (4 * (r - 1 / 4) ^ 3) r := by
      convert (((hasDerivAt_id r).sub_const (1 / 4 : ℝ)).pow 4) using 1
      · ext x; simp
      · norm_num
    have hval : 4 * (max 0 (r - 1 / 4)) ^ 3 = 4 * (r - 1 / 4) ^ 3 := by
      rw [max_eq_right (by linarith)]
    rw [hval]
    exact hd.congr_of_eventuallyEq hev

private lemma hasDerivAt_deriv_quarticTail (r : ℝ) :
    HasDerivAt (deriv quarticTail) (12 * (max 0 (r - 1 / 4)) ^ 2) r := by
  have heq_fn : deriv quarticTail = fun x ↦ 4 * (max 0 (x - 1 / 4)) ^ 3 :=
    funext fun x ↦ (hasDerivAt_quarticTail x).deriv
  rw [heq_fn]
  rcases lt_trichotomy r (1 / 4 : ℝ) with hlt | rfl | hgt
  · have hev : (fun x : ℝ ↦ 4 * (max 0 (x - 1 / 4)) ^ 3) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
      Eventually.mono (Iio_mem_nhds hlt) fun x (hx : x < 1 / 4) ↦ by
        dsimp only; rw [max_eq_left (by linarith), zero_pow (by decide), mul_zero]
    have hval : 12 * (max 0 (r - 1 / 4)) ^ 2 = 0 := by
      rw [max_eq_left (by linarith), zero_pow (by decide), mul_zero]
    rw [hval]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · refine hasDerivAt_iff_tendsto_slope_zero.mpr ?_
    simp only [sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun t : ℝ ↦ 4 * |t| ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      convert (((continuous_abs.pow 2).const_mul 4).tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds using 1
      norm_num
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) h2
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv, inv_mul_eq_div]
    have hnum : |4 * (max 0 (1 / 4 + t - 1 / 4)) ^ 3| ≤ 4 * |t| ^ 3 := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ 3) (by norm_num)
      rcases le_total t 0 with ht0 | ht0
      · simp [max_eq_left ht0]
      · rw [max_eq_right ht0, abs_of_nonneg ht0]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · calc |4 * (max 0 (1 / 4 + t - 1 / 4)) ^ 3| / |t| ≤ (4 * |t| ^ 3) / |t| :=
            div_le_div_of_nonneg_right hnum (abs_nonneg t)
        _ = 4 * |t| ^ 2 := by
            field_simp [abs_ne_zero.mpr ht]
  · have hev : (fun x : ℝ ↦ 4 * (max 0 (x - 1 / 4)) ^ 3) =ᶠ[𝓝 r]
        fun x ↦ 4 * (x - 1 / 4) ^ 3 :=
      Eventually.mono (Ioi_mem_nhds hgt) fun x (hx : 1 / 4 < x) ↦ by
        dsimp only; rw [max_eq_right (by linarith)]
    have hd : HasDerivAt (fun x : ℝ ↦ 4 * (x - 1 / 4) ^ 3) (12 * (r - 1 / 4) ^ 2) r := by
      convert (((hasDerivAt_id r).sub_const (1 / 4 : ℝ)).pow 3).const_mul 4 using 1
      · ext x; simp
      · norm_num; ring
    have hval : 12 * (max 0 (r - 1 / 4)) ^ 2 = 12 * (r - 1 / 4) ^ 2 := by
      rw [max_eq_right (by linarith)]
    rw [hval]
    exact hd.congr_of_eventuallyEq hev

private lemma contDiff_two_quarticTail : ContDiff ℝ 2 quarticTail := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_quarticTail r).differentiableAt, by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv, contDiff_zero]
  refine ⟨fun r ↦ (hasDerivAt_deriv_quarticTail r).differentiableAt, by simp, ?_⟩
  have heq : deriv (deriv quarticTail) = fun r ↦ 12 * (max 0 (r - 1 / 4)) ^ 2 :=
    funext fun r ↦ (hasDerivAt_deriv_quarticTail r).deriv
  rw [heq]
  fun_prop

private lemma isRegularBregmanGen_klUnitGen_add_quarticTail :
    IsRegularBregmanGen (fun r ↦ klUnitGen r + quarticTail r) := by
  have hkl := isRegularBregmanGen_klUnitGen
  have hq2 : ContDiffOn ℝ 2 quarticTail (Ioo 0 1) := contDiff_two_quarticTail.contDiffOn
  have hq1 : ContDiffOn ℝ 1 quarticTail (Ioc 0 1) :=
    (contDiff_two_quarticTail.of_le (by norm_num)).contDiffOn
  have h2_eq : ∀ r ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv 2 (fun t ↦ klUnitGen t + quarticTail t) r =
        iteratedDeriv 2 klUnitGen r + 12 * (max 0 (r - 1 / 4)) ^ 2 := fun r hr ↦ by
    have hd1 : deriv (fun t ↦ klUnitGen t + quarticTail t) =ᶠ[𝓝 r]
        fun t ↦ deriv klUnitGen t + deriv quarticTail t :=
      Eventually.mono (isOpen_Ioo.mem_nhds hr) fun t ht ↦ by
        rw [(hasDerivAt_self_Ioo_kl hkl.2.2.1 ht |>.fun_add (hasDerivAt_quarticTail t)).deriv,
          ← (hasDerivAt_quarticTail t).deriv]
    rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hd1,
      ((hasDerivAt_deriv_Ioo_kl hkl.2.2.1 hr).fun_add (hasDerivAt_deriv_quarticTail r)).deriv,
      iteratedDeriv_succ, iteratedDeriv_one]
  refine ⟨hkl.1.add contDiff_two_quarticTail.continuous.continuousOn,
    hkl.2.1.add hq1, hkl.2.2.1.add hq2,
    fun r hr ↦ ?_, ?_, fun r hr s hs hrs ↦ ?_⟩
  · rw [h2_eq r hr]
    have hpos := hkl.2.2.2.1 r hr
    have hnn : 0 ≤ 12 * (max 0 (r - 1 / 4)) ^ 2 := by positivity
    linarith
  · have hev : unitDeriv klUnitGen =ᶠ[𝓝[>] 0]
        unitDeriv (fun t ↦ klUnitGen t + quarticTail t) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
      have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      have hqt0 : deriv quarticTail t = 0 := by
        rw [(hasDerivAt_quarticTail t).deriv, max_eq_left (by linarith [ht.2]),
          zero_pow (by decide), mul_zero]
      rw [unitDeriv_eq_deriv_of_mem_Ioo ht1, unitDeriv_eq_deriv_of_mem_Ioo ht1,
        (hasDerivAt_self_Ioo_kl hkl.2.2.1 ht1 |>.fun_add (hasDerivAt_quarticTail t)).deriv,
        ← (hasDerivAt_quarticTail t).deriv, hqt0, add_zero]
    exact hkl.2.2.2.2.1.congr' hev
  · dsimp only
    rw [h2_eq r hr, h2_eq s hs]
    have hm := hkl.2.2.2.2.2 hr hs hrs
    have hmax : max 0 (r - 1 / 4) ≤ max 0 (s - 1 / 4) :=
      max_le_max le_rfl (sub_le_sub_right hrs (1 / 4))
    have hpow : (max 0 (r - 1 / 4)) ^ 2 ≤ (max 0 (s - 1 / 4)) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) hmax 2
    have hmul : r * (12 * (max 0 (r - 1 / 4)) ^ 2) ≤ s * (12 * (max 0 (s - 1 / 4)) ^ 2) :=
      mul_le_mul hrs (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity) hs.1.le
    linarith

/-- **Fixed-Marginal Counterexample for Subsection 4.3**: for the regular generator
$U(r) = U_o(r) + \max(0, r - 1/4)^4$, the fixed uniform marginals $x = y = (1/2, 1/2) \in
\mathcal{P}_2$, and scales $\widetilde{a} = 1/4 < a = 1/2$, one has
$\widetilde{a}^{-1} \mathfrak{D}_U(\widetilde{a} x, \widetilde{a} y) =
a^{-1} \mathfrak{D}_U(a x, a y)$, whereas $U$ does not agree with any affine transformation
of $U_o$ on $[0, 1/2]$. -/
theorem exists_isRegularBregmanGen_bregmanRadiusOn_eq_not_affine_klUnitGen :
    ∃ (U : ℝ → ℝ) (x y : Fin 2 → ℝ),
      IsRegularBregmanGen U ∧ x ∈ probSimplex 2 ∧ y ∈ probSimplex 2 ∧
        (1 / 4 : ℝ)⁻¹ * bregmanRadiusOn (1 / 4) U x y =
          (1 / 2 : ℝ)⁻¹ * bregmanRadiusOn (1 / 2) U x y ∧
        ¬ ∃ l > 0, ∃ μ₀ μ₁ : ℝ, EqOn U (affineGen klUnitGen l μ₀ μ₁) (Icc 0 (1 / 2)) := by
  let U : ℝ → ℝ := fun r ↦ klUnitGen r + quarticTail r
  let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hU := isRegularBregmanGen_klUnitGen_add_quarticTail
  have hx : x ∈ probSimplex 2 := ⟨fun _ ↦ by norm_num, by simp [x]⟩
  have h_eq_kl : ∀ {c : ℝ}, 0 < c → c ≤ 1 / 2 →
      c⁻¹ * bregmanRadiusOn c U x x = bregmanRadius klUnitGen x x := by
    intro c hc hc2
    rw [inv_mul_bregmanRadiusOn_eq_bregmanRadius hU hc (hc2.trans (by norm_num)) hx hx]
    let Uc := domainScaledGen U 1 c⁻¹
    let Vc := affineGen klUnitGen 1 0 (Real.log c)
    have hUc_Icc : ∀ r ∈ Icc (0 : ℝ) (1 / 2), Uc r = Vc r := fun r hr ↦ by
      have hcr_le : c * r ≤ 1 / 4 := by nlinarith [hc, hr.1, hr.2]
      have hqt0 : quarticTail (c * r) = 0 := by
        rw [quarticTail, max_eq_left (by linarith), zero_pow (by decide)]
      rcases eq_or_lt_of_le hr.1 with rfl | hrpos
      · rw [mul_zero] at hqt0
        simp [Uc, Vc, domainScaledGen_def, U, hqt0, klUnitGen_zero, affineGen_def]
      · simp only [Uc, Vc, domainScaledGen_def, inv_one, mul_one, inv_inv, U, hqt0, add_zero,
          klUnitGen_of_pos (mul_pos hc hrpos), klUnitGen_of_pos hrpos, affineGen_def]
        rw [Real.log_mul hc.ne' hrpos.ne']
        field_simp [hc.ne']
        ring
    have hD_eq : ∀ P ∈ transportPlans x x,
        planBregmanReal Uc P (prodPlan x x) = planBregmanReal klUnitGen P (prodPlan x x) := by
      intro P hP
      have hplan_vc : planBregmanReal Uc P (prodPlan x x) =
          planBregmanReal Vc P (prodPlan x x) := by
        rw [planBregmanReal_def, planBregmanReal_def]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hxy0
        · rfl
        · have hP_half : P i j ∈ Icc (0 : ℝ) (1 / 2) :=
            ⟨hP.1 i j, (entry_le_marginals_of_mem_transportPlans hP i j).1⟩
          have hQ_half : prodPlan x x i j ∈ Icc (0 : ℝ) (1 / 2) :=
            ⟨(prodPlan_mem_transportPlans hx hx).1 i j,
              (entry_le_marginals_of_mem_transportPlans
                (prodPlan_mem_transportPlans hx hx) i j).1⟩
          have hQ_pos : 0 < prodPlan x x i j := hQ_half.1.lt_of_ne (Ne.symm hxy0)
          have hQ_lt_half : prodPlan x x i j < 1 / 2 := by
            simp only [prodPlan_def, Matrix.of_apply, x]
            norm_num
          have hQ_lt1 : prodPlan x x i j < 1 :=
            lt_of_lt_of_le hQ_lt_half (by norm_num : (1 / 2 : ℝ) ≤ 1)
          have hd_eq : unitDeriv Uc (prodPlan x x i j) = unitDeriv Vc (prodPlan x x i j) := by
            have hev : Uc =ᶠ[𝓝 (prodPlan x x i j)] Vc :=
              Eventually.mono (Ioo_mem_nhds hQ_pos hQ_lt_half)
                fun t ht ↦ hUc_Icc t ⟨ht.1.le, ht.2.le⟩
            rw [unitDeriv_eq_deriv_of_mem_Ioo ⟨hQ_pos, hQ_lt1⟩,
              unitDeriv_eq_deriv_of_mem_Ioo ⟨hQ_pos, hQ_lt1⟩,
              Filter.EventuallyEq.deriv_eq hev]
          rw [scalarBregmanReal_def, scalarBregmanReal_def, hd_eq, hUc_Icc _ hP_half,
            hUc_Icc _ hQ_half]
      rw [hplan_vc]
      simpa using planBregmanReal_affineGen isRegularBregmanGen_klUnitGen.isBregmanGen
        1 0 (Real.log c) hx hx P
    rw [bregmanRadius_def, bregmanRadius_def]
    congr 1
    ext t
    simp only [mem_image]
    refine exists_congr fun P ↦ and_congr_right fun hP ↦ ?_
    rw [hD_eq P hP]
  refine ⟨U, x, x, hU, hx, hx, ?_, ?_⟩
  · rw [h_eq_kl (by norm_num) (by norm_num), h_eq_kl (by norm_num) le_rfl]
  · rintro ⟨l, hl, μ₀, μ₁, hIcc⟩
    have hev_eq : U =ᶠ[𝓝 (1 / 8 : ℝ)] affineGen klUnitGen l μ₀ μ₁ :=
      Eventually.mono
        (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1 / 2))
        fun t ht ↦ hIcc ⟨ht.1.le, ht.2.le⟩
    have hev_eq2 : U =ᶠ[𝓝 (3 / 8 : ℝ)] affineGen klUnitGen l μ₀ μ₁ :=
      Eventually.mono
        (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num : (3 / 8 : ℝ) < 1 / 2))
        fun t ht ↦ hIcc ⟨ht.1.le, ht.2.le⟩
    have h2_18 : iteratedDeriv 2 U (1 / 8) =
        iteratedDeriv 2 (affineGen klUnitGen l μ₀ μ₁) (1 / 8) :=
      hev_eq.iteratedDeriv_eq 2
    have h2_38 : iteratedDeriv 2 U (3 / 8) =
        iteratedDeriv 2 (affineGen klUnitGen l μ₀ μ₁) (3 / 8) :=
      hev_eq2.iteratedDeriv_eq 2
    rw [iteratedDeriv_two_affineGen isRegularBregmanGen_klUnitGen.2.2.1 l μ₀ μ₁
      (by norm_num : (1 / 8 : ℝ) ∈ Ioo 0 1), iteratedDeriv_two_klUnitGen
      (by norm_num : (1 / 8 : ℝ) ∈ Ioo 0 1)] at h2_18
    rw [iteratedDeriv_two_affineGen isRegularBregmanGen_klUnitGen.2.2.1 l μ₀ μ₁
      (by norm_num : (3 / 8 : ℝ) ∈ Ioo 0 1), iteratedDeriv_two_klUnitGen
      (by norm_num : (3 / 8 : ℝ) ∈ Ioo 0 1)] at h2_38
    have hkl_18 := iteratedDeriv_two_klUnitGen (by norm_num : (1 / 8 : ℝ) ∈ Ioo 0 1)
    have hkl_38 := iteratedDeriv_two_klUnitGen (by norm_num : (3 / 8 : ℝ) ∈ Ioo 0 1)
    have hU_18 : iteratedDeriv 2 U (1 / 8) = 8 := by
      have hd1 : deriv U =ᶠ[𝓝 (1 / 8 : ℝ)] fun t ↦ deriv klUnitGen t + deriv quarticTail t :=
        Eventually.mono
          (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1))
          fun t ht ↦ by
            rw [(hasDerivAt_self_Ioo_kl isRegularBregmanGen_klUnitGen.2.2.1 ht |>.fun_add
              (hasDerivAt_quarticTail t)).deriv, ← (hasDerivAt_quarticTail t).deriv]
      rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hd1,
        ((hasDerivAt_deriv_Ioo_kl isRegularBregmanGen_klUnitGen.2.2.1
          (by norm_num : (1 / 8 : ℝ) ∈ Ioo 0 1)).fun_add
          (hasDerivAt_deriv_quarticTail (1 / 8))).deriv, hkl_18]
      norm_num [max_eq_left]
    have hU_38 : iteratedDeriv 2 U (3 / 8) = 8 / 3 + 12 * (1 / 8 : ℝ) ^ 2 := by
      have hd1 : deriv U =ᶠ[𝓝 (3 / 8 : ℝ)] fun t ↦ deriv klUnitGen t + deriv quarticTail t :=
        Eventually.mono
          (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num : (3 / 8 : ℝ) < 1))
          fun t ht ↦ by
            rw [(hasDerivAt_self_Ioo_kl isRegularBregmanGen_klUnitGen.2.2.1 ht |>.fun_add
              (hasDerivAt_quarticTail t)).deriv, ← (hasDerivAt_quarticTail t).deriv]
      rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hd1,
        ((hasDerivAt_deriv_Ioo_kl isRegularBregmanGen_klUnitGen.2.2.1
          (by norm_num : (3 / 8 : ℝ) ∈ Ioo 0 1)).fun_add
          (hasDerivAt_deriv_quarticTail (3 / 8))).deriv, hkl_38]
      norm_num [max_eq_right]
    linarith

end Papers.arxiv_2309_11666
