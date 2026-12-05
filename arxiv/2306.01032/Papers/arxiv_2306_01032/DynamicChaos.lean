module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Konstantinos Metaxas, Lampros Flokas, Georgios Piliouras, "Chaos persists in large-scale
   multi-agent learning despite adaptive learning rates", arXiv:2306.01032 (v2),
   https://arxiv.org/abs/2306.01032. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01032.TurbulentSets
public import Papers.arxiv_2306_01032.DynamicExpansion

/-!
# Symbolic Tracking and Dynamic Li--Yorke Chaos for Adaptive MWU

This module formalizes Section 5.2 (`Body/Turbulence.tex`, lines 50--79) and Appendix C.2
(`Appendix/OmittedProofsTurbulence_new.tex`, lines 61--188) of `arXiv:2306.01032v2` under the
standard
Lean axioms:

1. **Threshold `dThreshold` and perpetual covering below the limit rate**:
   for $b \in (0, 1) \setminus \{1/2\}$ and $a^\star > d_b = \max(z_b, u_b)$, continuity of
   $f_{\min}$ and $f_{\max}$ yields $\varepsilon > 0$ with $a^\star - \varepsilon > z_b$ and
   $K_{a^\star} \cup J_{a^\star} \subseteq \mathcal{F}(a^\star - \varepsilon)$.
2. **Symbolic Tracking Lemma (Lemma 5.3, `lemma:tracking`)**:
   a single strictly increasing sequence $(n_i)_{i \in \mathbb{N}}$ simultaneously realizes every
   symbolic sequence $c : \mathbb{N} \to \mathrm{Bool}$ through the decaying turbulent sets
   $V_{a^\star}^i$ and $U_{a^\star}^i$ (`varRateIter_tracking_on`, `dynIter_tracking`,
   `lemma_tracking`).
3. **Uncountable scrambled binary sequences and Theorem 5.4 (`theorem:dynamic-li-yorke`)**:
   quotienting $\mathbb{N} \to \mathrm{Bool}$ by finite differences and interleaving `false`
   at even positions constructs an uncountable scrambled binary set
   (`exists_uncountable_scrambled_seq`), yielding Li--Yorke chaos for normalized 1D iterates
   (`dynIter_isTrajectoryLiYorkeChaoticOn`), 2D normalized dynamics
   (`normAdaptiveStep_isNonautonomousLiYorkeChaoticOn`,
   `normAdaptiveStep_isNonautonomousLiYorkeChaotic`), and 2D congestion-game adaptive MWU
   (`congestionAdaptiveStep_isNonautonomousLiYorkeChaoticOn`,
   `congestionAdaptiveStep_isNonautonomousLiYorkeChaotic`, `theorem_dynamic_li_yorke`).
4. **Corollary 5.5 (`Body/Turbulence.tex`, lines 77--79) and discontinuous counterexample**:
   repaired chaos theorem for continuous uniformly convergent rate sequences
   (`varRateIter_isTrajectoryLiYorkeChaoticOn_of_tendstoUniformlyOn`), a counterexample showing
   continuity on $[0, 1]$ cannot be omitted (`counterexample_corollary_discontinuous`), and an
   explicit non-vacuity witness (`nonvacuity_dynamic_li_yorke`).

## Main declarations

- `Papers.«arxiv-2306.01032».dThreshold`
- `Papers.«arxiv-2306.01032».varRateIter_tracking_on`,
  `Papers.«arxiv-2306.01032».dynIter_tracking`, `Papers.«arxiv-2306.01032».lemma_tracking`
- `Papers.«arxiv-2306.01032».exists_uncountable_scrambled_seq`
- `Papers.«arxiv-2306.01032».dynIter_isTrajectoryLiYorkeChaoticOn`,
  `Papers.«arxiv-2306.01032».normAdaptiveStep_isNonautonomousLiYorkeChaotic`,
  `Papers.«arxiv-2306.01032».congestionAdaptiveStep_isNonautonomousLiYorkeChaotic`,
  `Papers.«arxiv-2306.01032».theorem_dynamic_li_yorke`
- `Papers.«arxiv-2306.01032».varRateIter_isTrajectoryLiYorkeChaoticOn_of_tendstoUniformlyOn`
- `Papers.«arxiv-2306.01032».counterexample_corollary_discontinuous`
- `Papers.«arxiv-2306.01032».nonvacuity_dynamic_li_yorke`

## Source correspondence

- `Body/Turbulence.tex` (`arXiv:2306.01032v2`):
  - Lemma `lemma:tracking` (lines 56--58): `lemma_tracking`, `dynIter_tracking`
  - Theorem `theorem:dynamic-li-yorke` (lines 72--74):
    `congestionAdaptiveStep_isNonautonomousLiYorkeChaotic`, `theorem_dynamic_li_yorke`
  - Corollary (lines 77--79): `varRateIter_isTrajectoryLiYorkeChaoticOn_of_tendstoUniformlyOn`
- `Appendix/OmittedProofsTurbulence_new.tex`:
  - Restated Lemma `app:lemma:tracking` (lines 67--133)
  - Restated Theorem `app:theorem:dynamic-li-yorke` (lines 135--188)

## Formalization notes

Corollary 2 (`Body/Turbulence.tex`, lines 77--79) omits the standing requirement
$b \in (0, 1) \setminus \{1/2\}$ and continuity of each $a_n$ on $[0, 1]$;
`counterexample_corollary_discontinuous` constructs for all $b, a^\star \in \mathbb{R}$ a
sequence $a_n$ converging uniformly on $[0, 1]$ to $a^\star$ in one step whose
`varRateIter` trajectories map $[0, 1]$ into $\{0, 1/2, b, 1\}$ at time $1$ and hence are not
Li--Yorke chaotic on $[0, 1]$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_01032

open Set Function Filter Topology Metric Dynamics

/-! ### 1. Threshold `dThreshold` and perpetual covering below the limit rate -/

section ThresholdAndCovering

/-- Chaos threshold $d_b = \max(z_b, u_b)$ for adaptive MWU dynamics
(`lemma:tracking`, `theorem:dynamic-li-yorke`). -/
noncomputable def dThreshold (b : ℝ) : ℝ :=
  max (zThreshold b) (uThreshold b)

lemma dThreshold_def (b : ℝ) : dThreshold b = max (zThreshold b) (uThreshold b) := by rfl

lemma zThreshold_le_dThreshold (b : ℝ) : zThreshold b ≤ dThreshold b := le_max_left _ _

lemma uThreshold_le_dThreshold (b : ℝ) : uThreshold b ≤ dThreshold b := le_max_right _ _

lemma sThreshold_lt_dThreshold {b : ℝ} (hb : b ∈ Ioo 0 1) : sThreshold b < dThreshold b :=
  (sThreshold_lt_uThreshold hb).trans_le (uThreshold_le_dThreshold b)

private lemma exists_perpetualSet_sub_cover_turbulent {b aStar : ℝ} (hb : b ∈ Ioo 0 1)
    (hb_ne : b ≠ 1 / 2) (haStar : dThreshold b < aStar) :
    ∃ ε > 0, zThreshold b < aStar - ε ∧
      turbulentSetK aStar b ∪ turbulentSetJ aStar b ⊆ perpetualSet (aStar - ε) b := by
  have ha_z : zThreshold b < aStar := (zThreshold_le_dThreshold b).trans_lt haStar
  have ha_u : uThreshold b < aStar := (uThreshold_le_dThreshold b).trans_lt haStar
  have ha4 : 4 < aStar := (four_lt_sThreshold hb).trans ((sThreshold_lt_uThreshold hb).trans ha_u)
  have hsub_int := turbulentSetK_union_turbulentSetJ_subset_interior_perpetualSet hb hb_ne ha_u
  rw [perpetualSet_def, interior_Icc, turbulentSetK_def, turbulentSetJ_def] at hsub_int
  let kL := turbulentKLeft aStar b
  let kR := turbulentKRight aStar b
  let jL := turbulentJLeft aStar b
  let jR := turbulentJRight aStar b
  have hkL : kL ∈ Ioo (fMin aStar b) (fMax aStar b) :=
    hsub_int (Or.inl (left_mem_Icc.mpr (turbulentKLeft_lt_turbulentKRight aStar b).le))
  have hkR : kR ∈ Ioo (fMin aStar b) (fMax aStar b) :=
    hsub_int (Or.inl (right_mem_Icc.mpr (turbulentKLeft_lt_turbulentKRight aStar b).le))
  have hjL : jL ∈ Ioo (fMin aStar b) (fMax aStar b) :=
    hsub_int (Or.inr (left_mem_Icc.mpr (turbulentJLeft_lt_turbulentJRight aStar b).le))
  have hjR : jR ∈ Ioo (fMin aStar b) (fMax aStar b) :=
    hsub_int (Or.inr (right_mem_Icc.mpr (turbulentJLeft_lt_turbulentJRight aStar b).le))
  have hmin_lt : fMin aStar b < min kL jL := lt_min hkL.1 hjL.1
  have hmax_gt : max kR jR < fMax aStar b := max_lt hkR.2 hjR.2
  have hfMin_cont : ContinuousAt (fun a ↦ fMin a b) aStar :=
    (continuousOn_fMin_Ioi_four b).continuousAt (Ioi_mem_nhds ha4)
  have hfMax_cont : ContinuousAt (fun a ↦ fMax a b) aStar :=
    (continuousOn_fMax_Ioi_four b).continuousAt (Ioi_mem_nhds ha4)
  have hnhd : {a : ℝ | zThreshold b < a ∧ fMin a b < min kL jL ∧ max kR jR < fMax a b} ∈
      𝓝 aStar :=
    Filter.inter_mem (Ioi_mem_nhds ha_z) (Filter.inter_mem
      (hfMin_cont.preimage_mem_nhds (Iio_mem_nhds hmin_lt))
      (hfMax_cont.preimage_mem_nhds (Ioi_mem_nhds hmax_gt)))
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hnhd
  have hmem_ball : aStar - r / 2 ∈ Metric.ball aStar r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (by linarith))]
    linarith
  obtain ⟨hz', hfmin', hfmax'⟩ := hr hmem_ball
  refine ⟨r / 2, half_pos hr_pos, hz', ?_⟩
  rw [perpetualSet_def]
  exact union_subset
    (by
      rw [turbulentSetK_def]
      exact Icc_subset_Icc (hfmin'.le.trans (min_le_left _ _))
        ((le_max_left _ _).trans hfmax'.le))
    (by
      rw [turbulentSetJ_def]
      exact Icc_subset_Icc (hfmin'.le.trans (min_le_right _ _))
        ((le_max_right _ _).trans hfmax'.le))

end ThresholdAndCovering

/-! ### 2. Symbolic Tracking Lemma (`lemma:tracking`, `app:lemma:tracking`) -/

section TrackingLemma

private noncomputable def targetSet (aStar b : ℝ) (i : ℕ) (isV : Bool) : Set ℝ :=
  cond isV (decaySetV aStar b i) (decaySetU aStar b i)

private noncomputable def targetLeft (aStar b : ℝ) (i : ℕ) (isV : Bool) : ℝ :=
  cond isV (decayVLeft aStar b i) (decayULeft aStar b i)

private noncomputable def targetRight (aStar b : ℝ) (i : ℕ) (isV : Bool) : ℝ :=
  cond isV (decayVRight aStar b i) (decayURight aStar b i)

private lemma targetSet_eq_Icc (aStar b : ℝ) (i : ℕ) (isV : Bool) :
    targetSet aStar b i isV = Icc (targetLeft aStar b i isV) (targetRight aStar b i isV) := by
  cases isV <;> simp [targetSet, targetLeft, targetRight, decaySetV_eq_Icc, decaySetU_eq_Icc]

private lemma targetLeft_lt_targetRight (aStar b : ℝ) (i : ℕ) (isV : Bool) :
    targetLeft aStar b i isV < targetRight aStar b i isV := by
  cases isV <;> simp [targetLeft, targetRight, decayVLeft_lt_decayVRight, decayULeft_lt_decayURight]

private lemma targetSet_subset_union {aStar b : ℝ} (i : ℕ) (isV : Bool) :
    targetSet aStar b i isV ⊆ turbulentSetK aStar b ∪ turbulentSetJ aStar b := by
  cases isV
  · exact (decaySetU_subset_J aStar b i).trans subset_union_right
  · exact (decaySetV_subset_K aStar b i).trans subset_union_left

private lemma targetSet_zero_true (aStar b : ℝ) :
    targetSet aStar b 0 true = turbulentSetK aStar b := by
  simp [targetSet, decaySetV_zero]

private lemma exists_margin_for_level {b aStar : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (haStar : uThreshold b < aStar) (i : ℕ) :
    ∃ ε > 0, ∀ isV : Bool,
      Icc (min (turbulentKLeft aStar b) (turbulentJLeft aStar b) - ε)
          (max (turbulentKRight aStar b) (turbulentJRight aStar b) + ε) ⊆
        (mwuMap aStar b)^[2 * i + 2] '' targetSet aStar b i isV := by
  let L₀ := min (turbulentKLeft aStar b) (turbulentJLeft aStar b)
  let R₀ := max (turbulentKRight aStar b) (turbulentJRight aStar b)
  have hkL := left_mem_Icc.mpr (turbulentKLeft_lt_turbulentKRight aStar b).le
  have hkR := right_mem_Icc.mpr (turbulentKLeft_lt_turbulentKRight aStar b).le
  have hjL := left_mem_Icc.mpr (turbulentJLeft_lt_turbulentJRight aStar b).le
  have hjR := right_mem_Icc.mpr (turbulentJLeft_lt_turbulentJRight aStar b).le
  have hL₀_mem : L₀ ∈ turbulentSetK aStar b ∪ turbulentSetJ aStar b := by
    rw [turbulentSetK_def, turbulentSetJ_def]
    rcases min_cases (turbulentKLeft aStar b) (turbulentJLeft aStar b) with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (h ▸ hkL)
    · exact Or.inr (h ▸ hjL)
  have hR₀_mem : R₀ ∈ turbulentSetK aStar b ∪ turbulentSetJ aStar b := by
    rw [turbulentSetK_def, turbulentSetJ_def]
    rcases max_cases (turbulentKRight aStar b) (turbulentJRight aStar b) with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (h ▸ hkR)
    · exact Or.inr (h ▸ hjR)
  have hone : ∀ isV : Bool,
      ∃ ε > 0, Icc (L₀ - ε) (R₀ + ε) ⊆
        (mwuMap aStar b)^[2 * i + 2] '' targetSet aStar b i isV := by
    intro isV
    have hcov : turbulentSetK aStar b ∪ turbulentSetJ aStar b ⊆
        interior ((mwuMap aStar b)^[2 * i + 2] '' targetSet aStar b i isV) := by
      cases isV
      · exact decaySetU_nhd_covering hb hb_ne haStar i
      · exact decaySetV_nhd_covering hb hb_ne haStar i
    have hsub01 : targetSet aStar b i isV ⊆ Icc (0 : ℝ) 1 := by
      cases isV
      · exact (decaySetU_subset_J aStar b i).trans
          ((turbulentSetJ_subset_Ioo_zero_one hb hb_ne haStar).trans Ioo_subset_Icc_self)
      · exact (decaySetV_subset_K aStar b i).trans
          ((turbulentSetK_subset_Ioo_zero_one hb hb_ne haStar).trans Ioo_subset_Icc_self)
    have himg :
        (mwuMap aStar b)^[2 * i + 2] '' targetSet aStar b i isV =
          Icc (sInf ((mwuMap aStar b)^[2 * i + 2] '' targetSet aStar b i isV))
            (sSup ((mwuMap aStar b)^[2 * i + 2] '' targetSet aStar b i isV)) := by
      rw [targetSet_eq_Icc]
      exact ((continuousOn_iterate_mwuMap aStar b (2 * i + 2)).mono
        (targetSet_eq_Icc aStar b i isV ▸ hsub01)).image_Icc
        (targetLeft_lt_targetRight aStar b i isV).le
    rw [himg, interior_Icc] at hcov
    have hL := hcov hL₀_mem
    have hR := hcov hR₀_mem
    let ε := min (L₀ - sInf ((mwuMap aStar b)^[2 * i + 2] '' targetSet aStar b i isV))
      (sSup ((mwuMap aStar b)^[2 * i + 2] '' targetSet aStar b i isV) - R₀)
    have hεL : ε ≤ L₀ - sInf ((mwuMap aStar b)^[2 * i + 2] '' targetSet aStar b i isV) :=
      min_le_left _ _
    have hεR : ε ≤ sSup ((mwuMap aStar b)^[2 * i + 2] '' targetSet aStar b i isV) - R₀ :=
      min_le_right _ _
    refine ⟨ε, lt_min (sub_pos.mpr hL.1) (sub_pos.mpr hR.2), ?_⟩
    rw [himg]
    exact Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨ε₁, hε₁, h1⟩ := hone true
  obtain ⟨ε₂, hε₂, h2⟩ := hone false
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun isV ↦ ?_⟩
  cases isV
  · exact (Icc_subset_Icc (by linarith [min_le_right ε₁ ε₂])
      (by linarith [min_le_right ε₁ ε₂])).trans h2
  · exact (Icc_subset_Icc (by linarith [min_le_left ε₁ ε₂])
      (by linarith [min_le_left ε₁ ε₂])).trans h1

/-- Core tracking theorem for general varying-rate MWU trajectories `varRateIter b aSeq`:
for $b \in (0, 1) \setminus \{1/2\}$ and $a^\star > u_b$, given an interval
$[\gamma, \delta] \subseteq [0, 1]$ on which `aSeq n` are continuous, $a_n \to a^\star$ uniformly,
and `varRateIter b aSeq n '' Icc γ δ` covers $K_{a^\star} \cup J_{a^\star}$ for all
$n \ge n^\star$, there is a single strictly increasing sequence $n_i$ tracking every binary choice
sequence $c : \mathbb{N} \to \mathrm{Bool}$ through $V_{a^\star}^i$ and $U_{a^\star}^i$. -/
theorem varRateIter_tracking_on {b aStar γ δ : ℝ} {aSeq : ℕ → ℝ → ℝ}
    (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2) (haStar : uThreshold b < aStar)
    (hgle : γ ≤ δ) (hsub : Icc γ δ ⊆ Icc (0 : ℝ) 1)
    (hcont : ∀ k, ContinuousOn (aSeq k) (Icc γ δ))
    (hunif : TendstoUniformlyOn aSeq (fun _ ↦ aStar) atTop (Icc γ δ))
    {nStar : ℕ}
    (hcover : ∀ n ≥ nStar,
      turbulentSetK aStar b ∪ turbulentSetJ aStar b ⊆ (varRateIter b aSeq n) '' Icc γ δ) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      ∀ c : ℕ → Bool, ∃ x₀ ∈ Icc γ δ, ∀ i : ℕ,
        varRateIter b aSeq (n i) x₀ ∈
          cond (c i) (decaySetV aStar b i) (decaySetU aStar b i) := by
  classical
  let L₀ := min (turbulentKLeft aStar b) (turbulentJLeft aStar b)
  let R₀ := max (turbulentKRight aStar b) (turbulentJRight aStar b)
  have hLR_union : turbulentSetK aStar b ∪ turbulentSetJ aStar b ⊆ Icc L₀ R₀ :=
    union_subset
      (by rw [turbulentSetK_def]; exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))
      (by rw [turbulentSetJ_def]; exact Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))
  have hL₀_lt_R₀ : L₀ ≤ R₀ :=
    (min_le_left _ _).trans ((turbulentKLeft_lt_turbulentKRight aStar b).le.trans (le_max_left _ _))
  let ε : ℕ → ℝ := fun i ↦ Classical.choose (exists_margin_for_level hb hb_ne haStar i)
  have hε_spec : ∀ i, 0 < ε i ∧ ∀ isV : Bool,
      Icc (L₀ - ε i) (R₀ + ε i) ⊆ (mwuMap aStar b)^[2 * i + 2] '' targetSet aStar b i isV :=
    fun i ↦ Classical.choose_spec (exists_margin_for_level hb hb_ne haStar i)
  have hm_ex : ∀ i : ℕ, ∃ m₀ : ℕ, ∀ t ≥ m₀, ∀ x₀ ∈ Icc γ δ,
      |varRateIter b aSeq (t + (2 * i + 2)) x₀ -
        (mwuMap aStar b)^[2 * i + 2] (varRateIter b aSeq t x₀)| ≤ ε i :=
    fun i ↦ varRateIter_tendstoUniformlyOn_iterate (Ioo_subset_Icc_self hb) hsub hunif
      (2 * i + 2) (ε i) (hε_spec i).1
  let m : ℕ → ℕ := fun i ↦ Classical.choose (hm_ex i)
  have hm_spec : ∀ i t, m i ≤ t → ∀ x₀ ∈ Icc γ δ,
      |varRateIter b aSeq (t + (2 * i + 2)) x₀ -
        (mwuMap aStar b)^[2 * i + 2] (varRateIter b aSeq t x₀)| ≤ ε i :=
    fun i ↦ Classical.choose_spec (hm_ex i)
  let n : ℕ → ℕ := Nat.rec (max nStar (m 0))
    fun i prev ↦ prev + 2 * (i + 1) + 2 * ((m (i + 1) - (prev + 2 * (i + 1)) + 1) / 2)
  have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun i ↦ by dsimp [n]; omega
  have hn_ge_m : ∀ i, m i ≤ n i := fun i ↦ by
    cases i with
    | zero => exact le_max_right _ _
    | succ i => dsimp [n]; omega
  have hn_ge_m0 : ∀ i, m 0 ≤ n i := fun i ↦ (hn_ge_m 0).trans (hn_mono.monotone (Nat.zero_le i))
  have hpert : ∀ (i t : ℕ) (isV : Bool) (u v : ℝ),
      m i ≤ t → u ≤ v → Icc u v ⊆ Icc γ δ →
      varRateIter b aSeq t '' Icc u v = targetSet aStar b i isV →
      turbulentSetK aStar b ∪ turbulentSetJ aStar b ⊆
        varRateIter b aSeq (t + (2 * i + 2)) '' Icc u v := by
    intro i t isV u v ht huv huv_sub himg
    have hcov_fat := (hε_spec i).2 isV
    have hL_in : L₀ - ε i ∈ (mwuMap aStar b)^[2 * i + 2] '' targetSet aStar b i isV :=
      hcov_fat ⟨le_rfl, by linarith [(hε_spec i).1]⟩
    have hR_in : R₀ + ε i ∈ (mwuMap aStar b)^[2 * i + 2] '' targetSet aStar b i isV :=
      hcov_fat ⟨by linarith [(hε_spec i).1], le_rfl⟩
    rw [← himg] at hL_in hR_in
    obtain ⟨_, ⟨p₁, hp₁, rfl⟩, hp₁_eq⟩ := hL_in
    obtain ⟨_, ⟨p₂, hp₂, rfl⟩, hp₂_eq⟩ := hR_in
    have h_est₁ := abs_le.mp (hm_spec i t ht p₁ (huv_sub hp₁))
    have h_est₂ := abs_le.mp (hm_spec i t ht p₂ (huv_sub hp₂))
    have hp₁_le : varRateIter b aSeq (t + (2 * i + 2)) p₁ ≤ L₀ := by linarith [hp₁_eq, h_est₁.2]
    have hp₂_ge : R₀ ≤ varRateIter b aSeq (t + (2 * i + 2)) p₂ := by linarith [hp₂_eq, h_est₂.1]
    have hord : (varRateIter b aSeq (t + (2 * i + 2)) '' Icc u v).OrdConnected :=
      (isPreconnected_Icc.image _
        ((continuousOn_varRateIter hsub hcont _).mono huv_sub)).ordConnected
    exact hLR_union.trans ((Icc_subset_Icc hp₁_le hp₂_ge).trans
      (hord.out (mem_image_of_mem _ hp₁) (mem_image_of_mem _ hp₂)))
  have heven_preserve : ∀ (q t : ℕ) (u v : ℝ),
      m 0 ≤ t → u ≤ v → Icc u v ⊆ Icc γ δ →
      turbulentSetK aStar b ∪ turbulentSetJ aStar b ⊆ varRateIter b aSeq t '' Icc u v →
      turbulentSetK aStar b ∪ turbulentSetJ aStar b ⊆
        varRateIter b aSeq (t + 2 * q) '' Icc u v := by
    intro q t u v ht huv huv_sub hB_cov
    induction q with
    | zero => simpa using hB_cov
    | succ q ih =>
      have hK_cov : IntervalCovers (varRateIter b aSeq (t + 2 * q)) u v
          (turbulentKLeft aStar b) (turbulentKRight aStar b) := by
        rw [intervalCovers_iff]
        refine ⟨huv, (turbulentKLeft_lt_turbulentKRight aStar b).le, ?_⟩
        rw [← turbulentSetK_def]
        exact subset_union_left.trans ih
      obtain ⟨u', v', hu', huv', hv', _, himg', _⟩ :=
        hK_cov.exists_exact_subinterval ((continuousOn_varRateIter hsub hcont _).mono huv_sub)
      have huv'_sub : Icc u' v' ⊆ Icc γ δ := (Icc_subset_Icc hu' hv').trans huv_sub
      have h_next := hpert 0 (t + 2 * q) true u' v' (ht.trans (Nat.le_add_right _ _)) huv'
        huv'_sub (by rw [targetSet_zero_true, turbulentSetK_def, himg'])
      rw [show t + 2 * (q + 1) = (t + 2 * q) + (2 * 0 + 2) by omega]
      exact h_next.trans (image_mono (Icc_subset_Icc hu' hv'))
  have hex_exact_lvl : ∀ (i t : ℕ) (isV : Bool) (u v : ℝ),
      u ≤ v → Icc u v ⊆ Icc γ δ →
      turbulentSetK aStar b ∪ turbulentSetJ aStar b ⊆ varRateIter b aSeq t '' Icc u v →
      ∃ u' v' : ℝ, u ≤ u' ∧ u' ≤ v' ∧ v' ≤ v ∧
        varRateIter b aSeq t '' Icc u' v' = targetSet aStar b i isV := by
    intro i t isV u v huv hsub_uv hB
    have hcov : IntervalCovers (varRateIter b aSeq t) u v
        (targetLeft aStar b i isV) (targetRight aStar b i isV) := by
      rw [intervalCovers_iff]
      refine ⟨huv, (targetLeft_lt_targetRight aStar b i isV).le, ?_⟩
      rw [← targetSet_eq_Icc]
      exact (targetSet_subset_union i isV).trans hB
    obtain ⟨u', v', hu', huv', hv', _, himg', _⟩ :=
      hcov.exists_exact_subinterval ((continuousOn_varRateIter hsub hcont t).mono hsub_uv)
    exact ⟨u', v', hu', huv', hv', by rw [targetSet_eq_Icc, himg']⟩
  refine ⟨n, hn_mono, fun c ↦ ?_⟩
  let Good : ℕ → ℝ × ℝ → Prop := fun i p ↦
    p.1 ≤ p.2 ∧ Icc p.1 p.2 ⊆ Icc γ δ ∧
      varRateIter b aSeq (n i) '' Icc p.1 p.2 = targetSet aStar b i (c i)
  have hbase_ex : ∃ p : ℝ × ℝ, Good 0 p := by
    obtain ⟨u, v, hu, huv, hv, himg⟩ :=
      hex_exact_lvl 0 (n 0) (c 0) γ δ hgle Subset.rfl (hcover (n 0) (le_max_left _ _))
    exact ⟨(u, v), huv, Icc_subset_Icc hu hv, himg⟩
  have hnext_ex : ∀ i (p : ℝ × ℝ), Good i p →
      ∃ q : ℝ × ℝ, p.1 ≤ q.1 ∧ q.2 ≤ p.2 ∧ Good (i + 1) q := by
    rintro i ⟨u, v⟩ ⟨huv, huv_sub, himg⟩
    have hB0 : turbulentSetK aStar b ∪ turbulentSetJ aStar b ⊆
        varRateIter b aSeq (n i + (2 * i + 2)) '' Icc u v :=
      hpert i (n i) (c i) u v (hn_ge_m i) huv huv_sub himg
    have hB1 : turbulentSetK aStar b ∪ turbulentSetJ aStar b ⊆
        varRateIter b aSeq (n (i + 1)) '' Icc u v := by
      have h_eq : n (i + 1) =
          (n i + (2 * i + 2)) + 2 * ((m (i + 1) - (n i + 2 * (i + 1)) + 1) / 2) := by
        dsimp [n]; ring
      rw [h_eq]
      exact heven_preserve ((m (i + 1) - (n i + 2 * (i + 1)) + 1) / 2)
        (n i + (2 * i + 2)) u v ((hn_ge_m0 i).trans (Nat.le_add_right _ _)) huv huv_sub hB0
    obtain ⟨u', v', hu', huv', hv', himg'⟩ :=
      hex_exact_lvl (i + 1) (n (i + 1)) (c (i + 1)) u v huv huv_sub hB1
    exact ⟨(u', v'), hu', hv', huv', (Icc_subset_Icc hu' hv').trans huv_sub, himg'⟩
  let stepPair : ℕ → ℝ × ℝ → ℝ × ℝ := fun i p ↦
    if h : Good i p then Classical.choose (hnext_ex i p h) else p
  let pair : ℕ → ℝ × ℝ := Nat.rec (Classical.choose hbase_ex) stepPair
  have hpair_good : ∀ i, Good i (pair i) ∧
      (pair i).1 ≤ (pair (i + 1)).1 ∧ (pair (i + 1)).2 ≤ (pair i).2 := by
    intro i
    induction i with
    | zero =>
      have hg0 : Good 0 (pair 0) := Classical.choose_spec hbase_ex
      have hstep : stepPair 0 (pair 0) = Classical.choose (hnext_ex 0 (pair 0) hg0) := by
        dsimp only [stepPair]
        split_ifs
        rfl
      have hs0 := Classical.choose_spec (hnext_ex 0 (pair 0) hg0)
      change Good 0 (pair 0) ∧ (pair 0).1 ≤ (stepPair 0 (pair 0)).1 ∧
        (stepPair 0 (pair 0)).2 ≤ (pair 0).2
      rw [hstep]
      exact ⟨hg0, hs0.1, hs0.2.1⟩
    | succ i ih =>
      have hgi : Good (i + 1) (pair (i + 1)) := by
        rcases ih with ⟨hg_i, _⟩
        have hstep : stepPair i (pair i) = Classical.choose (hnext_ex i (pair i) hg_i) := by
          dsimp only [stepPair]
          split_ifs
          rfl
        change Good (i + 1) (stepPair i (pair i))
        rw [hstep]
        exact (Classical.choose_spec (hnext_ex i (pair i) hg_i)).2.2
      have hstep1 :
          stepPair (i + 1) (pair (i + 1)) =
            Classical.choose (hnext_ex (i + 1) (pair (i + 1)) hgi) := by
        dsimp only [stepPair]
        split_ifs
        rfl
      have hs := Classical.choose_spec (hnext_ex (i + 1) (pair (i + 1)) hgi)
      change Good (i + 1) (pair (i + 1)) ∧
        (pair (i + 1)).1 ≤ (stepPair (i + 1) (pair (i + 1))).1 ∧
        (stepPair (i + 1) (pair (i + 1))).2 ≤ (pair (i + 1)).2
      rw [hstep1]
      exact ⟨hgi, hs.1, hs.2.1⟩
  have hmono_fst : Monotone (fun i ↦ (pair i).1) :=
    monotone_nat_of_le_succ fun i ↦ (hpair_good i).2.1
  have hanti_snd : Antitone (fun i ↦ (pair i).2) :=
    antitone_nat_of_succ_le fun i ↦ (hpair_good i).2.2
  have hcross : ∀ i j, (pair i).1 ≤ (pair j).2 := fun i j ↦
    (hmono_fst (le_max_left i j)).trans
      ((hpair_good (max i j)).1.1.trans (hanti_snd (le_max_right i j)))
  let x₀ : ℝ := sSup (Set.range fun i ↦ (pair i).1)
  have hbdd : BddAbove (Set.range fun i ↦ (pair i).1) :=
    ⟨(pair 0).2, by rintro _ ⟨i, rfl⟩; exact hcross i 0⟩
  have hx₀_mem : ∀ i : ℕ, x₀ ∈ Icc (pair i).1 (pair i).2 := fun i ↦
    ⟨le_csSup hbdd (mem_range_self i), csSup_le (Set.range_nonempty _) fun _ ⟨j, hj⟩ ↦
      hj ▸ hcross j i⟩
  refine ⟨x₀, (hpair_good 0).1.2.1 (hx₀_mem 0), fun i ↦ ?_⟩
  have himg_i :
      varRateIter b aSeq (n i) x₀ ∈ varRateIter b aSeq (n i) '' Icc (pair i).1 (pair i).2 :=
    mem_image_of_mem _ (hx₀_mem i)
  rw [(hpair_good i).1.2.2] at himg_i
  exact himg_i

/-- **Lemma 5.3 (`lemma:tracking`, `app:lemma:tracking`)** specialized to `dynIter b g a₀` on any
compact subinterval $[\gamma, \delta] \subset (0, 1)$ containing $b$ in its interior. -/
theorem dynIter_tracking {b aMin aMax γ δ : ℝ} {g : ℝ → ℝ} {a₀ : ℝ}
    (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2) (haMin : dThreshold b < aMin) (hle : aMin ≤ aMax)
    (hg_cont : Continuous g) (hg_bnd : ∀ r, g r ∈ Icc aMin aMax) (ha₀ : a₀ ∈ Icc aMin aMax)
    (hgb : γ < b) (hbd : b < δ) (hsub : Icc γ δ ⊆ Ioo 0 1) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      ∀ c : ℕ → Bool, ∃ x₀ ∈ Icc γ δ, ∀ i : ℕ,
        dynIter b g a₀ (n i) x₀ ∈
          cond (c i) (decaySetV (g 0) b i) (decaySetU (g 0) b i) := by
  have haStar_gt : dThreshold b < g 0 := haMin.trans_le (hg_bnd 0).1
  obtain ⟨ε, hε, hz', hperp_cov⟩ := exists_perpetualSet_sub_cover_turbulent hb hb_ne haStar_gt
  have haMin_z : zThreshold b < aMin := (zThreshold_le_dThreshold b).trans_lt haMin
  obtain ⟨nStar, hnStar⟩ :=
    dynIter_volume_expansion_of_lt hb haMin_z hle hg_cont hg_bnd ha₀ hε hz' hgb hbd hsub
  simp_rw [dynIter_eq_varRateIter] at hnStar ⊢
  exact varRateIter_tracking_on hb hb_ne ((uThreshold_le_dThreshold b).trans_lt haStar_gt)
    (hgb.trans hbd).le (hsub.trans Ioo_subset_Icc_self)
    (fun k ↦ continuousOn_dynRate (hsub.trans Ioo_subset_Icc_self) hg_cont k)
    (dynRate_tendstoUniformlyOn hb ((sThreshold_lt_dThreshold hb).trans haMin)
      hle hg_cont hg_bnd ha₀ hsub)
    (fun n hn ↦ hperp_cov.trans (hnStar n hn))

/-- **Lemma 5.3 (`lemma:tracking`, `Body/Turbulence.tex`, lines 56--58)**:
for $b \in (0, 1) \setminus \{1/2\}$, there exists $d_b$ (`dThreshold b`) such that for any
$a_{\min} > d_b$, continuous $g : \mathbb{R} \to [a_{\min}, a_{\max}]$, and
$a_0 \in [a_{\min}, a_{\max}]$, there exists a strictly increasing sequence $n_i$ realizing
every symbolic sequence in $(0, 1) \subseteq [0, 1]$. -/
theorem lemma_tracking {b : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2) :
    ∃ d_b : ℝ, sThreshold b < d_b ∧
      ∀ {aMin aMax a₀ : ℝ} {g : ℝ → ℝ}, d_b < aMin → aMin ≤ aMax →
        Continuous g → (∀ r, g r ∈ Icc aMin aMax) → a₀ ∈ Icc aMin aMax →
        ∃ n : ℕ → ℕ, StrictMono n ∧
          ∀ c : ℕ → Bool, ∃ x₀ ∈ Ioo (0 : ℝ) 1, ∀ i : ℕ,
            dynIter b g a₀ (n i) x₀ ∈
              cond (c i) (decaySetV (g 0) b i) (decaySetU (g 0) b i) := by
  refine ⟨dThreshold b, sThreshold_lt_dThreshold hb, fun haMin hle hg_cont hg_bnd ha₀ ↦ ?_⟩
  let γ : ℝ := b / 2
  let δ : ℝ := (b + 1) / 2
  have hgb : γ < b := half_lt_self hb.1
  have hbd : b < δ := by dsimp [δ]; linarith [hb.2]
  have hsub : Icc γ δ ⊆ Ioo (0 : ℝ) 1 :=
    Icc_subset_Ioo (half_pos hb.1) (by dsimp [δ]; linarith [hb.2])
  obtain ⟨n, hn, htrack⟩ :=
    dynIter_tracking hb hb_ne haMin hle hg_cont hg_bnd ha₀ hgb hbd hsub
  exact ⟨n, hn, fun c ↦ let ⟨x₀, hx₀, hc⟩ := htrack c; ⟨x₀, hsub hx₀, hc⟩⟩

end TrackingLemma

/-! ### 3. Uncountable scrambled binary sequences (`app:theorem:dynamic-li-yorke`) -/

section ScrambledBinarySequences

/-- A set $S \subseteq (\mathbb{N} \to \mathrm{Bool})$ is scrambled if every distinct pair
agrees infinitely often and differs infinitely often. -/
def IsScrambledBinarySeqSet (S : Set (ℕ → Bool)) : Prop :=
  S.Pairwise fun s t ↦ (∀ N : ℕ, ∃ k ≥ N, s k ≠ t k) ∧ (∀ N : ℕ, ∃ l ≥ N, s l = t l)

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨e, he⟩ := (countable_iff_exists_surjective (α := ℕ → Bool)).mp h
  obtain ⟨k, hk⟩ := he fun n ↦ !(e n n)
  have hkk : e k k = !(e k k) := congrFun hk k
  cases e k k <;> simp at hkk

private def finiteDiffSetoid : Setoid (ℕ → Bool) where
  r s t := {k : ℕ | s k ≠ t k}.Finite
  iseqv :=
    ⟨fun _ ↦ by simp,
     fun h ↦ by simpa [ne_comm] using h,
     fun {s t u} hst htu ↦ (hst.union htu).subset fun k hsu ↦ by
       by_contra hnot
       simp only [mem_union, mem_ofPred_eq, not_or, not_ne_iff] at hnot
       exact hsu (hnot.1.trans hnot.2)⟩

private def flipFinset (s : ℕ → Bool) (F : Finset ℕ) : ℕ → Bool :=
  fun k ↦ if k ∈ F then !(s k) else s k

private def interleaveFalse (s : ℕ → Bool) : ℕ → Bool :=
  fun k ↦ if Even k then false else s (k / 2)

/-- **Uncountable scrambled binary sequence set** (`Appendix/OmittedProofsTurbulence.tex`,
lines 139--152): quotienting `ℕ → Bool` by finite differences and interleaving `false` at even
indices produces an uncountable scrambled family of binary sequences. -/
theorem exists_uncountable_scrambled_seq :
    ∃ S : Set (ℕ → Bool), ¬ S.Countable ∧ IsScrambledBinarySeqSet S := by
  have hquot_uncountable : ¬ Countable (Quotient finiteDiffSetoid) := by
    intro hquot
    let decode : Quotient finiteDiffSetoid × Finset ℕ → (ℕ → Bool) :=
      fun p ↦ flipFinset (Quotient.out p.1) p.2
    have hsurj : Surjective decode := by
      intro t
      let q := Quotient.mk finiteDiffSetoid t
      have hr : finiteDiffSetoid.r (Quotient.out q) t := Quotient.exact (Quotient.out_eq q)
      refine ⟨(q, hr.toFinset), ?_⟩
      ext k
      dsimp only [decode, flipFinset]
      split_ifs with hk
      · have hne : Quotient.out q k ≠ t k := (Finite.mem_toFinset hr).mp hk
        cases h1 : Quotient.out q k <;> cases h2 : t k <;> simp_all
      · by_contra hne
        exact hk ((Finite.mem_toFinset hr).mpr hne)
    exact not_countable_nat_bool hsurj.countable
  let f : Quotient finiteDiffSetoid → (ℕ → Bool) := fun q ↦ interleaveFalse (Quotient.out q)
  have hf_inj : Injective f := by
    intro q₁ q₂ heq
    have hout : Quotient.out q₁ = Quotient.out q₂ := by
      ext k
      have hk := congrFun heq (2 * k + 1)
      simp only [f, interleaveFalse, show ¬ Even (2 * k + 1) by simp,
        show (2 * k + 1) / 2 = k by omega] at hk
      exact hk
    calc q₁ = Quotient.mk finiteDiffSetoid (Quotient.out q₁) := (Quotient.out_eq q₁).symm
      _ = Quotient.mk finiteDiffSetoid (Quotient.out q₂) := by rw [hout]
      _ = q₂ := Quotient.out_eq q₂
  refine ⟨Set.range f, fun hcnt ↦ ?_, fun _ hs₁ _ hs₂ hne ↦ ?_⟩
  · have : Countable (Set.range f) := hcnt.to_subtype
    exact hquot_uncountable (hf_inj.codRestrict (fun q ↦ Set.mem_range_self q)).countable
  · obtain ⟨q₁, rfl⟩ := hs₁
    obtain ⟨q₂, rfl⟩ := hs₂
    have hq_ne : q₁ ≠ q₂ := fun h ↦ hne (congrArg f h)
    have hinf : ({k : ℕ | Quotient.out q₁ k ≠ Quotient.out q₂ k}).Infinite := by
      intro hfin
      exact hq_ne (calc q₁ = Quotient.mk finiteDiffSetoid (Quotient.out q₁) :=
          (Quotient.out_eq q₁).symm
        _ = Quotient.mk finiteDiffSetoid (Quotient.out q₂) := Quotient.sound hfin
        _ = q₂ := Quotient.out_eq q₂)
    refine ⟨fun N ↦ ?_, fun N ↦ ⟨2 * N, by omega, ?_⟩⟩
    · obtain ⟨k, hk_diff, hkN⟩ := hinf.exists_gt N
      refine ⟨2 * k + 1, by omega, ?_⟩
      simpa [f, interleaveFalse, show ¬ Even (2 * k + 1) by simp,
        show (2 * k + 1) / 2 = k by omega] using hk_diff
    · have hev : Even (2 * N) := even_two_mul N
      simp [f, interleaveFalse, hev]

end ScrambledBinarySequences

/-! ### 4. Dynamic Li--Yorke chaos (`theorem:dynamic-li-yorke`, `app:theorem:dynamic-li-yorke`) -/

section DynamicLiYorkeChaos

private lemma turbulent_disjoint_gap {b aStar : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2)
    (haStar : uThreshold b < aStar) :
    ∃ δ > 0, ∀ x ∈ turbulentSetK aStar b, ∀ y ∈ turbulentSetJ aStar b, δ ≤ dist x y := by
  let kL := turbulentKLeft aStar b
  let kR := turbulentKRight aStar b
  let jL := turbulentJLeft aStar b
  let jR := turbulentJRight aStar b
  have hk_lt := turbulentKLeft_lt_turbulentKRight aStar b
  have hj_lt := turbulentJLeft_lt_turbulentJRight aStar b
  have hdisj := disjoint_turbulentSetK_turbulentSetJ hb hb_ne haStar
  rw [turbulentSetK_def, turbulentSetJ_def] at hdisj
  rcases lt_or_ge kR jL with h | h
  · exact ⟨jL - kR, sub_pos.mpr h, fun x hx y hy ↦ by
      rw [turbulentSetK_def] at hx; rw [turbulentSetJ_def] at hy
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hx.2, hy.1])]
      linarith [hx.2, hy.1]⟩
  · have hkj : jR < kL := by
      by_contra hle
      push Not at hle
      have hmem : max kL jL ∈ Icc kL kR ∩ Icc jL jR :=
        ⟨⟨le_max_left _ _, max_le hk_lt.le h⟩, ⟨le_max_right _ _, max_le hle hj_lt.le⟩⟩
      exact Set.disjoint_left.mp hdisj hmem.1 hmem.2
    exact ⟨kL - jR, sub_pos.mpr hkj, fun x hx y hy ↦ by
      rw [turbulentSetK_def] at hx; rw [turbulentSetJ_def] at hy
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1, hy.2])]
      linarith [hx.1, hy.2]⟩

private theorem isTrajectoryLiYorkeChaoticOn_of_tracking {b aStar : ℝ} {traj : ℕ → ℝ → ℝ}
    {D : Set ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2) (haStar : uThreshold b < aStar)
    {n : ℕ → ℕ} (hn : StrictMono n)
    (htrack : ∀ c : ℕ → Bool, ∃ x₀ ∈ D, ∀ i : ℕ,
      traj (n i) x₀ ∈ cond (c i) (decaySetV aStar b i) (decaySetU aStar b i)) :
    IsTrajectoryLiYorkeChaoticOn traj D := by
  classical
  obtain ⟨S', hS'_uncount, hS'_scr⟩ := exists_uncountable_scrambled_seq
  let xOf : (ℕ → Bool) → ℝ := fun c ↦ Classical.choose (htrack c)
  have hxOf_mem : ∀ c, xOf c ∈ D := fun c ↦ (Classical.choose_spec (htrack c)).1
  have hxOf_hit : ∀ c i,
      traj (n i) (xOf c) ∈ cond (c i) (decaySetV aStar b i) (decaySetU aStar b i) :=
    fun c i ↦ (Classical.choose_spec (htrack c)).2 i
  have hdisj : ∀ c₁ c₂ k, c₁ k ≠ c₂ k →
      traj (n k) (xOf c₁) ≠ traj (n k) (xOf c₂) := by
    intro c₁ c₂ k hne heq
    have h1 := hxOf_hit c₁ k
    have h2 := hxOf_hit c₂ k
    cases hc1 : c₁ k <;> cases hc2 : c₂ k
    · exact hne (hc1.trans hc2.symm)
    · rw [hc1] at h1; rw [hc2] at h2; rw [heq] at h1
      exact Disjoint.notMem_of_mem_left (disjoint_decaySetV_decaySetU hb hb_ne haStar k k).symm
        h1 h2
    · rw [hc1] at h1; rw [hc2] at h2; rw [heq] at h1
      exact Disjoint.notMem_of_mem_left (disjoint_decaySetV_decaySetU hb hb_ne haStar k k)
        h1 h2
    · exact hne (hc1.trans hc2.symm)
  have hxOf_inj : InjOn xOf S' := by
    intro c₁ hc₁ c₂ hc₂ heq
    by_contra hne
    obtain ⟨k, _, hk⟩ := (hS'_scr hc₁ hc₂ hne).1 0
    exact hdisj c₁ c₂ k hk (congrArg (traj (n k)) heq)
  obtain ⟨δ, hδ, hδ_gap⟩ := turbulent_disjoint_gap hb hb_ne haStar
  rw [isTrajectoryLiYorkeChaoticOn_iff]
  refine ⟨xOf '' S', fun _ ⟨c, _, hc⟩ ↦ hc ▸ hxOf_mem c, fun hQ_cnt ↦ ?_, ?_⟩
  · have : Countable (xOf '' S') := hQ_cnt.to_subtype
    let fQ : S' → xOf '' S' := fun c ↦ ⟨xOf c.1, mem_image_of_mem xOf c.2⟩
    have hfQ_inj : Injective fQ := fun c₁ c₂ heq ↦
      Subtype.ext (hxOf_inj c₁.2 c₂.2 (congrArg Subtype.val heq))
    have hcntS' : Countable S' := hfQ_inj.countable
    exact hS'_uncount (Set.countable_coe_iff.mp hcntS')
  · rw [isTrajectoryScrambledSet_iff]
    rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ hpq
    have hne : c₁ ≠ c₂ := fun h ↦ hpq (congrArg xOf h)
    obtain ⟨hdiff, hsame⟩ := hS'_scr hc₁ hc₂ hne
    rw [isTrajectoryScrambledPair_iff]
    refine ⟨fun ε hε N ↦ ?_, δ, hδ, fun N ↦ ?_⟩
    · have hV := (Metric.tendsto_atTop.mp (decaySetV_diam_tendsto_zero hb hb_ne haStar)) ε hε
      have hU := (Metric.tendsto_atTop.mp (decaySetU_diam_tendsto_zero hb hb_ne haStar)) ε hε
      obtain ⟨N₁, hN₁⟩ := hV
      obtain ⟨N₂, hN₂⟩ := hU
      obtain ⟨l, hl_ge, hl_eq⟩ := hsame (max N (max N₁ N₂))
      refine ⟨n l, (le_max_left _ _).trans (hl_ge.trans (hn.id_le l)), ?_⟩
      have h1 := hxOf_hit c₁ l
      have h2 := hxOf_hit c₂ l
      rw [← hl_eq] at h2
      cases hc : c₁ l
      · simp only [hc, Bool.cond_false] at h1 h2
        have hd : dist (traj (n l) (xOf c₁)) (traj (n l) (xOf c₂)) ≤
            diam (decaySetU aStar b l) :=
          Metric.dist_le_diam_of_mem (decaySetU_eq_Icc aStar b l ▸ isBounded_Icc _ _) h1 h2
        have hdU := hN₂ l ((le_max_right N₁ N₂).trans ((le_max_right N _).trans hl_ge))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg] at hdU
        exact hd.trans_lt hdU
      · simp only [hc, Bool.cond_true] at h1 h2
        have hd : dist (traj (n l) (xOf c₁)) (traj (n l) (xOf c₂)) ≤
            diam (decaySetV aStar b l) :=
          Metric.dist_le_diam_of_mem (decaySetV_eq_Icc aStar b l ▸ isBounded_Icc _ _) h1 h2
        have hdV := hN₁ l ((le_max_left N₁ N₂).trans ((le_max_right N _).trans hl_ge))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg] at hdV
        exact hd.trans_lt hdV
    · obtain ⟨k, hk_ge, hk_ne⟩ := hdiff N
      refine ⟨n k, hk_ge.trans (hn.id_le k), ?_⟩
      have h1 := hxOf_hit c₁ k
      have h2 := hxOf_hit c₂ k
      cases hc1 : c₁ k <;> cases hc2 : c₂ k
      · exact absurd (hc1.trans hc2.symm) hk_ne
      · rw [hc1] at h1; rw [hc2] at h2
        rw [dist_comm]
        exact hδ_gap _ (decaySetV_subset_K aStar b k h2) _ (decaySetU_subset_J aStar b k h1)
      · rw [hc1] at h1; rw [hc2] at h2
        exact hδ_gap _ (decaySetV_subset_K aStar b k h1) _ (decaySetU_subset_J aStar b k h2)
      · exact absurd (hc1.trans hc2.symm) hk_ne

lemma IsTrajectoryLiYorkeChaoticOn.mono {X Y : Type*} [PseudoMetricSpace Y]
    {traj : ℕ → X → Y} {D₁ D₂ : Set X} (h : IsTrajectoryLiYorkeChaoticOn traj D₁)
    (hsub : D₁ ⊆ D₂) : IsTrajectoryLiYorkeChaoticOn traj D₂ := by
  rw [isTrajectoryLiYorkeChaoticOn_iff] at h ⊢
  obtain ⟨S, hSD, hcnt, hscr⟩ := h
  exact ⟨S, hSD.trans hsub, hcnt, hscr⟩

lemma IsNonautonomousLiYorkeChaoticOn.mono {X : Type*} [PseudoMetricSpace X]
    {F : X → ℕ → X} {D₁ D₂ : Set X} (h : IsNonautonomousLiYorkeChaoticOn F D₁)
    (hsub : D₁ ⊆ D₂) : IsNonautonomousLiYorkeChaoticOn F D₂ := by
  rw [isNonautonomousLiYorkeChaoticOn_iff] at h ⊢
  obtain ⟨S, hSD, hcnt, hscr⟩ := h
  exact ⟨S, hSD.trans hsub, hcnt, hscr⟩

/-- Normalized 1D trajectory Li--Yorke chaos (`theorem:dynamic-li-yorke`,
`app:theorem:dynamic-li-yorke`): for $b \in (0, 1) \setminus \{1/2\}$, $a_{\min} > d_b$,
$g : \mathbb{R} \to [a_{\min}, a_{\max}]$ continuous, and $a_0 \in [a_{\min}, a_{\max}]$, the
trajectory family `dynIter b g a₀` is Li--Yorke chaotic on $(0, 1)$. -/
theorem dynIter_isTrajectoryLiYorkeChaoticOn {b aMin aMax a₀ : ℝ} {g : ℝ → ℝ}
    (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2) (haMin : dThreshold b < aMin) (hle : aMin ≤ aMax)
    (hg_cont : Continuous g) (hg_bnd : ∀ r, g r ∈ Icc aMin aMax) (ha₀ : a₀ ∈ Icc aMin aMax) :
    IsTrajectoryLiYorkeChaoticOn (dynIter b g a₀) (Ioo 0 1) := by
  let γ : ℝ := b / 2
  let δ : ℝ := (b + 1) / 2
  have hgb : γ < b := half_lt_self hb.1
  have hbd : b < δ := by dsimp [δ]; linarith [hb.2]
  have hsub : Icc γ δ ⊆ Ioo (0 : ℝ) 1 :=
    Icc_subset_Ioo (half_pos hb.1) (by dsimp [δ]; linarith [hb.2])
  obtain ⟨n, hn, htrack⟩ :=
    dynIter_tracking hb hb_ne haMin hle hg_cont hg_bnd ha₀ hgb hbd hsub
  have haStar_u : uThreshold b < g 0 :=
    (uThreshold_le_dThreshold b).trans_lt (haMin.trans_le (hg_bnd 0).1)
  exact isTrajectoryLiYorkeChaoticOn_of_tracking hb hb_ne haStar_u hn
    fun c ↦ let ⟨x₀, hx₀, hc⟩ := htrack c; ⟨x₀, hsub hx₀, hc⟩

private lemma dist_fin2_fst_le (u v : EuclideanSpace ℝ (Fin 2)) :
    dist (u 0) (v 0) ≤ dist u v := by
  simpa [dist_eq_norm] using PiLp.norm_apply_le (u - v) 0

private lemma dist_fin2_le_add (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ≤ dist (u 0) (v 0) + dist (u 1) (v 1) := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    change ‖u 0 - v 0‖ ^ 2 + ‖u 1 - v 1‖ ^ 2 ≤ (‖u 0 - v 0‖ + ‖u 1 - v 1‖) ^ 2
    nlinarith [norm_nonneg (u 0 - v 0), norm_nonneg (u 1 - v 1)]⟩

/-- Two-dimensional normalized non-autonomous Li--Yorke chaos (`theorem:dynamic-li-yorke`,
`app:theorem:dynamic-li-yorke`): `normAdaptiveStep b g` is Li--Yorke chaotic on
$\{(x, r) \in \mathbb{R}^2 \mid x \in (0, 1),\ r = 0\}$. -/
theorem normAdaptiveStep_isNonautonomousLiYorkeChaoticOn {b aMin aMax : ℝ} {g : ℝ → ℝ}
    (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2) (haMin : dThreshold b < aMin) (hle : aMin ≤ aMax)
    (hg_cont : Continuous g) (hg_bnd : ∀ r, g r ∈ Icc aMin aMax) :
    IsNonautonomousLiYorkeChaoticOn (normAdaptiveStep b g)
      {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Ioo (0 : ℝ) 1 ∧ z 1 = 0} := by
  have h1d := dynIter_isTrajectoryLiYorkeChaoticOn hb hb_ne haMin hle hg_cont hg_bnd (hg_bnd 0)
  rw [isTrajectoryLiYorkeChaoticOn_iff] at h1d
  obtain ⟨Q, hQ_sub, hQ_uncount, hQ_scr⟩ := h1d
  let embed : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![x, 0]
  have hembed_inj : Injective embed := fun x y hxy ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hxy
    simpa [embed] using this
  let F := normAdaptiveStep b g
  rw [isNonautonomousLiYorkeChaoticOn_iff]
  refine ⟨embed '' Q, ?_, fun hcnt ↦ ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hQ_sub hx, by simp [embed]⟩
  · have : Countable (embed '' Q) := hcnt.to_subtype
    let φ : Q → embed '' Q := fun x ↦ ⟨embed x.1, mem_image_of_mem embed x.2⟩
    have hφ_inj : Injective φ := fun x y hxy ↦
      Subtype.ext (hembed_inj (congrArg Subtype.val hxy))
    have hcntQ : Countable Q := hφ_inj.countable
    exact hQ_uncount (Set.countable_coe_iff.mp hcntQ)
  · rw [isNonautonomousScrambledSet_iff]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    have hne : p ≠ q := fun h ↦ hpq (congrArg embed h)
    have hpair1d := (isTrajectoryScrambledPair_iff (traj := dynIter b g (g 0))).mp
      (isTrajectoryScrambledSet_iff.mp hQ_scr hp hq hne)
    obtain ⟨hprox1d, δ, hδ, hsep1d⟩ := hpair1d
    have hg0_eq : ∀ x : ℝ, g ((embed x) 1) = g 0 := fun x ↦ by simp [embed]
    have hfst : ∀ x n, nonautonomousOrbit F (embed x) n 0 = dynIter b g (g 0) n x := fun x n ↦ by
      rw [nonautonomousOrbit_normAdaptiveStep_fst, hg0_eq x]
      rfl
    have hsnd_tendsto : ∀ x ∈ Q,
        Tendsto (fun n ↦ nonautonomousOrbit F (embed x) n 1) atTop (𝓝 0) := by
      intro x hx
      have hlim := dynCumSum_div_tendsto_zero hb ((sThreshold_lt_dThreshold hb).trans haMin) hle
        hg_bnd (hg_bnd 0) (hQ_sub hx)
      rw [← tendsto_add_atTop_iff_nat 1] at hlim ⊢
      refine hlim.congr fun n ↦ ?_
      rw [nonautonomousOrbit_normAdaptiveStep_snd b g (embed x) (by omega), hg0_eq x]
      rfl
    have hdist1_tendsto :
        Tendsto (fun n ↦
          dist (nonautonomousOrbit F (embed p) n 1) (nonautonomousOrbit F (embed q) n 1))
          atTop (𝓝 0) := by
      simpa using (hsnd_tendsto p hp).dist (hsnd_tendsto q hq)
    rw [isNonautonomousScrambledPair_iff]
    refine ⟨fun ε hε N ↦ ?_, δ, hδ, fun N ↦ ?_⟩
    · obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (hdist1_tendsto.eventually (Iio_mem_nhds (half_pos hε)))
      obtain ⟨n, hn, h0⟩ := hprox1d (ε / 2) (half_pos hε) (max N N₁)
      refine ⟨n, (le_max_left N N₁).trans hn, ?_⟩
      change dist (dynIter b g (g 0) n p) (dynIter b g (g 0) n q) < ε / 2 at h0
      rw [← hfst p n, ← hfst q n] at h0
      have h1 := hN₁ n ((le_max_right N N₁).trans hn)
      exact (dist_fin2_le_add _ _).trans_lt ((add_lt_add h0 h1).trans_eq (add_halves ε))
    · obtain ⟨n, hn, h0⟩ := hsep1d N
      change δ ≤ dist (dynIter b g (g 0) n p) (dynIter b g (g 0) n q) at h0
      rw [← hfst p n, ← hfst q n] at h0
      exact ⟨n, hn, h0.trans (dist_fin2_fst_le _ _)⟩

/-- Global two-dimensional non-autonomous Li--Yorke chaos for `normAdaptiveStep b g`
(`app:theorem:dynamic-li-yorke`, `Appendix/OmittedProofsTurbulence.tex`, lines 171--174). -/
theorem normAdaptiveStep_isNonautonomousLiYorkeChaotic {b aMin aMax : ℝ} {g : ℝ → ℝ}
    (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2) (haMin : dThreshold b < aMin) (hle : aMin ≤ aMax)
    (hg_cont : Continuous g) (hg_bnd : ∀ r, g r ∈ Icc aMin aMax) :
    IsNonautonomousLiYorkeChaotic (normAdaptiveStep b g) :=
  (normAdaptiveStep_isNonautonomousLiYorkeChaoticOn hb hb_ne haMin hle hg_cont hg_bnd).to_chaotic

lemma CongestionGame.eqShare_ne_half_iff (G : CongestionGame) :
    G.eqShare ≠ 1 / 2 ↔ G.gamma ≠ G.delta := by
  have hsum : G.delta + G.gamma ≠ 0 := (add_pos G.delta_pos G.gamma_pos).ne'
  rw [CongestionGame.eqShare_def, ne_eq, div_eq_div_iff hsum (by norm_num)]
  constructor <;> intro h heq <;> exact h (by linarith)

private lemma normRate_comp_continuous (G : CongestionGame) {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (fun r ↦ G.normRate (h r)) := by
  simp only [CongestionGame.normRate_def]
  exact (continuous_const.mul hh).mul continuous_const

private lemma nonautonomousOrbit_congestionAdaptiveStep_eq (G : CongestionGame) (h : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    nonautonomousOrbit (congestionAdaptiveStep G h) z n =
      nonautonomousOrbit (normAdaptiveStep G.eqShare (fun r ↦ G.normRate (h r))) z n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nonautonomousOrbit_succ, nonautonomousOrbit_succ, ih,
      congestionAdaptiveStep_eq_normAdaptiveStep]

/-- Subset Li--Yorke chaos for the congestion-game adaptive MWU dynamics `eq:old-update`
(`Body/Prelims.tex`, lines 65--68; `Body/Turbulence.tex`, lines 72--74). -/
theorem congestionAdaptiveStep_isNonautonomousLiYorkeChaoticOn (G : CongestionGame) {h : ℝ → ℝ}
    {aMin aMax : ℝ} (hb_ne : G.eqShare ≠ 1 / 2) (haMin : dThreshold G.eqShare < aMin)
    (hle : aMin ≤ aMax) (hh_cont : Continuous h)
    (hh_bnd : ∀ r, G.normRate (h r) ∈ Icc aMin aMax) :
    IsNonautonomousLiYorkeChaoticOn (congestionAdaptiveStep G h)
      {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Ioo (0 : ℝ) 1 ∧ z 1 = 0} := by
  have hnorm := normAdaptiveStep_isNonautonomousLiYorkeChaoticOn G.eqShare_mem_Ioo hb_ne haMin hle
    (normRate_comp_continuous G hh_cont) hh_bnd
  rw [isNonautonomousLiYorkeChaoticOn_iff] at hnorm ⊢
  rcases hnorm with ⟨S, hS, hcnt, hscr⟩
  refine ⟨S, hS, hcnt, ?_⟩
  rw [isNonautonomousScrambledSet_iff] at hscr ⊢
  intro p hp q hq hpq
  have hpair := hscr hp hq hpq
  simpa only [isNonautonomousScrambledPair_iff, nonautonomousOrbit_congestionAdaptiveStep_eq]
    using hpair

/-- Global non-autonomous Li--Yorke chaos for the congestion-game adaptive MWU dynamics
`congestionAdaptiveStep G h` (`eq:old-update`, `Body/Turbulence.tex`, lines 72--74). -/
theorem congestionAdaptiveStep_isNonautonomousLiYorkeChaotic (G : CongestionGame) {h : ℝ → ℝ}
    {aMin aMax : ℝ} (hb_ne : G.eqShare ≠ 1 / 2) (haMin : dThreshold G.eqShare < aMin)
    (hle : aMin ≤ aMax) (hh_cont : Continuous h)
    (hh_bnd : ∀ r, G.normRate (h r) ∈ Icc aMin aMax) :
    IsNonautonomousLiYorkeChaotic (congestionAdaptiveStep G h) :=
  (congestionAdaptiveStep_isNonautonomousLiYorkeChaoticOn
    G hb_ne haMin hle hh_cont hh_bnd).to_chaotic

/-- **Theorem 5.4 (`theorem:dynamic-li-yorke`, `app:theorem:dynamic-li-yorke`)**
(`Body/Turbulence.tex`, lines 72--74): for every $b \in (0, 1) \setminus \{1/2\}$, there exists
$d_b > s_b$ (`dThreshold b`) such that whenever a two-strategy congestion game has Nash share
$b = \frac{\delta}{\delta + \gamma}$ and continuous adaptive learning rate $\eta_n = h(r_n)$ with
normalized rates $N h(r) (\delta + \gamma) \in [a_{\min}, a_{\max}]$ above $d_b$, the
non-autonomous system of `eq:old-update` is Li--Yorke chaotic. -/
theorem theorem_dynamic_li_yorke {b : ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2) :
    ∃ d_b : ℝ, sThreshold b < d_b ∧
      ∀ (G : CongestionGame) (h : ℝ → ℝ) (aMin aMax : ℝ),
        G.eqShare = b → d_b < aMin → aMin ≤ aMax → Continuous h →
        (∀ r, G.normRate (h r) ∈ Icc aMin aMax) →
        IsNonautonomousLiYorkeChaotic (congestionAdaptiveStep G h) :=
  ⟨dThreshold b, sThreshold_lt_dThreshold hb, fun G _ _ _ hGb haMin hle hh_cont hh_bnd ↦
    congestionAdaptiveStep_isNonautonomousLiYorkeChaotic
      G (hGb ▸ hb_ne) (hGb ▸ haMin) hle hh_cont hh_bnd⟩

/-- **Repaired Corollary 5.5** (`Body/Turbulence.tex`, lines 77--79): for
$b \in (0, 1) \setminus \{1/2\}$ and $a^\star > d_b$, if $(a_n)_{n \in \mathbb{N}}$ is a sequence
of maps continuous on $[0, 1]$ converging uniformly on $[0, 1]$ to $a^\star$, then
`varRateIter b aSeq` is Li--Yorke chaotic on $[0, 1]$. -/
theorem varRateIter_isTrajectoryLiYorkeChaoticOn_of_tendstoUniformlyOn {b aStar : ℝ}
    {aSeq : ℕ → ℝ → ℝ} (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2) (haStar : dThreshold b < aStar)
    (hcont : ∀ n, ContinuousOn (aSeq n) (Icc 0 1))
    (hunif : TendstoUniformlyOn aSeq (fun _ ↦ aStar) atTop (Icc 0 1)) :
    IsTrajectoryLiYorkeChaoticOn (varRateIter b aSeq) (Icc 0 1) := by
  obtain ⟨ε, hε, hz', hperp_cov⟩ := exists_perpetualSet_sub_cover_turbulent hb hb_ne haStar
  obtain ⟨nDag, hnDag⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hunif) ε hε)
  have ha_ev : ∃ nDag : ℕ, ∀ n ≥ nDag, ∀ x₀ ∈ Icc (0 : ℝ) 1, aStar - ε ≤ aSeq n x₀ := by
    refine ⟨nDag, fun n hn x₀ hx₀ ↦ ?_⟩
    have hdist : |aStar - aSeq n x₀| < ε := by
      simpa [Real.dist_eq] using hnDag n hn x₀ hx₀
    linarith [(abs_lt.mp hdist).2]
  obtain ⟨γ, δ, hgb, hbd, hsub01, n₀, hn₀⟩ :=
    varRateIter_volume_expansion_eventually hb hz' hcont ha_ev
  have hsub01_Icc : Icc γ δ ⊆ Icc (0 : ℝ) 1 := hsub01.trans Ioo_subset_Icc_self
  have haStar_u : uThreshold b < aStar := (uThreshold_le_dThreshold b).trans_lt haStar
  obtain ⟨n, hn_mono, htrack⟩ := varRateIter_tracking_on hb hb_ne haStar_u (hgb.trans hbd).le
    hsub01_Icc (fun k ↦ (hcont k).mono hsub01_Icc) (hunif.mono hsub01_Icc)
    (fun m hm ↦ hperp_cov.trans (hn₀ m hm))
  exact isTrajectoryLiYorkeChaoticOn_of_tracking hb hb_ne haStar_u hn_mono
    fun c ↦ let ⟨x₀, hx₀, hc⟩ := htrack c; ⟨x₀, hsub01_Icc hx₀, hc⟩

/-- **Errata 3 Counterexample**: Corollary 5.5 (`Body/Turbulence.tex`, lines 77--79) fails if
continuity of $a_n$ on $[0, 1]$ is omitted. For all $b, a^\star \in \mathbb{R}$, defining
$a_0(x) = \frac{\log(x / (1 - x))}{x - b}$ for $x \in (0, 1) \setminus \{b\}$ (with
$a_0(x) = a^\star$ on $\{0, b, 1\}$) and $a_n(x) = a^\star$ for $n \ge 1$ gives a sequence
converging uniformly on $[0, 1]$ to $a^\star$ in one step whose time-$1$ image of $[0, 1]$ lies
in $\{0, 1/2, b, 1\}$, precluding Li--Yorke chaos on $[0, 1]$. -/
theorem counterexample_corollary_discontinuous (b aStar : ℝ) :
    ∃ aSeq : ℕ → ℝ → ℝ,
      TendstoUniformlyOn aSeq (fun _ ↦ aStar) atTop (Icc 0 1) ∧
      ¬ IsTrajectoryLiYorkeChaoticOn (varRateIter b aSeq) (Icc 0 1) := by
  let a0 : ℝ → ℝ := fun x ↦
    if x = 0 ∨ x = b ∨ x = 1 then aStar else Real.log (x / (1 - x)) / (x - b)
  let aSeq : ℕ → ℝ → ℝ
    | 0 => a0
    | _ + 1 => fun _ ↦ aStar
  have hunif : TendstoUniformlyOn aSeq (fun _ ↦ aStar) atTop (Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [eventually_atTop]
    refine ⟨1, fun n hn _ _ ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 1 m]
    simpa [aSeq] using hε
  have himg1 : ∀ x ∈ Icc (0 : ℝ) 1,
      varRateIter b aSeq 1 x ∈ ({0, 1 / 2, b, 1} : Set ℝ) := by
    intro x hx
    rw [varRateIter_succ, varRateIter_zero]
    by_cases h0 : x = 0
    · subst h0; simp
    by_cases hb : x = b
    · subst hb; simp
    by_cases h1 : x = 1
    · subst h1; simp
    have hx0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h0)
    have hx1 : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx.2 h1)
    have hxb : x - b ≠ 0 := sub_ne_zero.mpr hb
    have hcond : ¬ (x = 0 ∨ x = b ∨ x = 1) := by simp [h0, hb, h1]
    have ha0_eq : aSeq 0 x = Real.log (x / (1 - x)) / (x - b) := by
      simp [aSeq, a0, h0, hb, h1]
    have hexp : Real.exp (aSeq 0 x * (x - b)) = x / (1 - x) := by
      rw [ha0_eq, div_mul_cancel₀ _ hxb, Real.exp_log (div_pos hx0 hx1)]
    have hmwu : mwuMap (aSeq 0 x) b x = 1 / 2 := by
      rw [mwuMap_def, hexp, mul_div_cancel₀ _ hx1.ne', show x + x = 2 * x by ring,
        mul_comm 2 x, div_mul_eq_div_div, div_self hx0.ne']
    simp [hmwu]
  have hagree : ∀ {p q : ℝ}, varRateIter b aSeq 1 p = varRateIter b aSeq 1 q →
      ∀ m : ℕ, varRateIter b aSeq (m + 1) p = varRateIter b aSeq (m + 1) q := by
    intro p q hpq m
    induction m with
    | zero => exact hpq
    | succ m ih =>
      show varRateIter b aSeq ((m + 1) + 1) p = varRateIter b aSeq ((m + 1) + 1) q
      rw [varRateIter_succ b aSeq (m + 1) p, varRateIter_succ b aSeq (m + 1) q, ih]
  refine ⟨aSeq, hunif, fun hchaos ↦ ?_⟩
  rw [isTrajectoryLiYorkeChaoticOn_iff] at hchaos
  obtain ⟨S, hS_sub, hS_uncount, hS_scr⟩ := hchaos
  let F : Set ℝ := {0, 1 / 2, b, 1}
  have hF_count : F.Countable :=
    (((countable_singleton (1 : ℝ)).insert b).insert (1 / 2)).insert 0
  have hinj : InjOn (varRateIter b aSeq 1) S := by
    intro p hp q hq hpq
    by_contra hne
    have hpair := (isTrajectoryScrambledPair_iff (traj := varRateIter b aSeq)).mp
      (isTrajectoryScrambledSet_iff.mp hS_scr hp hq hne)
    obtain ⟨δ, hδ, hsep⟩ := hpair.2
    obtain ⟨n, hn, hdist⟩ := hsep 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    change δ ≤ dist (varRateIter b aSeq (1 + m) p) (varRateIter b aSeq (1 + m) q) at hdist
    rw [add_comm 1 m, hagree hpq m, dist_self] at hdist
    exact (hδ.trans_le hdist).false
  let φ : S → F := fun x ↦ ⟨varRateIter b aSeq 1 x.1, himg1 x.1 (hS_sub x.2)⟩
  have hφ_inj : Injective φ := fun x y hxy ↦
    Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy))
  have : Countable F := hF_count.to_subtype
  have hcntS : Countable S := hφ_inj.countable
  exact hS_uncount (Set.countable_coe_iff.mp hcntS)

/-- Intended-domain non-vacuity witness: concrete asymmetric congestion game $G$
($\gamma = 2, \delta = 1, N = 1$, so $b = 1/3 \in (0, 1) \setminus \{1/2\}$), continuous
non-constant rate adaptation map $h$, and continuous uniformly convergent rate sequence
satisfying all hypotheses of `theorem_dynamic_li_yorke`,
`dynIter_isTrajectoryLiYorkeChaoticOn`, and
`varRateIter_isTrajectoryLiYorkeChaoticOn_of_tendstoUniformlyOn`. -/
theorem nonvacuity_dynamic_li_yorke :
    ∃ (G : CongestionGame) (h : ℝ → ℝ) (aMin aMax : ℝ) (aSeq : ℕ → ℝ → ℝ) (aStar : ℝ),
      G.eqShare ∈ Ioo (0 : ℝ) 1 ∧ G.eqShare ≠ 1 / 2 ∧
      dThreshold G.eqShare < aMin ∧ aMin < aMax ∧
      Continuous h ∧ (∀ r, G.normRate (h r) ∈ Icc aMin aMax) ∧
      dThreshold G.eqShare < aStar ∧
      (∀ n, ContinuousOn (aSeq n) (Icc 0 1)) ∧
      TendstoUniformlyOn aSeq (fun _ ↦ aStar) atTop (Icc 0 1) ∧
      IsTrajectoryLiYorkeChaoticOn (dynIter G.eqShare (fun r ↦ G.normRate (h r)) aMin) (Ioo 0 1) ∧
      IsNonautonomousLiYorkeChaotic (congestionAdaptiveStep G h) ∧
      IsTrajectoryLiYorkeChaoticOn (varRateIter G.eqShare aSeq) (Icc 0 1) := by
  let G : CongestionGame :=
    { gamma := 2, delta := 1, flow := 1,
      gamma_pos := by norm_num, delta_pos := by norm_num, flow_pos := by norm_num }
  have hGb : G.eqShare = 1 / 3 := by
    rw [CongestionGame.eqShare_def]
    norm_num
  have hb : G.eqShare ∈ Ioo (0 : ℝ) 1 := G.eqShare_mem_Ioo
  have hb_ne : G.eqShare ≠ 1 / 2 := by rw [hGb]; norm_num
  let aMin : ℝ := dThreshold G.eqShare + 1
  let aMax : ℝ := dThreshold G.eqShare + 2
  let h : ℝ → ℝ := fun r ↦ (aMin + Real.sin r ^ 2) / 3
  have haMin : dThreshold G.eqShare < aMin := lt_add_one _
  have haMin_lt : aMin < aMax := by dsimp [aMin, aMax]; linarith
  have hh_cont : Continuous h :=
    ((continuous_const.add (Real.continuous_sin.pow 2)).div_const 3)
  have hh_bnd : ∀ r, G.normRate (h r) ∈ Icc aMin aMax := by
    intro r
    have hrate : G.normRate (h r) = aMin + Real.sin r ^ 2 := by
      rw [CongestionGame.normRate_def]
      dsimp only [G, h]
      ring
    have hs0 : 0 ≤ Real.sin r ^ 2 := sq_nonneg _
    have hs1 : Real.sin r ^ 2 ≤ 1 := by
      have h1 := Real.sin_sq_add_cos_sq r
      linarith [sq_nonneg (Real.cos r)]
    rw [hrate]
    exact ⟨by linarith, by dsimp [aMin, aMax]; linarith⟩
  let aSeq : ℕ → ℝ → ℝ := fun n _ ↦ aMin + 1 / ((n : ℝ) + 1)
  have haSeq_cont : ∀ n, ContinuousOn (aSeq n) (Icc 0 1) := fun _ ↦ continuousOn_const
  have haSeq_unif : TendstoUniformlyOn aSeq (fun _ ↦ aMin) atTop (Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    rw [eventually_atTop]
    refine ⟨N, fun n hn _ _ ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.dist_eq, show aMin - (aMin + 1 / ((n : ℝ) + 1)) = -(1 / ((n : ℝ) + 1)) by ring,
      abs_neg, abs_of_pos (one_div_pos.mpr hn_pos), one_div_lt hn_pos hε]
    have hN' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact ⟨G, h, aMin, aMax, aSeq, aMin, hb, hb_ne, haMin, haMin_lt, hh_cont, hh_bnd, haMin,
    haSeq_cont, haSeq_unif,
    dynIter_isTrajectoryLiYorkeChaoticOn hb hb_ne haMin haMin_lt.le
      (normRate_comp_continuous G hh_cont) hh_bnd ⟨le_rfl, haMin_lt.le⟩,
    congestionAdaptiveStep_isNonautonomousLiYorkeChaotic G hb_ne haMin haMin_lt.le hh_cont hh_bnd,
    varRateIter_isTrajectoryLiYorkeChaoticOn_of_tendstoUniformlyOn
      hb hb_ne haMin haSeq_cont haSeq_unif⟩

/-- Intended-domain non-vacuity witness for fixed-rate volume expansion (`volume_expansion`,
Theorem 3.5) and strict turbulence (`mwuMap_iterate_two_strictlyTurbulentOn`, Lemma 5.1)
at $b = 1/3$ and $[\gamma, \delta] = [1/4, 1/2] \subset (0, 1)$. -/
theorem nonvacuity_fixedRate_and_turbulence :
    ∃ (b a γ δ : ℝ), b ∈ Ioo (0 : ℝ) 1 ∧ b ≠ 1 / 2 ∧
      vThreshold b < a ∧ uThreshold b < a ∧
      γ < b ∧ b < δ ∧ Icc γ δ ⊆ Ioo (0 : ℝ) 1 ∧
      (∃ n₀ : ℕ, ∀ n ≥ n₀, (mwuMap a b)^[n] '' Icc γ δ = perpetualSet a b) ∧
      IsStrictlyTurbulentOn ((mwuMap a b)^[2]) (perpetualSet a b) ∧
      IsTurbulentOn ((mwuMap a b)^[2]) (perpetualSet a b) := by
  have hb : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hb_ne : (1 / 3 : ℝ) ≠ 1 / 2 := by norm_num
  let a : ℝ := max (vThreshold (1 / 3)) (uThreshold (1 / 3)) + 1
  have ha_v : vThreshold (1 / 3) < a := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have ha_u : uThreshold (1 / 3) < a := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have hsub : Icc (1 / 4 : ℝ) (1 / 2) ⊆ Ioo (0 : ℝ) 1 :=
    Icc_subset_Ioo (by norm_num) (by norm_num)
  have hturb := mwuMap_iterate_two_strictlyTurbulentOn hb hb_ne ha_u
  exact ⟨1 / 3, a, 1 / 4, 1 / 2, hb, hb_ne, ha_v, ha_u, by norm_num, by norm_num, hsub,
    volume_expansion hb ha_v (by norm_num) (by norm_num) hsub, hturb, hturb.isTurbulentOn⟩

end DynamicLiYorkeChaos

end Papers.arxiv_2306_01032
