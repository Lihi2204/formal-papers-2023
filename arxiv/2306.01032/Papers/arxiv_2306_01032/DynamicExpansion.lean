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

public import Papers.arxiv_2306_01032.FixedRate
public import Papers.arxiv_2306_01032.DynamicCesaro

/-!
# Dynamic Volume Expansion for Adaptive MWU Dynamics

This module formalizes Section 4.3 (`Body/DynamicRate.tex`, lines 74--114) and Appendix B.4
(`Appendix/OmittedProofsDynamicRate_new.tex`, lines 181--329) of `arXiv:2306.01032v2` under the
standard Lean axioms:

1. **Basic dynamic volume expansion (Lemma 4.8 and Remark 4.8)**:
   for any sequence of continuous rate functions `aSeq n` bounded below by $a_{\min} > z_b$ on
   $[\gamma, \delta] \subseteq \mathcal{D}(a_{\min})$ with $\gamma < b < \delta$, the image
   $x_n([\gamma, \delta])$ eventually covers $\mathcal{F}(a_{\min})$
   (`varRateIter_volume_expansion_basic` and `dynIter_volume_expansion_basic`).
2. **Full dynamic volume expansion (Theorem 4.9)**:
   when $a_n(x_0) \ge a_{\min} > s_b$ everywhere on $[\gamma, \delta] \subset (0, 1)$ with
   $\gamma < b < \delta$ and eventually $a_n(x_0) > \tilde{a} > z_b$ uniformly on
   $[\gamma, \delta]$, the image $x_n([\gamma, \delta])$ eventually covers
   $\mathcal{F}(\tilde{a})$ (`varRateIter_volume_expansion`, `dynIter_volume_expansion_of_lt`,
   `dynIter_volume_expansion`).
3. **One-sided counterexample (`README.md#formalization-notes`)**:
   like Theorem `thm:volume-expansion`, both Lemma 4.8 and Theorem 4.9 fail for one-sided
   intervals $[1/2, \delta]$ at $b = 1/2$ (`counterexample_dynamic_volume_expansion_oneSided`).

## Main declarations

- `Papers.«arxiv-2306.01032».varRateIter_volume_expansion_basic`
- `Papers.«arxiv-2306.01032».dynIter_volume_expansion_basic`
- `Papers.«arxiv-2306.01032».varRateIter_volume_expansion`
- `Papers.«arxiv-2306.01032».varRateIter_volume_expansion_eventually`
- `Papers.«arxiv-2306.01032».dynIter_volume_expansion_of_lt`
- `Papers.«arxiv-2306.01032».dynIter_volume_expansion`
- `Papers.«arxiv-2306.01032».counterexample_dynamic_volume_expansion_oneSided`

## Source correspondence

- `Body/DynamicRate.tex` (`arXiv:2306.01032v2`):
  - Lemma `lemma:dynamic-learning:volume-expansion-basic` and Remark (lines 76--87):
    `varRateIter_volume_expansion_basic`, `dynIter_volume_expansion_basic`
  - Theorem `theorem:dynamic-volume-expansion` (lines 106--112):
    `varRateIter_volume_expansion`, `dynIter_volume_expansion_of_lt`, `dynIter_volume_expansion`
- `Appendix/OmittedProofsDynamicRate_new.tex`:
  - Restated Lemma `app:lemma:dynamic-learning:volume-expansion-basic` (lines 181--247):
    `varRateIter_volume_expansion_basic`, `dynIter_volume_expansion_basic`
  - Restated Theorem `app:theorem:dynamic-volume-expansion` (lines 251--329):
    `varRateIter_volume_expansion`, `dynIter_volume_expansion`

## Formalization notes

As in Theorem `thm:volume-expansion` (Section 3), the hypothesis $\{b\} \subset [\gamma, \delta]$
in Lemma `lemma:dynamic-learning:volume-expansion-basic` (`Body/DynamicRate.tex`, line 77) and
Theorem `theorem:dynamic-volume-expansion` (`Body/DynamicRate.tex`, line 108) must require $b$ in
the interior $(\gamma, \delta)$ rather than a one-sided interval $[b, \delta]$;
`counterexample_dynamic_volume_expansion_oneSided` witnesses failure for
$[1/2, x_{\min}(a_{\min})]$ at $b = 1/2$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_01032

open Set Function Filter Topology

/-! ### 1. Core expansion from a covered decreasing interval -/

section CoreExpansion

private lemma sThreshold_lt_zThreshold {b : ℝ} (hb : b ∈ Ioo 0 1) :
    sThreshold b < zThreshold b := by
  rw [zThreshold_def]
  exact (sThreshold_lt_aThreshold hb).trans_le (le_max_left _ _)

private lemma decreasingInterval_subset_Ioo {a : ℝ} (ha : 4 < a) :
    decreasingInterval a ⊆ Ioo (0 : ℝ) 1 := by
  obtain ⟨hxM0, _, _, hxm1⟩ := xMax_bounds ha
  rw [decreasingInterval_def]
  exact Icc_subset_Ioo hxM0 hxm1

private lemma decreasingInterval_subset_decreasingInterval {a₁ a₂ : ℝ} (ha₁ : 4 < a₁)
    (hle : a₁ ≤ a₂) : decreasingInterval a₁ ⊆ decreasingInterval a₂ := by
  have ha₂ : 4 < a₂ := ha₁.trans_le hle
  rw [decreasingInterval_def, decreasingInterval_def]
  exact Icc_subset_Icc (strictAntiOn_xMax_Ioi_four.antitoneOn ha₁ ha₂ hle)
    (strictMonoOn_xMin_Ioi_four.monotoneOn ha₁ ha₂ hle)

private lemma ordConnected_image_varRateIter {b γ δ : ℝ} {aSeq : ℕ → ℝ → ℝ}
    (hsub : Icc γ δ ⊆ Ioo (0 : ℝ) 1) (hcont : ∀ n, ContinuousOn (aSeq n) (Icc γ δ)) (t : ℕ) :
    ((varRateIter b aSeq t) '' Icc γ δ).OrdConnected :=
  (isPreconnected_Icc.image (varRateIter b aSeq t)
    (continuousOn_varRateIter (hsub.trans Ioo_subset_Icc_self) hcont t)).ordConnected

private lemma b_mem_image_varRateIter {b γ δ : ℝ} {aSeq : ℕ → ℝ → ℝ}
    (hgb : γ < b) (hbd : b < δ) (t : ℕ) :
    b ∈ (varRateIter b aSeq t) '' Icc γ δ :=
  ⟨b, ⟨hgb.le, hbd.le⟩, varRateIter_self b aSeq t⟩

private lemma varRateIter_expansion_from {b a γ δ r q : ℝ} {aSeq : ℕ → ℝ → ℝ} {m : ℕ}
    (hb : b ∈ Ioo 0 1) (ha : zThreshold b < a) (hgb : γ < b) (hbd : b < δ)
    (hsub01 : Icc γ δ ⊆ Ioo 0 1) (hcont : ∀ n, ContinuousOn (aSeq n) (Icc γ δ))
    (ha_ge : ∀ n ≥ m, ∀ x₀ ∈ Icc γ δ, a ≤ aSeq n x₀)
    (hrb : r < b) (hbq : b < q) (hrq_dec : Icc r q ⊆ decreasingInterval a)
    (hrq_img : Icc r q ⊆ (varRateIter b aSeq m) '' Icc γ δ) :
    ∃ n₀ : ℕ, m ≤ n₀ ∧ ∀ n ≥ n₀, perpetualSet a b ⊆ (varRateIter b aSeq n) '' Icc γ δ := by
  have ha_a : aThreshold b < a := by
    rw [zThreshold_def] at ha
    exact (le_max_left _ _).trans_lt ha
  have ha_lk : max (lThreshold b) (kThreshold b) < a := by
    rw [zThreshold_def] at ha
    exact (le_max_right _ _).trans_lt ha
  have ha_s : sThreshold b < a := (sThreshold_lt_aThreshold hb).trans ha_a
  have ha4 : 4 < a := (four_lt_sThreshold hb).trans ha_s
  obtain ⟨hfM, hxMb, hbxm, hxm_f⟩ := mwuMap_structure hb ha_a
  have hdec01 : decreasingInterval a ⊆ Ioo (0 : ℝ) 1 := decreasingInterval_subset_Ioo ha4
  have hord : ∀ t, ((varRateIter b aSeq t) '' Icc γ δ).OrdConnected :=
    ordConnected_image_varRateIter hsub01 hcont
  have hb_mem : ∀ t, b ∈ (varRateIter b aSeq t) '' Icc γ δ := b_mem_image_varRateIter hgb hbd
  have hb_dec : b ∈ decreasingInterval a := mem_decreasingInterval_iff.mpr ⟨hxMb.le, hbxm.le⟩
  obtain ⟨x', hx', nStar, hstay, hnot⟩ :=
    exists_escape_of_decreasingInterval hb ha_lk hrb hbq hrq_dec
  have htrack : ∀ (s : ℕ), m ≤ s → x' ∈ (varRateIter b aSeq s) '' Icc γ δ →
      ∀ k ≤ nStar, (mwuMap a b)^[k] x' ∈ (varRateIter b aSeq (s + k)) '' Icc γ δ := by
    intro s hs hx'_s k hk
    induction k with
    | zero => simpa using hx'_s
    | succ k ih =>
      have hk_lt : k < nStar := hk
      have hy_mem : (mwuMap a b)^[k] x' ∈ (varRateIter b aSeq (s + k)) '' Icc γ δ :=
        ih hk_lt.le
      have hy_dec : (mwuMap a b)^[k] x' ∈ decreasingInterval a := hstay k hk_lt
      have hy01 : (mwuMap a b)^[k] x' ∈ Ioo (0 : ℝ) 1 := hdec01 hy_dec
      set y := (mwuMap a b)^[k] x'
      rw [← add_assoc, Function.iterate_succ_apply']
      rcases lt_trichotomy y b with hyb | hyb | hby
      · obtain ⟨p, hp, hpy⟩ := hy_mem
        have hby' : b < mwuMap a b y := by
          simpa [mwuMap_self] using
            strictAntiOn_mwuMap_decreasingInterval ha4 b hy_dec hb_dec hyb
        have hle : mwuMap a b y ≤ mwuMap (aSeq (s + k) p) b y :=
          (strictMono_mwuMap_left_of_lt hy01.1 hyb hy01.2).monotone
            (ha_ge (s + k) (by omega) p hp)
        have hp_next : mwuMap (aSeq (s + k) p) b y ∈
            (varRateIter b aSeq (s + k + 1)) '' Icc γ δ :=
          ⟨p, hp, by rw [varRateIter_succ, hpy]⟩
        exact (hord (s + k + 1)).out (hb_mem _) hp_next ⟨hby'.le, hle⟩
      · rw [show (mwuMap a b)^[k] x' = b from hyb, mwuMap_self]
        exact hb_mem _
      · obtain ⟨p, hp, hpy⟩ := hy_mem
        have hby' : mwuMap a b y < b := by
          simpa [mwuMap_self] using
            strictAntiOn_mwuMap_decreasingInterval ha4 b hb_dec hy_dec hby
        have hle : mwuMap (aSeq (s + k) p) b y ≤ mwuMap a b y :=
          (strictAnti_mwuMap_left_of_gt hy01.1 hby hy01.2).antitone
            (ha_ge (s + k) (by omega) p hp)
        have hp_next : mwuMap (aSeq (s + k) p) b y ∈
            (varRateIter b aSeq (s + k + 1)) '' Icc γ δ :=
          ⟨p, hp, by rw [varRateIter_succ, hpy]⟩
        exact (hord (s + k + 1)).out hp_next (hb_mem _) ⟨hle, hby'.le⟩
  have hx'_m : x' ∈ (varRateIter b aSeq m) '' Icc γ δ :=
    hrq_img ⟨hrb.le.trans hx'.1.le, (hx'.2.trans_le (min_le_right _ _)).le⟩
  have hx'_m1 : x' ∈ (varRateIter b aSeq (m + 1)) '' Icc γ δ := by
    obtain ⟨p, hp, hpr⟩ := hrq_img (left_mem_Icc.mpr (hrb.trans hbq).le)
    have hr01 : r ∈ Ioo (0 : ℝ) 1 := hdec01 (hrq_dec (left_mem_Icc.mpr (hrb.trans hbq).le))
    have hle : mwuMap a b r ≤ mwuMap (aSeq m p) b r :=
      (strictMono_mwuMap_left_of_lt hr01.1 hrb hr01.2).monotone (ha_ge m le_rfl p hp)
    have hp_next : mwuMap (aSeq m p) b r ∈ (varRateIter b aSeq (m + 1)) '' Icc γ δ :=
      ⟨p, hp, by rw [varRateIter_succ, hpr]⟩
    exact (hord (m + 1)).out (hb_mem _) hp_next
      ⟨hx'.1.le, (hx'.2.trans_le (min_le_left _ _)).le.trans hle⟩
  have hyStar_m : (mwuMap a b)^[nStar] x' ∈ (varRateIter b aSeq (m + nStar)) '' Icc γ δ :=
    htrack m le_rfl hx'_m nStar le_rfl
  have hyStar_m1 :
      (mwuMap a b)^[nStar] x' ∈ (varRateIter b aSeq (m + nStar + 1)) '' Icc γ δ := by
    simpa [add_assoc, add_comm 1 nStar] using htrack (m + 1) (Nat.le_succ m) hx'_m1 nStar le_rfl
  set yStar := (mwuMap a b)^[nStar] x'
  have hdec_sub : decreasingInterval a ⊆ (varRateIter b aSeq (m + nStar + 1)) '' Icc γ δ := by
    rw [mem_decreasingInterval_iff, not_and_or, not_le, not_le] at hnot
    rcases hnot with hy_lt | hy_gt
    · have hxM_mem : xMax a ∈ (varRateIter b aSeq (m + nStar)) '' Icc γ δ :=
        (hord (m + nStar)).out hyStar_m (hb_mem _) ⟨hy_lt.le, hxMb.le⟩
      obtain ⟨p, hp, hpxM⟩ := hxM_mem
      have hxM01 : xMax a ∈ Ioo (0 : ℝ) 1 :=
        hdec01 (mem_decreasingInterval_iff.mpr ⟨le_rfl, (hxMb.trans hbxm).le⟩)
      have hle : fMax a b ≤ mwuMap (aSeq (m + nStar) p) b (xMax a) := by
        rw [fMax_def]
        exact (strictMono_mwuMap_left_of_lt hxM01.1 hxMb hxM01.2).monotone
          (ha_ge (m + nStar) (Nat.le_add_right m nStar) p hp)
      have hp_next : mwuMap (aSeq (m + nStar) p) b (xMax a) ∈
          (varRateIter b aSeq (m + nStar + 1)) '' Icc γ δ :=
        ⟨p, hp, by rw [varRateIter_succ, hpxM]⟩
      rw [decreasingInterval_def]
      exact (Icc_subset_Icc hy_lt.le (hxm_f.le.trans hle)).trans
        ((hord (m + nStar + 1)).out hyStar_m1 hp_next)
    · have hxm_mem : xMin a ∈ (varRateIter b aSeq (m + nStar)) '' Icc γ δ :=
        (hord (m + nStar)).out (hb_mem _) hyStar_m ⟨hbxm.le, hy_gt.le⟩
      obtain ⟨p, hp, hpxm⟩ := hxm_mem
      have hxm01 : xMin a ∈ Ioo (0 : ℝ) 1 :=
        hdec01 (mem_decreasingInterval_iff.mpr ⟨(hxMb.trans hbxm).le, le_rfl⟩)
      have hle : mwuMap (aSeq (m + nStar) p) b (xMin a) ≤ fMin a b := by
        rw [fMin_def]
        exact (strictAnti_mwuMap_left_of_gt hxm01.1 hbxm hxm01.2).antitone
          (ha_ge (m + nStar) (Nat.le_add_right m nStar) p hp)
      have hp_next : mwuMap (aSeq (m + nStar) p) b (xMin a) ∈
          (varRateIter b aSeq (m + nStar + 1)) '' Icc γ δ :=
        ⟨p, hp, by rw [varRateIter_succ, hpxm]⟩
      rw [decreasingInterval_def]
      exact (Icc_subset_Icc (hle.trans hfM.le) hy_gt.le).trans
        ((hord (m + nStar + 1)).out hp_next hyStar_m1)
  have hstep_perp : ∀ t ≥ m, decreasingInterval a ⊆ (varRateIter b aSeq t) '' Icc γ δ →
      perpetualSet a b ⊆ (varRateIter b aSeq (t + 1)) '' Icc γ δ := by
    intro t ht hsub_t
    have hxM_dec : xMax a ∈ decreasingInterval a :=
      mem_decreasingInterval_iff.mpr ⟨le_rfl, (hxMb.trans hbxm).le⟩
    have hxm_dec : xMin a ∈ decreasingInterval a :=
      mem_decreasingInterval_iff.mpr ⟨(hxMb.trans hbxm).le, le_rfl⟩
    obtain ⟨p₁, hp₁, hpxM⟩ := hsub_t hxM_dec
    obtain ⟨p₂, hp₂, hpxm⟩ := hsub_t hxm_dec
    have hle₁ : fMax a b ≤ mwuMap (aSeq t p₁) b (xMax a) := by
      rw [fMax_def]
      exact (strictMono_mwuMap_left_of_lt (hdec01 hxM_dec).1 hxMb (hdec01 hxM_dec).2).monotone
        (ha_ge t ht p₁ hp₁)
    have hle₂ : mwuMap (aSeq t p₂) b (xMin a) ≤ fMin a b := by
      rw [fMin_def]
      exact (strictAnti_mwuMap_left_of_gt (hdec01 hxm_dec).1 hbxm (hdec01 hxm_dec).2).antitone
        (ha_ge t ht p₂ hp₂)
    have hp₁_next : mwuMap (aSeq t p₁) b (xMax a) ∈ (varRateIter b aSeq (t + 1)) '' Icc γ δ :=
      ⟨p₁, hp₁, by rw [varRateIter_succ, hpxM]⟩
    have hp₂_next : mwuMap (aSeq t p₂) b (xMin a) ∈ (varRateIter b aSeq (t + 1)) '' Icc γ δ :=
      ⟨p₂, hp₂, by rw [varRateIter_succ, hpxm]⟩
    rw [perpetualSet_def]
    exact (Icc_subset_Icc hle₂ hle₁).trans ((hord (t + 1)).out hp₂_next hp₁_next)
  have hdec_sub_perp : decreasingInterval a ⊆ perpetualSet a b := by
    rw [decreasingInterval_def, perpetualSet_def]
    exact Icc_subset_Icc hfM.le hxm_f.le
  have hcover : ∀ k : ℕ, perpetualSet a b ⊆ (varRateIter b aSeq (m + nStar + 2 + k)) '' Icc γ δ :=
    fun k ↦ by
      induction k with
      | zero => exact hstep_perp (m + nStar + 1) (by omega) hdec_sub
      | succ k ih =>
        rw [← add_assoc]
        exact hstep_perp (m + nStar + 2 + k) (by omega) (hdec_sub_perp.trans ih)
  refine ⟨m + nStar + 2, by omega, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hcover k

end CoreExpansion

/-! ### 2. Basic dynamic volume expansion (Lemma 4.8 and Remark 4.8) -/

section BasicDynamicExpansion

/-- **Lemma 4.8 and Remark 4.8 (`lemma:dynamic-learning:volume-expansion-basic`)**:
for any varying sequence of continuous rate functions `aSeq n` bounded below by $a_{\min} > z_b$
on $[\gamma, \delta] \subseteq \mathcal{D}(a_{\min})$ with $\gamma < b < \delta$, the iterates
eventually cover $\mathcal{F}(a_{\min})$. -/
theorem varRateIter_volume_expansion_basic {b aMin γ δ : ℝ} {aSeq : ℕ → ℝ → ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : zThreshold b < aMin) (hgb : γ < b) (hbd : b < δ)
    (hsub : Icc γ δ ⊆ decreasingInterval aMin)
    (hcont : ∀ n, ContinuousOn (aSeq n) (Icc γ δ))
    (ha_ge : ∀ n : ℕ, ∀ x₀ ∈ Icc γ δ, aMin ≤ aSeq n x₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, perpetualSet aMin b ⊆ (varRateIter b aSeq n) '' Icc γ δ := by
  have ha4 : 4 < aMin := (four_lt_sThreshold hb).trans ((sThreshold_lt_zThreshold hb).trans haMin)
  have hsub01 : Icc γ δ ⊆ Ioo 0 1 := hsub.trans (decreasingInterval_subset_Ioo ha4)
  have h0_img : Icc γ δ ⊆ (varRateIter b aSeq 0) '' Icc γ δ := by
    intro x hx
    exact ⟨x, hx, varRateIter_zero b aSeq x⟩
  obtain ⟨n₀, _, hn₀⟩ := varRateIter_expansion_from hb haMin hgb hbd hsub01 hcont
    (fun n _ ↦ ha_ge n) hgb hbd hsub h0_img
  exact ⟨n₀, hn₀⟩

/-- **Lemma 4.8 (`lemma:dynamic-learning:volume-expansion-basic`)** specialized to
`dynIter b g a₀`. -/
theorem dynIter_volume_expansion_basic {b aMin aMax γ δ : ℝ} {g : ℝ → ℝ} {a₀ : ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : zThreshold b < aMin) (_hle : aMin ≤ aMax)
    (hg_cont : Continuous g) (hg_bnd : ∀ r, g r ∈ Icc aMin aMax) (ha₀ : a₀ ∈ Icc aMin aMax)
    (hgb : γ < b) (hbd : b < δ) (hsub : Icc γ δ ⊆ decreasingInterval aMin) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, perpetualSet aMin b ⊆ (dynIter b g a₀ n) '' Icc γ δ := by
  have ha4 : 4 < aMin := (four_lt_sThreshold hb).trans ((sThreshold_lt_zThreshold hb).trans haMin)
  have hsub01 : Icc γ δ ⊆ Ioo 0 1 := hsub.trans (decreasingInterval_subset_Ioo ha4)
  simp_rw [dynIter_eq_varRateIter]
  exact varRateIter_volume_expansion_basic hb haMin hgb hbd hsub
    (fun n ↦ continuousOn_dynRate (hsub01.trans Ioo_subset_Icc_self) hg_cont n)
    (fun n x₀ _ ↦ (dynRate_mem_Icc hg_bnd ha₀ n x₀).1)

end BasicDynamicExpansion

/-! ### 3. Full dynamic volume expansion (Theorem 4.9) and one-sided counterexample -/

section FullDynamicExpansion

/-- **Theorem 4.9 (`theorem:dynamic-volume-expansion`, general `varRateIter` form)**:
if $a_n(x_0) \ge a_{\min} > s_b$ everywhere on $[\gamma, \delta] \subset (0, 1)$ with
$\gamma < b < \delta$ and eventually $a_n(x_0) > \tilde{a} > z_b$ uniformly on $[\gamma, \delta]$,
then $(x_n([\gamma, \delta]))$ eventually covers $\mathcal{F}(\tilde{a})$. -/
theorem varRateIter_volume_expansion {b aMin aTilde γ δ : ℝ} {aSeq : ℕ → ℝ → ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : sThreshold b < aMin) (haTilde : zThreshold b < aTilde)
    (hgb : γ < b) (hbd : b < δ) (hsub : Icc γ δ ⊆ Ioo 0 1)
    (hcont : ∀ n, ContinuousOn (aSeq n) (Icc γ δ))
    (ha_ge : ∀ n : ℕ, ∀ x₀ ∈ Icc γ δ, aMin ≤ aSeq n x₀)
    (ha_ev : ∃ nDag : ℕ, ∀ n ≥ nDag, ∀ x₀ ∈ Icc γ δ, aTilde < aSeq n x₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, perpetualSet aTilde b ⊆ (varRateIter b aSeq n) '' Icc γ δ := by
  obtain ⟨nDag, hnDag⟩ := ha_ev
  have haMin4 : 4 < aMin := (four_lt_sThreshold hb).trans haMin
  obtain ⟨hxM_lt_b, hb_lt_xm⟩ := xMax_lt_and_lt_xMin hb haMin
  have hnear : ∀ᶠ x in 𝓝 b, x ∈ Icc γ δ ∧
      ∀ k ∈ Finset.range nDag, varRateIter b aSeq k x ∈ Ioo (xMax aMin) (xMin aMin) := by
    refine Filter.inter_mem (Icc_mem_nhds hgb hbd)
      ((Filter.eventually_all_finset (Finset.range nDag)).mpr ?_)
    intro k _
    have hk_cont : ContinuousAt (varRateIter b aSeq k) b :=
      (continuousOn_varRateIter (hsub.trans Ioo_subset_Icc_self) hcont k).continuousAt
        (Icc_mem_nhds hgb hbd)
    have hnb : Ioo (xMax aMin) (xMin aMin) ∈ 𝓝 (varRateIter b aSeq k b) := by
      rw [varRateIter_self]
      exact isOpen_Ioo.mem_nhds ⟨hxM_lt_b, hb_lt_xm⟩
    exact hk_cont.preimage_mem_nhds hnb
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  set η := η₀ / 2
  have hη : 0 < η := half_pos hη₀
  have hη_spec : ∀ x ∈ Icc (b - η) (b + η), x ∈ Icc γ δ ∧
      ∀ k < nDag, varRateIter b aSeq k x ∈ Ioo (xMax aMin) (xMin aMin) := by
    intro x hx
    have hx_ball : x ∈ Metric.ball b η₀ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp only [η] at hx
      constructor <;> linarith [hx.1, hx.2]
    exact ⟨(hball x hx_ball).1, fun k hk ↦ (hball x hx_ball).2 k (Finset.mem_range.mpr hk)⟩
  have hopp : ∀ k ≤ nDag,
      (varRateIter b aSeq k (b - η) < b ∧ b < varRateIter b aSeq k (b + η)) ∨
      (varRateIter b aSeq k (b + η) < b ∧ b < varRateIter b aSeq k (b - η)) := by
    intro k hk
    induction k with
    | zero =>
      left
      simp only [varRateIter_zero]
      exact ⟨by linarith, by linarith⟩
    | succ k ih =>
      have hk_lt : k < nDag := hk
      have hflip : ∀ {x a : ℝ}, x ∈ Ioo (xMax aMin) (xMin aMin) → aMin ≤ a →
          (x < b → b < mwuMap a b x) ∧ (b < x → mwuMap a b x < b) := by
        intro x a hx ha_a
        have ha4 : 4 < a := haMin4.trans_le ha_a
        have hx_dec : x ∈ decreasingInterval a :=
          decreasingInterval_subset_decreasingInterval haMin4 ha_a
            (mem_decreasingInterval_iff.mpr ⟨hx.1.le, hx.2.le⟩)
        have hb_dec : b ∈ decreasingInterval a :=
          decreasingInterval_subset_decreasingInterval haMin4 ha_a
            (mem_decreasingInterval_iff.mpr ⟨hxM_lt_b.le, hb_lt_xm.le⟩)
        refine ⟨fun hxb ↦ ?_, fun hbx ↦ ?_⟩
        · simpa [mwuMap_self] using strictAntiOn_mwuMap_decreasingInterval ha4 b hx_dec hb_dec hxb
        · simpa [mwuMap_self] using strictAntiOn_mwuMap_decreasingInterval ha4 b hb_dec hx_dec hbx
      have hbm : b - η ∈ Icc (b - η) (b + η) := ⟨le_rfl, by linarith⟩
      have hbp : b + η ∈ Icc (b - η) (b + η) := ⟨by linarith, le_rfl⟩
      have hm_dec := (hη_spec (b - η) hbm).2 k hk_lt
      have hp_dec := (hη_spec (b + η) hbp).2 k hk_lt
      have hm_a := ha_ge k (b - η) (hη_spec (b - η) hbm).1
      have hp_a := ha_ge k (b + η) (hη_spec (b + η) hbp).1
      rcases ih hk_lt.le with ⟨hm_lt, hp_gt⟩ | ⟨hp_lt, hm_gt⟩
      · right
        rw [varRateIter_succ, varRateIter_succ]
        exact ⟨(hflip hp_dec hp_a).2 hp_gt, (hflip hm_dec hm_a).1 hm_lt⟩
      · left
        rw [varRateIter_succ, varRateIter_succ]
        exact ⟨(hflip hm_dec hm_a).2 hm_gt, (hflip hp_dec hp_a).1 hp_lt⟩
  have hbm_mem : b - η ∈ Icc γ δ := (hη_spec (b - η) ⟨le_rfl, by linarith⟩).1
  have hbp_mem : b + η ∈ Icc γ δ := (hη_spec (b + η) ⟨by linarith, le_rfl⟩).1
  obtain ⟨u, hu_mem, v, hv_mem, hub, hbv⟩ :
      ∃ u ∈ (varRateIter b aSeq nDag) '' Icc γ δ,
      ∃ v ∈ (varRateIter b aSeq nDag) '' Icc γ δ, u < b ∧ b < v := by
    rcases hopp nDag le_rfl with ⟨hm_lt, hp_gt⟩ | ⟨hp_lt, hm_gt⟩
    · exact ⟨_, ⟨b - η, hbm_mem, rfl⟩, _, ⟨b + η, hbp_mem, rfl⟩, hm_lt, hp_gt⟩
    · exact ⟨_, ⟨b + η, hbp_mem, rfl⟩, _, ⟨b - η, hbm_mem, rfl⟩, hp_lt, hm_gt⟩
  have haTilde_s : sThreshold b < aTilde := (sThreshold_lt_zThreshold hb).trans haTilde
  obtain ⟨hxMT_b, hb_xmT⟩ := xMax_lt_and_lt_xMin hb haTilde_s
  set r := max u (xMax aTilde)
  set q := min v (xMin aTilde)
  have hrb : r < b := max_lt hub hxMT_b
  have hbq : b < q := lt_min hbv hb_xmT
  have hrq_dec : Icc r q ⊆ decreasingInterval aTilde := by
    rw [decreasingInterval_def]
    exact Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
  have hrq_img : Icc r q ⊆ (varRateIter b aSeq nDag) '' Icc γ δ :=
    (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)).trans
      ((ordConnected_image_varRateIter hsub hcont nDag).out hu_mem hv_mem)
  obtain ⟨n₀, _, hn₀⟩ := varRateIter_expansion_from hb haTilde hgb hbd hsub hcont
    (fun n hn x₀ hx₀ ↦ (hnDag n hn x₀ hx₀).le) hrb hbq hrq_dec hrq_img
  exact ⟨n₀, hn₀⟩

/-- Eventually expanding variant of `varRateIter_volume_expansion` for arbitrary rate sequences
$a_n : [0, 1] \to \mathbb{R}$ that are continuous on $[0, 1]$ and eventually bounded below by
$\tilde{a} > z_b$ (used in Corollary 5.5). -/
theorem varRateIter_volume_expansion_eventually {b aTilde : ℝ} {aSeq : ℕ → ℝ → ℝ}
    (hb : b ∈ Ioo 0 1) (haTilde : zThreshold b < aTilde)
    (hcont : ∀ n, ContinuousOn (aSeq n) (Icc 0 1))
    (ha_ev : ∃ nDag : ℕ, ∀ n ≥ nDag, ∀ x₀ ∈ Icc 0 1, aTilde ≤ aSeq n x₀) :
    ∃ γ δ : ℝ, γ < b ∧ b < δ ∧ Icc γ δ ⊆ Ioo 0 1 ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, perpetualSet aTilde b ⊆ (varRateIter b aSeq n) '' Icc γ δ := by
  obtain ⟨nDag, hnDag⟩ := ha_ev
  have ha_s : sThreshold b < aTilde := (sThreshold_lt_zThreshold hb).trans haTilde
  have ha4 : 4 < aTilde := (four_lt_sThreshold hb).trans ha_s
  obtain ⟨hxMb, hbxm⟩ := xMax_lt_and_lt_xMin hb ha_s
  have hcont_m : ContinuousOn (varRateIter b aSeq nDag) (Icc 0 1) :=
    continuousOn_varRateIter Subset.rfl hcont nDag
  have hnear0 : {x : ℝ | varRateIter b aSeq nDag x < xMax aTilde} ∈ 𝓝[Icc (0 : ℝ) 1] 0 := by
    have hca : ContinuousWithinAt (varRateIter b aSeq nDag) (Icc 0 1) 0 :=
      hcont_m.continuousWithinAt ⟨le_rfl, zero_le_one⟩
    have h0 : varRateIter b aSeq nDag 0 < xMax aTilde := by
      rw [varRateIter_zero_eq]; exact (xMax_bounds ha4).1
    exact hca.tendsto (Iio_mem_nhds h0)
  have hnear1 : {x : ℝ | xMin aTilde < varRateIter b aSeq nDag x} ∈ 𝓝[Icc (0 : ℝ) 1] 1 := by
    have hca : ContinuousWithinAt (varRateIter b aSeq nDag) (Icc 0 1) 1 :=
      hcont_m.continuousWithinAt ⟨zero_le_one, le_rfl⟩
    have h1 : xMin aTilde < varRateIter b aSeq nDag 1 := by
      rw [varRateIter_one_eq]; exact (xMax_bounds ha4).2.2.2
    exact hca.tendsto (Ioi_mem_nhds h1)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhdsWithin_iff.mp hnear0
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhdsWithin_iff.mp hnear1
  let γ : ℝ := min (b / 2) (r₀ / 2)
  let δ : ℝ := max ((b + 1) / 2) (1 - r₁ / 2)
  have hγ0 : 0 < γ := lt_min (half_pos hb.1) (half_pos hr₀_pos)
  have hgb : γ < b := (min_le_left _ _).trans_lt (half_lt_self hb.1)
  have hbd : b < δ := (by linarith [hb.2] : b < (b + 1) / 2).trans_le (le_max_left _ _)
  have hδ1 : δ < 1 := max_lt (by linarith [hb.2]) (sub_lt_self 1 (half_pos hr₁_pos))
  have hsub01 : Icc γ δ ⊆ Ioo (0 : ℝ) 1 := Icc_subset_Ioo hγ0 hδ1
  have hγ_val : varRateIter b aSeq nDag γ < xMax aTilde :=
    hr₀ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hγ0]
      exact (min_le_right _ _).trans_lt (half_lt_self hr₀_pos),
      ⟨hγ0.le, (hgb.trans hb.2).le⟩⟩
  have hδ_val : xMin aTilde < varRateIter b aSeq nDag δ :=
    hr₁ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hδ1)]
      have : 1 - δ ≤ r₁ / 2 := by linarith [le_max_right ((b + 1) / 2) (1 - r₁ / 2)]
      exact this.trans_lt (half_lt_self hr₁_pos),
      ⟨(hb.1.trans hbd).le, hδ1.le⟩⟩
  have hdec_sub_img : Icc (xMax aTilde) (xMin aTilde) ⊆ (varRateIter b aSeq nDag) '' Icc γ δ := by
    have hiv := intermediate_value_Icc (hgb.trans hbd).le
      (hcont_m.mono (hsub01.trans Ioo_subset_Icc_self))
    exact (Icc_subset_Icc hγ_val.le hδ_val.le).trans hiv
  obtain ⟨n₀, _, hn₀⟩ := varRateIter_expansion_from hb haTilde hgb hbd hsub01
    (fun n ↦ (hcont n).mono (hsub01.trans Ioo_subset_Icc_self))
    (fun n hn x₀ hx₀ ↦ hnDag n hn x₀ (hsub01.trans Ioo_subset_Icc_self hx₀))
    hxMb hbxm (by rw [decreasingInterval_def]) hdec_sub_img
  exact ⟨γ, δ, hgb, hbd, hsub01, n₀, hn₀⟩

/-- **Theorem 4.9 (`theorem:dynamic-volume-expansion`)** in lower-threshold form allowing
$g(0) = a_{\min}$ as well as $g(0) > a_{\min}$. -/
theorem dynIter_volume_expansion_of_lt {b aMin aMax γ δ ε : ℝ} {g : ℝ → ℝ} {a₀ : ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : zThreshold b < aMin) (hle : aMin ≤ aMax)
    (hg_cont : Continuous g) (hg_bnd : ∀ r, g r ∈ Icc aMin aMax) (ha₀ : a₀ ∈ Icc aMin aMax)
    (hε : 0 < ε) (haTilde : zThreshold b < g 0 - ε)
    (hgb : γ < b) (hbd : b < δ) (hsub : Icc γ δ ⊆ Ioo 0 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, perpetualSet (g 0 - ε) b ⊆ (dynIter b g a₀ n) '' Icc γ δ := by
  have haMin_s : sThreshold b < aMin := (sThreshold_lt_zThreshold hb).trans haMin
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (dynRate_tendstoUniformlyOn hb haMin_s hle hg_cont hg_bnd ha₀ hsub) ε hε
  obtain ⟨nDag, hnDag⟩ := eventually_atTop.mp hunif
  have ha_ev : ∃ nDag : ℕ, ∀ n ≥ nDag, ∀ x₀ ∈ Icc γ δ, g 0 - ε < dynRate b g a₀ n x₀ := by
    refine ⟨nDag, fun n hn x₀ hx₀ ↦ ?_⟩
    have hdist : |g 0 - dynRate b g a₀ n x₀| < ε := by
      simpa [Real.dist_eq] using hnDag n hn x₀ hx₀
    linarith [(abs_lt.mp hdist).2]
  simp_rw [dynIter_eq_varRateIter]
  exact varRateIter_volume_expansion hb haMin_s haTilde hgb hbd hsub
    (fun n ↦ continuousOn_dynRate (hsub.trans Ioo_subset_Icc_self) hg_cont n)
    (fun n x₀ _ ↦ (dynRate_mem_Icc hg_bnd ha₀ n x₀).1) ha_ev

/-- **Theorem 4.9 (`theorem:dynamic-volume-expansion`, `app:theorem:dynamic-volume-expansion`)**:
for $a_{\min} > z_b$, $\varepsilon > 0$ with $g(0) - \varepsilon > a_{\min}$, and
$[\gamma, \delta] \subset (0, 1)$ containing $b$ in its interior, $x_n([\gamma, \delta])$
eventually covers $\mathcal{F}(g(0) - \varepsilon)$. -/
theorem dynIter_volume_expansion {b aMin aMax γ δ ε : ℝ} {g : ℝ → ℝ} {a₀ : ℝ}
    (hb : b ∈ Ioo 0 1) (haMin : zThreshold b < aMin) (hle : aMin ≤ aMax)
    (hg_cont : Continuous g) (hg_bnd : ∀ r, g r ∈ Icc aMin aMax) (ha₀ : a₀ ∈ Icc aMin aMax)
    (hε : 0 < ε) (haTilde : aMin < g 0 - ε)
    (hgb : γ < b) (hbd : b < δ) (hsub : Icc γ δ ⊆ Ioo 0 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, perpetualSet (g 0 - ε) b ⊆ (dynIter b g a₀ n) '' Icc γ δ :=
  dynIter_volume_expansion_of_lt hb haMin hle hg_cont hg_bnd ha₀ hε (haMin.trans haTilde)
    hgb hbd hsub

private lemma dynRate_const (b a x₀ : ℝ) (n : ℕ) :
    dynRate b (fun _ ↦ a) a n x₀ = a := by
  cases n with
  | zero => exact dynRate_zero b _ a x₀
  | succ n => exact dynRate_succ b _ a n x₀

private lemma dynIter_const (b a x₀ : ℝ) (n : ℕ) :
    dynIter b (fun _ ↦ a) a n x₀ = (mwuMap a b)^[n] x₀ := by
  induction n with
  | zero => exact dynIter_zero b _ a x₀
  | succ n ih => rw [dynIter_succ, dynRate_const, ih, Function.iterate_succ_apply']

private lemma half_oneSided_parity {a : ℝ} (ha : aThreshold (1 / 2) < a) (k : ℕ) :
    (Even k → (mwuMap a (1 / 2))^[k] '' Icc (1 / 2) (xMin a) ⊆
      Icc (1 / 2) (fMax a (1 / 2))) ∧
    (Odd k → (mwuMap a (1 / 2))^[k] '' Icc (1 / 2) (xMin a) ⊆
      Icc (fMin a (1 / 2)) (1 / 2)) := by
  have hb : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ha_s : sThreshold (1 / 2) < a := (sThreshold_lt_aThreshold hb).trans ha
  have ha4 : 4 < a := (four_lt_sThreshold hb).trans ha_s
  obtain ⟨hfM, hxMb, hbxm, hxm_f⟩ := mwuMap_structure hb ha
  obtain ⟨_, _, _, hxm1⟩ := xMax_bounds ha4
  have hfMin01 : fMin a (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨(fMin_pos_and_fMax_lt_one ha4 (1 / 2)).1,
      (fMin_lt_and_lt_fMax hb ha_s).1.trans (by norm_num)⟩
  have h_ffMin_gt : (1 / 2 : ℝ) < mwuMap a (1 / 2) (fMin a (1 / 2)) := by
    have h1 := one_sub_mwuMap_div_mwuMap hfMin01 a (1 / 2)
    have h2 := one_sub_mwuMap_div_mwuMap ⟨by linarith, hxm1⟩ a (1 / 2)
    rw [← fMin_def a (1 / 2)] at h2
    rw [h2, mul_assoc, ← Real.exp_add] at h1
    rw [show a * (xMin a - 1 / 2) + a * (fMin a (1 / 2) - 1 / 2) =
      a * (fMin a (1 / 2) - xMax a) by rw [← one_sub_xMin a]; ring] at h1
    have hratio : (1 - xMin a) / xMin a < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hexp : Real.exp (a * (fMin a (1 / 2) - xMax a)) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hfM))
    have hprod := (mul_lt_mul_of_pos_right hratio (Real.exp_pos _)).trans (by rwa [one_mul])
    rw [← h1, div_lt_one (mwuMap_mem_Ioo hfMin01 a (1 / 2)).1] at hprod
    linarith
  have hmaps_left : MapsTo (mwuMap a (1 / 2)) (Icc (fMin a (1 / 2)) (1 / 2))
      (Icc (1 / 2) (fMax a (1 / 2))) := fun x hx ↦ by
    refine ⟨?_, (mem_perpetualSet_iff.mp (mapsTo_perpetualSet hb ha_s
      (mem_perpetualSet_iff.mpr ⟨hx.1, hx.2.trans (fMin_lt_and_lt_fMax hb ha_s).2.le⟩))).2⟩
    rcases le_or_gt x (xMax a) with hle | hgt
    · exact h_ffMin_gt.le.trans ((strictMonoOn_mwuMap_Icc_xMax ha4 (1 / 2)).monotoneOn
        ⟨hfMin01.1.le, hfM.le⟩ ⟨hfMin01.1.le.trans hx.1, hle⟩ hx.1)
    · simpa [mwuMap_self] using (strictAntiOn_mwuMap_decreasingInterval ha4 (1 / 2)).antitoneOn
        (mem_decreasingInterval_iff.mpr ⟨hgt.le, hx.2.trans hbxm.le⟩)
        (mem_decreasingInterval_iff.mpr ⟨hxMb.le, hbxm.le⟩) hx.2
  have hfmax_eq : fMax a (1 / 2) = 1 - fMin a (1 / 2) := by
    convert fMax_one_sub ha4 (1 / 2) using 2; norm_num
  have hmaps_right : MapsTo (mwuMap a (1 / 2)) (Icc (1 / 2) (fMax a (1 / 2)))
      (Icc (fMin a (1 / 2)) (1 / 2)) := fun x hx ↦ by
    have hx01 : x ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx.1], hx.2.trans (fMin_pos_and_fMax_lt_one ha4 (1 / 2)).2.le⟩
    have hy := hmaps_left (x := 1 - x) ⟨by linarith [hx.2, hfmax_eq], by linarith [hx.1]⟩
    have hmwu : mwuMap a (1 / 2) (1 - x) = 1 - mwuMap a (1 / 2) x := by
      convert mwuMap_one_sub hx01 a (1 / 2) using 2; norm_num
    rw [hmwu, hfmax_eq] at hy
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  induction k with
  | zero =>
    exact ⟨fun _ ↦ by simpa using Icc_subset_Icc le_rfl hxm_f.le,
      fun h ↦ absurd h (by decide)⟩
  | succ k ih =>
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · rw [Function.iterate_succ', Set.image_comp]
      exact (image_mono (ih.2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)))).trans
        (mapsTo_iff_image_subset.mp hmaps_left)
    · rw [Function.iterate_succ', Set.image_comp]
      exact (image_mono (ih.1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)))).trans
        (mapsTo_iff_image_subset.mp hmaps_right)

/-- **Errata 1 Dynamic Counterexample**: at $b = 1/2$, both Lemma 4.8
(`dynIter_volume_expansion_basic`) and Theorem 4.9 (`dynIter_volume_expansion`) fail for the
one-sided interval $[1/2, x_{\min}(a_{\min})] \subseteq \mathcal{D}(a_{\min})$ regardless of
how large $a_{\min}$ is chosen. -/
theorem counterexample_dynamic_volume_expansion_oneSided :
    ∀ v : ℝ, ∃ aMin > v, ∃ (aMax : ℝ) (g : ℝ → ℝ) (a₀ δ ε : ℝ),
      zThreshold (1 / 2) < aMin ∧ aMin ≤ aMax ∧ Continuous g ∧
      (∀ r, g r ∈ Icc aMin aMax) ∧ a₀ ∈ Icc aMin aMax ∧
      0 < ε ∧ aMin < g 0 - ε ∧ (1 / 2 : ℝ) < δ ∧
      Icc (1 / 2 : ℝ) δ ⊆ decreasingInterval aMin ∧
      Icc (1 / 2 : ℝ) δ ⊆ Ioo (0 : ℝ) 1 ∧
      (∀ n : ℕ, ¬ perpetualSet aMin (1 / 2) ⊆ (dynIter (1 / 2) g a₀ n) '' Icc (1 / 2) δ) ∧
      (∀ n : ℕ, ¬ perpetualSet (g 0 - ε) (1 / 2) ⊆
        (dynIter (1 / 2) g a₀ n) '' Icc (1 / 2) δ) := by
  intro v
  have hb : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let aMin : ℝ := max v (zThreshold (1 / 2)) + 1
  let aMax : ℝ := aMin + 2
  let g : ℝ → ℝ := fun _ ↦ aMax
  let δ : ℝ := xMin aMin
  have haMin_z : zThreshold (1 / 2) < aMin := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have haMin_s : sThreshold (1 / 2) < aMin := (sThreshold_lt_zThreshold hb).trans haMin_z
  have haMin4 : 4 < aMin := (four_lt_sThreshold hb).trans haMin_s
  have haMin_aMax : aMax = aMin + 2 := rfl
  have haMax_a : aThreshold (1 / 2) < aMax := by
    rw [zThreshold_def] at haMin_z
    linarith [le_max_left (aThreshold (1 / 2)) (max (lThreshold (1 / 2)) (kThreshold (1 / 2)))]
  obtain ⟨hxMb, hbxm⟩ := xMax_lt_and_lt_xMin hb haMin_s
  obtain ⟨_, _, _, hxm1⟩ := xMax_bounds haMin4
  have hxm_le : xMin aMin ≤ xMin aMax :=
    strictMonoOn_xMin_Ioi_four.monotoneOn haMin4 (show 4 < aMax by linarith) (by linarith)
  have himg_sub : ∀ n : ℕ, (dynIter (1 / 2) g aMax n) '' Icc (1 / 2) δ ⊆
      (mwuMap aMax (1 / 2))^[n] '' Icc (1 / 2) (xMin aMax) := by
    intro n
    rw [show (dynIter (1 / 2) g aMax n) '' Icc (1 / 2) δ =
        (mwuMap aMax (1 / 2))^[n] '' Icc (1 / 2) δ from
      image_congr fun x _ ↦ dynIter_const (1 / 2) aMax x n]
    exact image_mono (Icc_subset_Icc_right hxm_le)
  have hnot_sub : ∀ aTilde : ℝ, sThreshold (1 / 2) < aTilde →
      ∀ n : ℕ, ¬ perpetualSet aTilde (1 / 2) ⊆ (dynIter (1 / 2) g aMax n) '' Icc (1 / 2) δ := by
    intro aTilde haTilde n hsub_n
    have haTilde4 : 4 < aTilde := (four_lt_sThreshold hb).trans haTilde
    have hcov := hsub_n.trans (himg_sub n)
    rcases Nat.even_or_odd n with hev | hodd
    · have hmem := hcov (mem_perpetualSet_iff.mpr ⟨le_rfl, (fMin_lt_fMax haTilde4 (1 / 2)).le⟩)
      linarith [((half_oneSided_parity haMax_a n).1 hev hmem).1,
        (fMin_lt_and_lt_fMax hb haTilde).1]
    · have hmem := hcov (mem_perpetualSet_iff.mpr ⟨(fMin_lt_fMax haTilde4 (1 / 2)).le, le_rfl⟩)
      linarith [((half_oneSided_parity haMax_a n).2 hodd hmem).2,
        (fMin_lt_and_lt_fMax hb haTilde).2]
  refine ⟨aMin, lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one, aMax, g, aMax, δ, 1,
    haMin_z, by linarith, continuous_const, fun _ ↦ ⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩,
    zero_lt_one, by simp only [g]; linarith, hbxm,
    by rw [decreasingInterval_def]; exact Icc_subset_Icc hxMb.le le_rfl,
    Icc_subset_Ioo (by norm_num) hxm1,
    hnot_sub aMin haMin_s, hnot_sub (g 0 - 1) (by simp only [g]; linarith)⟩

end FullDynamicExpansion

end Papers.arxiv_2306_01032
