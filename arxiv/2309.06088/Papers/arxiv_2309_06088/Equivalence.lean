module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Szilárd Gy. Révész, "Kahane's upper density and syndetic sets in LCA groups",
arXiv:2309.06088 (v2), https://arxiv.org/abs/2309.06088v2. Original paper copyright (c) 2023
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2309_06088.ClassicalDensity
public import Papers.arxiv_2309_06088.Defs
public import Papers.arxiv_2309_06088.TotikSeparation
public import Papers.arxiv_2309_06088.TranslationLemma

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Equivalence of Generalized and Classical Upper Densities on $\mathbb{R}^d$ and $\mathbb{Z}^d$

This module formalizes the equivalence results from Sections 4 and 5 of
Szilárd Gy. Révész, "Kahane's upper density and syndetic sets in LCA groups" (`arXiv:2309.06088v2`),
and publicly re-exports the translate lower-bound lemma (`Papers.arxiv_2309_06088.TranslationLemma`)
and Totik's separation theorem (`Papers.arxiv_2309_06088.TotikSeparation`):

- **Equivalence with classical Kahane upper density** (`Theorem 3`, `th:Requivalence`, and
  `Remark 2`, `c:easy`, Sections 4–5): on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), for any
  bounded measurable set $K$ with $|K| = |\overline{K}| = 1$ and any locally finite Borel measure
  $\nu$ (or any Borel measure $\nu$ when $K$ is bounded open),
  $\overline{D}(\nu) = \overline{D}_K(\nu)$;
  the analogous equivalence $\overline{D}(\nu) = \overline{D}_K(\nu)$ also holds on the discrete
  lattice $\mathbb{Z}^d$ (`Fin d → ℤ`).

## Main declarations

- `Papers.arxiv_2309_06088.auud_eq_kahaneUpperDensity_of_isUniformlyLocallyBounded`,
  `Papers.arxiv_2309_06088.auud_eq_kahaneUpperDensity_of_isFiniteMeasureOnCompacts`,
  `Papers.arxiv_2309_06088.auud_eq_kahaneUpperDensity_of_isOpen`: equivalence of $\overline{D}$
  and classical Kahane upper density $\overline{D}_K$ on $\mathbb{R}^d$.
- `Papers.arxiv_2309_06088.auud_count_eq_kahaneUpperDensityInt_of_isOpen`: equivalence of
  $\overline{D}$ and classical Kahane upper density $\overline{D}_K$ on $\mathbb{Z}^d$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.06088v2`):
- `th:Requivalence`, `c:easy` (Sections 4–5):
  `auud_eq_kahaneUpperDensity_of_isUniformlyLocallyBounded`,
  `auud_eq_kahaneUpperDensity_of_isFiniteMeasureOnCompacts`,
  `auud_eq_kahaneUpperDensity_of_isOpen`, `auud_count_eq_kahaneUpperDensityInt_of_isOpen`.
- `l:translationlemma`, `VN+z` (Section 5): re-exported from
  `Papers.arxiv_2309_06088.TranslationLemma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_06088

open Filter Set MeasureTheory
open scoped ENNReal NNReal Pointwise Topology

/-! ### Equivalence of $\overline{D}(\nu)$ and $\overline{D}_K(\nu)$ -/

section EuclideanAndLatticeEquivalence

/-- Minkowski sum `K + closedBall 0 δ` is contained in the closed thickening
`Metric.cthickening δ K`. -/
private lemma add_closedBall_zero_subset_cthickening {E : Type*} [SeminormedAddCommGroup E]
    (K : Set E) (δ : ℝ) :
    K + Metric.closedBall (0 : E) δ ⊆ Metric.cthickening δ K := by
  rintro _ ⟨k, hk, b, hb, rfl⟩
  refine Metric.mem_cthickening_of_dist_le (k + b) k δ K hk ?_
  simpa [dist_eq_norm] using hb

/-- Scaling distributes over Minkowski sum in a real vector space. -/
private lemma smul_add_distrib_real {E : Type*} [AddCommGroup E] [Module ℝ E] (r : ℝ)
    (A B : Set E) :
    r • (A + B) = r • A + r • B := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨r • a, ⟨a, ha, rfl⟩, r • b, ⟨b, hb, rfl⟩, (smul_add r a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, smul_add r a b⟩

/-- Volume of `r • S` in `EuclideanSpace ℝ (Fin d)` for `0 ≤ r`. -/
private lemma volume_smul_euclidean {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    volume (r • S) = ENNReal.ofReal (r ^ d) * volume S := by
  have h := Measure.addHaar_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin d))) hr S
  simpa [finrank_euclideanSpace_fin] using h

/-- Compactness of closure of a bounded subset in a proper metric space. -/
private lemma isCompact_closure_of_bdd {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    {S : Set E} (hS : Bornology.IsBounded S) : IsCompact (closure S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  · obtain ⟨R, hR⟩ := hS.subset_closedBall x₀
    exact (isCompact_closedBall x₀ R).of_isClosed_subset isClosed_closure
      (closure_minimal hR Metric.isClosed_closedBall)

/-- For any bounded set $K \subseteq \mathbb{R}^d$ and any $\eta > 0$, there exists $\delta > 0$
such that `volume (Metric.cthickening δ K) ≤ volume (closure K) + ENNReal.ofReal η`. -/
private lemma exists_cthickening_volume_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_bdd : Bornology.IsBounded K) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ volume (Metric.cthickening δ K) ≤ volume (closure K) + ENNReal.ofReal η := by
  have hKc : IsCompact (closure K) := isCompact_closure_of_bdd hK_bdd
  have hKc_lt_top : volume (closure K) < ⊤ := hKc.measure_lt_top
  have hlt : volume (closure K) < volume (closure K) + ENNReal.ofReal η :=
    ENNReal.lt_add_right hKc_lt_top.ne (ENNReal.ofReal_pos.mpr hη).ne'
  obtain ⟨U, hKc_sub_U, hU_open, hU_lt⟩ := (closure K).exists_isOpen_lt_of_lt _ hlt
  obtain ⟨δ, hδ_pos, hcth_sub⟩ := hKc.exists_cthickening_subset_open hU_open hKc_sub_U
  refine ⟨δ, hδ_pos, ?_⟩
  have hmono_set : Metric.cthickening δ K ⊆ U :=
    (Metric.cthickening_subset_of_subset δ subset_closure).trans hcth_sub
  exact (measure_mono hmono_set).trans hU_lt.le

/-- **General equivalence on $\mathbb{R}^d$** (`Remark 2`, `c:easy`): for any bounded measurable
subset $K \subseteq \mathbb{R}^d$ with $|K| = |\overline{K}| = 1$ and any uniformly locally
bounded Borel measure $\nu$, the generalized asymptotic uniform upper density $\overline{D}(\nu)$
coincides with the classical Kahane upper density $\overline{D}_K(\nu)$. -/
theorem auud_eq_kahaneUpperDensity_of_isUniformlyLocallyBounded {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_bdd : Bornology.IsBounded K)
    (hK_meas : MeasurableSet K) (hK_vol : volume K = 1) (hKc_vol : volume (closure K) = 1)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsUniformlyLocallyBounded ν) :
    auud volume ν = kahaneUpperDensity K ν := by
  have hK_ne : K.Nonempty := by
    by_contra hK_empty
    rw [not_nonempty_iff_eq_empty] at hK_empty
    simp [hK_empty] at hK_vol
  apply le_antisymm
  · rw [kahaneUpperDensity_def]
    refine le_of_forall_lt fun γ hγ ↦ ?_
    obtain ⟨γ', hγ_lt_γ', hγ'_lt⟩ := exists_between hγ
    refine hγ_lt_γ'.trans_le (le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun R ↦ ?_)
      (hu_le := ⟨(⊤ : ℝ≥0∞), Filter.Eventually.of_forall fun _ ↦ le_top⟩))
    let r : ℝ := max R 1
    have hr_pos : 0 < r := zero_lt_one.trans_le (le_max_right R 1)
    have hr_ge : R ≤ r := le_max_left R 1
    let W : Set (EuclideanSpace ℝ (Fin d)) := r • K
    have hWm : MeasurableSet W := hK_meas.const_smul₀ r
    have hW_bdd : Bornology.IsBounded W := by
      obtain ⟨M₀, hM₀⟩ := hK_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
      rw [isBounded_iff_forall_norm_le]
      refine ⟨r * max M₀ 0, fun y hy ↦ ?_⟩
      rcases hy with ⟨k, hk, hyk⟩
      subst hyk
      have hk_norm : ‖k‖ ≤ max M₀ 0 := by
        have h1 : dist k 0 ≤ M₀ := Metric.mem_closedBall.mp (hM₀ hk)
        rw [dist_zero_right] at h1
        exact h1.trans (le_max_left M₀ 0)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact mul_le_mul_of_nonneg_left hk_norm hr_pos.le
    have hWc : IsCompact (closure W) := isCompact_closure_of_bdd hW_bdd
    obtain ⟨x, hx⟩ := exists_vadd_measure_ge_of_lt_auud hν hWm hWc hγ'_lt
    have hvolW : volume W = ENNReal.ofReal (r ^ d) := by
      rw [volume_smul_euclidean hr_pos.le K, hK_vol, mul_one]
    have hvolW_pos : 0 < volume W := by
      rw [hvolW]
      exact ENNReal.ofReal_pos.mpr (pow_pos hr_pos d)
    have hvolW_ne_top : volume W ≠ ⊤ := by
      rw [hvolW]
      exact ENNReal.ofReal_ne_top
    refine ⟨r, hr_ge, ?_⟩
    rw [ENNReal.le_div_iff_mul_le (Or.inl hvolW_pos.ne') (Or.inl hvolW_ne_top)]
    exact hx.trans (le_iSup (fun y : EuclideanSpace ℝ (Fin d) ↦ ν (y +ᵥ (r • K))) x)
  · refine le_auud_of_forall_isCompact_nonempty fun C hC hCne ↦ ?_
    refine le_of_forall_lt fun τ hτ ↦ ?_
    obtain ⟨τ', hτ_lt_τ', hτ'_lt⟩ := exists_between hτ
    have hτ'_ne_top : τ' ≠ ⊤ := (hτ'_lt.trans_le le_top).ne
    obtain ⟨R_C, hC_sub⟩ := hC.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let a : ℝ := max R_C 1
    have ha_pos : 0 < a := zero_lt_one.trans_le (le_max_right R_C 1)
    have hC_sub_ball : C ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a :=
      hC_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R_C 1))
    let η : ℝ := if τ' = 0 then 1 else ((τ'.toReal - τ.toReal) / (2 * τ.toReal + 1))
    have hτ_ne_top : τ ≠ ⊤ := (hτ_lt_τ'.trans_le le_top).ne
    have hτ_lt_real : τ.toReal < τ'.toReal :=
      (ENNReal.toReal_lt_toReal hτ_ne_top hτ'_ne_top).mpr hτ_lt_τ'
    have hη_pos : 0 < η := by
      dsimp [η]
      split_ifs
      · exact zero_lt_one
      · have hnum : 0 < τ'.toReal - τ.toReal := by linarith
        have hden : 0 < 2 * τ.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := τ)]
        exact div_pos hnum hden
    obtain ⟨δ, hδ_pos, hcth_vol⟩ := exists_cthickening_volume_le hK_bdd (η := η / 2) (by linarith)
    have hδ_half_pos : 0 < δ / 2 := by linarith
    have hev_r : ∀ᶠ r : ℝ in atTop, max 1 (2 * a / δ) ≤ r :=
      eventually_ge_atTop (max 1 (2 * a / δ))
    have hfreq : ∃ᶠ r : ℝ in atTop,
        τ' < (⨆ x : EuclideanSpace ℝ (Fin d), ν (x +ᵥ (r • K))) / volume (r • K) := by
      rw [kahaneUpperDensity_def] at hτ'_lt
      exact frequently_lt_of_lt_limsup (by isBoundedDefault) hτ'_lt
    obtain ⟨r, hsup_gt, hr_ge⟩ := (hfreq.and_eventually hev_r).exists
    have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_left 1 (2 * a / δ)).trans hr_ge)
    have h2a_le : 2 * a ≤ r * δ := by
      have h1 : 2 * a / δ ≤ r := (le_max_right 1 (2 * a / δ)).trans hr_ge
      exact (div_le_iff₀ hδ_pos).mp h1
    have har_le : a / r ≤ δ / 2 := by
      rw [div_le_div_iff₀ hr_pos zero_lt_two]
      linarith
    have hvol_rK : volume (r • K) = ENNReal.ofReal (r ^ d) := by
      rw [volume_smul_euclidean hr_pos.le K, hK_vol, mul_one]
    have hsup_mul : τ' * volume (r • K) <
        ⨆ x : EuclideanSpace ℝ (Fin d), ν (x +ᵥ (r • K)) := by
      rw [← ENNReal.lt_div_iff_mul_lt
        (Or.inl (by rw [hvol_rK]; exact (ENNReal.ofReal_pos.mpr (pow_pos hr_pos d)).ne'))
        (Or.inl (by rw [hvol_rK]; exact ENNReal.ofReal_ne_top))]
      exact hsup_gt
    obtain ⟨x, hx_gt⟩ := lt_iSup_iff.mp hsup_mul
    let V₀ : Set (EuclideanSpace ℝ (Fin d)) :=
      K + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2)
    let V : Set (EuclideanSpace ℝ (Fin d)) := x +ᵥ (r • V₀)
    have hV₀_open : IsOpen V₀ := Metric.isOpen_ball.add_left
    have hV₀_ne : V₀.Nonempty := hK_ne.add ⟨0, Metric.mem_ball_self hδ_half_pos⟩
    have hV₀_bdd : Bornology.IsBounded V₀ := hK_bdd.add Metric.isBounded_ball
    have hV_bdd : Bornology.IsBounded V := by
      obtain ⟨M₀, hM₀⟩ := hV₀_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
      rw [isBounded_iff_forall_norm_le]
      refine ⟨‖x‖ + r * max M₀ 0, fun y hy ↦ ?_⟩
      rcases hy with ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hv_norm : ‖v‖ ≤ max M₀ 0 := by
        have h1 : dist v 0 ≤ M₀ := Metric.mem_closedBall.mp (hM₀ hv)
        rw [dist_zero_right] at h1
        exact h1.trans (le_max_left M₀ 0)
      calc
        ‖x +ᵥ (r • v)‖ ≤ ‖x‖ + ‖r • v‖ := norm_add_le x (r • v)
        _ = ‖x‖ + r * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
        _ ≤ ‖x‖ + r * max M₀ 0 := by gcongr
    have hV_pre : IsPrecompactOpen V :=
      ⟨(hV₀_open.smul₀ hr_pos.ne').vadd x, (hV₀_ne.smul_set).vadd_set,
        isCompact_closure_of_bdd hV_bdd⟩
    have hsub_V : x +ᵥ (r • K) ⊆ V := by
      refine vadd_set_mono (smul_set_mono ?_)
      intro k hk
      exact ⟨k, hk, 0, Metric.mem_ball_self hδ_half_pos, add_zero k⟩
    have hCV_sub : C + V ⊆ x +ᵥ (r • Metric.cthickening δ K) := by
      have hC_smul : C ⊆ r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (a / r) := by
        intro c hc
        refine ⟨r⁻¹ • c, ?_, smul_inv_smul₀ hr_pos.ne' c⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr_pos)]
        have hc_norm : ‖c‖ ≤ a := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hC_sub_ball hc
        calc
          r⁻¹ * ‖c‖ ≤ r⁻¹ * a := mul_le_mul_of_nonneg_left hc_norm (inv_pos.mpr hr_pos).le
          _ = a / r := by ring
      have h1 : V₀ + Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (a / r) ⊆
          Metric.cthickening δ K := by
        rintro _ ⟨_, ⟨k, hk, b₁, hb₁, rfl⟩, b₂, hb₂, rfl⟩
        have hb₁' : ‖b₁‖ < δ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hb₁
        have hb₂' : ‖b₂‖ ≤ a / r := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hb₂
        have hb_sum : b₁ + b₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ := by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc
            ‖b₁ + b₂‖ ≤ ‖b₁‖ + ‖b₂‖ := norm_add_le b₁ b₂
            _ ≤ δ / 2 + a / r := by linarith
            _ ≤ δ := by linarith
        change (k + b₁) + b₂ ∈ Metric.cthickening δ K
        rw [add_assoc]
        exact add_closedBall_zero_subset_cthickening K δ ⟨k, hk, b₁ + b₂, hb_sum, rfl⟩
      calc
        C + V = C + (x +ᵥ (r • V₀)) := rfl
        _ = x +ᵥ (r • V₀ + C) := by rw [add_comm C (x +ᵥ (r • V₀)), vadd_add_assoc]
        _ ⊆ x +ᵥ (r • V₀ + r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (a / r)) :=
          vadd_set_mono (Set.add_subset_add_left hC_smul)
        _ = x +ᵥ (r • (V₀ + Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (a / r))) := by
          rw [← smul_add_distrib_real r]
        _ ⊆ x +ᵥ (r • Metric.cthickening δ K) := vadd_set_mono (smul_set_mono h1)
    have hvol_CV : volume (C + V) ≤ ENNReal.ofReal (r ^ d) * (1 + ENNReal.ofReal (η / 2)) := by
      calc
        volume (C + V) ≤ volume (x +ᵥ (r • Metric.cthickening δ K)) := measure_mono hCV_sub
        _ = volume (r • Metric.cthickening δ K) := measure_vadd volume x _
        _ = ENNReal.ofReal (r ^ d) * volume (Metric.cthickening δ K) :=
          volume_smul_euclidean hr_pos.le _
        _ ≤ ENNReal.ofReal (r ^ d) * (volume (closure K) + ENNReal.ofReal (η / 2)) := by gcongr
        _ = ENNReal.ofReal (r ^ d) * (1 + ENNReal.ofReal (η / 2)) := by rw [hKc_vol]
    have hprod_gt : τ * volume (C + V) < ν V := by
      have h1 : τ * (1 + ENNReal.ofReal (η / 2)) ≤ τ' := by
        rw [← ENNReal.toReal_le_toReal
          (ENNReal.mul_ne_top hτ_ne_top
            (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩))
          hτ'_ne_top]
        rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith)]
        dsimp [η]
        split_ifs with hτ'0
        · exfalso
          rw [hτ'0] at hτ_lt_τ'
          exact not_lt_zero hτ_lt_τ'
        · have hnonneg : 0 ≤ τ.toReal := ENNReal.toReal_nonneg
          have hpos_den : 0 < 2 * τ.toReal + 1 := by linarith
          have hle_half : τ.toReal * ((τ'.toReal - τ.toReal) / (2 * τ.toReal + 1) / 2) ≤
              (τ'.toReal - τ.toReal) / 2 := by
            rw [div_div, mul_div_assoc', div_le_div_iff₀ (by linarith) zero_lt_two]
            nlinarith
          linarith
      calc
        τ * volume (C + V) ≤ τ * (ENNReal.ofReal (r ^ d) * (1 + ENNReal.ofReal (η / 2))) := by
          gcongr
        _ = (τ * (1 + ENNReal.ofReal (η / 2))) * volume (r • K) := by
          rw [hvol_rK]
          ring
        _ ≤ τ' * volume (r • K) := by gcongr
        _ < ν (x +ᵥ (r • K)) := hx_gt
        _ ≤ ν V := measure_mono hsub_V
    have hquot : τ < ν V / volume (C + V) := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (hV_pre.measure_add_ne_zero hC hCne))
        (Or.inl (hV_pre.measure_add_ne_top hC hCne))]
      exact hprod_gt
    exact hquot.trans_le
      (le_iSup_of_le V (le_iSup (fun _ : IsPrecompactOpen V ↦ ν V / volume (C + V)) hV_pre))

/-- Extract a compact witness `M ⊆ closedBall 0 R₀` (`0 < R₀`) witnessing failure of uniform
local boundedness in `EuclideanSpace ℝ (Fin d)`. -/
private lemma exists_compact_closedBall_unbounded_vadd {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (hν : ¬ IsUniformlyLocallyBounded ν) :
    ∃ (M : Set (EuclideanSpace ℝ (Fin d))) (R₀ : ℝ),
      IsCompact M ∧ 0 < R₀ ∧ M ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ ∧
        ∀ C : ℝ≥0, ∃ x : EuclideanSpace ℝ (Fin d), (C : ℝ≥0∞) < ν (x +ᵥ M) := by
  rw [isUniformlyLocallyBounded_iff] at hν
  push Not at hν
  obtain ⟨M, hM_comp, hM_unb⟩ := hν
  obtain ⟨R_M, hM_sub⟩ := hM_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨M, max R_M 1, hM_comp, zero_lt_one.trans_le (le_max_right R_M 1),
    hM_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R_M 1)), hM_unb⟩

/-- If a Borel measure $\nu$ on $\mathbb{R}^d$ fails to be uniformly locally bounded, then
$\overline{D}(\nu) = \infty$. -/
private lemma auud_eq_top_of_not_isUniformlyLocallyBounded {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (hν : ¬ IsUniformlyLocallyBounded ν) :
    auud volume ν = ⊤ := by
  obtain ⟨M, R₀, _, hR₀_pos, hM_sub_ball, hM_unb⟩ :=
    exists_compact_closedBall_unbounded_vadd ν hν
  let U₀ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (R₀ + 1)
  have hU₀_pre : IsPrecompactOpen U₀ :=
    ⟨Metric.isOpen_ball, ⟨0, Metric.mem_ball_self (by positivity)⟩,
      isCompact_closure_of_bdd Metric.isBounded_ball⟩
  have hM_sub_U₀ : M ⊆ U₀ :=
    hM_sub_ball.trans (Metric.closedBall_subset_ball (by linarith))
  rw [auud_def]
  refine top_unique (le_iInf fun C ↦ le_iInf fun hC ↦ le_iInf fun hCne ↦ ?_)
  have hCU₀ : IsPrecompactOpen (C + U₀) := hU₀_pre.add_isCompact_left hC hCne
  have hCU₀_pos : 0 < volume (C + U₀) := hCU₀.measure_pos
  have hCU₀_lt_top : volume (C + U₀) < ⊤ := hCU₀.measure_lt_top
  rw [ENNReal.eq_top_of_forall_nnreal_le
    (x := ⨆ (V : Set (EuclideanSpace ℝ (Fin d))) (_ : IsPrecompactOpen V),
      ν V / volume (C + V)) fun r ↦ ?_]
  obtain ⟨n, hn⟩ := exists_nat_gt (((r : ℝ≥0∞) * volume (C + U₀)).toReal)
  obtain ⟨x, hx⟩ := hM_unb n
  let V : Set (EuclideanSpace ℝ (Fin d)) := x +ᵥ U₀
  have hV_pre : IsPrecompactOpen V := hU₀_pre.vadd x
  have hvol_CV : volume (C + V) = volume (C + U₀) := by
    have hshift : C + V = x +ᵥ (C + U₀) := by
      rw [add_comm C V, vadd_add_assoc, add_comm U₀ C]
    rw [hshift, measure_vadd]
  have hprod_le : (r : ℝ≥0∞) * volume (C + V) ≤ ν V := by
    have hr_mul_ne : (r : ℝ≥0∞) * volume (C + U₀) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hCU₀_lt_top.ne
    have hr_le_n : (r : ℝ≥0∞) * volume (C + U₀) ≤ n := by
      calc
        (r : ℝ≥0∞) * volume (C + U₀) =
            ENNReal.ofReal ((r : ℝ≥0∞) * volume (C + U₀)).toReal :=
          (ENNReal.ofReal_toReal hr_mul_ne).symm
        _ ≤ ENNReal.ofReal n := ENNReal.ofReal_le_ofReal hn.le
        _ = n := ENNReal.ofReal_natCast n
    calc
      (r : ℝ≥0∞) * volume (C + V) = (r : ℝ≥0∞) * volume (C + U₀) := by rw [hvol_CV]
      _ ≤ n := hr_le_n
      _ ≤ ν (x +ᵥ M) := hx.le
      _ ≤ ν V := measure_mono (vadd_set_mono hM_sub_U₀)
  have hquot : (r : ℝ≥0∞) ≤ ν V / volume (C + V) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (hvol_CV ▸ hCU₀_pos.ne'))
      (Or.inl (hvol_CV ▸ hCU₀_lt_top.ne))]
    exact hprod_le
  exact hquot.trans
    (le_iSup_of_le V (le_iSup (fun _ : IsPrecompactOpen V ↦ ν V / volume (C + V)) hV_pre))

/-- **Equivalence on $\mathbb{R}^d$ for locally finite Borel measures** (`Remark 2`, `c:easy`):
for any bounded measurable subset $K \subseteq \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) with
$|K| = |\overline{K}| = 1$ and any locally finite Borel measure $\nu$,
$\overline{D}(\nu) = \overline{D}_K(\nu)$. -/
theorem auud_eq_kahaneUpperDensity_of_isFiniteMeasureOnCompacts {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_bdd : Bornology.IsBounded K)
    (hK_meas : MeasurableSet K) (hK_vol : volume K = 1) (hKc_vol : volume (closure K) = 1)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasureOnCompacts ν] :
    auud volume ν = kahaneUpperDensity K ν := by
  by_cases hν : IsUniformlyLocallyBounded ν
  · exact auud_eq_kahaneUpperDensity_of_isUniformlyLocallyBounded hK_bdd hK_meas
      hK_vol hKc_vol hν
  · have hauud_top : auud volume ν = ⊤ :=
      auud_eq_top_of_not_isUniformlyLocallyBounded ν hν
    obtain ⟨M, R₀, hM_comp, hR₀_pos, hM_sub_ball, hM_unb⟩ :=
      exists_compact_closedBall_unbounded_vadd ν hν
    obtain ⟨R_K', hK_sub⟩ := hK_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let R_K : ℝ := max R_K' 1
    have hK_sub_ball : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_K :=
      hK_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R_K' 1))
    have hkahane_top : kahaneUpperDensity K ν = ⊤ := by
      rw [kahaneUpperDensity_def]
      refine top_unique (le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun R ↦ ?_)
        (hu_le := ⟨(⊤ : ℝ≥0∞), Filter.Eventually.of_forall fun _ ↦ le_top⟩))
      let r : ℝ := max R 1
      have hr_ge : R ≤ r := le_max_left R 1
      have hr_pos : 0 < r := zero_lt_one.trans_le (le_max_right R 1)
      have hrK_meas : MeasurableSet (r • K) := by
        rw [← Set.preimage_smul_inv₀ hr_pos.ne']
        exact hK_meas.preimage (continuous_const_smul r⁻¹).measurable
      have hvol_rK : volume (r • K) = ENNReal.ofReal (r ^ d) := by
        rw [volume_smul_euclidean hr_pos.le K, hK_vol, mul_one]
      let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (R₀ + r * R_K)
      have hB_comp : IsCompact B := isCompact_closedBall 0 (R₀ + r * R_K)
      have hB_pos : 0 < volume B := by
        have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R₀ + r * R_K)) :=
          Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by positivity)⟩
        exact hball_pos.trans_le (measure_mono Metric.ball_subset_closedBall)
      have hB_lt_top : volume B < ⊤ := hB_comp.measure_lt_top
      have hsup_top : (⨆ z : EuclideanSpace ℝ (Fin d), ν (z +ᵥ (r • K))) = ⊤ := by
        refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_gt (((c : ℝ≥0∞) * volume B).toReal / (r ^ d))
        obtain ⟨x, hx⟩ := hM_unb n
        let μ₁ : Measure (EuclideanSpace ℝ (Fin d)) := ν.restrict (x +ᵥ M)
        let μ₂ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (x +ᵥ B)
        have hμ₁_fin : IsFiniteMeasure μ₁ :=
          ⟨by simp only [μ₁, Measure.restrict_apply_univ]; exact (hM_comp.vadd x).measure_lt_top⟩
        have hμ₂_fin : IsFiniteMeasure μ₂ :=
          ⟨by simp only [μ₂, Measure.restrict_apply_univ]; exact (hB_comp.vadd x).measure_lt_top⟩
        let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
          fun p ↦ (r • K).indicator (fun _ ↦ 1) (p.1 - p.2)
        have hf_meas : Measurable f :=
          (Measurable.indicator measurable_const hrK_meas).comp
            (measurable_fst.sub measurable_snd)
        have hswap := lintegral_lintegral_swap
          (f := fun y z ↦ f (y, z)) hf_meas.aemeasurable (μ := μ₁) (ν := μ₂)
        have hlhs : ∫⁻ y, ∫⁻ z, f (y, z) ∂μ₂ ∂μ₁ = ENNReal.ofReal (r ^ d) * ν (x +ᵥ M) := by
          have hin : ∀ y ∈ x +ᵥ M, ∫⁻ z, f (y, z) ∂μ₂ = ENNReal.ofReal (r ^ d) := by
            rintro y ⟨m, hm, rfl⟩
            have hsub_B : (x +ᵥ m) +ᵥ (-(r • K)) ⊆ x +ᵥ B := by
              rintro _ ⟨w, hw, rfl⟩
              rcases Set.mem_neg.mp hw with ⟨k, hk, hwk⟩
              have hw_eq : w = -(r • k) := neg_eq_iff_eq_neg.mp hwk.symm
              have hm_norm : ‖m‖ ≤ R₀ := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hM_sub_ball hm
              have hk_norm : ‖k‖ ≤ R_K := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hK_sub_ball hk
              refine ⟨m - r • k, ?_, by rw [hw_eq]; simp [vadd_eq_add]; abel⟩
              rw [Metric.mem_closedBall, dist_zero_right]
              calc
                ‖m - r • k‖ ≤ ‖m‖ + ‖r • k‖ := norm_sub_le m (r • k)
                _ = ‖m‖ + r * ‖k‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
                _ ≤ R₀ + r * R_K := add_le_add hm_norm (mul_le_mul_of_nonneg_left hk_norm hr_pos.le)
            have hset_eq : (fun z ↦ f (x +ᵥ m, z)) =
                ((x +ᵥ m) +ᵥ (-(r • K))).indicator (fun _ ↦ 1) := by
              ext z
              by_cases hz : (x +ᵥ m) - z ∈ r • K
              · have hz' : z ∈ (x +ᵥ m) +ᵥ (-(r • K)) := by
                  refine ⟨-((x +ᵥ m) - z), ?_, ?_⟩
                  · simpa [Set.mem_neg] using hz
                  · simp only [vadd_eq_add]; abel
                dsimp only [f]
                rw [indicator_of_mem hz, indicator_of_mem hz']
              · have hz' : z ∉ (x +ᵥ m) +ᵥ (-(r • K)) := by
                  rintro ⟨w, hw, hwz⟩
                  apply hz
                  have hwm : w = -((x +ᵥ m) - z) := by
                    simp only [vadd_eq_add] at hwz ⊢
                    exact eq_neg_of_add_eq_zero_left (by rw [← hwz]; abel)
                  rw [hwm] at hw
                  simpa [Set.mem_neg] using hw
                dsimp only [f]
                rw [indicator_of_notMem hz, indicator_of_notMem hz']
            have hmeas_set : MeasurableSet ((x +ᵥ m) +ᵥ (-(r • K))) :=
              MeasurableSet.const_vadd (MeasurableSet.neg hrK_meas) (x +ᵥ m)
            have hneg_smul : -(r • K) = (-1 : ℝ) • (r • K) := by
              ext z
              refine ⟨fun hz ↦ ⟨-z, Set.mem_neg.mp hz, by simp⟩, ?_⟩
              rintro ⟨w, hw, rfl⟩
              simpa [Set.mem_neg] using hw
            rw [hset_eq, lintegral_indicator hmeas_set, setLIntegral_one]
            simp only [μ₂, Measure.restrict_apply hmeas_set, inter_eq_left.mpr hsub_B, measure_vadd]
            rw [hneg_smul, Measure.addHaar_smul volume (-1 : ℝ) (r • K)]
            simp [hvol_rK]
          rw [lintegral_congr_ae ((ae_restrict_mem (hM_comp.vadd x).measurableSet).mono
            fun y hy ↦ hin y hy), lintegral_const]
          rw [Measure.restrict_apply_univ, mul_comm]
        have hrhs : ∫⁻ z, ∫⁻ y, f (y, z) ∂μ₁ ∂μ₂ ≤
            (⨆ w : EuclideanSpace ℝ (Fin d), ν (w +ᵥ (r • K))) * volume B := by
          have hin_le : ∀ z, ∫⁻ y, f (y, z) ∂μ₁ ≤
              ⨆ w : EuclideanSpace ℝ (Fin d), ν (w +ᵥ (r • K)) := by
            intro z
            have hset_eq : (fun y ↦ f (y, z)) = (z +ᵥ (r • K)).indicator (fun _ ↦ 1) := by
              ext y
              by_cases hy : y - z ∈ r • K
              · have hy' : y ∈ z +ᵥ (r • K) := ⟨y - z, hy, by simp [vadd_eq_add]⟩
                dsimp only [f]
                rw [indicator_of_mem hy, indicator_of_mem hy']
              · have hy' : y ∉ z +ᵥ (r • K) := by
                  rintro ⟨w, hw, hwy⟩
                  apply hy
                  have : y - z = w := by simp [← hwy, vadd_eq_add]
                  rwa [this]
                dsimp only [f]
                rw [indicator_of_notMem hy, indicator_of_notMem hy']
            have hmeas_set : MeasurableSet (z +ᵥ (r • K)) := MeasurableSet.const_vadd hrK_meas z
            rw [hset_eq, lintegral_indicator hmeas_set, setLIntegral_one]
            calc
              μ₁ (z +ᵥ (r • K)) = ν ((z +ᵥ (r • K)) ∩ (x +ᵥ M)) :=
                Measure.restrict_apply hmeas_set
              _ ≤ ν (z +ᵥ (r • K)) := measure_mono inter_subset_left
              _ ≤ ⨆ w, ν (w +ᵥ (r • K)) := le_iSup (fun w ↦ ν (w +ᵥ (r • K))) z
          calc
            ∫⁻ z, ∫⁻ y, f (y, z) ∂μ₁ ∂μ₂ ≤
                ∫⁻ _, ⨆ w : EuclideanSpace ℝ (Fin d), ν (w +ᵥ (r • K)) ∂μ₂ :=
              lintegral_mono hin_le
            _ = (⨆ w : EuclideanSpace ℝ (Fin d), ν (w +ᵥ (r • K))) * volume B := by
              simp [μ₂, measure_vadd]
        have hmul_le : (c : ℝ≥0∞) * volume B ≤ ENNReal.ofReal (r ^ d) * ν (x +ᵥ M) := by
          have h1 : ((c : ℝ≥0∞) * volume B).toReal ≤ r ^ d * (n : ℝ) := by
            have := (div_lt_iff₀ (pow_pos hr_pos d)).mp hn
            linarith
          have hcB_ne : (c : ℝ≥0∞) * volume B ≠ ⊤ :=
            ENNReal.mul_ne_top ENNReal.coe_ne_top hB_lt_top.ne
          calc
            (c : ℝ≥0∞) * volume B = ENNReal.ofReal ((c : ℝ≥0∞) * volume B).toReal :=
              (ENNReal.ofReal_toReal hcB_ne).symm
            _ ≤ ENNReal.ofReal (r ^ d * (n : ℝ)) := ENNReal.ofReal_le_ofReal h1
            _ = ENNReal.ofReal (r ^ d) * (n : ℝ≥0∞) := by
              rw [ENNReal.ofReal_mul (pow_nonneg hr_pos.le d), ENNReal.ofReal_natCast]
            _ ≤ ENNReal.ofReal (r ^ d) * ν (x +ᵥ M) := mul_le_mul_of_nonneg_left hx.le zero_le
        have hle_mul : (c : ℝ≥0∞) * volume B ≤
            (⨆ w : EuclideanSpace ℝ (Fin d), ν (w +ᵥ (r • K))) * volume B :=
          hmul_le.trans (hlhs ▸ hswap ▸ hrhs)
        have hc_div : (c : ℝ≥0∞) ≤
            ((⨆ w : EuclideanSpace ℝ (Fin d), ν (w +ᵥ (r • K))) * volume B) / volume B :=
          (ENNReal.le_div_iff_mul_le (Or.inl hB_pos.ne') (Or.inl hB_lt_top.ne)).mpr hle_mul
        rwa [ENNReal.mul_div_cancel_right hB_pos.ne' hB_lt_top.ne] at hc_div
      refine ⟨r, hr_ge, ?_⟩
      rw [hsup_top, ENNReal.top_div_of_ne_top (hvol_rK ▸ ENNReal.ofReal_ne_top)]
    rw [hauud_top, hkahane_top]

/-- **Equivalence on $\mathbb{R}^d$ for bounded open base sets** (`Theorem 3`, `th:Requivalence`):
for any bounded open subset $K \subseteq \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) with
$|K| = |\overline{K}| = 1$ and any Borel measure $\nu$,
$\overline{D}(\nu) = \overline{D}_K(\nu)$. -/
theorem auud_eq_kahaneUpperDensity_of_isOpen {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_bdd : Bornology.IsBounded K) (hK_open : IsOpen K)
    (hK_vol : volume K = 1) (hKc_vol : volume (closure K) = 1)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    auud volume ν = kahaneUpperDensity K ν := by
  by_cases hν : IsUniformlyLocallyBounded ν
  · exact auud_eq_kahaneUpperDensity_of_isUniformlyLocallyBounded hK_bdd hK_open.measurableSet
      hK_vol hKc_vol hν
  · have hauud_top : auud volume ν = ⊤ :=
      auud_eq_top_of_not_isUniformlyLocallyBounded ν hν
    have hK_ne : K.Nonempty := by
      by_contra hK_empty
      rw [not_nonempty_iff_eq_empty] at hK_empty
      simp [hK_empty] at hK_vol
    obtain ⟨k₀, hk₀⟩ := hK_ne
    obtain ⟨ε₀, hε₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hK_open k₀ hk₀
    obtain ⟨M, R₀, _, hR₀_pos, hM_sub_ball, hM_unb⟩ :=
      exists_compact_closedBall_unbounded_vadd ν hν
    have hkahane_top : kahaneUpperDensity K ν = ⊤ := by
      rw [kahaneUpperDensity_def]
      refine top_unique (le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun R ↦ ?_)
        (hu_le := ⟨(⊤ : ℝ≥0∞), Filter.Eventually.of_forall fun _ ↦ le_top⟩))
      let r : ℝ := max R ((R₀ + 1) / ε₀)
      have hr_ge : R ≤ r := le_max_left R _
      have hr_pos : 0 < r :=
        lt_of_lt_of_le (div_pos (by linarith) hε₀_pos) (le_max_right R _)
      have hM_cov : ∀ x : EuclideanSpace ℝ (Fin d), x +ᵥ M ⊆ (x - r • k₀) +ᵥ (r • K) := by
        intro x y hy
        rcases hy with ⟨m, hm, hmy⟩
        subst hmy
        have hm_norm : ‖m‖ ≤ R₀ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hM_sub_ball hm
        have hmem_ball : k₀ + r⁻¹ • m ∈ Metric.ball k₀ ε₀ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hr_pos)]
          have hr_bound : (R₀ + 1) / ε₀ ≤ r := le_max_right R _
          have : R₀ + 1 ≤ r * ε₀ := (div_le_iff₀ hε₀_pos).mp hr_bound
          rw [inv_mul_lt_iff₀ hr_pos]
          linarith
        refine ⟨r • (k₀ + r⁻¹ • m), ⟨k₀ + r⁻¹ • m, hball_sub hmem_ball, rfl⟩, ?_⟩
        rw [smul_add, smul_inv_smul₀ hr_pos.ne']
        simp only [vadd_eq_add]
        abel_nf
      have hsup_top : (⨆ y : EuclideanSpace ℝ (Fin d), ν (y +ᵥ (r • K))) = ⊤ := by
        refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
        obtain ⟨x, hx⟩ := hM_unb (⌈(c : ℝ)⌉₊)
        have hc_le : (c : ℝ≥0∞) ≤ (⌈(c : ℝ)⌉₊ : ℝ≥0) := by
          exact_mod_cast Nat.le_ceil (c : ℝ)
        calc
          (c : ℝ≥0∞) ≤ (⌈(c : ℝ)⌉₊ : ℝ≥0) := hc_le
          _ ≤ ν (x +ᵥ M) := hx.le
          _ ≤ ν ((x - r • k₀) +ᵥ (r • K)) := measure_mono (hM_cov x)
          _ ≤ ⨆ y : EuclideanSpace ℝ (Fin d), ν (y +ᵥ (r • K)) :=
            le_iSup (fun y : EuclideanSpace ℝ (Fin d) ↦ ν (y +ᵥ (r • K))) (x - r • k₀)
      have hvol_lt_top : volume (r • K) ≠ ⊤ := by
        rw [volume_smul_euclidean hr_pos.le K, hK_vol, mul_one]
        exact ENNReal.ofReal_ne_top
      refine ⟨r, hr_ge, ?_⟩
      rw [hsup_top, ENNReal.top_div_of_ne_top hvol_lt_top]
    rw [hauud_top, hkahane_top]

/-- Volume of the unit half-open cube `[0, 1)^d` in `EuclideanSpace ℝ (Fin d)` equals `1`. -/
private lemma volume_unitHalfOpenCube_eq_one (d : ℕ) :
    volume {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ∈ Ico (0 : ℝ) 1} = 1 := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : e ⁻¹' (univ.pi (fun _ : Fin d ↦ Ico (0 : ℝ) 1)) =
      {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ∈ Ico (0 : ℝ) 1} := by
    ext y
    simp [e]
  rw [← hpre,
    hmp.measure_preimage (MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ico)).nullMeasurableSet,
    volume_pi_pi (fun _ : Fin d ↦ Ico (0 : ℝ) 1)]
  simp [Real.volume_Ico]

/-- **Equivalence on $\mathbb{Z}^d$** (`Theorem 3`, `th:Requivalence`, discrete lattice case): for
any bounded open subset $K \subseteq \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) with
$|K| = |\overline{K}| = 1$ and any measure $\nu$ on `Fin d → ℤ`, the generalized upper density
$\overline{D}(\nu)$ with respect to counting Haar measure coincides with the classical Kahane upper
density $\overline{D}_K(\nu)$ on $\mathbb{Z}^d$. -/
theorem auud_count_eq_kahaneUpperDensityInt_of_isOpen {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_bdd : Bornology.IsBounded K) (hK_open : IsOpen K)
    (hK_vol : volume K = 1) (hKc_vol : volume (closure K) = 1) (ν : Measure (Fin d → ℤ)) :
    auud Measure.count ν = kahaneUpperDensityInt K ν := by
  have hK_ne : K.Nonempty := by
    by_contra hK_empty
    rw [not_nonempty_iff_eq_empty] at hK_empty
    simp [hK_empty] at hK_vol
  let Q₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, y i ∈ Ico (0 : ℝ) 1}
  have hQ₀_meas : MeasurableSet Q₀ := by
    have heq : Q₀ = ⋂ i : Fin d, {y : EuclideanSpace ℝ (Fin d) | y i ∈ Ico (0 : ℝ) 1} := by
      ext y; simp [Q₀]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable
  have hQ₀_vol : volume Q₀ = 1 := volume_unitHalfOpenCube_eq_one d
  let ρ_box : ℝ := Real.sqrt d + 1
  have hρ_box_pos : 0 < ρ_box := by positivity
  have hQ₀_norm : ∀ u ∈ Q₀, ‖u‖ ≤ ρ_box := by
    intro u hu
    rw [EuclideanSpace.norm_eq]
    have hsum_le : ∑ i : Fin d, ‖u i‖ ^ 2 ≤ (d : ℝ) := by
      calc
        ∑ i : Fin d, ‖u i‖ ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h0 : 0 ≤ u i := (hu i).1
          have h1 : u i ≤ 1 := (hu i).2.le
          rw [Real.norm_of_nonneg h0]
          nlinarith
        _ = (d : ℝ) := by simp
    have hsqrt : Real.sqrt (∑ i : Fin d, ‖u i‖ ^ 2) ≤ Real.sqrt d := Real.sqrt_le_sqrt hsum_le
    linarith
  have hbox_disj : Pairwise (fun z₁ z₂ : Fin d → ℤ ↦
      Disjoint (intLatticeEmb d z₁ +ᵥ Q₀) (intLatticeEmb d z₂ +ᵥ Q₀)) := by
    intro z₁ z₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
    apply hne
    funext i
    have hi : (intLatticeEmb d z₂ +ᵥ u₂) i = (intLatticeEmb d z₁ +ᵥ u₁) i :=
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) heq
    simp only [vadd_eq_add, PiLp.add_apply, intLatticeEmb_apply] at hi
    have h0₁ : 0 ≤ u₁ i := (hu₁ i).1
    have h1₁ : u₁ i < 1 := (hu₁ i).2
    have h0₂ : 0 ≤ u₂ i := (hu₂ i).1
    have h1₂ : u₂ i < 1 := (hu₂ i).2
    have hlt₁ : (z₁ i : ℝ) < (z₂ i : ℝ) + 1 := by linarith
    have hlt₂ : (z₂ i : ℝ) < (z₁ i : ℝ) + 1 := by linarith
    have hz₁ : z₁ i ≤ z₂ i := Int.lt_add_one_iff.mp (by exact_mod_cast hlt₁)
    have hz₂ : z₂ i ≤ z₁ i := Int.lt_add_one_iff.mp (by exact_mod_cast hlt₂)
    omega
  have hcount_le_cth : ∀ (r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d))), 0 < r →
      Bornology.IsBounded S → (intLatticeEmb d ⁻¹' (r • S)).Finite →
      ((intLatticeEmb d ⁻¹' (r • S)).ncard : ℝ) ≤
        r ^ d * (volume (Metric.cthickening (ρ_box / r) S)).toReal := by
    intro r S hr hS hfin
    let F : Finset (Fin d → ℤ) := hfin.toFinset
    have hF_card : F.card = (intLatticeEmb d ⁻¹' (r • S)).ncard :=
      (ncard_eq_toFinset_card _ hfin).symm
    have hunion_sub : (⋃ z ∈ F, intLatticeEmb d z +ᵥ Q₀) ⊆
        r • Metric.cthickening (ρ_box / r) S := by
      rintro y hy
      rcases mem_iUnion₂.mp hy with ⟨z, hz, u, hu, rfl⟩
      have hzS : intLatticeEmb d z ∈ r • S := hfin.mem_toFinset.mp hz
      rcases hzS with ⟨s, hs, hzs⟩
      refine ⟨r⁻¹ • (intLatticeEmb d z + u), ?_, smul_inv_smul₀ hr.ne' _⟩
      refine Metric.mem_cthickening_of_dist_le _ s (ρ_box / r) S hs ?_
      have hdiff : r⁻¹ • (intLatticeEmb d z + u) - s = r⁻¹ • u := by
        rw [← hzs, smul_add, inv_smul_smul₀ hr.ne']
        abel
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      calc
        r⁻¹ * ‖u‖ ≤ r⁻¹ * ρ_box := mul_le_mul_of_nonneg_left (hQ₀_norm u hu) (inv_pos.mpr hr).le
        _ = ρ_box / r := by ring
    have hvol_le : (F.card : ℝ≥0∞) ≤
        ENNReal.ofReal (r ^ d) * volume (Metric.cthickening (ρ_box / r) S) := by
      calc
        (F.card : ℝ≥0∞) = ∑ _z ∈ F, volume Q₀ := by simp [hQ₀_vol]
        _ = ∑ z ∈ F, volume (intLatticeEmb d z +ᵥ Q₀) := by simp [measure_vadd]
        _ = volume (⋃ z ∈ F, intLatticeEmb d z +ᵥ Q₀) :=
          (measure_biUnion_finset (fun z₁ _ z₂ _ hne ↦ hbox_disj hne)
            (fun z _ ↦ hQ₀_meas.const_vadd _)).symm
        _ ≤ volume (r • Metric.cthickening (ρ_box / r) S) := measure_mono hunion_sub
        _ = ENNReal.ofReal (r ^ d) * volume (Metric.cthickening (ρ_box / r) S) :=
          volume_smul_euclidean hr.le _
    have hcth_ne_top : volume (Metric.cthickening (ρ_box / r) S) ≠ ⊤ :=
      ((measure_mono subset_closure).trans_lt
        (isCompact_closure_of_bdd hS.cthickening).measure_lt_top).ne
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcth_ne_top) hvol_le
    rw [ENNReal.toReal_natCast, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le d), hF_card] at hreal
    exact hreal
  have hinner_vol_tendsto : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦
        volume {y ∈ K | Metric.closedBall y (δ / ((n : ℝ) + 1)) ⊆ K}) atTop (𝓝 (volume K)) := by
    intro δ hδ
    let E : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun n ↦ {y ∈ K | Metric.closedBall y (δ / ((n : ℝ) + 1)) ⊆ K}
    have hmono : Monotone E := by
      intro m n hmn y hy
      refine ⟨hy.1, Subset.trans ?_ hy.2⟩
      refine Metric.closedBall_subset_closedBall ?_
      exact div_le_div_of_nonneg_left hδ.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hunion : (⋃ n : ℕ, E n) = K := by
      ext y
      simp only [mem_iUnion, E, mem_ofPred_eq]
      refine ⟨fun ⟨_, hyK, _⟩ ↦ hyK, fun hyK ↦ ?_⟩
      obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hK_open y hyK
      obtain ⟨n, hn⟩ := exists_nat_gt (δ / ε)
      refine ⟨n, hyK, Subset.trans ?_ hball⟩
      refine Metric.closedBall_subset_ball ?_
      rw [div_lt_iff₀ (by positivity)]
      have h1 : δ < (n : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hn
      nlinarith
    have htend' := tendsto_measure_iUnion_atTop (μ := volume) hmono
    rw [hunion] at htend'
    exact htend'
  have hfin_preimage : ∀ (r : ℝ) (S : Set (EuclideanSpace ℝ (Fin d))),
      Bornology.IsBounded S → (intLatticeEmb d ⁻¹' (r • S)).Finite := by
    intro r S hS
    obtain ⟨R₀, hR₀⟩ := hS.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let R : ℝ := |r| * max R₀ 0
    let B : ℤ := ⌈R⌉ + 1
    have hsub : intLatticeEmb d ⁻¹' (r • S) ⊆
        {z : Fin d → ℤ | ∀ i : Fin d, z i ∈ Set.Icc (-B) B} := by
      intro z hz i
      rcases hz with ⟨s, hs, hzs⟩
      have hs_norm : ‖s‖ ≤ max R₀ 0 := by
        have h1 : dist s 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hs)
        rw [dist_zero_right] at h1
        exact h1.trans (le_max_left R₀ 0)
      have hz_norm : ‖intLatticeEmb d z‖ ≤ R := by
        rw [← hzs, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hs_norm (abs_nonneg r)
      have hi_abs : |(z i : ℝ)| ≤ R := by
        have := PiLp.norm_apply_le (intLatticeEmb d z) i
        simpa [intLatticeEmb_apply, Real.norm_eq_abs] using this.trans hz_norm
      have hi_le : z i ≤ B := by
        have h1 : z i ≤ ⌈R⌉ := Int.le_ceil_iff.mpr (by
          have h2 : (z i : ℝ) ≤ (⌈R⌉ : ℝ) := (le_abs_self _).trans (hi_abs.trans (Int.le_ceil _))
          have h3 : (⌈R⌉ : ℝ) < R + 1 := Int.ceil_lt_add_one R
          linarith)
        omega
      have hneg_le : -B ≤ z i := by
        have h1 : -(z i) ≤ ⌈R⌉ := Int.le_ceil_iff.mpr (by
          have h2 : (-(z i) : ℝ) ≤ (⌈R⌉ : ℝ) :=
            (neg_le_abs _).trans (hi_abs.trans (Int.le_ceil _))
          have h3 : (⌈R⌉ : ℝ) < R + 1 := Int.ceil_lt_add_one R
          rw [Int.cast_neg]
          linarith)
        omega
      exact ⟨hneg_le, hi_le⟩
    exact (Set.Finite.pi' fun _ ↦ Set.finite_Icc (-B) B).subset hsub
  have hcount_ge_inner : ∀ r : ℝ, 0 < r →
      volume {y ∈ K | Metric.closedBall y (ρ_box / r) ⊆ K} ≤
        ENNReal.ofReal (r⁻¹ ^ d) * Measure.count (intLatticeEmb d ⁻¹' (r • K)) := by
    intro r hr
    let K_in : Set (EuclideanSpace ℝ (Fin d)) :=
      {y ∈ K | Metric.closedBall y (ρ_box / r) ⊆ K}
    have hK_in_sub : r • K_in ⊆
        ⋃ z ∈ (intLatticeEmb d ⁻¹' (r • K)), intLatticeEmb d z +ᵥ Q₀ := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := hw
      let z : Fin d → ℤ := fun i ↦ ⌊(r • y) i⌋
      have hfloor : r • y ∈ intLatticeEmb d z +ᵥ Q₀ := by
        refine ⟨WithLp.toLp 2 (fun i ↦ (r • y) i - (z i : ℝ)), ?_, ?_⟩
        · intro i
          simp only [mem_Ico, z]
          exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
        · ext i
          simp [intLatticeEmb_apply, vadd_eq_add]
      have hz_mem : z ∈ intLatticeEmb d ⁻¹' (r • K) := by
        have hdist : dist (r⁻¹ • intLatticeEmb d z) y ≤ ρ_box / r := by
          rcases hfloor with ⟨u, hu, hzu⟩
          have hdiff : r⁻¹ • intLatticeEmb d z - y = -(r⁻¹ • u) := by
            have h1 : intLatticeEmb d z = r • y - u := eq_sub_of_add_eq hzu
            rw [h1, smul_sub, inv_smul_smul₀ hr.ne']
            abel
          rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hr)]
          calc
            r⁻¹ * ‖u‖ ≤ r⁻¹ * ρ_box := mul_le_mul_of_nonneg_left (hQ₀_norm u hu) (inv_pos.mpr hr).le
            _ = ρ_box / r := by ring
        have hmem_K : r⁻¹ • intLatticeEmb d z ∈ K := hy.2 hdist
        refine ⟨r⁻¹ • intLatticeEmb d z, hmem_K, smul_inv_smul₀ hr.ne' _⟩
      exact mem_iUnion₂.mpr ⟨z, hz_mem, hfloor⟩
    have hW_fin : (intLatticeEmb d ⁻¹' (r • K)).Finite := hfin_preimage r K hK_bdd
    have hvol_rKin : volume (r • K_in) ≤ Measure.count (intLatticeEmb d ⁻¹' (r • K)) := by
      have hunion_eq : (⋃ z ∈ (intLatticeEmb d ⁻¹' (r • K)), intLatticeEmb d z +ᵥ Q₀) =
          ⋃ z ∈ hW_fin.toFinset, intLatticeEmb d z +ᵥ Q₀ := by
        ext y
        simp [hW_fin.mem_toFinset]
      calc
        volume (r • K_in) ≤
            volume (⋃ z ∈ (intLatticeEmb d ⁻¹' (r • K)), intLatticeEmb d z +ᵥ Q₀) :=
          measure_mono hK_in_sub
        _ = volume (⋃ z ∈ hW_fin.toFinset, intLatticeEmb d z +ᵥ Q₀) := by rw [hunion_eq]
        _ ≤ ∑ z ∈ hW_fin.toFinset, volume (intLatticeEmb d z +ᵥ Q₀) :=
          measure_biUnion_finset_le _ _
        _ = (hW_fin.toFinset.card : ℝ≥0∞) := by simp [measure_vadd, hQ₀_vol]
        _ = Measure.count (intLatticeEmb d ⁻¹' (r • K)) :=
          (Measure.count_apply_finite _ hW_fin).symm
    have hscale : volume K_in = ENNReal.ofReal (r⁻¹ ^ d) * volume (r • K_in) := by
      have heq : K_in = r⁻¹ • (r • K_in) := (inv_smul_smul₀ hr.ne' K_in).symm
      conv_lhs => rw [heq]
      exact volume_smul_euclidean (inv_pos.mpr hr).le _
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hvol_rKin zero_le
  have hcth_trans : ∀ (δ₁ δ₂ : ℝ) (S : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ δ₁ → 0 ≤ δ₂ →
      Metric.cthickening δ₁ (Metric.cthickening δ₂ S) ⊆ Metric.cthickening (δ₁ + δ₂) S := by
    intro δ₁ δ₂ S hδ₁ hδ₂ y hy
    rw [Metric.mem_cthickening_iff] at hy ⊢
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt1 : Metric.infEDist y (Metric.cthickening δ₂ S) <
        ENNReal.ofReal δ₁ + (ε : ℝ≥0∞) / 2 :=
      hy.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top
        (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') (by norm_num)).ne')
    obtain ⟨z, hz_cth, hyz⟩ := Metric.infEDist_lt_iff.mp hlt1
    rw [Metric.mem_cthickening_iff] at hz_cth
    have hlt2 : Metric.infEDist z S < ENNReal.ofReal δ₂ + (ε : ℝ≥0∞) / 2 :=
      hz_cth.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top
        (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') (by norm_num)).ne')
    obtain ⟨s, hs, hzs⟩ := Metric.infEDist_lt_iff.mp hlt2
    calc
      Metric.infEDist y S ≤ edist y s := Metric.infEDist_le_edist_of_mem hs
      _ ≤ edist y z + edist z s := edist_triangle y z s
      _ ≤ (ENNReal.ofReal δ₁ + (ε : ℝ≥0∞) / 2) + (ENNReal.ofReal δ₂ + (ε : ℝ≥0∞) / 2) :=
        add_le_add hyz.le hzs.le
      _ = ENNReal.ofReal (δ₁ + δ₂) + ε := by
        rw [ENNReal.ofReal_add hδ₁ hδ₂]
        calc
          (ENNReal.ofReal δ₁ + (ε : ℝ≥0∞) / 2) + (ENNReal.ofReal δ₂ + (ε : ℝ≥0∞) / 2)
            = (ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂) + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by
              ac_rfl
          _ = ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂ + ε := by rw [ENNReal.add_halves]
  obtain ⟨k₀, hk₀⟩ := hK_ne
  obtain ⟨ε₀, hε₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hK_open k₀ hk₀
  have hW_ne_large : ∀ {r : ℝ}, (ρ_box + 1) / ε₀ ≤ r →
      (intLatticeEmb d ⁻¹' (r • K)).Nonempty := by
    intro r hr_bound
    have hr_pos : 0 < r := lt_of_lt_of_le (div_pos (by linarith) hε₀_pos) hr_bound
    let z : Fin d → ℤ := fun i ↦ ⌊(r • k₀) i⌋
    refine ⟨z, r⁻¹ • intLatticeEmb d z, ?_, smul_inv_smul₀ hr_pos.ne' _⟩
    refine hball_sub ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hvec : ‖intLatticeEmb d z - r • k₀‖ ≤ ρ_box := by
      rw [EuclideanSpace.norm_eq]
      have hsum_le : ∑ i : Fin d, ‖(intLatticeEmb d z - r • k₀) i‖ ^ 2 ≤ (d : ℝ) := by
        calc
          ∑ i : Fin d, ‖(intLatticeEmb d z - r • k₀) i‖ ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simp only [PiLp.sub_apply, intLatticeEmb_apply, z, Real.norm_eq_abs]
            have hfl : (⌊(r • k₀) i⌋ : ℝ) ≤ (r • k₀) i := Int.floor_le _
            have hlt : (r • k₀) i < (⌊(r • k₀) i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
            have habs : |(⌊(r • k₀) i⌋ : ℝ) - (r • k₀) i| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith
            nlinarith [abs_nonneg ((⌊(r • k₀) i⌋ : ℝ) - (r • k₀) i)]
          _ = (d : ℝ) := by simp
      have hsqrt : Real.sqrt (∑ i : Fin d, ‖(intLatticeEmb d z - r • k₀) i‖ ^ 2) ≤ Real.sqrt d :=
        Real.sqrt_le_sqrt hsum_le
      linarith
    have hrew : r⁻¹ • intLatticeEmb d z - k₀ = r⁻¹ • (intLatticeEmb d z - r • k₀) := by
      rw [smul_sub, inv_smul_smul₀ hr_pos.ne']
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    have : ρ_box + 1 ≤ r * ε₀ := (div_le_iff₀ hε₀_pos).mp hr_bound
    rw [inv_mul_lt_iff₀ hr_pos]
    linarith
  apply le_antisymm
  · by_cases hν : IsUniformlyLocallyBounded ν
    · rw [kahaneUpperDensityInt_def]
      refine le_of_forall_lt fun γ hγ ↦ ?_
      obtain ⟨γ', hγ_lt_γ', hγ'_lt⟩ := exists_between hγ
      refine hγ_lt_γ'.trans_le (le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun R ↦ ?_)
        (hu_le := ⟨(⊤ : ℝ≥0∞), Filter.Eventually.of_forall fun _ ↦ le_top⟩))
      let r : ℝ := max R (max 1 ((ρ_box + 1) / ε₀))
      have hr_ge : R ≤ r := le_max_left R _
      have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_left 1 _).trans (le_max_right R _))
      let W : Set (Fin d → ℤ) := intLatticeEmb d ⁻¹' (r • K)
      have hW_fin : W.Finite := hfin_preimage r K hK_bdd
      have hW_ne : W.Nonempty := hW_ne_large ((le_max_right 1 _).trans (le_max_right R _))
      have : IsFiniteMeasureOnCompacts (Measure.count : Measure (Fin d → ℤ)) :=
        ⟨fun C hC ↦ by
          rw [Measure.count_apply_finite C hC.finite_of_discrete]
          exact ENNReal.natCast_lt_top _⟩
      have : (Measure.count : Measure (Fin d → ℤ)).IsAddHaarMeasure := ⟨⟩
      obtain ⟨x, hx⟩ :=
        exists_vadd_measure_ge_of_lt_auud hν hW_fin.measurableSet hW_fin.isCompact.closure hγ'_lt
      have hcountW_pos : 0 < Measure.count W := by
        rw [Measure.count_apply_finite W hW_fin]
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr (hW_fin.toFinset_nonempty.mpr hW_ne))
      have hcountW_ne_top : Measure.count W ≠ ⊤ := by
        rw [Measure.count_apply_finite W hW_fin]
        exact ENNReal.natCast_ne_top _
      refine ⟨r, hr_ge, ?_⟩
      rw [ENNReal.le_div_iff_mul_le (Or.inl hcountW_pos.ne') (Or.inl hcountW_ne_top)]
      exact hx.trans (le_iSup (fun y : Fin d → ℤ ↦ ν (y +ᵥ W)) x)
    · rw [isUniformlyLocallyBounded_iff] at hν
      push Not at hν
      obtain ⟨M, hM_comp, hM_unb⟩ := hν
      have hM_fin : M.Finite := hM_comp.finite_of_discrete
      have hM_emb_bdd : Bornology.IsBounded (intLatticeEmb d '' M) :=
        (hM_fin.image (intLatticeEmb d)).isBounded
      obtain ⟨R_M, hM_sub⟩ := hM_emb_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
      let R₀ : ℝ := max R_M 1
      have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le (le_max_right R_M 1)
      have hM_sub_ball :
          intLatticeEmb d '' M ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ :=
        hM_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R_M 1))
      have hkahane_top : kahaneUpperDensityInt K ν = ⊤ := by
        rw [kahaneUpperDensityInt_def]
        refine top_unique (le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun R ↦ ?_)
          (hu_le := ⟨(⊤ : ℝ≥0∞), Filter.Eventually.of_forall fun _ ↦ le_top⟩))
        let r : ℝ := max R (max 1 ((R₀ + ρ_box + 2) / ε₀))
        have hr_ge : R ≤ r := le_max_left R _
        have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_left 1 _).trans (le_max_right R _))
        let z₀ : Fin d → ℤ := fun i ↦ ⌊(r • k₀) i⌋
        let W : Set (Fin d → ℤ) := intLatticeEmb d ⁻¹' (r • K)
        have hW_fin : W.Finite := hfin_preimage r K hK_bdd
        have hM_cov : ∀ x : Fin d → ℤ, x +ᵥ M ⊆ (x - z₀) +ᵥ W := by
          intro x y hy
          rcases hy with ⟨m, hm, hmy⟩
          subst hmy
          have hm_norm : ‖intLatticeEmb d m‖ ≤ R₀ := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hM_sub_ball (mem_image_of_mem _ hm)
          have hvec : ‖intLatticeEmb d z₀ - r • k₀‖ ≤ ρ_box := by
            rw [EuclideanSpace.norm_eq]
            have hsum_le : ∑ i : Fin d, ‖(intLatticeEmb d z₀ - r • k₀) i‖ ^ 2 ≤ (d : ℝ) := by
              calc
                ∑ i : Fin d, ‖(intLatticeEmb d z₀ - r • k₀) i‖ ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  simp only [PiLp.sub_apply, intLatticeEmb_apply, z₀, Real.norm_eq_abs]
                  have hfl : (⌊(r • k₀) i⌋ : ℝ) ≤ (r • k₀) i := Int.floor_le _
                  have hlt : (r • k₀) i < (⌊(r • k₀) i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
                  have habs : |(⌊(r • k₀) i⌋ : ℝ) - (r • k₀) i| ≤ 1 := by
                    rw [abs_le]; constructor <;> linarith
                  nlinarith [abs_nonneg ((⌊(r • k₀) i⌋ : ℝ) - (r • k₀) i)]
                _ = (d : ℝ) := by simp
            have hsqrt : Real.sqrt (∑ i : Fin d, ‖(intLatticeEmb d z₀ - r • k₀) i‖ ^ 2) ≤
                Real.sqrt d := Real.sqrt_le_sqrt hsum_le
            linarith
          have hz_m_mem : z₀ + m ∈ W := by
            refine ⟨r⁻¹ • intLatticeEmb d (z₀ + m), hball_sub ?_, smul_inv_smul₀ hr_pos.ne' _⟩
            rw [Metric.mem_ball, dist_eq_norm]
            have hdiff : r⁻¹ • intLatticeEmb d (z₀ + m) - k₀ =
                r⁻¹ • ((intLatticeEmb d z₀ - r • k₀) + intLatticeEmb d m) := by
              ext i
              simp [intLatticeEmb_apply]
              field_simp [hr_pos.ne']
              ring
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
            have hnorm_sum : ‖(intLatticeEmb d z₀ - r • k₀) + intLatticeEmb d m‖ ≤ ρ_box + R₀ :=
              (norm_add_le _ _).trans (add_le_add hvec hm_norm)
            have hr_bound : (R₀ + ρ_box + 2) / ε₀ ≤ r :=
              (le_max_right 1 _).trans (le_max_right R _)
            have : R₀ + ρ_box + 2 ≤ r * ε₀ := (div_le_iff₀ hε₀_pos).mp hr_bound
            rw [inv_mul_lt_iff₀ hr_pos]
            nlinarith [inv_pos.mpr hr_pos]
          refine ⟨z₀ + m, hz_m_mem, ?_⟩
          simp only [vadd_eq_add]
          abel
        have hsup_top : (⨆ y : Fin d → ℤ, ν (y +ᵥ W)) = ⊤ := by
          refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
          obtain ⟨x, hx⟩ := hM_unb (⌈(c : ℝ)⌉₊)
          have hc_le : (c : ℝ≥0∞) ≤ (⌈(c : ℝ)⌉₊ : ℝ≥0) := by
            exact_mod_cast Nat.le_ceil (c : ℝ)
          calc
            (c : ℝ≥0∞) ≤ (⌈(c : ℝ)⌉₊ : ℝ≥0) := hc_le
            _ ≤ ν (x +ᵥ M) := hx.le
            _ ≤ ν ((x - z₀) +ᵥ W) := measure_mono (hM_cov x)
            _ ≤ ⨆ y : Fin d → ℤ, ν (y +ᵥ W) :=
              le_iSup (fun y : Fin d → ℤ ↦ ν (y +ᵥ W)) (x - z₀)
        have hcount_ne_top : Measure.count W ≠ ⊤ := by
          rw [Measure.count_apply_finite W hW_fin]
          exact ENNReal.natCast_ne_top _
        refine ⟨r, hr_ge, ?_⟩
        rw [hsup_top, ENNReal.top_div_of_ne_top hcount_ne_top]
      rw [hkahane_top]
      exact le_top
  · refine le_auud_of_forall_isCompact_nonempty fun C hC hCne ↦ ?_
    refine le_of_forall_lt fun τ hτ ↦ ?_
    obtain ⟨τ', hτ_lt_τ', hτ'_lt⟩ := exists_between hτ
    have hτ_ne_top : τ ≠ ⊤ := (hτ_lt_τ'.trans_le le_top).ne
    have hτ'_ne_top : τ' ≠ ⊤ := (hτ'_lt.trans_le le_top).ne
    have hτ_lt_real : τ.toReal < τ'.toReal :=
      (ENNReal.toReal_lt_toReal hτ_ne_top hτ'_ne_top).mpr hτ_lt_τ'
    have hC_fin : C.Finite := hC.finite_of_discrete
    obtain ⟨R_C, hC_sub⟩ := (hC_fin.image (intLatticeEmb d)).isBounded.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin d))
    let a : ℝ := max R_C 1
    have ha_pos : 0 < a := zero_lt_one.trans_le (le_max_right R_C 1)
    have hC_sub_ball : intLatticeEmb d '' C ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a :=
      hC_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R_C 1))
    let η : ℝ := if τ' = 0 then 1 else ((τ'.toReal - τ.toReal) / (2 * τ.toReal + 1))
    have hη_pos : 0 < η := by
      dsimp [η]
      split_ifs
      · exact zero_lt_one
      · exact div_pos (by linarith) (by linarith [ENNReal.toReal_nonneg (a := τ)])
    obtain ⟨δ, hδ_pos, hcth_vol⟩ := exists_cthickening_volume_le hK_bdd (η := η / 4) (by linarith)
    let η_in : ℝ := η / (4 * (1 + η))
    have hη_in_pos : 0 < η_in := by positivity
    have hη_in_lt_one : η_in < 1 := by
      dsimp [η_in]
      rw [div_lt_one (by positivity)]
      linarith
    have hlim_in := hinner_vol_tendsto ρ_box hρ_box_pos
    rw [hK_vol] at hlim_in
    have hnhds_in : Ioi (ENNReal.ofReal (1 - η_in)) ∈ 𝓝 (1 : ℝ≥0∞) :=
      Ioi_mem_nhds (by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith))
    obtain ⟨n₀, hn₀⟩ := (hlim_in.eventually hnhds_in).exists
    let R_min : ℝ := max 1 (max ((n₀ : ℝ) + 1) (max ((ρ_box + 1) / ε₀) ((ρ_box + a) / δ)))
    have hev_r : ∀ᶠ r : ℝ in atTop, R_min ≤ r := eventually_ge_atTop R_min
    have hfreq : ∃ᶠ r : ℝ in atTop,
        τ' < (⨆ x : Fin d → ℤ, ν (x +ᵥ (intLatticeEmb d ⁻¹' (r • K)))) /
          Measure.count (intLatticeEmb d ⁻¹' (r • K)) := by
      rw [kahaneUpperDensityInt_def] at hτ'_lt
      exact frequently_lt_of_lt_limsup (by isBoundedDefault) hτ'_lt
    obtain ⟨r, hsup_gt, hr_ge⟩ := (hfreq.and_eventually hev_r).exists
    have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_left 1 _).trans hr_ge)
    let W : Set (Fin d → ℤ) := intLatticeEmb d ⁻¹' (r • K)
    have hW_fin : W.Finite := hfin_preimage r K hK_bdd
    have hW_ne : W.Nonempty := hW_ne_large (by
      exact ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right 1 _).trans hr_ge))))
    have hcountW_pos : 0 < Measure.count W := by
      rw [Measure.count_apply_finite W hW_fin]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr (hW_fin.toFinset_nonempty.mpr hW_ne))
    have hcountW_ne_top : Measure.count W ≠ ⊤ := by
      rw [Measure.count_apply_finite W hW_fin]
      exact ENNReal.natCast_ne_top _
    obtain ⟨x, hx_gt⟩ := lt_iSup_iff.mp (by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hcountW_pos.ne') (Or.inl hcountW_ne_top)] at hsup_gt
      exact hsup_gt)
    let V : Set (Fin d → ℤ) := x +ᵥ W
    have hV_fin : V.Finite := hW_fin.vadd_set
    have hV_ne : V.Nonempty := hW_ne.vadd_set
    have hV_pre : IsPrecompactOpen V :=
      ⟨isOpen_discrete V, hV_ne, by rw [hV_fin.isClosed.closure_eq]; exact hV_fin.isCompact⟩
    have hCW_sub : C + W ⊆ intLatticeEmb d ⁻¹' (r • Metric.cthickening (a / r) K) := by
      rintro _ ⟨c, hc, w, hw, rfl⟩
      rcases hw with ⟨k, hk, hwk⟩
      have hc_norm : ‖intLatticeEmb d c‖ ≤ a := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hC_sub_ball (mem_image_of_mem _ hc)
      refine ⟨k + r⁻¹ • intLatticeEmb d c, ?_, ?_⟩
      · refine Metric.mem_cthickening_of_dist_le _ k (a / r) K hk ?_
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr_pos)]
        calc
          r⁻¹ * ‖intLatticeEmb d c‖ ≤ r⁻¹ * a :=
            mul_le_mul_of_nonneg_left hc_norm (inv_pos.mpr hr_pos).le
          _ = a / r := by ring
      · change r • (k + r⁻¹ • intLatticeEmb d c) = intLatticeEmb d (c + w)
        dsimp only at hwk
        rw [smul_add, smul_inv_smul₀ hr_pos.ne', hwk, map_add, add_comm]
    have hCW_fin : (C + W).Finite := hC_fin.add hW_fin
    have hcth_fin : (intLatticeEmb d ⁻¹' (r • Metric.cthickening (a / r) K)).Finite :=
      hfin_preimage r _ hK_bdd.cthickening
    have hCW_card_le : ((C + W).ncard : ℝ) ≤ r ^ d * (1 + η / 4) := by
      have hncard_mono : (C + W).ncard ≤
          (intLatticeEmb d ⁻¹' (r • Metric.cthickening (a / r) K)).ncard :=
        ncard_le_ncard hCW_sub hcth_fin
      have h1 :=
        (Nat.cast_le.mpr hncard_mono).trans (hcount_le_cth r _ hr_pos hK_bdd.cthickening hcth_fin)
      have hcth_sub : Metric.cthickening (ρ_box / r) (Metric.cthickening (a / r) K) ⊆
          Metric.cthickening δ K := by
        refine (hcth_trans (ρ_box / r) (a / r) K (div_nonneg hρ_box_pos.le hr_pos.le)
          (div_nonneg ha_pos.le hr_pos.le)).trans (Metric.cthickening_mono ?_ K)
        have hr_bound : (ρ_box + a) / δ ≤ r :=
          (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right 1 _).trans hr_ge))
        have hmul : ρ_box + a ≤ r * δ := (div_le_iff₀ hδ_pos).mp hr_bound
        rw [← add_div, div_le_iff₀ hr_pos]
        linarith
      have hrhs_lt_top : volume (closure K) + ENNReal.ofReal (η / 4) ≠ ⊤ :=
        (ENNReal.add_lt_top.mpr ⟨by simp [hKc_vol], ENNReal.ofReal_lt_top⟩).ne
      have hvol_real :
          (volume (Metric.cthickening (ρ_box / r) (Metric.cthickening (a / r) K))).toReal ≤
            1 + η / 4 := by
        have h1_vol : volume (Metric.cthickening (ρ_box / r) (Metric.cthickening (a / r) K)) ≤
            volume (Metric.cthickening δ K) := measure_mono (μ := volume) hcth_sub
        have hm := ENNReal.toReal_mono hrhs_lt_top (h1_vol.trans hcth_vol)
        rwa [hKc_vol, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith)] at hm
      exact h1.trans (mul_le_mul_of_nonneg_left hvol_real (pow_nonneg hr_pos.le d))
    have hW_card_ge : r ^ d * (1 - η_in) ≤ (W.ncard : ℝ) := by
      have hr_n0 : (n₀ : ℝ) + 1 ≤ r :=
        (le_max_left _ _).trans ((le_max_right 1 _).trans hr_ge)
      have hsub_in : {y ∈ K | Metric.closedBall y (ρ_box / ((n₀ : ℝ) + 1)) ⊆ K} ⊆
          {y ∈ K | Metric.closedBall y (ρ_box / r) ⊆ K} := by
        intro y hy
        refine ⟨hy.1, Subset.trans ?_ hy.2⟩
        exact Metric.closedBall_subset_closedBall
          (div_le_div_of_nonneg_left hρ_box_pos.le (by positivity) hr_n0)
      have hvol_ge := (hn₀.le.trans (measure_mono hsub_in)).trans (hcount_ge_inner r hr_pos)
      have hcount_eq : Measure.count W = (W.ncard : ℝ≥0∞) := by
        rw [Measure.count_apply_finite W hW_fin, ncard_eq_toFinset_card W hW_fin]
      rw [hcount_eq] at hvol_ge
      have hrhs_ne_top : ENNReal.ofReal (r⁻¹ ^ d) * (W.ncard : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
      have hreal := ENNReal.toReal_mono hrhs_ne_top hvol_ge
      rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (inv_pos.mpr hr_pos).le d),
        ENNReal.toReal_natCast, inv_pow] at hreal
      have hrpow_pos : 0 < r ^ d := pow_pos hr_pos d
      rw [inv_mul_eq_div, le_div_iff₀ hrpow_pos] at hreal
      linarith
    have hratio_le : ((C + W).ncard : ℝ) ≤ (1 + η) * (W.ncard : ℝ) := by
      have h3 : 1 + η / 4 ≤ (1 - η_in) * (1 + η) := by
        have : η_in * (1 + η) = η / 4 := by
          dsimp [η_in]
          field_simp
        linarith
      calc
        ((C + W).ncard : ℝ) ≤ r ^ d * (1 + η / 4) := hCW_card_le
        _ ≤ r ^ d * ((1 - η_in) * (1 + η)) :=
          mul_le_mul_of_nonneg_left h3 (pow_nonneg hr_pos.le d)
        _ = (r ^ d * (1 - η_in)) * (1 + η) := by ring
        _ ≤ (W.ncard : ℝ) * (1 + η) := mul_le_mul_of_nonneg_right hW_card_ge (by linarith)
        _ = (1 + η) * (W.ncard : ℝ) := mul_comm _ _
    have hCV_count_le :
        Measure.count (C + V) ≤ (1 + ENNReal.ofReal η) * Measure.count W := by
      have hshift : C + V = x +ᵥ (C + W) := by
        rw [add_comm C V, vadd_add_assoc, add_comm W C]
      have hcount_CV : Measure.count (C + V) = ((C + W).ncard : ℝ≥0∞) := by
        rw [hshift, measure_vadd, Measure.count_apply_finite _ hCW_fin,
          ncard_eq_toFinset_card _ hCW_fin]
      have hcount_W : Measure.count W = (W.ncard : ℝ≥0∞) := by
        rw [Measure.count_apply_finite W hW_fin, ncard_eq_toFinset_card W hW_fin]
      rw [hcount_CV, hcount_W]
      have h1 : (1 + ENNReal.ofReal η) * (W.ncard : ℝ≥0∞) =
          ENNReal.ofReal ((1 + η) * (W.ncard : ℝ)) := by
        rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add zero_le_one hη_pos.le,
          ENNReal.ofReal_one, ENNReal.ofReal_natCast]
      rw [h1, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hratio_le
    have hprod_gt : τ * Measure.count (C + V) < ν V := by
      have h1 : τ * (1 + ENNReal.ofReal η) ≤ τ' := by
        rw [← ENNReal.toReal_le_toReal
          (ENNReal.mul_ne_top hτ_ne_top
            (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩))
          hτ'_ne_top]
        rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_one, ENNReal.toReal_ofReal hη_pos.le]
        dsimp [η]
        split_ifs with hτ'0
        · exfalso
          rw [hτ'0] at hτ_lt_τ'
          exact not_lt_zero hτ_lt_τ'
        · have hnonneg : 0 ≤ τ.toReal := ENNReal.toReal_nonneg
          have hpos_den : 0 < 2 * τ.toReal + 1 := by linarith
          have hle_half : τ.toReal * ((τ'.toReal - τ.toReal) / (2 * τ.toReal + 1)) ≤
              (τ'.toReal - τ.toReal) / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ hpos_den zero_lt_two]
            nlinarith
          linarith
      calc
        τ * Measure.count (C + V) ≤ τ * ((1 + ENNReal.ofReal η) * Measure.count W) :=
          mul_le_mul_of_nonneg_left hCV_count_le zero_le
        _ = (τ * (1 + ENNReal.ofReal η)) * Measure.count W := by ring
        _ ≤ τ' * Measure.count W := mul_le_mul_of_nonneg_right h1 zero_le
        _ < ν (x +ᵥ W) := hx_gt
        _ = ν V := rfl
    have hquot : τ < ν V / Measure.count (C + V) := by
      have hCV_ne_zero : Measure.count (C + V) ≠ 0 := by
        have hCV_ne : (C + V).Nonempty := hCne.add hV_ne
        rw [Measure.count_apply_finite _ (hC_fin.add hV_fin)]
        exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
          ((hC_fin.add hV_fin).toFinset_nonempty.mpr hCV_ne)).ne'
      have hCV_ne_top : Measure.count (C + V) ≠ ⊤ := by
        rw [Measure.count_apply_finite _ (hC_fin.add hV_fin)]
        exact ENNReal.natCast_ne_top _
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hCV_ne_zero) (Or.inl hCV_ne_top)]
      exact hprod_gt
    exact hquot.trans_le
      (le_iSup_of_le V
        (le_iSup (fun _ : IsPrecompactOpen V ↦ ν V / Measure.count (C + V)) hV_pre))

end EuclideanAndLatticeEquivalence

end Papers.arxiv_2309_06088
