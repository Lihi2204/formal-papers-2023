module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Kline, Antti V. Vähäkangas,
   "Characterization of the upper Assouad codimension", arXiv:2311.12748v1,
   https://arxiv.org/abs/2311.12748v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12748.SelfAikawaForward
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.CoifmanFefferman
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.SelfImprovement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.CalderonZygmund.KrylovSafonov

/-!
# Self-Aikawa Characterization on Euclidean Space: Converse Implication

Formalization of the converse implication (B) $\implies$ (A) of Theorem 2.4
(`\label{t.self_aikawa}`) of *Characterization of the upper Assouad codimension* on $\mathbb{R}^n$:
if $E \subset \mathbb{R}^n$ is nonempty and uniformly porous (`Metric.IsUniformlyPorous`),
$\mathrm{dist}(\cdot, E)^{-\alpha}$ is locally integrable, and $E$ satisfies
`SelfAikawaConditionB n E α` for $0 \le \alpha < n$, then $\mathrm{dist}(\cdot, E)^{-\alpha} \in
A_\infty$ (proved via a Calderón–Zygmund dyadic cube good-$\lambda$ iteration) and hence $E$
satisfies the lower Aikawa condition with exponent $\alpha$.
Also provides a joint non-vacuity check on $(\mathbb{R}^1, \mathrm{volume}, \{0\})$ with
$\alpha = 1/2$.

## Main declarations

- `Papers.arxiv_2311_12748.self_aikawa_converse`: Converse implication (B) $\implies$ (A) of
  Theorem 2.4 (`\label{t.self_aikawa}`) for uniformly porous sets $E \subset \mathbb{R}^n$ with
  $\mathrm{dist}(\cdot, E)^{-\alpha} \in L^1_{\mathrm{loc}}(\mathbb{R}^n)$.
- `Papers.arxiv_2311_12748.self_aikawa_singleton_euc1`: Joint non-vacuity check verifying all
  hypotheses and both directions of Theorem 2.4 on $(\mathbb{R}^1, \mathrm{volume}, \{0\})$ with
  exponent $\alpha = 1/2$.

## Source correspondence

- Theorem 2.4 (`\label{t.self_aikawa}`, converse implication `(B) → (A)`):
  `self_aikawa_converse`.
-/

public section

namespace Papers.arxiv_2311_12748

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma measure_sdiff_le_of_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B : Set X} (hA : MeasurableSet A) (hAB : A ⊆ B) (hB : μ B ≠ ⊤)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (hAq : ENNReal.ofReal q * μ B ≤ μ A) :
    μ (B \ A) ≤ ENNReal.ofReal p * μ B := by
  have hsum : μ (B \ A) + μ A = μ B := by
    have h := measure_inter_add_sdiff (μ := μ) B hA; rwa [inter_eq_right.mpr hAB, add_comm] at h
  have hsplit : ENNReal.ofReal p * μ B + ENNReal.ofReal q * μ B = μ B := by
    rw [← add_mul, ← ENNReal.ofReal_add hp hq, hpq, ENNReal.ofReal_one, one_mul]
  by_contra hlt; push Not at hlt
  exact lt_irrefl (μ B) (hsplit ▸ (ENNReal.add_lt_add_of_lt_of_le
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB) hlt hAq).trans_eq (hsum.trans hsplit.symm))

private lemma ofReal_neg_rpow_le_aikawaWeight {n : ℕ} {E : Set (Euc n)} {a α : ℝ} {y : Euc n}
    (ha : 0 < a) (hya : infDist y E ≤ a) (hα : 0 ≤ α) :
    ENNReal.ofReal (a ^ (-α)) ≤ aikawaWeight E α y := by
  rw [aikawaWeight_apply, Real.rpow_neg ha.le,
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ha α),
    ← ENNReal.ofReal_rpow_of_pos ha, ← ENNReal.inv_rpow]
  exact ENNReal.rpow_le_rpow
    (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hya)) hα

private lemma measure_closure_eq_zero_of_isUniformlyPorous {n : ℕ} {E : Set (Euc n)}
    (hpor : Metric.IsUniformlyPorous E) : volume (closure E) = 0 := by
  obtain ⟨c_p, hc_p, hpor_ball⟩ := (isUniformlyPorous_iff_forall_ball E).mp hpor
  have hrest := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume (closure E) 0
  rw [ae_restrict_iff' isClosed_closure.measurableSet] at hrest
  have hae : ∀ᵐ x ∂volume, x ∉ closure E := by
    filter_upwards [hrest] with x hx hxcl
    let r : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1)
    have hlim : Tendsto r atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)) (.of_forall fun k ↦ by
            simp only [Set.mem_Ioi]; dsimp [r]; positivity)
    have ht := hx hxcl (fun _ ↦ x) r hlim
      (.of_forall fun k ↦ mem_closedBall_self (by dsimp [r]; positivity))
    have hle : ∀ k : ℕ, volume (closure E ∩ closedBall x (r k)) / volume (closedBall x (r k)) ≤
        ENNReal.ofReal (1 - (c_p / 2) ^ n) := fun k ↦ by
      have hrk : 0 < r k := by dsimp [r]; positivity
      obtain ⟨y, hy⟩ := hpor_ball x hrk
      have hdisj : Disjoint (closure E) (ball y (c_p * r k)) :=
        Set.disjoint_left.mpr fun z hzcl hzy ↦ by
          obtain ⟨e, heE, hze⟩ := mem_closure_iff.mp hzcl (c_p * r k - dist z y)
            (sub_pos.mpr (mem_ball.mp hzy))
          exact (hy (mem_ball.mpr (by linarith [dist_triangle e z y, dist_comm e z]))).2 heE
      have hsub : ball y (c_p * r k) ⊆ closedBall x (r k) := fun z hz ↦
        ball_subset_closedBall (hy hz).1
      have hcb : volume (closedBall x (r k)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ n) * volume (ball x (r k)) :=
        (measure_mono (closedBall_subset_ball (by linarith : r k < 2 * r k))).trans_eq
          (euclidean_volume_ball_mul x x two_pos)
      have hvol_hole : ENNReal.ofReal ((c_p / 2) ^ n) * volume (closedBall x (r k)) ≤
          volume (ball y (c_p * r k)) :=
        calc ENNReal.ofReal ((c_p / 2) ^ n) * volume (closedBall x (r k))
          _ ≤ ENNReal.ofReal ((c_p / 2) ^ n) *
                (ENNReal.ofReal ((2 : ℝ) ^ n) * volume (ball x (r k))) :=
              mul_le_mul_right hcb _
          _ = ENNReal.ofReal (c_p ^ n) * volume (ball x (r k)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2; rw [div_pow]; field_simp
          _ = volume (ball y (c_p * r k)) := (euclidean_volume_ball_mul y x hc_p).symm
      have hpow_le1 : (c_p / 2) ^ n ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp <|
        (ENNReal.mul_le_mul_iff_left (measure_closedBall_pos volume x hrk).ne'
          measure_closedBall_lt_top.ne).mp ((hvol_hole.trans (measure_mono hsub)).trans_eq
            (by simp : volume (closedBall x (r k)) =
              ENNReal.ofReal 1 * volume (closedBall x (r k))))
      have hsub_diff : closure E ∩ closedBall x (r k) ⊆ closedBall x (r k) \ ball y (c_p * r k) :=
        fun z hz ↦ ⟨hz.2, fun hzy ↦ Set.disjoint_left.mp hdisj hz.1 hzy⟩
      exact ENNReal.div_le_of_le_mul <| (measure_mono hsub_diff).trans
        (measure_sdiff_le_of_mul_le measurableSet_ball hsub measure_closedBall_lt_top.ne
          (sub_nonneg.mpr hpow_le1) (by positivity) (sub_add_cancel 1 _) hvol_hole)
    exact (le_of_tendsto ht (.of_forall hle)).not_gt
      (ENNReal.ofReal_lt_one.mpr (sub_lt_self 1 (by positivity)))
  exact measure_mono_null (fun x hx ↦ by simpa using hx) (ae_iff.mp hae)

private lemma selfAikawaConditionB_epsDelta {n : ℕ} {α : ℝ} (hα : 0 < α)
    {E : Set (Euc n)} (hE : E.Nonempty) (hB : SelfAikawaConditionB n E α) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (x : Euc n) {r : ℝ}, 0 < r →
      ∀ {K : Set (Euc n)}, MeasurableSet K → K ⊆ ball x r →
        volume K ≤ ENNReal.ofReal δ * volume (ball x r) →
          aikawaMeas n E α K ≤ ENNReal.ofReal ε * aikawaMeas n E α (ball x r) := by
  rw [selfAikawaConditionB_def] at hB; intro ε hε
  obtain ⟨δ₁, hδ₁, hB_app⟩ := hB (ε / (4 : ℝ) ^ n) (by positivity)
  refine ⟨min (δ₁ / 2) (ε / (2 * (4 : ℝ) ^ α)), by positivity, fun x r hr K hK hKB hK_vol ↦ ?_⟩
  by_cases hcase : 2 * r ≤ infDist x E
  · have hd_pos := lt_of_lt_of_le (by positivity) hcase
    have h4α : (0 : ℝ) < (4 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    have hreal_le : 2 ^ α * infDist x E ^ (-α) * min (δ₁ / 2) (ε / (2 * 4 ^ α)) ≤
        ε * (2 * infDist x E) ^ (-α) := by
      have h4 : 2 ^ α * infDist x E ^ (-α) * min (δ₁ / 2) (ε / (2 * 4 ^ α)) =
          (4 ^ α * min (δ₁ / 2) (ε / (2 * 4 ^ α))) * (2 * infDist x E) ^ (-α) := by
        rw [Real.mul_rpow (by norm_num) hd_pos.le,
          show (4 : ℝ) ^ α = (2 : ℝ) ^ α * (2 : ℝ) ^ α by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow zero_le_two zero_le_two],
          Real.rpow_neg zero_le_two]
        have h2α : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos two_pos α).ne'; field_simp [h2α]
      have hle : (4 : ℝ) ^ α * min (δ₁ / 2) (ε / (2 * 4 ^ α)) ≤ ε :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) h4α.le).trans
          ((by field_simp [h4α.ne'] : (4 : ℝ) ^ α * (ε / (2 * (4 : ℝ) ^ α)) = ε / 2).le.trans
            (half_le_self hε.le))
      rw [h4]; exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by positivity) _)
    have hνK_le : aikawaMeas n E α K ≤
        ENNReal.ofReal (ε * (2 * infDist x E) ^ (-α)) * volume (ball x r) := by
      rw [withDensity_apply _ hK]
      refine ((setLIntegral_mono' hK fun y hyK ↦ aikawaWeight_le_ofReal (a := infDist x E / 2)
        (by positivity) (by
          have htri : infDist x E ≤ dist x y + infDist y E :=
            Metric.infDist_le_infDist_add_dist.trans_eq (add_comm _ _)
          rw [dist_comm] at htri
          linarith [mem_ball.mp (hKB hyK)]) hα.le).trans_eq
          (setLIntegral_const _ _) |>.trans (mul_le_mul_right hK_vol _)).trans ?_
      rw [show infDist x E / 2 = 2⁻¹ * infDist x E by ring,
        Real.mul_rpow (by positivity) hd_pos.le, Real.inv_rpow zero_le_two,
        Real.rpow_neg zero_le_two, inv_inv, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hreal_le) _
    have hνB_ge : ENNReal.ofReal ((2 * infDist x E) ^ (-α)) * volume (ball x r) ≤
        aikawaMeas n E α (ball x r) := by
      rw [withDensity_apply _ measurableSet_ball, ← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_ball fun y hyB ↦
        ofReal_neg_rpow_le_aikawaWeight (by positivity) ?_ hα.le
      have htri : infDist y E ≤ dist y x + infDist x E :=
        Metric.infDist_le_infDist_add_dist.trans_eq (add_comm _ _)
      linarith [mem_ball.mp hyB]
    exact hνK_le.trans
      (by rw [ENNReal.ofReal_mul hε.le, mul_assoc]; exact mul_le_mul_right hνB_ge _)
  · push Not at hcase; obtain ⟨z, hzE, hxz⟩ := (infDist_lt_iff hE).mp hcase
    have hsub_ball : ball x r ⊆ ball z (2 * (2 * r)) := fun y hy ↦ by
      rw [mem_ball] at hy ⊢; linarith [dist_triangle y x z]
    have hK_vol' : volume (K ∩ ball z (2 * (2 * r))) ≤
        ENNReal.ofReal δ₁ * volume (ball z (2 * (2 * r))) :=
      (measure_mono inter_subset_left).trans (hK_vol.trans (mul_le_mul
        (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (half_le_self hδ₁.le)))
        (measure_mono hsub_ball) zero_le zero_le))
    have hint_2R := hB_app z hzE (2 * (2 * r)) (by positivity) K hK.nullMeasurableSet hK_vol'
    rw [setLAverage_eq, ENNReal.div_le_iff_le_mul
      (.inl (measure_ball_pos volume z (by positivity)).ne')
      (.inl measure_ball_lt_top.ne)] at hint_2R
    have hvol_2R : volume (ball z (2 * (2 * r))) =
        ENNReal.ofReal ((4 : ℝ) ^ n) * volume (ball x r) := by
      rw [show 2 * (2 * r) = 4 * r by ring]; exact euclidean_volume_ball_mul z x (by norm_num)
    have hνK_le : aikawaMeas n E α K ≤
        ENNReal.ofReal (ε * (4 * r) ^ (-α)) * volume (ball x r) := by
      rw [withDensity_apply _ hK, ← inter_eq_left.mpr (hKB.trans hsub_ball),
        ← Measure.restrict_restrict hK, ← lintegral_indicator hK]
      refine (hvol_2R ▸ hint_2R).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
      rw [show 2 * (2 * r) = 4 * r by ring]; field_simp [h4n]
    have hνB_ge : ENNReal.ofReal ((4 * r) ^ (-α)) * volume (ball x r) ≤
        aikawaMeas n E α (ball x r) := by
      rw [withDensity_apply _ measurableSet_ball, ← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_ball fun y hy ↦
        ofReal_neg_rpow_le_aikawaWeight (by positivity) ?_ hα.le
      have hyz := mem_ball.mp (hsub_ball hy); have hdyz := infDist_le_dist_of_mem (x := y) hzE
      linarith
    exact hνK_le.trans
      (by rw [ENNReal.ofReal_mul hε.le, mul_assoc]; exact mul_le_mul_right hνB_ge _)

private lemma aikawaMeas_doubling_of_epsDelta {n : ℕ} {α : ℝ} {E : Set (Euc n)}
    (hν_fin : ∀ (x : Euc n) {r : ℝ}, 0 < r → aikawaMeas n E α (ball x r) < ∞)
    (h_ed_ex : ∃ δ_b : ℝ, 0 < δ_b ∧ ∀ (x : Euc n) {r : ℝ}, 0 < r →
      ∀ {K : Set (Euc n)}, MeasurableSet K → K ⊆ ball x r →
        volume K ≤ ENNReal.ofReal δ_b * volume (ball x r) →
          aikawaMeas n E α K ≤ ENNReal.ofReal (2⁻¹ : ℝ) * aikawaMeas n E α (ball x r)) :
    ∃ D₀ : ℝ≥0, 0 < D₀ ∧ ∀ m : ℕ, ∀ (x : Euc n) {r : ℝ}, 0 < r →
      aikawaMeas n E α (ball x ((2 : ℝ) ^ m * r)) ≤
        (D₀ : ℝ≥0∞) ^ m * aikawaMeas n E α (ball x r) := by
  obtain ⟨δ_b, hδ_b, h_ed_half⟩ := h_ed_ex
  let δ := min (1 / 2 : ℝ) δ_b; have hδ_pos : 0 < δ := lt_min (by norm_num) hδ_b
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  let α_d := (1 - δ) ^ (-(((n : ℝ) + 1)⁻¹))
  have hαd_gt1 : 1 < α_d := by
    dsimp [α_d]; rw [Real.rpow_neg h1δ_pos.le, one_lt_inv_iff₀]
    exact ⟨Real.rpow_pos_of_pos h1δ_pos _,
      Real.rpow_lt_one h1δ_pos.le (sub_lt_self 1 hδ_pos) (by positivity)⟩
  have hαd_step : ∀ (x : Euc n) {r : ℝ}, 0 < r →
      aikawaMeas n E α (ball x (α_d * r)) ≤ 2 * aikawaMeas n E α (ball x r) := by
    intro x r hr; let B₁ := ball x r; let B₂ := ball x (α_d * r)
    have hαr := mul_pos (zero_lt_one.trans hαd_gt1) hr
    have hB₁_sub : B₁ ⊆ B₂ := ball_subset_ball (by nlinarith)
    have hαn_le : α_d ^ n ≤ (1 - δ)⁻¹ :=
      (pow_succ α_d n ▸ le_mul_of_one_le_right (pow_nonneg (zero_lt_one.trans hαd_gt1).le n)
        hαd_gt1.le).trans_eq (by
          dsimp [α_d]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1δ_pos.le, Nat.cast_add,
            Nat.cast_one, neg_mul, inv_mul_cancel₀ (by positivity), Real.rpow_neg_one])
    have hμ_diff : volume (B₂ \ B₁) ≤ ENNReal.ofReal δ_b * volume B₂ := by
      have h1_le : ENNReal.ofReal (1 - δ) * volume B₂ ≤ volume B₁ := by
        rw [euclidean_volume_ball_mul x x (zero_lt_one.trans hαd_gt1), ← mul_assoc,
          ← ENNReal.ofReal_mul h1δ_pos.le]
        exact (mul_le_mul_left (ENNReal.ofReal_le_one.mpr ((mul_le_mul_of_nonneg_left hαn_le
          h1δ_pos.le).trans_eq (mul_inv_cancel₀ h1δ_pos.ne'))) _).trans_eq (one_mul _)
      exact (measure_sdiff_le_of_mul_le (measurableSet_ball : MeasurableSet B₁) hB₁_sub
        (measure_ball_lt_top : volume B₂ < ⊤).ne hδ_pos.le h1δ_pos.le (add_sub_cancel δ 1)
        h1_le).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _)
    have h12_le : ENNReal.ofReal (2⁻¹ : ℝ) * aikawaMeas n E α B₂ ≤ aikawaMeas n E α B₁ := by
      have hsum : aikawaMeas n E α B₁ + aikawaMeas n E α (B₂ \ B₁) = aikawaMeas n E α B₂ := by
        have h := measure_inter_add_sdiff (μ := aikawaMeas n E α) B₂
          (measurableSet_ball : MeasurableSet B₁)
        rwa [inter_eq_right.mpr hB₁_sub] at h
      have hhalf : ENNReal.ofReal (2⁻¹ : ℝ) * aikawaMeas n E α B₂ +
          ENNReal.ofReal (2⁻¹ : ℝ) * aikawaMeas n E α B₂ = aikawaMeas n E α B₂ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num, ENNReal.ofReal_one, one_mul]
      have h_le_sub :=
        h_ed_half x hαr (measurableSet_ball.diff measurableSet_ball) sdiff_subset hμ_diff
      have h_diff_ne : aikawaMeas n E α (B₂ \ B₁) ≠ ∞ :=
        ((measure_mono sdiff_subset).trans_lt (hν_fin x hαr)).ne
      by_contra hlt; push Not at hlt
      have hlt' : aikawaMeas n E α B₂ < aikawaMeas n E α B₂ := by
        calc aikawaMeas n E α B₂
          _ = aikawaMeas n E α B₁ + aikawaMeas n E α (B₂ \ B₁) := hsum.symm
          _ < ENNReal.ofReal (2⁻¹ : ℝ) * aikawaMeas n E α B₂ +
                ENNReal.ofReal (2⁻¹ : ℝ) * aikawaMeas n E α B₂ :=
              ENNReal.add_lt_add_of_lt_of_le h_diff_ne hlt h_le_sub
          _ = aikawaMeas n E α B₂ := hhalf
      exact lt_irrefl _ hlt'
    calc aikawaMeas n E α B₂ = 2 * (ENNReal.ofReal (2⁻¹ : ℝ) * aikawaMeas n E α B₂) := by
          rw [← mul_assoc]
          have h2half : (2 : ℝ≥0∞) * ENNReal.ofReal (2⁻¹ : ℝ) = 1 := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
            norm_num
          rw [h2half, one_mul]
      _ ≤ 2 * aikawaMeas n E α B₁ := mul_le_mul_right h12_le _
  obtain ⟨m_d, hm_d⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hαd_gt1) 3).exists
  have hαd_iter : ∀ k : ℕ, ∀ (x : Euc n) {r : ℝ}, 0 < r →
      aikawaMeas n E α (ball x (α_d ^ k * r)) ≤
        (2 : ℝ≥0∞) ^ k * aikawaMeas n E α (ball x r) := by
    intro k; induction k with
    | zero => intro x r _; simp
    | succ k ih =>
      intro x r hr; rw [pow_succ, mul_assoc, pow_succ, mul_comm ((2 : ℝ≥0∞) ^ k), mul_assoc]
      exact (ih x (mul_pos (zero_lt_one.trans hαd_gt1) hr)).trans
        ((mul_le_mul_right (hαd_step x hr) _).trans_eq (by ring))
  let D₀ : ℝ≥0 := (2 : ℝ≥0) ^ m_d
  have hν_doub : ∀ (x : Euc n) {r : ℝ}, 0 < r →
      aikawaMeas n E α (ball x (2 * r)) ≤ (D₀ : ℝ≥0∞) * aikawaMeas n E α (ball x r) :=
    fun x r hr ↦ (measure_mono (ball_subset_ball
      (mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ α_d ^ m_d) hr.le))).trans
      (by simpa [D₀] using hαd_iter m_d x hr)
  have hν_doub_pow : ∀ m : ℕ, ∀ (x : Euc n) {r : ℝ}, 0 < r →
      aikawaMeas n E α (ball x ((2 : ℝ) ^ m * r)) ≤
        (D₀ : ℝ≥0∞) ^ m * aikawaMeas n E α (ball x r) := by
    intro m; induction m with
    | zero => intro x r _; simp
    | succ m ih =>
      intro x r hr; rw [pow_succ, mul_assoc, pow_succ, mul_comm ((D₀ : ℝ≥0∞) ^ m), mul_assoc]
      exact (ih x (by positivity)).trans ((mul_le_mul_right (hν_doub x hr) _).trans_eq (by ring))
  exact ⟨D₀, by dsimp [D₀]; positivity, hν_doub_pow⟩

private lemma dyadic_cz_parent_bdd {n : ℕ} {t_q : ℝ} (ht_q_pos : 0 < t_q) (ht_q_lt1 : t_q < 1)
    {j : ℕ} {k₀ : ℤ} {m₀ : Fin n → ℤ} {S : Set (Fin n → ℝ)} (hSm : MeasurableSet S)
    (hSQ : S ⊆ TauCeti.dyadicCube k₀ m₀)
    (hS_vol : volume S ≤ ENNReal.ofReal (t_q ^ (j + 1)) * volume (TauCeti.dyadicCube k₀ m₀)) :
    let Q₀ := TauCeti.dyadicCube k₀ m₀
    let t_enn := ENNReal.ofReal (t_q * (2 : ℝ) ^ n)
    let CZ := TauCeti.calderonZygmundCubes (Q₀.indicator (S.indicator 1)) t_enn
    (∀ q ∈ CZ, TauCeti.dyadicCube q.1 q.2 ⊆ Q₀) ∧
      ∀ p ∈ {p : ℤ × (Fin n → ℤ) | ∃ q ∈ CZ, p.1 = q.1 + 1 ∧
        TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube p.1 p.2}, p.1 ≤ k₀ := by
  intro Q₀ t_enn CZ
  have htj1_le : t_q ^ (j + 1) ≤ t_q * (2 : ℝ) ^ n :=
    calc t_q ^ (j + 1) = t_q * t_q ^ j := pow_succ' t_q j
      _ ≤ t_q * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht_q_pos.le ht_q_lt1.le) ht_q_pos.le
      _ ≤ t_q * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left (one_le_pow₀ one_le_two) ht_q_pos.le
  have hCZ_sub : ∀ q ∈ CZ, TauCeti.dyadicCube q.1 q.2 ⊆ Q₀ := fun q hq ↦
    TauCeti.dyadicCube_subset_of_mem_calderonZygmundCubes_indicator
      (g := S.indicator 1) (q₀ := (k₀, m₀)) (by
        rw [setLAverage_eq, lintegral_indicator hSm, Measure.restrict_restrict hSm]
        simp only [Pi.one_apply, setLIntegral_one]
        rw [inter_eq_left.mpr hSQ]
        exact ENNReal.div_le_of_le_mul (hS_vol.trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal htj1_le) _))) hq
  refine ⟨hCZ_sub, ?_⟩
  rintro p ⟨q, hq, hpq, _⟩
  have hq_lt_k₀ : q.1 < k₀ := by
    by_contra hge; push Not at hge
    have heqQ : TauCeti.dyadicCube q.1 q.2 = Q₀ := Subset.antisymm (hCZ_sub q hq)
      ((TauCeti.dyadicCube_subset_or_disjoint hge m₀ q.2).resolve_right
        (not_disjoint_iff_nonempty_inter.mpr ((TauCeti.dyadicCube_nonempty q.1 q.2).mono
          (subset_inter (hCZ_sub q hq) subset_rfl))))
    have havg := TauCeti.lt_setLAverage_of_mem_calderonZygmundCubes hq
    dsimp only [Q₀] at havg
    rw [heqQ, setLAverage_eq, lintegral_indicator (TauCeti.measurableSet_dyadicCube k₀ m₀),
      Measure.restrict_restrict (TauCeti.measurableSet_dyadicCube k₀ m₀), inter_self,
      lintegral_indicator hSm, Measure.restrict_restrict hSm] at havg
    simp only [Pi.one_apply, setLIntegral_one] at havg
    rw [inter_eq_left.mpr hSQ, ENNReal.lt_div_iff_mul_lt
      (.inl (TauCeti.volume_dyadicCube_pos k₀ m₀).ne')
      (.inl (TauCeti.volume_dyadicCube_ne_top k₀ m₀))] at havg
    exact (havg.trans_le (hS_vol.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal htj1_le) _))).false
  rw [hpq]; omega

private lemma dyadic_cz_cover_null_and_vol {n : ℕ} [Nonempty (Fin n)]
    {t_q : ℝ} (ht_q_pos : 0 < t_q) (ht_q2n_lt1 : t_q * (2 : ℝ) ^ n < 1)
    {j : ℕ} {k₀ : ℤ} {m₀ : Fin n → ℤ} {S : Set (Fin n → ℝ)} (hSm : MeasurableSet S)
    (hSQ : S ⊆ TauCeti.dyadicCube k₀ m₀)
    (hS_vol : volume S ≤ ENNReal.ofReal (t_q ^ (j + 1)) * volume (TauCeti.dyadicCube k₀ m₀))
    (hCZ_sub : ∀ q ∈ TauCeti.calderonZygmundCubes
      ((TauCeti.dyadicCube k₀ m₀).indicator (S.indicator 1)) (ENNReal.ofReal (t_q * (2 : ℝ) ^ n)),
      TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube k₀ m₀)
    {T_max : Set (ℤ × (Fin n → ℤ))}
    (hT_sub : T_max ⊆ {p : ℤ × (Fin n → ℤ) | ∃ q ∈ TauCeti.calderonZygmundCubes
      ((TauCeti.dyadicCube k₀ m₀).indicator (S.indicator 1)) (ENNReal.ofReal (t_q * (2 : ℝ) ^ n)),
      p.1 = q.1 + 1 ∧ TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube p.1 p.2})
    (hT_disj : T_max.Pairwise fun p₁ p₂ ↦
      Disjoint (TauCeti.dyadicCube p₁.1 p₁.2) (TauCeti.dyadicCube p₂.1 p₂.2))
    (hT_cov : ∀ p ∈ {p : ℤ × (Fin n → ℤ) | ∃ q ∈ TauCeti.calderonZygmundCubes
      ((TauCeti.dyadicCube k₀ m₀).indicator (S.indicator 1)) (ENNReal.ofReal (t_q * (2 : ℝ) ^ n)),
      p.1 = q.1 + 1 ∧ TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube p.1 p.2},
      ∃ p' ∈ T_max, TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube p'.1 p'.2) :
    let U := ⋃ p ∈ T_max, TauCeti.dyadicCube p.1 p.2
    volume (S \ U) = 0 ∧
      volume U ≤ ENNReal.ofReal (t_q ^ j) * volume (TauCeti.dyadicCube k₀ m₀) := by
  intro U
  let Q₀ := TauCeti.dyadicCube k₀ m₀
  let t_enn := ENNReal.ofReal (t_q * (2 : ℝ) ^ n)
  let g : (Fin n → ℝ) → ℝ≥0∞ := Q₀.indicator (S.indicator fun _ ↦ 1)
  have ht_pos_enn : t_enn ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have ht_lt1_enn : t_enn < 1 := ENNReal.ofReal_lt_one.mpr ht_q2n_lt1
  have hSU_null : volume (S \ U) = 0 := by
    have hg_meas : Measurable g :=
      (measurable_const.indicator hSm).indicator (TauCeti.measurableSet_dyadicCube k₀ m₀)
    have hg_fin : ∫⁻ x, g x ∂volume ≠ ∞ := by
      dsimp [g]; rw [lintegral_indicator (TauCeti.measurableSet_dyadicCube k₀ m₀),
        lintegral_indicator hSm, Measure.restrict_restrict hSm]
      simp only [setLIntegral_one]
      exact ((measure_mono inter_subset_right).trans_lt
        (lt_top_iff_ne_top.mpr (TauCeti.volume_dyadicCube_ne_top k₀ m₀))).ne
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [TauCeti.ae_le_of_forall_notMem_calderonZygmundCubes
      hg_meas.aemeasurable
      (le_rfl : (1 : ℝ) ≤ 1) (by simpa only [ENNReal.rpow_one] using hg_fin)
      ht_pos_enn] with x hx hmem
    refine (hx fun q hq hxq ↦ hmem.2 ?_).not_gt ?_
    · obtain ⟨p, hp, hsub⟩ := hT_cov (q.1 + 1, TauCeti.dyadicIndex (q.1 + 1) x)
        ⟨q, hq, rfl, TauCeti.dyadicCube_subset_dyadicCube (lt_add_one q.1).le hxq⟩
      exact mem_biUnion hp (hsub (TauCeti.mem_dyadicCube_dyadicIndex (q.1 + 1) x))
    · dsimp only [g, Q₀]
      rw [Set.indicator_of_mem (hSQ hmem.1), Set.indicator_of_mem hmem.1]
      simpa using ht_lt1_enn
  have hU_eq : U = ⋃ p : T_max, TauCeti.dyadicCube p.val.1 p.val.2 := by ext x; simp [U]
  have hU_disj : Pairwise fun p₁ p₂ : T_max ↦
      Disjoint (TauCeti.dyadicCube p₁.val.1 p₁.val.2)
        (TauCeti.dyadicCube p₂.val.1 p₂.val.2) :=
    fun p₁ p₂ hne ↦ hT_disj p₁.prop p₂.prop (Subtype.coe_ne_coe.mpr hne)
  have hSU_eq : S ∩ U = ⋃ p : T_max, S ∩ TauCeti.dyadicCube p.val.1 p.val.2 := by
    ext x; simp [U]
  have hSU_disj : Pairwise fun p₁ p₂ : T_max ↦
      Disjoint (S ∩ TauCeti.dyadicCube p₁.val.1 p₁.val.2)
        (S ∩ TauCeti.dyadicCube p₂.val.1 p₂.val.2) :=
    fun p₁ p₂ hne ↦ (hU_disj hne).mono inter_subset_right inter_subset_right
  have htq_enn_pos : ENNReal.ofReal t_q ≠ 0 := (ENNReal.ofReal_pos.mpr ht_q_pos).ne'
  have hp_vol : ∀ p : T_max,
      ENNReal.ofReal t_q * volume (TauCeti.dyadicCube p.val.1 p.val.2) ≤
        volume (S ∩ TauCeti.dyadicCube p.val.1 p.val.2) := by
    intro p; obtain ⟨q, hq, hpq, hqp⟩ := hT_sub p.prop
    have hq_lt := TauCeti.mul_volume_lt_setLIntegral_of_mem_calderonZygmundCubes hq
    rw [lintegral_indicator (TauCeti.measurableSet_dyadicCube k₀ m₀),
      Measure.restrict_restrict (TauCeti.measurableSet_dyadicCube k₀ m₀),
      lintegral_indicator hSm, Measure.restrict_restrict hSm] at hq_lt
    simp only [Pi.one_apply, setLIntegral_one] at hq_lt
    rw [inter_eq_right.mpr (hCZ_sub q hq)] at hq_lt
    have hmul2n :
        (2 : ℝ≥0∞) ^ n * (ENNReal.ofReal t_q * volume (TauCeti.dyadicCube p.val.1 p.val.2)) ≤
          (2 : ℝ≥0∞) ^ n * volume (S ∩ TauCeti.dyadicCube p.val.1 p.val.2) :=
      calc (2 : ℝ≥0∞) ^ n *
            (ENNReal.ofReal t_q * volume (TauCeti.dyadicCube p.val.1 p.val.2))
        _ = t_enn * volume (TauCeti.dyadicCube p.val.1 p.val.2) := by
            dsimp [t_enn]
            rw [ENNReal.ofReal_mul ht_q_pos.le, ENNReal.ofReal_pow zero_le_two,
              ENNReal.ofReal_ofNat]
            ring
        _ = (2 : ℝ≥0∞) ^ n * (t_enn * volume (TauCeti.dyadicCube q.1 q.2)) := by
            rw [hpq, TauCeti.volume_dyadicCube_add_one q.1 q.2, Fintype.card_fin]; ring
        _ ≤ (2 : ℝ≥0∞) ^ n * volume (S ∩ TauCeti.dyadicCube q.1 q.2) :=
            mul_le_mul_right hq_lt.le _
        _ ≤ (2 : ℝ≥0∞) ^ n * volume (S ∩ TauCeti.dyadicCube p.val.1 p.val.2) :=
            mul_le_mul_right (measure_mono (inter_subset_inter_right S hqp)) _
    exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero n two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).mp hmul2n
  have htot : ENNReal.ofReal t_q * volume U ≤
      ENNReal.ofReal t_q * (ENNReal.ofReal (t_q ^ j) * volume Q₀) := by
    have := T_max.to_countable
    calc ENNReal.ofReal t_q * volume U
      _ = ENNReal.ofReal t_q * ∑' p : T_max, volume (TauCeti.dyadicCube p.val.1 p.val.2) := by
          rw [hU_eq, measure_iUnion hU_disj
            (fun p : T_max ↦ TauCeti.measurableSet_dyadicCube p.val.1 p.val.2)]
      _ = ∑' p : T_max, ENNReal.ofReal t_q * volume (TauCeti.dyadicCube p.val.1 p.val.2) :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' p : T_max, volume (S ∩ TauCeti.dyadicCube p.val.1 p.val.2) := tsum_le_tsum hp_vol
      _ = volume (S ∩ U) := by
          rw [hSU_eq, measure_iUnion hSU_disj
            (fun p : T_max ↦ hSm.inter (TauCeti.measurableSet_dyadicCube p.val.1 p.val.2))]
      _ ≤ ENNReal.ofReal (t_q ^ (j + 1)) * volume Q₀ :=
          (measure_mono inter_subset_left).trans hS_vol
      _ = ENNReal.ofReal t_q * (ENNReal.ofReal (t_q ^ j) * volume Q₀) := by
          rw [pow_succ', ENNReal.ofReal_mul ht_q_pos.le, mul_assoc]
  exact ⟨hSU_null, (ENNReal.mul_le_mul_iff_right htq_enn_pos ENNReal.ofReal_ne_top).mp htot⟩

private lemma dyadic_good_lambda_decay {n : ℕ} [Nonempty (Fin n)]
    {t_q : ℝ} (ht_q_pos : 0 < t_q) (ht_q_lt1 : t_q < 1) (ht_q2n_lt1 : t_q * (2 : ℝ) ^ n < 1)
    {ν_u : Measure (Fin n → ℝ)}
    (hνu_null : ∀ {A : Set (Fin n → ℝ)}, MeasurableSet A → volume A = 0 → ν_u A = 0)
    (hcube_step : ∀ (k : ℤ) (m : Fin n → ℤ) {S : Set (Fin n → ℝ)}, MeasurableSet S →
      S ⊆ TauCeti.dyadicCube k m →
      volume S ≤ ENNReal.ofReal (t_q * (2 : ℝ) ^ n) * volume (TauCeti.dyadicCube k m) →
      ν_u S ≤ (2⁻¹ : ℝ≥0∞) * ν_u (TauCeti.dyadicCube k m)) :
    ∀ (j : ℕ) (k₀ : ℤ) (m₀ : Fin n → ℤ) {S : Set (Fin n → ℝ)}, MeasurableSet S →
      S ⊆ TauCeti.dyadicCube k₀ m₀ →
      volume S ≤ ENNReal.ofReal (t_q ^ j) * volume (TauCeti.dyadicCube k₀ m₀) →
      ν_u S ≤ (2⁻¹ : ℝ≥0∞) ^ j * ν_u (TauCeti.dyadicCube k₀ m₀) := by
  intro j; induction j with
  | zero => intro k₀ m₀ S _ hSQ _; simpa using measure_mono hSQ
  | succ j ih =>
    intro k₀ m₀ S hSm hSQ hS_vol
    let Q₀ := TauCeti.dyadicCube k₀ m₀
    obtain ⟨hCZ_sub, hT_bdd⟩ := dyadic_cz_parent_bdd ht_q_pos ht_q_lt1 hSm hSQ hS_vol
    obtain ⟨T_max, hT_sub, hT_disj, hT_cov⟩ :=
      TauCeti.exists_subset_pairwiseDisjoint_forall_dyadicCube_subset hT_bdd
    let U := ⋃ p ∈ T_max, TauCeti.dyadicCube p.1 p.2
    have hUm : MeasurableSet U :=
      MeasurableSet.biUnion T_max.to_countable fun p _ ↦ TauCeti.measurableSet_dyadicCube p.1 p.2
    have hU_sub : U ⊆ Q₀ := iUnion₂_subset fun p hp ↦ by
      obtain ⟨q, hq, _, hqp⟩ := hT_sub hp
      exact (TauCeti.dyadicCube_subset_or_disjoint (hT_bdd p (hT_sub hp)) p.2 m₀).resolve_right
        (not_disjoint_iff_nonempty_inter.mpr ((TauCeti.dyadicCube_nonempty q.1 q.2).mono
          (subset_inter hqp (hCZ_sub q hq))))
    obtain ⟨hSU_null, hU_vol⟩ := dyadic_cz_cover_null_and_vol ht_q_pos ht_q2n_lt1 hSm hSQ hS_vol
      hCZ_sub hT_sub hT_disj hT_cov
    have hU_eq : U = ⋃ p : T_max, TauCeti.dyadicCube p.val.1 p.val.2 := by ext x; simp [U]
    have hU_disj : Pairwise fun p₁ p₂ : T_max ↦
        Disjoint (TauCeti.dyadicCube p₁.val.1 p₁.val.2)
          (TauCeti.dyadicCube p₂.val.1 p₂.val.2) :=
      fun p₁ p₂ hne ↦ hT_disj p₁.prop p₂.prop (Subtype.coe_ne_coe.mpr hne)
    have hSU_eq : S ∩ U = ⋃ p : T_max, S ∩ TauCeti.dyadicCube p.val.1 p.val.2 := by
      ext x; simp [U]
    have hSU_disj : Pairwise fun p₁ p₂ : T_max ↦
        Disjoint (S ∩ TauCeti.dyadicCube p₁.val.1 p₁.val.2)
          (S ∩ TauCeti.dyadicCube p₂.val.1 p₂.val.2) :=
      fun p₁ p₂ hne ↦ (hU_disj hne).mono inter_subset_right inter_subset_right
    have hstep_p : ∀ p : T_max,
        ν_u (S ∩ TauCeti.dyadicCube p.val.1 p.val.2) ≤
          (2⁻¹ : ℝ≥0∞) * ν_u (TauCeti.dyadicCube p.val.1 p.val.2) := fun p ↦ by
      obtain ⟨q, hq, hpq, hqp⟩ := hT_sub p.prop
      have havg_le := (TauCeti.mem_calderonZygmundCubes.mp hq).2 p.val.1 p.val.2
        (hpq ▸ lt_add_one q.1) hqp
      rw [setLAverage_eq, lintegral_indicator (TauCeti.measurableSet_dyadicCube k₀ m₀),
        Measure.restrict_restrict (TauCeti.measurableSet_dyadicCube k₀ m₀),
        lintegral_indicator hSm, Measure.restrict_restrict hSm] at havg_le
      simp only [Pi.one_apply, setLIntegral_one] at havg_le
      rw [inter_eq_right.mpr ((subset_biUnion_of_mem p.prop).trans hU_sub),
        ENNReal.div_le_iff_le_mul (.inl (TauCeti.volume_dyadicCube_pos _ _).ne')
          (.inl (TauCeti.volume_dyadicCube_ne_top _ _))] at havg_le
      exact hcube_step p.val.1 p.val.2
        (hSm.inter (TauCeti.measurableSet_dyadicCube p.val.1 p.val.2)) inter_subset_right havg_le
    have hνS_le : ν_u S ≤ (2⁻¹ : ℝ≥0∞) * ν_u U := by
      have := T_max.to_countable
      calc ν_u S = ν_u (S ∩ U) + ν_u (S \ U) := (measure_inter_add_sdiff S hUm).symm
        _ = ∑' p : T_max, ν_u (S ∩ TauCeti.dyadicCube p.val.1 p.val.2) := by
            rw [hνu_null (hSm.diff hUm) hSU_null, add_zero, hSU_eq, measure_iUnion hSU_disj
              (fun p : T_max ↦ hSm.inter (TauCeti.measurableSet_dyadicCube p.val.1 p.val.2))]
        _ ≤ ∑' p : T_max, (2⁻¹ : ℝ≥0∞) * ν_u (TauCeti.dyadicCube p.val.1 p.val.2) :=
            tsum_le_tsum hstep_p
        _ = (2⁻¹ : ℝ≥0∞) * ν_u U := by
            rw [ENNReal.tsum_mul_left, hU_eq, measure_iUnion hU_disj
              (fun p : T_max ↦ TauCeti.measurableSet_dyadicCube p.val.1 p.val.2)]
    exact (hνS_le.trans (mul_le_mul_right (ih k₀ m₀ hUm hU_sub hU_vol) _)).trans_eq
      (by rw [pow_succ', mul_assoc])

private noncomputable def eucPiEquiv (n : ℕ) : Euc n ≃L[ℝ] (Fin n → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)

private lemma eucPiEquiv_lip (n : ℕ) (x y : Euc n) :
    dist (eucPiEquiv n x) (eucPiEquiv n y) ≤
      (‖(eucPiEquiv n : Euc n →L[ℝ] (Fin n → ℝ))‖ + 1) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact ((eucPiEquiv n : Euc n →L[ℝ] (Fin n → ℝ)).le_opNorm (x - y)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg le_rfl zero_le_one) (norm_nonneg _))

private lemma eucPiEquiv_symm_lip (n : ℕ) (a b : Fin n → ℝ) :
    dist ((eucPiEquiv n).symm a) ((eucPiEquiv n).symm b) ≤
      (‖((eucPiEquiv n).symm : (Fin n → ℝ) →L[ℝ] Euc n)‖ + 1) * dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (((eucPiEquiv n).symm : (Fin n → ℝ) →L[ℝ] Euc n).le_opNorm (a - b)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg le_rfl zero_le_one) (norm_nonneg _))

private lemma dyadicCube_sandwich_balls {n : ℕ} (k : ℤ) (m : Fin n → ℤ) :
    let e := eucPiEquiv n
    let L₁ := ‖(e : Euc n →L[ℝ] (Fin n → ℝ))‖ + 1
    let L₂ := ‖(e.symm : (Fin n → ℝ) →L[ℝ] Euc n)‖ + 1
    ∃ a ∈ TauCeti.dyadicCube k m,
      ball (e.symm a) ((2 : ℝ) ^ k / (2 * L₁)) ⊆ e.symm '' TauCeti.dyadicCube k m ∧
      e.symm '' TauCeti.dyadicCube k m ⊆ ball (e.symm a) (L₂ * (2 : ℝ) ^ k) := by
  intro e L₁ L₂
  have hL₁ : 0 < L₁ := by dsimp [L₁]; positivity
  have hL₂ : 0 < L₂ := by dsimp [L₂]; positivity
  let a : Fin n → ℝ := fun i ↦ ((m i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have ha_mem : a ∈ TauCeti.dyadicCube k m := by
    rw [TauCeti.dyadicCube_eq_pi, Set.mem_pi]
    intro i _; dsimp only [a]; rw [Set.mem_Ico]; constructor <;> nlinarith
  refine ⟨a, ha_mem, fun x hx ↦ ⟨e x, TauCeti.ball_subset_dyadicCube k m (mem_ball.mpr <| by
      calc dist (e x) a = dist (e x) (e (e.symm a)) := by rw [e.apply_symm_apply]
        _ ≤ L₁ * dist x (e.symm a) := eucPiEquiv_lip n x (e.symm a)
        _ < L₁ * ((2 : ℝ) ^ k / (2 * L₁)) := mul_lt_mul_of_pos_left (mem_ball.mp hx) hL₁
        _ = (2 : ℝ) ^ k / 2 := by field_simp [hL₁.ne']), e.symm_apply_apply x⟩, ?_⟩
  rintro _ ⟨q, hqQ, rfl⟩; rw [mem_ball]
  refine (eucPiEquiv_symm_lip n q a).trans_lt
    (mul_lt_mul_of_pos_left ((dist_pi_lt_iff h2k).mpr fun i ↦ ?_) hL₂)
  have hi := ((dist_pi_le_iff (by positivity)).mp
    (mem_closedBall.mp (TauCeti.dyadicCube_subset_closedBall k m hqQ))) i
  rw [Real.dist_eq, abs_le] at hi; rw [Real.dist_eq, abs_lt]; dsimp [a]
  constructor <;> linarith

private lemma aikawaMeas_dyadicCube_step {n : ℕ} {α δ_q t_q : ℝ}
    {E : Set (Euc n)} {D₀ : ℝ≥0} (hD₀_pos : 0 < D₀) {m_q : ℕ}
    (hm_q : 2 * (‖(eucPiEquiv n : Euc n →L[ℝ] (Fin n → ℝ))‖ + 1) *
      (‖((eucPiEquiv n).symm : (Fin n → ℝ) →L[ℝ] Euc n)‖ + 1) + 1 ≤ (2 : ℝ) ^ m_q)
    (htq_le : t_q * (2 : ℝ) ^ n ≤ δ_q)
    (hν_doub_pow : ∀ m : ℕ, ∀ (x : Euc n) {r : ℝ}, 0 < r →
      aikawaMeas n E α (ball x ((2 : ℝ) ^ m * r)) ≤
        (D₀ : ℝ≥0∞) ^ m * aikawaMeas n E α (ball x r))
    (h_ed_q : ∀ (x : Euc n) {r : ℝ}, 0 < r →
      ∀ {K : Set (Euc n)}, MeasurableSet K → K ⊆ ball x r →
        volume K ≤ ENNReal.ofReal δ_q * volume (ball x r) →
          aikawaMeas n E α K ≤
            ENNReal.ofReal ((2 : ℝ)⁻¹ * ((D₀ : ℝ) ^ m_q)⁻¹) * aikawaMeas n E α (ball x r)) :
    let e := eucPiEquiv n
    let ν_u := volume.withDensity (aikawaWeight E α ∘ e.symm)
    ∀ (k : ℤ) (m : Fin n → ℤ) {S : Set (Fin n → ℝ)}, MeasurableSet S →
      S ⊆ TauCeti.dyadicCube k m →
      volume S ≤ ENNReal.ofReal (t_q * (2 : ℝ) ^ n) * volume (TauCeti.dyadicCube k m) →
      ν_u S ≤ (2⁻¹ : ℝ≥0∞) * ν_u (TauCeti.dyadicCube k m) := by
  intro e ν_u k m S hSm hSQ hS_vol
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin n)
  let L₁ := ‖(e : Euc n →L[ℝ] (Fin n → ℝ))‖ + 1
  let L₂ := ‖(e.symm : (Fin n → ℝ) →L[ℝ] Euc n)‖ + 1
  have hL₁ : 0 < L₁ := by dsimp [L₁]; positivity
  have hL₂ : 0 < L₂ := by dsimp [L₂]; positivity
  obtain ⟨a, _, hc_in, hc_out⟩ := dyadicCube_sandwich_balls (n := n) k m
  let c := e.symm a; let r₁ := (2 : ℝ) ^ k / (2 * L₁); let r₂ := L₂ * (2 : ℝ) ^ k
  have hr₁ : 0 < r₁ := by dsimp [r₁]; positivity
  have hr₂ : 0 < r₂ := by dsimp [r₂]; positivity
  have hr₂_eq : r₂ = (2 * L₁ * L₂) * r₁ := by dsimp [r₁, r₂]; field_simp [hL₁.ne']
  have hνu_eq : ∀ {T : Set (Fin n → ℝ)}, MeasurableSet T → ν_u T = aikawaMeas n E α (e.symm '' T) :=
    fun {T} hTm ↦ by
      have himg : e.symm '' T = e ⁻¹' T := by ext x; simp [e.symm_apply_eq]
      rw [himg, withDensity_apply _ hTm, withDensity_apply _ (hTm.preimage e.continuous.measurable),
        ← hmp.setLIntegral_comp_preimage_emb
          e.toHomeomorph.isOpenEmbedding.measurableEmbedding (aikawaWeight E α ∘ e.symm) T]
      exact setLIntegral_congr_fun (hTm.preimage e.continuous.measurable) fun x _ ↦ by simp
  have hSm' : MeasurableSet (e.symm '' S) := by
    rw [show e.symm '' S = e ⁻¹' S by ext x; simp [e.symm_apply_eq]]
    exact hSm.preimage e.continuous.measurable
  have hvol_Q_le : volume (TauCeti.dyadicCube k m) ≤ volume (ball c r₂) := by
    have himgQ : e.symm '' TauCeti.dyadicCube k m = e ⁻¹' TauCeti.dyadicCube k m := by
      ext x; simp [e.symm_apply_eq]
    calc volume (TauCeti.dyadicCube k m) = volume (e.symm '' TauCeti.dyadicCube k m) := by
          rw [himgQ, hmp.measure_preimage
            (TauCeti.measurableSet_dyadicCube k m).nullMeasurableSet]
      _ ≤ volume (ball c r₂) := measure_mono hc_out
  have hS'_vol : volume (e.symm '' S) ≤ ENNReal.ofReal δ_q * volume (ball c r₂) := by
    have himgS : e.symm '' S = e ⁻¹' S := by ext x; simp [e.symm_apply_eq]
    rw [himgS, hmp.measure_preimage hSm.nullMeasurableSet]
    exact hS_vol.trans (mul_le_mul (ENNReal.ofReal_le_ofReal htq_le) hvol_Q_le zero_le zero_le)
  have hν_B₂ : aikawaMeas n E α (ball c r₂) ≤
      (D₀ : ℝ≥0∞) ^ m_q * aikawaMeas n E α (e.symm '' TauCeti.dyadicCube k m) :=
    ((measure_mono (ball_subset_ball (x := c) (show r₂ ≤ (2 : ℝ) ^ m_q * r₁ by
      rw [hr₂_eq]; exact mul_le_mul_of_nonneg_right (by linarith) hr₁.le))).trans
      (hν_doub_pow m_q c hr₁)).trans (mul_le_mul_right (measure_mono hc_in) _)
  rw [hνu_eq hSm, hνu_eq (TauCeti.measurableSet_dyadicCube k m)]
  refine (h_ed_q c hr₂ hSm' ((image_mono hSQ).trans hc_out) hS'_vol).trans
    ((mul_le_mul_right hν_B₂ _).trans ?_)
  rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_inv_of_pos (by positivity), ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_pow, mul_assoc (2⁻¹ : ℝ≥0∞),
    ENNReal.inv_mul_cancel (pow_ne_zero m_q (ENNReal.coe_ne_zero.mpr hD₀_pos.ne'))
      (ENNReal.pow_ne_top ENNReal.coe_ne_top), mul_one]

private lemma ball_subset_dyadicCube_grid {n : ℕ} (x : Euc n) {r : ℝ} (hr : 0 < r) :
    let e := eucPiEquiv n
    let L₁ := ‖(e : Euc n →L[ℝ] (Fin n → ℝ))‖ + 1
    ∃ (k : ℤ) (I : Finset (Fin n → ℤ)),
      (I.card : ℝ) ≤ (3 : ℝ) ^ n ∧ L₁ * r < (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * L₁ * r ∧
      (e '' ball x r ⊆ ⋃ m ∈ I, TauCeti.dyadicCube k m) ∧
      ∀ m ∈ I, ∀ a ∈ TauCeti.dyadicCube k m, dist a (e x) < 2 * (2 : ℝ) ^ k := by
  intro e L₁
  have hL₁ : 0 < L₁ := by dsimp [L₁]; positivity
  let k : ℤ := ⌊Real.logb 2 (L₁ * r)⌋ + 1
  have h2k_gt : L₁ * r < (2 : ℝ) ^ k := by
    have hk_gt : Real.logb 2 (L₁ * r) < (k : ℝ) := by
      dsimp only [k]; push_cast; exact Int.lt_floor_add_one _
    have h1 := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hk_gt
    rwa [Real.rpow_logb two_pos one_lt_two.ne' (by positivity), Real.rpow_intCast] at h1
  have h2k_le : (2 : ℝ) ^ k ≤ 2 * L₁ * r := by
    have hk_le : (k : ℝ) ≤ Real.logb 2 (L₁ * r) + 1 := by
      dsimp only [k]; push_cast; linarith [Int.floor_le (Real.logb 2 (L₁ * r))]
    have h1 := Real.rpow_le_rpow_of_exponent_le one_le_two hk_le
    rw [Real.rpow_intCast, Real.rpow_add two_pos,
      Real.rpow_logb two_pos one_lt_two.ne' (by positivity), Real.rpow_one] at h1
    linarith
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  let m₀ : Fin n → ℤ := TauCeti.dyadicIndex k (e x)
  let I : Finset (Fin n → ℤ) := Fintype.piFinset fun i ↦ ({m₀ i - 1, m₀ i, m₀ i + 1} : Finset ℤ)
  have hI_card : (I.card : ℝ) ≤ (3 : ℝ) ^ n := by
    have hc : I.card ≤ 3 ^ n :=
      calc I.card = ∏ i, ({m₀ i - 1, m₀ i, m₀ i + 1} : Finset ℤ).card := Fintype.card_piFinset _
        _ ≤ ∏ _i : Fin n, 3 := Finset.prod_le_prod fun i _ ↦
            (Finset.card_insert_le _ _).trans
              (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        _ = 3 ^ n := by simp
    exact_mod_cast hc
  have hB_cov : e '' ball x r ⊆ ⋃ m ∈ I, TauCeti.dyadicCube k m := by
    rintro _ ⟨z, hz, rfl⟩; let mz := TauCeti.dyadicIndex k (e z)
    refine mem_biUnion (Fintype.mem_piFinset.mpr fun i ↦ ?_)
      (TauCeti.mem_dyadicCube_dyadicIndex k (e z))
    have hdist_i : |e z i - e x i| < (2 : ℝ) ^ k := by
      have := (dist_pi_lt_iff h2k_pos).mp ((eucPiEquiv_lip n z x).trans_lt
        ((mul_lt_mul_of_pos_left (mem_ball.mp hz) hL₁).trans h2k_gt)) i
      rwa [Real.dist_eq] at this
    have hmz := TauCeti.mem_dyadicCube_dyadicIndex k (e z)
    have hm0 := TauCeti.mem_dyadicCube_dyadicIndex k (e x)
    simp only [TauCeti.dyadicCube_eq_pi, Set.mem_pi] at hmz hm0
    have hmzi := Set.mem_Ico.mp (hmz i (mem_univ i))
    have hm0i := Set.mem_Ico.mp (hm0 i (mem_univ i))
    have hlt_hi : mz i < m₀ i + 2 := by
      exact_mod_cast lt_of_mul_lt_mul_right (by linarith [(abs_lt.mp hdist_i).2] :
        (mz i : ℝ) * (2 : ℝ) ^ k < ((m₀ i : ℝ) + 2) * (2 : ℝ) ^ k) h2k_pos.le
    have hgt_lo : m₀ i - 2 < mz i := by
      exact_mod_cast lt_of_mul_lt_mul_right (by linarith [(abs_lt.mp hdist_i).1] :
        ((m₀ i : ℝ) - 2) * (2 : ℝ) ^ k < (mz i : ℝ) * (2 : ℝ) ^ k) h2k_pos.le
    dsimp only [mz] at hlt_hi hgt_lo
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  refine ⟨k, I, hI_card, h2k_gt, h2k_le, hB_cov, fun m hm a haQ ↦ ?_⟩
  rw [dist_pi_lt_iff (by positivity)]; intro i
  have hmi := (Fintype.mem_piFinset.mp hm) i
  have hm0 := TauCeti.mem_dyadicCube_dyadicIndex k (e x)
  simp only [TauCeti.dyadicCube_eq_pi, Set.mem_pi] at haQ hm0
  have hma := Set.mem_Ico.mp (haQ i (mem_univ i))
  have hm0i := Set.mem_Ico.mp (hm0 i (mem_univ i))
  have hdiff : |(m i : ℝ) - (m₀ i : ℝ)| ≤ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmi
    rcases hmi with h | h | h <;> rw [h] <;> push_cast <;> norm_num
  rw [Real.dist_eq, abs_lt]
  constructor <;>
    nlinarith [hma.1, hma.2, hm0i.1, hm0i.2, h2k_pos, (abs_le.mp hdiff).1, (abs_le.mp hdiff).2]

private lemma aikawaMeas_dyadicCube_le_ball {n : ℕ} {α : ℝ} {E : Set (Euc n)}
    {D₀ : ℝ≥0} {m_b : ℕ}
    (hm_b : 6 * (‖(eucPiEquiv n : Euc n →L[ℝ] (Fin n → ℝ))‖ + 1) *
      (‖((eucPiEquiv n).symm : (Fin n → ℝ) →L[ℝ] Euc n)‖ + 1) + 1 ≤ (2 : ℝ) ^ m_b)
    (hν_doub_pow : ∀ m : ℕ, ∀ (x : Euc n) {r : ℝ}, 0 < r →
      aikawaMeas n E α (ball x ((2 : ℝ) ^ m * r)) ≤
        (D₀ : ℝ≥0∞) ^ m * aikawaMeas n E α (ball x r))
    (x : Euc n) {r : ℝ} (hr : 0 < r) (k : ℤ) (m : Fin n → ℤ)
    (h2k_gt : (‖(eucPiEquiv n : Euc n →L[ℝ] (Fin n → ℝ))‖ + 1) * r < (2 : ℝ) ^ k)
    (h2k_le : (2 : ℝ) ^ k ≤ 2 * (‖(eucPiEquiv n : Euc n →L[ℝ] (Fin n → ℝ))‖ + 1) * r)
    (ha_dist : ∀ a ∈ TauCeti.dyadicCube k m, dist a (eucPiEquiv n x) < 2 * (2 : ℝ) ^ k) :
    let e := eucPiEquiv n
    volume (ball x r) ≤ ENNReal.ofReal ((2 : ℝ) ^ n) * volume (TauCeti.dyadicCube k m) ∧
    volume.withDensity (aikawaWeight E α ∘ e.symm) (TauCeti.dyadicCube k m) ≤
      (D₀ : ℝ≥0∞) ^ m_b * aikawaMeas n E α (ball x r) := by
  intro e
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin n)
  let L₁ := ‖(e : Euc n →L[ℝ] (Fin n → ℝ))‖ + 1
  let L₂ := ‖(e.symm : (Fin n → ℝ) →L[ℝ] Euc n)‖ + 1
  have hL₁ : 0 < L₁ := by dsimp [L₁]; positivity
  have hL₂ : 0 < L₂ := by dsimp [L₂]; positivity
  obtain ⟨a, haQ, hc_in, hc_out⟩ := dyadicCube_sandwich_balls (n := n) k m
  let c := e.symm a; let r₁ := (2 : ℝ) ^ k / (2 * L₁)
  have hvol_B_le : volume (ball x r) ≤
      ENNReal.ofReal ((2 : ℝ) ^ n) * volume (TauCeti.dyadicCube k m) := by
    have himgQ : e.symm '' TauCeti.dyadicCube k m = e ⁻¹' TauCeti.dyadicCube k m := by
      ext y; simp [e.symm_apply_eq]
    calc volume (ball x r) = volume (ball c r) := by
          rw [Measure.addHaar_ball_center volume x, Measure.addHaar_ball_center volume c]
      _ ≤ volume (ball c (2 * r₁)) :=
          measure_mono (ball_subset_ball (by
            dsimp only [r₁]
            rw [show 2 * ((2 : ℝ) ^ k / (2 * L₁)) = (2 : ℝ) ^ k / L₁ by field_simp [hL₁.ne'],
              le_div_iff₀ hL₁, mul_comm]
            exact h2k_gt.le))
      _ = ENNReal.ofReal ((2 : ℝ) ^ n) * volume (ball c r₁) :=
          euclidean_volume_ball_mul c c two_pos
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n) * volume (e.symm '' TauCeti.dyadicCube k m) :=
          mul_le_mul_right (measure_mono hc_in) _
      _ = ENNReal.ofReal ((2 : ℝ) ^ n) * volume (TauCeti.dyadicCube k m) := by
          rw [himgQ, hmp.measure_preimage
            (TauCeti.measurableSet_dyadicCube k m).nullMeasurableSet]
  have hνQ_le : volume.withDensity (aikawaWeight E α ∘ e.symm) (TauCeti.dyadicCube k m) ≤
      (D₀ : ℝ≥0∞) ^ m_b * aikawaMeas n E α (ball x r) := by
    have himgQ : e.symm '' TauCeti.dyadicCube k m = e ⁻¹' TauCeti.dyadicCube k m := by
      ext y; simp [e.symm_apply_eq]
    have hνu_Q : volume.withDensity (aikawaWeight E α ∘ e.symm) (TauCeti.dyadicCube k m) =
        aikawaMeas n E α (e.symm '' TauCeti.dyadicCube k m) := by
      rw [himgQ, withDensity_apply _ (TauCeti.measurableSet_dyadicCube k m),
        withDensity_apply _
          ((TauCeti.measurableSet_dyadicCube k m).preimage e.continuous.measurable),
        ← hmp.setLIntegral_comp_preimage_emb e.toHomeomorph.isOpenEmbedding.measurableEmbedding
          (aikawaWeight E α ∘ e.symm) (TauCeti.dyadicCube k m)]
      exact setLIntegral_congr_fun
        ((TauCeti.measurableSet_dyadicCube k m).preimage e.continuous.measurable) fun _ _ ↦ by simp
    rw [hνu_Q]
    have ha_ex := ha_dist a haQ
    have hQ_sub_B : e.symm '' TauCeti.dyadicCube k m ⊆ ball x ((2 : ℝ) ^ m_b * r) :=
      hc_out.trans fun y hy ↦ by
        rw [mem_ball] at hy ⊢
        have hax : dist (e.symm a) x < 2 * L₂ * (2 : ℝ) ^ k := by
          calc dist (e.symm a) x = dist (e.symm a) (e.symm (e x)) := by rw [e.symm_apply_apply]
            _ ≤ L₂ * dist a (e x) := eucPiEquiv_symm_lip n a (e x)
            _ < L₂ * (2 * (2 : ℝ) ^ k) := mul_lt_mul_of_pos_left ha_ex hL₂
            _ = 2 * L₂ * (2 : ℝ) ^ k := by ring
        have h3L : 3 * L₂ * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ m_b * r := by
          nlinarith [mul_le_mul_of_nonneg_left h2k_le (show 0 ≤ 3 * L₂ by positivity)]
        linarith [dist_triangle y (e.symm a) x]
    exact (measure_mono hQ_sub_B).trans (hν_doub_pow m_b x hr)
  exact ⟨hvol_B_le, hνQ_le⟩

private lemma aikawaMeas_dyadicCube_slice_bound {n : ℕ} {α t_q q_vol η : ℝ}
    (ht_q_pos : 0 < t_q) (hq_pos : 0 < q_vol) (hη_pos : 0 < η)
    (htq_rpow_η : t_q ^ η = 2⁻¹) {j j₀ : ℕ} (hj₀_prod : (2 : ℝ) ^ n * t_q ^ j₀ ≤ 1)
    (hq_gt : t_q ^ (j + 1) < q_vol) (hq_le : q_vol ≤ t_q ^ j)
    {E : Set (Euc n)} {D₀ : ℝ≥0} {m_b : ℕ}
    (hm_b : 6 * (‖(eucPiEquiv n : Euc n →L[ℝ] (Fin n → ℝ))‖ + 1) *
      (‖((eucPiEquiv n).symm : (Fin n → ℝ) →L[ℝ] Euc n)‖ + 1) + 1 ≤ (2 : ℝ) ^ m_b)
    (hν_doub_pow : ∀ m : ℕ, ∀ (x : Euc n) {r : ℝ}, 0 < r →
      aikawaMeas n E α (ball x ((2 : ℝ) ^ m * r)) ≤
        (D₀ : ℝ≥0∞) ^ m * aikawaMeas n E α (ball x r))
    (hcube_pow : ∀ (j : ℕ) (k₀ : ℤ) (m₀ : Fin n → ℤ) {S : Set (Fin n → ℝ)}, MeasurableSet S →
      S ⊆ TauCeti.dyadicCube k₀ m₀ →
      volume S ≤ ENNReal.ofReal (t_q ^ j) * volume (TauCeti.dyadicCube k₀ m₀) →
      volume.withDensity (aikawaWeight E α ∘ (eucPiEquiv n).symm) S ≤
        (2⁻¹ : ℝ≥0∞) ^ j * volume.withDensity (aikawaWeight E α ∘ (eucPiEquiv n).symm)
          (TauCeti.dyadicCube k₀ m₀))
    (x : Euc n) {r : ℝ} (hr : 0 < r) {S : Set (Euc n)} (hSm : MeasurableSet S)
    (hS_eq_q : volume S = ENNReal.ofReal q_vol * volume (ball x r))
    (k : ℤ) (m : Fin n → ℤ)
    (h2k_gt : (‖(eucPiEquiv n : Euc n →L[ℝ] (Fin n → ℝ))‖ + 1) * r < (2 : ℝ) ^ k)
    (h2k_le : (2 : ℝ) ^ k ≤ 2 * (‖(eucPiEquiv n : Euc n →L[ℝ] (Fin n → ℝ))‖ + 1) * r)
    (ha_dist : ∀ a ∈ TauCeti.dyadicCube k m, dist a (eucPiEquiv n x) < 2 * (2 : ℝ) ^ k) :
    let e := eucPiEquiv n
    volume.withDensity (aikawaWeight E α ∘ e.symm) ((e '' S) ∩ TauCeti.dyadicCube k m) ≤
      ENNReal.ofReal ((D₀ : ℝ) ^ m_b * (2 : ℝ) ^ (j₀ + 1) * q_vol ^ η) *
        aikawaMeas n E α (ball x r) := by
  intro e
  let ν_u := volume.withDensity (aikawaWeight E α ∘ e.symm)
  obtain ⟨hvol_B_le, hνQ_le⟩ :=
    aikawaMeas_dyadicCube_le_ball hm_b hν_doub_pow x hr k m h2k_gt h2k_le ha_dist
  have hSm_e : MeasurableSet (e '' S) := by
    rw [show e '' S = e.symm ⁻¹' S by
      ext y; exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz,
        fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩]
    exact hSm.preimage e.symm.continuous.measurable
  have hvol_eS : volume (e '' S) = volume S := by
    rw [show e '' S = e.symm ⁻¹' S by
      ext y; exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz,
        fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩]
    exact (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hSm.nullMeasurableSet
  have hpow_eta : ((2 : ℝ)⁻¹) ^ (j + 1) ≤ q_vol ^ η :=
    calc ((2 : ℝ)⁻¹) ^ (j + 1) = (t_q ^ (j + 1)) ^ η := by
          rw [← htq_rpow_η, ← Real.rpow_natCast, ← Real.rpow_mul ht_q_pos.le,
            mul_comm, Real.rpow_mul ht_q_pos.le, Real.rpow_natCast]
      _ ≤ q_vol ^ η := Real.rpow_le_rpow (pow_nonneg ht_q_pos.le _) hq_gt.le hη_pos.le
  have hslice_le : ν_u ((e '' S) ∩ TauCeti.dyadicCube k m) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (j₀ + 1) * q_vol ^ η) * ν_u (TauCeti.dyadicCube k m) := by
    by_cases hj : j < j₀
    · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j₀ + 1) * q_vol ^ η := by
        have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (j₀ + 1) * ((2 : ℝ)⁻¹) ^ (j + 1) := by
          rw [inv_pow, ← div_eq_mul_inv, one_le_div (pow_pos two_pos _)]
          exact pow_le_pow_right₀ one_le_two (by omega)
        exact h2pow.trans (mul_le_mul_of_nonneg_left hpow_eta (by positivity))
      exact (measure_mono inter_subset_right).trans
        (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr h1))
    · push Not at hj
      have hvol_slice : volume ((e '' S) ∩ TauCeti.dyadicCube k m) ≤
          ENNReal.ofReal (t_q ^ (j - j₀)) * volume (TauCeti.dyadicCube k m) := by
        calc volume ((e '' S) ∩ TauCeti.dyadicCube k m) ≤ volume (e '' S) :=
              measure_mono inter_subset_left
          _ = ENNReal.ofReal q_vol * volume (ball x r) := by rw [hvol_eS, hS_eq_q]
          _ ≤ ENNReal.ofReal (t_q ^ j) *
                (ENNReal.ofReal ((2 : ℝ) ^ n) * volume (TauCeti.dyadicCube k m)) :=
              mul_le_mul (ENNReal.ofReal_le_ofReal hq_le) hvol_B_le zero_le zero_le
          _ = ENNReal.ofReal ((2 : ℝ) ^ n * t_q ^ j) * volume (TauCeti.dyadicCube k m) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg ht_q_pos.le _), mul_comm (t_q ^ j)]
          _ ≤ ENNReal.ofReal (t_q ^ (j - j₀)) * volume (TauCeti.dyadicCube k m) := by
              refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
              have hsplit_j : (2 : ℝ) ^ n * t_q ^ j =
                  ((2 : ℝ) ^ n * t_q ^ j₀) * t_q ^ (j - j₀) := by
                rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
              rw [hsplit_j]; exact mul_le_of_le_one_left (pow_nonneg ht_q_pos.le _) hj₀_prod
      refine (hcube_pow (j - j₀) k m
        (hSm_e.inter (TauCeti.measurableSet_dyadicCube k m)) inter_subset_right
        hvol_slice).trans (mul_le_mul_left ?_ _)
      rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) by
        rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_pow (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2eq : ((2 : ℝ)⁻¹) ^ (j - j₀) = (2 : ℝ) ^ (j₀ + 1) * ((2 : ℝ)⁻¹) ^ (j + 1) := by
        rw [inv_pow, inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero (j + 1) two_ne_zero),
          inv_mul_eq_iff_eq_mul₀ (pow_ne_zero (j - j₀) two_ne_zero), ← pow_add,
          show j - j₀ + (j₀ + 1) = j + 1 by omega]
      rw [h2eq]; exact mul_le_mul_of_nonneg_left hpow_eta (by positivity)
  calc ν_u ((e '' S) ∩ TauCeti.dyadicCube k m)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (j₀ + 1) * q_vol ^ η) * ν_u (TauCeti.dyadicCube k m) :=
        hslice_le
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (j₀ + 1) * q_vol ^ η) *
          ((D₀ : ℝ≥0∞) ^ m_b * aikawaMeas n E α (ball x r)) := mul_le_mul_right hνQ_le _
    _ = ENNReal.ofReal ((D₀ : ℝ) ^ m_b * (2 : ℝ) ^ (j₀ + 1) * q_vol ^ η) *
          aikawaMeas n E α (ball x r) := by
        have hD : (D₀ : ℝ≥0∞) ^ m_b = ENNReal.ofReal ((D₀ : ℝ) ^ m_b) := by
          rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
        rw [← mul_assoc, hD, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

private lemma selfAikawaConditionB_subset_bound {n : ℕ}
    {α t_q η : ℝ} (ht_q_pos : 0 < t_q) (ht_q_lt1 : t_q < 1) (hη_pos : 0 < η)
    (htq_rpow_η : t_q ^ η = 2⁻¹) {j₀ : ℕ} (hj₀_prod : (2 : ℝ) ^ n * t_q ^ j₀ ≤ 1)
    {E : Set (Euc n)} {D₀ : ℝ≥0} {m_b : ℕ}
    (hm_b : 6 * (‖(eucPiEquiv n : Euc n →L[ℝ] (Fin n → ℝ))‖ + 1) *
      (‖((eucPiEquiv n).symm : (Fin n → ℝ) →L[ℝ] Euc n)‖ + 1) + 1 ≤ (2 : ℝ) ^ m_b)
    (hν_doub_pow : ∀ m : ℕ, ∀ (x : Euc n) {r : ℝ}, 0 < r →
      aikawaMeas n E α (ball x ((2 : ℝ) ^ m * r)) ≤
        (D₀ : ℝ≥0∞) ^ m * aikawaMeas n E α (ball x r))
    (hcube_pow : ∀ (j : ℕ) (k₀ : ℤ) (m₀ : Fin n → ℤ) {S : Set (Fin n → ℝ)}, MeasurableSet S →
      S ⊆ TauCeti.dyadicCube k₀ m₀ →
      volume S ≤ ENNReal.ofReal (t_q ^ j) * volume (TauCeti.dyadicCube k₀ m₀) →
      volume.withDensity (aikawaWeight E α ∘ (eucPiEquiv n).symm) S ≤
        (2⁻¹ : ℝ≥0∞) ^ j * volume.withDensity (aikawaWeight E α ∘ (eucPiEquiv n).symm)
          (TauCeti.dyadicCube k₀ m₀))
    (x : Euc n) {r : ℝ} (hr : 0 < r) {S : Set (Euc n)}
    (hSm : MeasurableSet S) (hSB : S ⊆ ball x r) :
    let C_sub : ℝ≥0 := ⟨(3 : ℝ) ^ n * (D₀ : ℝ) ^ m_b * (2 : ℝ) ^ (j₀ + 1), by positivity⟩
    aikawaMeas n E α S / aikawaMeas n E α (ball x r) ≤
      (C_sub : ℝ≥0∞) * (volume S / volume (ball x r)) ^ η := by
  intro C_sub
  let e := eucPiEquiv n
  let ν_u := volume.withDensity (aikawaWeight E α ∘ e.symm)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin n)
  by_cases hS0 : volume S = 0
  · have hνS0 : aikawaMeas n E α S = 0 := by
      rw [withDensity_apply _ hSm]; exact setLIntegral_measure_zero _ _ hS0
    rw [hνS0, ENNReal.zero_div]; exact zero_le
  · have hB_pos := measure_ball_pos volume x hr
    have hB_top : volume (ball x r) ≠ ∞ := measure_ball_lt_top.ne
    let q_vol : ℝ := (volume S / volume (ball x r)).toReal
    have hdiv_ne_top : volume S / volume (ball x r) ≠ ∞ :=
      ENNReal.div_ne_top (ne_top_of_le_ne_top hB_top (measure_mono hSB)) hB_pos.ne'
    have hq_pos : 0 < q_vol :=
      ENNReal.toReal_pos (ENNReal.div_pos hS0 hB_top).ne' hdiv_ne_top
    have hq_le1 : q_vol ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (ENNReal.ofReal_one.symm ▸ ENNReal.div_le_of_le_mul ((measure_mono hSB).trans_eq
        (one_mul _).symm))
    have hq_ofReal : ENNReal.ofReal q_vol = volume S / volume (ball x r) :=
      ENNReal.ofReal_toReal hdiv_ne_top
    have hS_eq_q : volume S = ENNReal.ofReal q_vol * volume (ball x r) := by
      rw [hq_ofReal, ENNReal.div_mul_cancel hB_pos.ne' hB_top]
    have htinv_gt1 : 1 < t_q⁻¹ := (one_lt_inv₀ ht_q_pos).mpr ht_q_lt1
    let j : ℕ := ⌊Real.logb (t_q⁻¹) (q_vol⁻¹)⌋₊
    have hq_gt : t_q ^ (j + 1) < q_vol := by
      have h1 := Real.rpow_lt_rpow_of_exponent_lt htinv_gt1
        (Nat.lt_floor_add_one (Real.logb (t_q⁻¹) (q_vol⁻¹)))
      rw [Real.rpow_logb (zero_lt_one.trans htinv_gt1) htinv_gt1.ne' (inv_pos.mpr hq_pos),
        ← Nat.cast_add_one, Real.rpow_natCast, inv_pow] at h1
      exact (inv_lt_inv₀ hq_pos (pow_pos ht_q_pos _)).mp h1
    have hq_le : q_vol ≤ t_q ^ j := by
      have hlog_nonneg : 0 ≤ Real.logb (t_q⁻¹) (q_vol⁻¹) :=
        Real.logb_nonneg htinv_gt1 ((one_le_inv₀ hq_pos).mpr hq_le1)
      have h1 := Real.rpow_le_rpow_of_exponent_le htinv_gt1.le (Nat.floor_le hlog_nonneg)
      rw [Real.rpow_logb (zero_lt_one.trans htinv_gt1) htinv_gt1.ne' (inv_pos.mpr hq_pos),
        Real.rpow_natCast, inv_pow] at h1
      exact (inv_le_inv₀ (pow_pos ht_q_pos _) hq_pos).mp h1
    obtain ⟨k, I, hI_card, h2k_gt, h2k_le, hB_cov, ha_dist⟩ := ball_subset_dyadicCube_grid x hr
    have hSm_e : MeasurableSet (e '' S) := by
      rw [show e '' S = e.symm ⁻¹' S by
        ext y; exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz,
          fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩]
      exact hSm.preimage e.symm.continuous.measurable
    have hm_bound : ∀ m ∈ I,
        ν_u ((e '' S) ∩ TauCeti.dyadicCube k m) ≤
          ENNReal.ofReal ((D₀ : ℝ) ^ m_b * (2 : ℝ) ^ (j₀ + 1) * q_vol ^ η) *
            aikawaMeas n E α (ball x r) := fun m hm ↦
      aikawaMeas_dyadicCube_slice_bound ht_q_pos hq_pos hη_pos htq_rpow_η hj₀_prod hq_gt hq_le
        hm_b hν_doub_pow hcube_pow x hr hSm hS_eq_q k m h2k_gt h2k_le (ha_dist m hm)
    have hνu_eS : ν_u (e '' S) = aikawaMeas n E α S := by
      have himg2 : S = e ⁻¹' (e '' S) := by ext y; simp
      rw [withDensity_apply _ hSm_e, withDensity_apply _ hSm,
        ← hmp.setLIntegral_comp_preimage_emb e.toHomeomorph.isOpenEmbedding.measurableEmbedding
          (aikawaWeight E α ∘ e.symm) (e '' S), ← himg2]
      exact setLIntegral_congr_fun hSm fun _ _ ↦ by simp
    have hcov_S : e '' S ⊆ ⋃ m ∈ I, (e '' S) ∩ TauCeti.dyadicCube k m := fun y hy ↦ by
      obtain ⟨m, hm, hym⟩ := mem_iUnion₂.mp (hB_cov (image_mono hSB hy))
      exact mem_iUnion₂.mpr ⟨m, hm, hy, hym⟩
    have htot_S : aikawaMeas n E α S ≤
        (C_sub : ℝ≥0∞) * (volume S / volume (ball x r)) ^ η * aikawaMeas n E α (ball x r) := by
      calc aikawaMeas n E α S = ν_u (e '' S) := hνu_eS.symm
        _ ≤ ∑ m ∈ I, ν_u ((e '' S) ∩ TauCeti.dyadicCube k m) :=
            (measure_mono hcov_S).trans (measure_biUnion_finset_le I _)
        _ ≤ ∑ _m ∈ I, ENNReal.ofReal ((D₀ : ℝ) ^ m_b * (2 : ℝ) ^ (j₀ + 1) * q_vol ^ η) *
              aikawaMeas n E α (ball x r) := Finset.sum_le_sum hm_bound
        _ = (I.card : ℝ≥0∞) *
              (ENNReal.ofReal ((D₀ : ℝ) ^ m_b * (2 : ℝ) ^ (j₀ + 1) * q_vol ^ η) *
                aikawaMeas n E α (ball x r)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_sub : ℝ≥0∞) * (volume S / volume (ball x r)) ^ η * aikawaMeas n E α (ball x r) := by
            rw [← ENNReal.ofReal_natCast, ← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← hq_ofReal, ENNReal.ofReal_rpow_of_pos hq_pos, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_mul (NNReal.coe_nonneg C_sub)]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            change _ ≤ (3 : ℝ) ^ n * (D₀ : ℝ) ^ m_b * (2 : ℝ) ^ (j₀ + 1) * q_vol ^ η
            nlinarith [hI_card,
              show (0 : ℝ) ≤ (D₀ : ℝ) ^ m_b * (2 : ℝ) ^ (j₀ + 1) * q_vol ^ η by positivity]
    exact ENNReal.div_le_of_le_mul htot_S

private lemma selfAikawaConditionB_isMuckenhouptInfty {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    {E : Set (Euc n)} (hE : E.Nonempty) (hcl_null : volume (closure E) = 0)
    (hν_fin : ∀ (x : Euc n) {r : ℝ}, 0 < r → aikawaMeas n E α (ball x r) < ∞)
    (hB : SelfAikawaConditionB n E α) :
    IsMuckenhouptInfty volume (aikawaWeight E α) := by
  have h_ed := selfAikawaConditionB_epsDelta hα hE hB
  obtain ⟨D₀, hD₀_pos, hν_doub_pow⟩ :=
    aikawaMeas_doubling_of_epsDelta hν_fin (h_ed (2⁻¹ : ℝ) (by norm_num))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e := eucPiEquiv n
  let L₁ : ℝ := ‖(e : Euc n →L[ℝ] (Fin n → ℝ))‖ + 1
  let L₂ : ℝ := ‖(e.symm : (Fin n → ℝ) →L[ℝ] Euc n)‖ + 1
  obtain ⟨m_q, hm_q⟩ :=
    (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) (2 * L₁ * L₂ + 1)).exists
  obtain ⟨m_b, hm_b⟩ :=
    (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) (6 * L₁ * L₂ + 1)).exists
  obtain ⟨δ_q, hδ_q, h_ed_q⟩ := h_ed ((2 : ℝ)⁻¹ * ((D₀ : ℝ) ^ m_q)⁻¹) (by positivity)
  let t_q : ℝ := min ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n) (δ_q / (2 : ℝ) ^ n)
  have ht_q_pos : 0 < t_q := by dsimp [t_q]; positivity
  have ht_q2n_lt1 : t_q * (2 : ℝ) ^ n < 1 := by
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_lt ?_
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]; norm_num
  have ht_q_lt1 : t_q < 1 := lt_of_le_of_lt (le_mul_of_one_le_right ht_q_pos.le
    (one_le_pow₀ one_le_two)) ht_q2n_lt1
  have htq_le : t_q * (2 : ℝ) ^ n ≤ δ_q :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  have hνu_null : ∀ {A : Set (Fin n → ℝ)}, MeasurableSet A → volume A = 0 →
      volume.withDensity (aikawaWeight E α ∘ e.symm) A = 0 := fun hA h0 ↦ by
    rw [withDensity_apply _ hA]; exact setLIntegral_measure_zero _ _ h0
  have hcube_step := aikawaMeas_dyadicCube_step hD₀_pos hm_q htq_le hν_doub_pow h_ed_q
  have hcube_pow := dyadic_good_lambda_decay ht_q_pos ht_q_lt1 ht_q2n_lt1 hνu_null hcube_step
  have htinv_gt1 : 1 < t_q⁻¹ := (one_lt_inv₀ ht_q_pos).mpr ht_q_lt1
  obtain ⟨j₀, hj₀⟩ :=
    (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt htinv_gt1) ((2 : ℝ) ^ n)).exists
  have hj₀_prod : (2 : ℝ) ^ n * t_q ^ j₀ ≤ 1 := by
    rw [← inv_inv (t_q ^ j₀), ← inv_pow, ← div_eq_mul_inv]
    exact (div_le_one (pow_pos (zero_lt_one.trans htinv_gt1) j₀)).mpr hj₀
  let η : ℝ := Real.log 2 / Real.log (t_q⁻¹)
  have hη_pos : 0 < η := div_pos (Real.log_pos one_lt_two) (Real.log_pos htinv_gt1)
  have htq_rpow_η : t_q ^ η = 2⁻¹ := by
    have h1 : (t_q⁻¹) ^ η = 2 := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans htinv_gt1)]
      dsimp [η]; rw [mul_div_cancel₀ _ (Real.log_pos htinv_gt1).ne', Real.exp_log two_pos]
    rw [← inv_inv t_q, Real.inv_rpow (zero_lt_one.trans htinv_gt1).le, h1]
  let C_sub : ℝ≥0 := ⟨(3 : ℝ) ^ n * (D₀ : ℝ) ^ m_b * (2 : ℝ) ^ (j₀ + 1), by positivity⟩
  refine MeasureTheory.isMuckenhouptInfty_of_subset_bound
    (aikawaWeight_measurable E α).aemeasurable
    (aikawaWeight_ae_pos_lt_top hα.le hE hcl_null) hν_fin (C := C_sub) hη_pos ?_
  intro x r hr S hSm hSB
  exact selfAikawaConditionB_subset_bound ht_q_pos ht_q_lt1 hη_pos htq_rpow_η hj₀_prod hm_b
    hν_doub_pow hcube_pow x hr hSm hSB

/-- Converse implication `(B) → (A)` of the Euclidean self-Aikawa characterization: if `E ⊂ ℝ^n` is
nonempty and uniformly porous (`Metric.IsUniformlyPorous`), `dist(·, E) ^ (-α)` is locally
integrable, and `E` satisfies `SelfAikawaConditionB n E α` for `0 ≤ α < n`, then `E` satisfies the
lower Aikawa condition with exponent `α`. -/
theorem self_aikawa_converse {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hαn : α < n)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : E.Nonempty)
    (hpor : Metric.IsUniformlyPorous E)
    (hloc : LocallyIntegrable (fun y ↦ Metric.infDist y E ^ (-α)) volume)
    (hB : SelfAikawaConditionB n E α) :
    SatisfiesLowerAikawa volume E α := by
  rcases eq_or_lt_of_le hα0 with rfl | hα
  · exact satisfiesLowerAikawa_zero volume E
  · have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hαn; linarith
    have hcl_null := measure_closure_eq_zero_of_isUniformlyPorous hpor
    have hν_fin : ∀ (x : Euc n) {r : ℝ}, 0 < r → aikawaMeas n E α (ball x r) < ∞ := by
      intro x r _; rw [withDensity_apply _ measurableSet_ball]
      have hae_w : aikawaWeight E α =ᵐ[volume.restrict (ball x r)]
          fun y ↦ ENNReal.ofReal (infDist y E ^ (-α)) := by
        filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hcl_null)] with y hy
        exact aikawaWeight_eq_ofReal ((infDist_pos_iff_notMem_closure hE).mp hy)
      have hae_enorm : (fun y ↦ ‖infDist y E ^ (-α)‖ₑ) =ᵐ[volume.restrict (ball x r)]
          fun y ↦ ENNReal.ofReal (infDist y E ^ (-α)) :=
        .of_forall fun _ ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg infDist_nonneg _)
      rw [lintegral_congr_ae hae_w, ← lintegral_congr_ae hae_enorm]
      exact ((hloc.integrableOn_isCompact (isCompact_closedBall x r)).mono_set
        ball_subset_closedBall).2
    obtain ⟨p, hp, hAp⟩ := isMuckenhouptInfty_iff.mp
      (selfAikawaConditionB_isMuckenhouptInfty hn hα hE hcl_null hν_fin hB)
    obtain ⟨c_p, hc_p, hpor_ball⟩ := (isUniformlyPorous_iff_forall_ball E).mp hpor
    have hp1 := sub_pos.mpr hp
    have hK_fin : muckenhouptConst volume p (aikawaWeight E α) < ∞ :=
      (isMuckenhouptWeight_iff.mp hAp).2.2
    let c₀ := ((c_p / 2) ^ n * (c_p / 2) ^ (α / (p - 1))) ^ (p - 1)
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
    let C_aik := (muckenhouptConst volume p (aikawaWeight E α)).toReal / c₀ + 1
    refine ⟨C_aik, by dsimp [C_aik]; positivity, fun z _ R hR _ ↦ ?_⟩
    have : Nonempty E := hE.to_subtype; obtain ⟨y₀, hy₀⟩ := hpor_ball z hR
    let r' := c_p * R / 2; have hr'_pos : 0 < r' := by dsimp [r']; positivity
    have hB'_sub : ball y₀ r' ⊆ ball z R := fun y hy ↦
      (hy₀ (ball_subset_ball (by dsimp [r']; linarith [mul_pos hc_p hR]) hy)).1
    have hpt_inv : ∀ y ∈ ball y₀ r',
        ENNReal.ofReal (r' ^ (α / (p - 1))) ≤ aikawaWeight E α y ^ (-(1 / (p - 1))) :=
      fun y hy ↦ by
        have hd_ge : r' ≤ infDist y E := by
          rw [infDist_eq_iInf]; refine le_ciInf fun e ↦ ?_
          have h1 : c_p * R ≤ dist y₀ e.1 := not_lt.mp fun hlt ↦
            (hy₀ (mem_ball.mpr (by simpa [dist_comm] using hlt))).2 e.2
          have h2 := mem_ball.mp hy; dsimp [r'] at h2 ⊢
          linarith [dist_triangle y₀ y e.1, dist_comm y₀ y]
        have heq2 : ENNReal.ofReal (r' ^ (-α)) ^ (-(1 / (p - 1))) =
            ENNReal.ofReal (r' ^ (α / (p - 1))) := by
          rw [ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr'_pos _),
            ← Real.rpow_mul hr'_pos.le,
            ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr'_pos _)]
          congr 1; rw [← Real.rpow_neg hr'_pos.le]; congr 1; field_simp [hp1.ne']
        rw [← heq2, ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr
          (ENNReal.rpow_le_rpow (aikawaWeight_le_ofReal hr'_pos hd_ge hα.le) (by positivity))
    have hvol_B' : volume (ball y₀ r') = ENNReal.ofReal ((c_p / 2) ^ n) * volume (ball z R) := by
      rw [show r' = (c_p / 2) * R by dsimp [r']; ring]
      exact euclidean_volume_ball_mul y₀ z (by positivity)
    have hdual_ge : ENNReal.ofReal (c₀ * R ^ α) ≤
        (⨍⁻ y in ball z R, aikawaWeight E α y ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) := by
      have havg_ge : ENNReal.ofReal ((c_p / 2) ^ n * r' ^ (α / (p - 1))) ≤
          ⨍⁻ y in ball z R, aikawaWeight E α y ^ (-(1 / (p - 1))) ∂volume := by
        rw [setLAverage_eq, ENNReal.le_div_iff_mul_le (.inl (measure_ball_pos volume z hR).ne')
          (.inl measure_ball_lt_top.ne), ENNReal.ofReal_mul (by positivity), mul_right_comm,
          ← hvol_B', mul_comm, ← setLIntegral_const]
        exact (setLIntegral_mono' measurableSet_ball hpt_inv).trans (lintegral_mono_set hB'_sub)
      calc ENNReal.ofReal (c₀ * R ^ α)
        _ = ENNReal.ofReal ((c_p / 2) ^ n * r' ^ (α / (p - 1))) ^ (p - 1) := by
            rw [ENNReal.ofReal_rpow_of_pos (by positivity)]; congr 1
            rw [show r' = (c_p / 2) * R by dsimp [r']; ring,
              Real.mul_rpow (by positivity) hR.le,
              Real.mul_rpow (pow_nonneg (by positivity) n) (by positivity),
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR.le,
              div_mul_cancel₀ _ hp1.ne']
            dsimp [c₀]; rw [show (c_p / 2) ^ n * (c_p / 2) ^ (α / (p - 1)) =
              (c_p / 2) ^ (α / (p - 1)) * (c_p / 2) ^ n by ring,
              Real.mul_rpow (by positivity) (by positivity)]; ring
        _ ≤ (⨍⁻ y in ball z R, aikawaWeight E α y ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) :=
            ENNReal.rpow_le_rpow havg_ge hp1.le
    have hcR_pos : 0 < c₀ * R ^ α := mul_pos hc₀_pos (Real.rpow_pos_of_pos hR α)
    calc ⨍⁻ y in ball z R, aikawaWeight E α y ∂volume
      _ ≤ muckenhouptConst volume p (aikawaWeight E α) * (ENNReal.ofReal (c₀ * R ^ α))⁻¹ := by
          rw [← mul_one (⨍⁻ y in ball z R, aikawaWeight E α y ∂volume),
            ← ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hcR_pos).ne' ENNReal.ofReal_ne_top,
            ← mul_assoc]
          exact mul_le_mul_left ((mul_le_mul_right hdual_ge _).trans
            (mul_rpow_setLAverage_le_muckenhouptConst volume p (aikawaWeight E α) z hR)) _
      _ ≤ ENNReal.ofReal (C_aik * R ^ (-α)) := by
          rw [← ENNReal.ofReal_toReal hK_fin.ne, ← ENNReal.ofReal_inv_of_pos hcR_pos,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show (muckenhouptConst volume p (aikawaWeight E α)).toReal * (c₀ * R ^ α)⁻¹ =
              ((muckenhouptConst volume p (aikawaWeight E α)).toReal / c₀) * R ^ (-α) by
            rw [Real.rpow_neg hR.le]; field_simp [hc₀_pos.ne']]
          dsimp [C_aik]; nlinarith [Real.rpow_nonneg hR.le (-α)]

section ConcreteExamples

private lemma lintegral_ball_zero_rpow_neg_half (R : ℝ) (hR : 0 < R) :
    (∫⁻ t in Metric.ball (0 : ℝ) R, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)))) =
      ENNReal.ofReal (4 * R ^ (1 / 2 : ℝ)) := by
  have hsplit : Metric.ball (0 : ℝ) R = Ioo (-R) 0 ∪ ({0} ∪ Ioo 0 R) := by
    ext t; simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt, mem_union,
      mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact Or.inl ⟨h1, ht⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨ht, h2⟩)
    · rintro (⟨h1, h2⟩ | rfl | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hint_Ioo : (∫⁻ t in Ioo (0 : ℝ) R, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)))) =
      ENNReal.ofReal (2 * R ^ (1 / 2 : ℝ)) := by
    have hi : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hi_Ioc : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Ioc 0 R) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hi
    have h_val : (∫ t in Ioc (0 : ℝ) R, t ^ (-(1 / 2 : ℝ))) = 2 * R ^ (1 / 2 : ℝ) := by
      rw [← intervalIntegral.integral_of_le hR.le,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
      have hhalf : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [hhalf, Real.zero_rpow (by norm_num), sub_zero]
      ring
    have h_ofReal : (∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)))) =
        ENNReal.ofReal (∫ t in Ioc (0 : ℝ) R, t ^ (-(1 / 2 : ℝ))) :=
      (ofReal_integral_eq_lintegral_ofReal hi_Ioc
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          Real.rpow_nonneg ht.1.le _)).symm
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [abs_of_pos ht.1],
      h_ofReal, h_val]
  have hint_Ioo_neg : (∫⁻ t in Ioo (-R) 0, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)))) =
      ENNReal.ofReal (2 * R ^ (1 / 2 : ℝ)) := by
    have hi0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hi_neg : IntervalIntegrable (fun t : ℝ ↦ (-t) ^ (-(1 / 2 : ℝ))) volume (-R) 0 := by
      simpa using ((IntervalIntegrable.iff_comp_neg (a := 0) (b := R)
        (eNorm_ne_top)).mp hi0).symm
    have hi_Ioc : IntegrableOn (fun t : ℝ ↦ (-t) ^ (-(1 / 2 : ℝ))) (Ioc (-R) 0) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hi_neg
    have h_val : (∫ t in Ioc (-R) 0, (-t) ^ (-(1 / 2 : ℝ))) = 2 * R ^ (1 / 2 : ℝ) := by
      rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ 0),
        intervalIntegral.integral_comp_neg (a := -R) (b := 0)
          (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))]
      simp only [neg_zero, neg_neg]
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
      have hhalf : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [hhalf, Real.zero_rpow (by norm_num), sub_zero]
      ring
    have h_ofReal : (∫⁻ t in Ioc (-R) 0, ENNReal.ofReal ((-t) ^ (-(1 / 2 : ℝ)))) =
        ENNReal.ofReal (∫ t in Ioc (-R) 0, (-t) ^ (-(1 / 2 : ℝ))) :=
      (ofReal_integral_eq_lintegral_ofReal hi_Ioc
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          Real.rpow_nonneg (neg_nonneg.mpr ht.2) _)).symm
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [abs_of_nonpos ht.2],
      h_ofReal, h_val]
  have hdisj1 : Disjoint (Ioo (-R) 0) ({0} ∪ Ioo 0 R) :=
    disjoint_left.mpr fun t ht1 ht2 ↦ by
      rcases ht2 with rfl | ht2
      · linarith [ht1.2]
      · linarith [ht1.2, ht2.1]
  have hdisj2 : Disjoint ({(0 : ℝ)} : Set ℝ) (Ioo 0 R) :=
    disjoint_left.mpr fun t ht1 ht2 ↦ by rw [mem_singleton_iff.mp ht1] at ht2; linarith [ht2.1]
  rw [hsplit, lintegral_union ((measurableSet_singleton 0).union measurableSet_Ioo) hdisj1,
    lintegral_union measurableSet_Ioo hdisj2,
    setLIntegral_measure_zero _ _ (measure_singleton (0 : ℝ)),
    zero_add, hint_Ioo_neg, hint_Ioo, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- Non-vacuity check: `{0} ⊂ ℝ^1` with exponent `α = 1 / 2` jointly inhabits all hypotheses
and both `self_aikawa_forward` and `self_aikawa_converse`. -/
theorem self_aikawa_singleton_euc1 :
    SatisfiesLowerAikawa (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))) (1 / 2) ∧
    SelfAikawaConditionB 1
      ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))) (1 / 2) := by
  let E₀ : Set (Euc 1) := {0}
  have hE₀ : E₀.Nonempty := ⟨0, mem_singleton 0⟩
  let e : Euc 1 ≃L[ℝ] (Fin 1 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  let e₁ : Euc 1 ≃ᵐ ℝ :=
    e.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp₁ : MeasurePreserving e₁ volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have he₁_norm : ∀ y : Euc 1, dist y 0 = |e₁ y| := fun y ↦ by
    rw [dist_zero_right, EuclideanSpace.norm_eq]
    simp [e₁, e, Real.sqrt_sq_eq_abs]
  have hinf_eq : ∀ y : Euc 1, infDist y E₀ = |e₁ y| := fun y ↦ by
    dsimp [E₀]
    refine le_antisymm (infDist_le_dist_of_mem (mem_singleton 0) |>.trans_eq (he₁_norm y)) ?_
    exact (le_infDist ⟨0, mem_singleton 0⟩).mpr fun w hw ↦ by
      rw [mem_singleton_iff.mp hw, he₁_norm y]
  have h_ball_eq : ∀ R : ℝ, Metric.ball (0 : Euc 1) R = e₁ ⁻¹' Metric.ball (0 : ℝ) R := fun R ↦ by
    ext y; simp [Metric.mem_ball, he₁_norm]
  have hzero_null : (volume : Measure (Euc 1)) ({0} : Set (Euc 1)) = 0 := by
    have hpre0 : ({(0 : Euc 1)} : Set (Euc 1)) = e₁ ⁻¹' ({0} : Set ℝ) := by
      ext y; simp [e₁, e, PiLp.ext_iff, Fin.forall_fin_one]
    rw [hpre0, hmp₁.measure_preimage (measurableSet_singleton 0).nullMeasurableSet,
      measure_singleton (0 : ℝ)]
  have h_ball_euc_int : ∀ R : ℝ, 0 < R →
      (∫⁻ y in Metric.ball (0 : Euc 1) R, ENNReal.ofReal (|e₁ y| ^ (-(1 / 2 : ℝ)))) =
        ENNReal.ofReal (4 * R ^ (1 / 2 : ℝ)) := by
    intro R hR
    rw [h_ball_eq R, hmp₁.setLIntegral_comp_preimage_emb e₁.measurableEmbedding
      (fun t ↦ ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ))))]
    exact lintegral_ball_zero_rpow_neg_half R hR
  have hAik₀ : SatisfiesLowerAikawa volume E₀ (1 / 2) := by
    refine ⟨2, by norm_num, fun z hz R hR _ ↦ ?_⟩
    rw [mem_singleton_iff.mp hz]
    have hae_eq : (fun y ↦ (ENNReal.ofReal (infDist y E₀))⁻¹ ^ (1 / 2 : ℝ)) =ᵐ[
        (volume : Measure (Euc 1)).restrict (Metric.ball (0 : Euc 1) R)]
        fun y ↦ ENNReal.ofReal (|e₁ y| ^ (-(1 / 2 : ℝ))) := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hzero_null)] with y hy
      have hy_pos : 0 < |e₁ y| := abs_pos.mpr fun h0 ↦ hy <| by
        rw [mem_singleton_iff, ← dist_le_zero, he₁_norm, h0, abs_zero]
      rw [← aikawaWeight_apply (E := E₀), aikawaWeight_eq_ofReal (hinf_eq y ▸ hy_pos), hinf_eq y]
    have hvol_B :
        (volume : Measure (Euc 1)) (Metric.ball (0 : Euc 1) R) = ENNReal.ofReal (2 * R) := by
      rw [h_ball_eq R, hmp₁.measure_preimage measurableSet_ball.nullMeasurableSet, Real.volume_ball]
    rw [setLAverage_eq, lintegral_congr_ae hae_eq, h_ball_euc_int R hR, hvol_B,
      ENNReal.div_le_iff_le_mul (.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsplit_R : R ^ (1 / 2 : ℝ) = R ^ (-(1 / 2 : ℝ)) * R := by
      calc R ^ (1 / 2 : ℝ) = R ^ (-(1 / 2 : ℝ) + 1) := by ring_nf
        _ = R ^ (-(1 / 2 : ℝ)) * R ^ (1 : ℝ) := Real.rpow_add hR _ _
        _ = R ^ (-(1 / 2 : ℝ)) * R := by rw [Real.rpow_one]
    rw [hsplit_R]
    exact le_of_eq (by ring)
  have hB₀ : SelfAikawaConditionB 1 E₀ (1 / 2) :=
    self_aikawa_forward (by norm_num) (by norm_num) hE₀ hAik₀
  have hpor₀ : Metric.IsUniformlyPorous E₀ := Metric.isUniformlyPorous_singleton (0 : Euc 1)
  have hloc₀ : LocallyIntegrable (fun y ↦ Metric.infDist y E₀ ^ (-(1 / 2 : ℝ))) volume := by
    intro x
    let R : ℝ := ‖x‖ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    refine ⟨Metric.ball (0 : Euc 1) R, isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith), ?_⟩
    refine ⟨((continuous_infDist_pt E₀).measurable.pow_const _).aestronglyMeasurable, ?_⟩
    have hae_enorm : (fun y ↦ ‖Metric.infDist y E₀ ^ (-(1 / 2 : ℝ))‖ₑ) =ᵐ[
        (volume : Measure (Euc 1)).restrict (Metric.ball (0 : Euc 1) R)]
        fun y ↦ ENNReal.ofReal (|e₁ y| ^ (-(1 / 2 : ℝ))) :=
      ae_of_all _ fun y ↦ by
        dsimp only; rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg infDist_nonneg _), hinf_eq]
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hae_enorm, h_ball_euc_int R hR]
    exact ENNReal.ofReal_lt_top
  exact ⟨self_aikawa_converse (by norm_num) (by norm_num) hE₀ hpor₀ hloc₀ hB₀, hB₀⟩

end ConcreteExamples

end Papers.arxiv_2311_12748
