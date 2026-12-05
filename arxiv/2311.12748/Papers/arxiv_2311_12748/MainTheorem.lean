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

public import Papers.arxiv_2311_12748.Defs
import Papers.arxiv_2311_12748.LocalHardy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Characterization of the Upper Assouad Codimension

Proof of the main characterization theorem of *Characterization of the upper Assouad codimension*:
establishing the easy direction from upper Assouad codimension to the upper Aikawa condition,
the fractional Gagliardo energy bound for distance cutoff functions, the converse direction via the
local fractional Hardy inequality, and the main theorem identifying
$\overline{\mathrm{co\,dim}}_A(E)$ with the infimum of all $\alpha > 0$ for which $E$ satisfies
the upper Aikawa condition.

## Main declarations

- `Papers.arxiv_2311_12748.satisfiesUpperAikawa_of_upperAssouadCodim_lt`: If
  $\overline{\mathrm{co\,dim}}_A(E) < \alpha$, then $E$ satisfies the upper Aikawa condition with
  exponent $\alpha$.
- `Papers.arxiv_2311_12748.cutoff_fracEnergy_le`: Fractional energy upper bound on `ball z R`
  for `u(x) = min 1 (4 * r⁻¹ * infDist x E)`.

## Source correspondence

- Lemma 5.1 (`\label{e.easy}`): `satisfiesUpperAikawa_of_upperAssouadCodim_lt`.
- Lemma 5.2 (`\label{t.difficult_converse}`): `cutoff_fracEnergy_le` and
  `upperAssouadCodim_le_of_satisfiesUpperAikawa`.
- Theorem 5.3 (`\label{t.main}`): `upperAssouadCodim_eq_sInf_satisfiesUpperAikawa`.
-/

public section

namespace Papers.arxiv_2311_12748

open MeasureTheory Metric Set
open scoped ENNReal NNReal

section EasyDirection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma satisfiesUpperAikawa_ball_step {μ : Measure X} {α Q c ε θ : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hθ_pos : 0 < θ) (hθ_lt_one : θ < 1)
    (hθ_ineq : 1 / ε ≤ (c / 2) * θ ^ (Q - α)) {E : Set X}
    (hQ_est : ∀ z ∈ E, ∀ r R : ℝ, 0 < r → r < R → ENNReal.ofReal R < scaleBound E →
      ENNReal.ofReal (c * (r / R) ^ Q) * μ (Metric.ball z R) ≤
        μ (Metric.thickening r E ∩ Metric.ball z R))
    {z : X} (hz : z ∈ E) {R : ℝ} (hR : 0 < R) (hR_bound : ENNReal.ofReal R < scaleBound E)
    (hμR_pos : 0 < μ (Metric.ball z R)) (hμR_top : μ (Metric.ball z R) < ⊤)
    {K : Set X} (hK : MeasurableSet[borel X] K)
    (hK_meas : μ (Metric.ball z R \ K) ≤ ENNReal.ofReal ((c / 2) * θ ^ Q) * μ (Metric.ball z R)) :
    ENNReal.ofReal (R ^ (-α) / ε) ≤
      ⨍⁻ y in Metric.ball z R,
        K.indicator (fun w ↦ (ENNReal.ofReal (Metric.infDist w E))⁻¹ ^ α) y ∂μ := by
  let r : ℝ := θ * R
  have hr_pos : 0 < r := mul_pos hθ_pos hR
  have hr_lt_R : r < R := mul_lt_of_lt_one_left hR hθ_lt_one
  have hr_div_R : r / R = θ := mul_div_cancel_right₀ θ hR.ne'
  have hEr_ball : ENNReal.ofReal (c * θ ^ Q) * μ (Metric.ball z R) ≤
      μ (Metric.thickening r E ∩ Metric.ball z R) := by
    rw [← hr_div_R]
    exact hQ_est z hz r R hr_pos hr_lt_R hR_bound
  have hsplit_union : Metric.thickening r E ∩ Metric.ball z R ⊆
      (Metric.thickening r E ∩ K ∩ Metric.ball z R) ∪ (Metric.ball z R \ K) := by
    intro y ⟨hyE, hyB⟩
    by_cases hyK : y ∈ K
    · exact Or.inl ⟨⟨hyE, hyK⟩, hyB⟩
    · exact Or.inr ⟨hyB, hyK⟩
  have hmeas_sum : μ (Metric.thickening r E ∩ Metric.ball z R) ≤
      μ (Metric.thickening r E ∩ K ∩ Metric.ball z R) + μ (Metric.ball z R \ K) :=
    (measure_mono hsplit_union).trans (measure_union_le _ _)
  have hhalf_le : ENNReal.ofReal ((c / 2) * θ ^ Q) * μ (Metric.ball z R) ≤
      μ (Metric.thickening r E ∩ K ∩ Metric.ball z R) := by
    have hsum_eq : ENNReal.ofReal ((c / 2) * θ ^ Q) * μ (Metric.ball z R) +
        ENNReal.ofReal ((c / 2) * θ ^ Q) * μ (Metric.ball z R) =
        ENNReal.ofReal (c * θ ^ Q) * μ (Metric.ball z R) := by
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring_nf
    have hfin_term : ENNReal.ofReal ((c / 2) * θ ^ Q) * μ (Metric.ball z R) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμR_top.ne
    have h1 : ENNReal.ofReal ((c / 2) * θ ^ Q) * μ (Metric.ball z R) +
        ENNReal.ofReal ((c / 2) * θ ^ Q) * μ (Metric.ball z R) ≤
        μ (Metric.thickening r E ∩ K ∩ Metric.ball z R) +
          ENNReal.ofReal ((c / 2) * θ ^ Q) * μ (Metric.ball z R) :=
      calc ENNReal.ofReal ((c / 2) * θ ^ Q) * μ (Metric.ball z R) +
              ENNReal.ofReal ((c / 2) * θ ^ Q) * μ (Metric.ball z R)
        _ = ENNReal.ofReal (c * θ ^ Q) * μ (Metric.ball z R) := hsum_eq
        _ ≤ μ (Metric.thickening r E ∩ Metric.ball z R) := hEr_ball
        _ ≤ μ (Metric.thickening r E ∩ K ∩ Metric.ball z R) + μ (Metric.ball z R \ K) := hmeas_sum
        _ ≤ μ (Metric.thickening r E ∩ K ∩ Metric.ball z R) +
              ENNReal.ofReal ((c / 2) * θ ^ Q) * μ (Metric.ball z R) :=
          add_le_add_right hK_meas _
    exact ENNReal.le_of_add_le_add_right hfin_term h1
  have hpointwise : ∀ y ∈ Metric.thickening r E ∩ K ∩ Metric.ball z R,
      (ENNReal.ofReal r)⁻¹ ^ α ≤
        K.indicator (fun w ↦ (ENNReal.ofReal (Metric.infDist w E))⁻¹ ^ α) y := by
    intro y ⟨⟨hyE, hyK⟩, _⟩
    rw [indicator_of_mem hyK]
    have hdist_lt : Metric.infDist y E < r :=
      (Metric.infDist_lt_iff ⟨z, hz⟩).mpr (Metric.mem_thickening_iff.mp hyE)
    apply ENNReal.rpow_le_rpow _ hα.le
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hdist_lt.le)
  have hint_lower : (ENNReal.ofReal r)⁻¹ ^ α * μ (Metric.thickening r E ∩ K ∩ Metric.ball z R) ≤
      ∫⁻ y in Metric.ball z R,
        K.indicator (fun w ↦ (ENNReal.ofReal (Metric.infDist w E))⁻¹ ^ α) y ∂μ := by
    have hmeas_set : MeasurableSet (Metric.thickening r E ∩ K ∩ Metric.ball z R) :=
      (Metric.isOpen_thickening.measurableSet.inter
        (OpensMeasurableSpace.borel_le K hK)).inter Metric.isOpen_ball.measurableSet
    calc (ENNReal.ofReal r)⁻¹ ^ α * μ (Metric.thickening r E ∩ K ∩ Metric.ball z R)
      _ = ∫⁻ _ in Metric.thickening r E ∩ K ∩ Metric.ball z R, (ENNReal.ofReal r)⁻¹ ^ α ∂μ := by
        rw [setLIntegral_const]
      _ ≤ ∫⁻ y in Metric.thickening r E ∩ K ∩ Metric.ball z R,
            K.indicator (fun w ↦ (ENNReal.ofReal (Metric.infDist w E))⁻¹ ^ α) y ∂μ :=
        setLIntegral_mono' hmeas_set hpointwise
      _ ≤ ∫⁻ y in Metric.ball z R,
            K.indicator (fun w ↦ (ENNReal.ofReal (Metric.infDist w E))⁻¹ ^ α) y ∂μ :=
        lintegral_mono_set inter_subset_right
  have h_inv_r : (ENNReal.ofReal r)⁻¹ ^ α = ENNReal.ofReal (r ^ (-α)) := by
    have h1 : (ENNReal.ofReal r)⁻¹ ^ α = ENNReal.ofReal (r⁻¹ ^ α) := by
      rw [← ENNReal.ofReal_inv_of_pos hr_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hr_pos)]
    rw [h1, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le]
  have h_prod : ENNReal.ofReal (R ^ (-α) / ε) * μ (Metric.ball z R) ≤
      ∫⁻ y in Metric.ball z R,
        K.indicator (fun w ↦ (ENNReal.ofReal (Metric.infDist w E))⁻¹ ^ α) y ∂μ := by
    have h_alg : R ^ (-α) / ε ≤ r ^ (-α) * ((c / 2) * θ ^ Q) := by
      have hr_pow : r ^ (-α) = θ ^ (-α) * R ^ (-α) := Real.mul_rpow hθ_pos.le hR.le
      rw [hr_pow]
      have hθ_split : θ ^ (-α) * θ ^ Q = θ ^ (Q - α) := by
        rw [mul_comm, ← Real.rpow_add hθ_pos, sub_eq_add_neg]
      calc R ^ (-α) / ε = (1 / ε) * R ^ (-α) := by ring
        _ ≤ ((c / 2) * θ ^ (Q - α)) * R ^ (-α) :=
          mul_le_mul_of_nonneg_right hθ_ineq (Real.rpow_nonneg hR.le _)
        _ = (c / 2) * (θ ^ (-α) * θ ^ Q) * R ^ (-α) := by rw [hθ_split]
        _ = (θ ^ (-α) * R ^ (-α)) * ((c / 2) * θ ^ Q) := by ring
    calc ENNReal.ofReal (R ^ (-α) / ε) * μ (Metric.ball z R)
      _ ≤ ENNReal.ofReal (r ^ (-α) * ((c / 2) * θ ^ Q)) * μ (Metric.ball z R) :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal h_alg) _
      _ = (ENNReal.ofReal r)⁻¹ ^ α *
            (ENNReal.ofReal ((c / 2) * θ ^ Q) * μ (Metric.ball z R)) := by
        rw [h_inv_r, ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _), mul_assoc]
      _ ≤ (ENNReal.ofReal r)⁻¹ ^ α * μ (Metric.thickening r E ∩ K ∩ Metric.ball z R) :=
        mul_le_mul_right hhalf_le _
      _ ≤ ∫⁻ y in Metric.ball z R,
            K.indicator (fun w ↦ (ENNReal.ofReal (Metric.infDist w E))⁻¹ ^ α) y ∂μ :=
        hint_lower
  rw [setLAverage_eq]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hμR_pos.ne') (Or.inl hμR_top.ne)).mpr h_prod

/-- If `upperAssouadCodim μ E < α`, then `E` satisfies the upper Aikawa condition with exponent
`α > 0`. -/
theorem satisfiesUpperAikawa_of_upperAssouadCodim_lt {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {E : Set X} {α : ℝ} (hα : 0 < α) (hlt : upperAssouadCodim μ E < α) :
    SatisfiesUpperAikawa μ E α := by
  have hc0 : 0 < c_μ := zero_lt_one.trans hcμ
  have hlog_nonneg : 0 ≤ Real.log c_μ / Real.log 2 :=
    div_nonneg (Real.log_nonneg hcμ.le) (Real.log_nonneg one_le_two)
  have hne : {Q : ℝ | 0 ≤ Q ∧ ∃ c : ℝ, 0 < c ∧
      ∀ z ∈ E, ∀ r R : ℝ, 0 < r → r < R → ENNReal.ofReal R < scaleBound E →
        ENNReal.ofReal (c * (r / R) ^ Q) * μ (Metric.ball z R) ≤
          μ (Metric.thickening r E ∩ Metric.ball z R)}.Nonempty := by
    refine ⟨Real.log c_μ / Real.log 2, hlog_nonneg, c_μ⁻¹, inv_pos.mpr hc0,
      fun z hz r R hr hrR _ ↦ ?_⟩
    have hball_sub : Metric.ball z r ⊆ Metric.thickening r E ∩ Metric.ball z R := by
      refine fun y hy ↦ ⟨?_, Metric.ball_subset_ball hrR.le hy⟩
      rw [Metric.mem_thickening_iff]
      exact ⟨z, hz, by simpa [dist_comm] using Metric.mem_ball.mp hy⟩
    exact (measure_ball_ge_rpow_of_le hcμ hdoub z hr hrR.le).trans (measure_mono hball_sub)
  obtain ⟨Q, ⟨_, c, hc, hQ_est⟩, hQ_lt⟩ := exists_lt_of_csInf_lt hne hlt
  intro ε hε
  have hdiff_pos : 0 < α - Q := sub_pos.mpr hQ_lt
  let θ : ℝ := min (1 / 2) ((c * ε / 2) ^ (1 / (α - Q)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hθ_lt_one : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hθ_ineq : 1 / ε ≤ (c / 2) * θ ^ (Q - α) := by
    have h1 : θ ^ (α - Q) ≤ c * ε / 2 := by
      calc θ ^ (α - Q) ≤ ((c * ε / 2) ^ (1 / (α - Q))) ^ (α - Q) :=
            Real.rpow_le_rpow hθ_pos.le (min_le_right _ _) hdiff_pos.le
        _ = c * ε / 2 := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff_pos.ne', Real.rpow_one]
    have h2 : θ ^ (Q - α) = (θ ^ (α - Q))⁻¹ := by
      rw [← Real.rpow_neg hθ_pos.le, neg_sub]
    rw [h2]
    have hpow_pos : 0 < θ ^ (α - Q) := Real.rpow_pos_of_pos hθ_pos _
    have h3 : (c * ε / 2)⁻¹ ≤ (θ ^ (α - Q))⁻¹ := inv_anti₀ hpow_pos h1
    calc 1 / ε = (c / 2) * (c * ε / 2)⁻¹ := by field_simp [hc.ne', hε.ne']
      _ ≤ (c / 2) * (θ ^ (α - Q))⁻¹ := mul_le_mul_of_nonneg_left h3 (by positivity)
  exact ⟨(c / 2) * θ ^ Q, by positivity, fun z hz R hR hR_bound K hK hK_meas ↦
    satisfiesUpperAikawa_ball_step hα hc hθ_pos hθ_lt_one hθ_ineq hQ_est hz hR hR_bound
      (hball_pos z hR) (hball_fin z hR) hK hK_meas⟩

end EasyDirection

section CutoffHelpers

variable {X : Type*} [MetricSpace X]

/-- Distance cutoff function $u(x) = \min\{1, 4 r^{-1} \mathrm{dist}(x, E)\}$. -/
@[expose] noncomputable def distCutoff (E : Set X) (r : ℝ) (x : X) : ℝ :=
  min 1 (4 * r⁻¹ * Metric.infDist x E)

/-- Definitional unfolding of `distCutoff`. -/
theorem distCutoff_def (E : Set X) (r : ℝ) (x : X) :
    distCutoff E r x = min 1 (4 * r⁻¹ * Metric.infDist x E) :=
  rfl

/-- `distCutoff E r` vanishes identically on `closure E`. -/
theorem distCutoff_eq_zero_of_mem_closure (E : Set X) (r : ℝ)
    {x : X} (hx : x ∈ closure E) : distCutoff E r x = 0 := by
  rw [distCutoff_def, ← Metric.infDist_closure, Metric.infDist_zero_of_mem hx]
  simp

/-- `distCutoff E r` equals `1` outside `Metric.thickening (r / 4) E` when `E` is nonempty. -/
theorem distCutoff_eq_one_of_not_mem_thickening {E : Set X} (hE : E.Nonempty) {r : ℝ} (hr : 0 < r)
    {x : X} (hx : x ∉ Metric.thickening (r / 4) E) : distCutoff E r x = 1 := by
  rw [distCutoff_def, min_eq_left_iff]
  have hge : r / 4 ≤ Metric.infDist x E := by
    by_contra! hlt
    exact hx (Metric.mem_thickening_iff.mpr ((Metric.infDist_lt_iff hE).mp hlt))
  calc (1 : ℝ) = 4 * r⁻¹ * (r / 4) := by field_simp [hr.ne']
    _ ≤ 4 * r⁻¹ * Metric.infDist x E := mul_le_mul_of_nonneg_left hge (by positivity)

/-- Pointwise oscillation bound `|distCutoff E r x - distCutoff E r y| ≤ 1` for `r > 0`. -/
theorem abs_distCutoff_sub_le_one {E : Set X} {r : ℝ} (hr : 0 < r) (x y : X) :
    |distCutoff E r x - distCutoff E r y| ≤ 1 := by
  have hx0 : 0 ≤ distCutoff E r x :=
    le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg)
  have hy0 : 0 ≤ distCutoff E r y :=
    le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg)
  have hx1 : distCutoff E r x ≤ 1 := min_le_left _ _
  have hy1 : distCutoff E r y ≤ 1 := min_le_left _ _
  rw [abs_le]
  constructor <;> linarith

/-- Lipschitz bound `|distCutoff E r x - distCutoff E r y| ≤ 4 * r⁻¹ * dist x y` for `r > 0`. -/
theorem abs_distCutoff_sub_le_lip {E : Set X} {r : ℝ} (hr : 0 < r) (x y : X) :
    |distCutoff E r x - distCutoff E r y| ≤ 4 * r⁻¹ * dist x y := by
  set a : ℝ := 4 * r⁻¹ * Metric.infDist x E
  set b : ℝ := 4 * r⁻¹ * Metric.infDist y E
  have h1 : |min (1 : ℝ) a - min (1 : ℝ) b| ≤ |a - b| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (a - b))] using
      abs_min_sub_min_le_max (1 : ℝ) a 1 b
  have hinf : |Metric.infDist x E - Metric.infDist y E| ≤ dist x y :=
    abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add.mpr (Metric.infDist_le_infDist_add_dist.trans_eq (add_comm _ _)),
        by rw [dist_comm]
           exact sub_le_iff_le_add.mpr (Metric.infDist_le_infDist_add_dist.trans_eq (add_comm _ _))⟩
  calc |distCutoff E r x - distCutoff E r y|
    _ ≤ |a - b| := h1
    _ = 4 * r⁻¹ * |Metric.infDist x E - Metric.infDist y E| := by
      dsimp [a, b]
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * r⁻¹)]
    _ ≤ 4 * r⁻¹ * dist x y :=
      mul_le_mul_of_nonneg_left hinf (by positivity)

end CutoffHelpers

section CutoffEnergy

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma cutoff_shell_cover (x z : X) {r R : ℝ} (hr : 0 < r) :
    Metric.ball z R ⊆
      {x} ∪
        (⋃ k : ℕ,
          {y : X | (2 : ℝ) ^ (-(k : ℝ) - 1) * r ≤ dist x y ∧ dist x y < (2 : ℝ) ^ (-(k : ℝ)) * r}) ∪
        (⋃ k : ℕ,
          {y : X | (2 : ℝ) ^ (k : ℝ) * r ≤ dist x y ∧ dist x y < (2 : ℝ) ^ ((k : ℝ) + 1) * r}) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  intro y _
  by_cases hyx : y = x
  · exact Or.inl (Or.inl hyx)
  · have hd : 0 < dist x y := dist_pos.mpr (Ne.symm hyx)
    by_cases hdr : dist x y < r
    · refine Or.inl (Or.inr (mem_iUnion.mpr ?_))
      let t_log : ℝ := -Real.log (dist x y / r) / Real.log 2
      have ht_pos : 0 < t_log := by
        have h1 : dist x y / r < 1 := (div_lt_one hr).mpr hdr
        have h2 : Real.log (dist x y / r) < 0 := Real.log_neg (by positivity) h1
        exact div_pos (neg_pos.mpr h2) hlog2
      let m : ℕ := Nat.ceil t_log
      have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht_pos).ne'
      let k : ℕ := m - 1
      have hkm : k + 1 = m := Nat.sub_add_cancel hm_pos
      have hk_lt : (k : ℝ) < t_log := Nat.lt_ceil.mp (by omega)
      have hk_ge : t_log ≤ (k : ℝ) + 1 := by
        have h1 : t_log ≤ (m : ℝ) := Nat.le_ceil t_log
        rwa [← hkm, Nat.cast_add, Nat.cast_one] at h1
      refine ⟨k, ?_, ?_⟩
      · have h1 : (-(k : ℝ) - 1) * Real.log 2 ≤ Real.log (dist x y / r) := by
          have h2 := (div_le_iff₀ hlog2).mp hk_ge
          linarith
        calc (2 : ℝ) ^ (-(k : ℝ) - 1) * r
          _ = Real.exp ((-(k : ℝ) - 1) * Real.log 2) * r := by
            rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
          _ ≤ Real.exp (Real.log (dist x y / r)) * r :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) hr.le
          _ = dist x y := by rw [Real.exp_log (by positivity), div_mul_cancel₀ _ hr.ne']
      · have h1 : Real.log (dist x y / r) < (-(k : ℝ)) * Real.log 2 := by
          have h2 := (lt_div_iff₀ hlog2).mp hk_lt
          linarith
        have hlt_exp : dist x y / r < (2 : ℝ) ^ (-(k : ℝ)) := by
          calc dist x y / r = Real.exp (Real.log (dist x y / r)) :=
                (Real.exp_log (by positivity)).symm
            _ < Real.exp ((-(k : ℝ)) * Real.log 2) := Real.exp_lt_exp.mpr h1
            _ = (2 : ℝ) ^ (-(k : ℝ)) := by
              rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
        exact (div_lt_iff₀ hr).mp hlt_exp
    · push Not at hdr
      refine Or.inr (mem_iUnion.mpr ?_)
      let k : ℕ := Nat.floor (Real.log (dist x y / r) / Real.log 2)
      have hlog_nonneg : 0 ≤ Real.log (dist x y / r) / Real.log 2 :=
        div_nonneg (Real.log_nonneg ((one_le_div hr).mpr hdr)) hlog2.le
      have hk_le : (k : ℝ) ≤ Real.log (dist x y / r) / Real.log 2 := Nat.floor_le hlog_nonneg
      have hk_gt : Real.log (dist x y / r) / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      refine ⟨k, ?_, ?_⟩
      · have h1 : (k : ℝ) * Real.log 2 ≤ Real.log (dist x y / r) := (le_div_iff₀ hlog2).mp hk_le
        calc (2 : ℝ) ^ (k : ℝ) * r
          _ = Real.exp ((k : ℝ) * Real.log 2) * r := by
            rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
          _ ≤ Real.exp (Real.log (dist x y / r)) * r :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) hr.le
          _ = dist x y := by rw [Real.exp_log (by positivity), div_mul_cancel₀ _ hr.ne']
      · have h1 : Real.log (dist x y / r) < ((k : ℝ) + 1) * Real.log 2 :=
          (div_lt_iff₀ hlog2).mp hk_gt
        have hlt_exp : dist x y / r < (2 : ℝ) ^ ((k : ℝ) + 1) := by
          calc dist x y / r = Real.exp (Real.log (dist x y / r)) :=
                (Real.exp_log (by positivity)).symm
            _ < Real.exp (((k : ℝ) + 1) * Real.log 2) := Real.exp_lt_exp.mpr h1
            _ = (2 : ℝ) ^ ((k : ℝ) + 1) := by
              rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
        exact (div_lt_iff₀ hr).mp hlt_exp

private lemma cutoff_near_shell_le [SecondCountableTopology X] {μ : Measure X} {c_μ s p : ℝ}
    (hs0 : 0 < s) (hp0 : 0 < p)
    (hball_pos : ∀ (x : X) {ρ : ℝ}, 0 < ρ → 0 < μ (Metric.ball x ρ))
    (hball_fin : ∀ (x : X) {ρ : ℝ}, 0 < ρ → μ (Metric.ball x ρ) < ⊤)
    (hdoub : ∀ (x : X) {ρ : ℝ}, 0 < ρ →
      μ (Metric.ball x (2 * ρ)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x ρ))
    (E : Set X) {r : ℝ} (hr : 0 < r) (x : X) (k : ℕ) :
    let u : X → ℝ := distCutoff E r
    let K : X → X → ℝ≥0∞ := fun x y ↦
      ENNReal.ofReal (|u x - u y| ^ p) /
        (ENNReal.ofReal (dist x y ^ (s * p)) * μ (Metric.ball x (dist x y)))
    let nearShell : Set X :=
      {y : X | (2 : ℝ) ^ (-(k : ℝ) - 1) * r ≤ dist x y ∧ dist x y < (2 : ℝ) ^ (-(k : ℝ)) * r}
    let q_near : ℝ := (2 : ℝ) ^ (-((1 - s) * p))
    (∫⁻ y in nearShell, K x y ∂μ) ≤
      ENNReal.ofReal (4 ^ p * 2 ^ (s * p) * c_μ * r ^ (-s * p) * q_near ^ k) := by
  intro u K nearShell q_near
  have hsp0 : 0 < s * p := mul_pos hs0 hp0
  let ρ_lo : ℝ := (2 : ℝ) ^ (-(k : ℝ) - 1) * r
  let ρ_hi : ℝ := (2 : ℝ) ^ (-(k : ℝ)) * r
  have hρ_lo_pos : 0 < ρ_lo := by positivity
  have hρ_hi_eq : ρ_hi = 2 * ρ_lo := by
    dsimp [ρ_hi, ρ_lo]
    have h1 : -(k : ℝ) = (-(k : ℝ) - 1) + 1 := by linarith
    conv_lhs => rw [h1]
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
  have h_sub_ball : nearShell ⊆ Metric.ball x ρ_hi := fun y hy ↦
    Metric.mem_ball.mpr (by rw [dist_comm]; exact hy.2)
  have h_meas_le : μ nearShell ≤ ENNReal.ofReal c_μ * μ (Metric.ball x ρ_lo) := by
    calc μ nearShell ≤ μ (Metric.ball x ρ_hi) := measure_mono h_sub_ball
      _ = μ (Metric.ball x (2 * ρ_lo)) := by rw [hρ_hi_eq]
      _ ≤ ENNReal.ofReal c_μ * μ (Metric.ball x ρ_lo) := hdoub x hρ_lo_pos
  have h_pt : ∀ y ∈ nearShell,
      K x y ≤ ENNReal.ofReal ((4 * (2 : ℝ) ^ (-(k : ℝ))) ^ p / ρ_lo ^ (s * p)) /
        μ (Metric.ball x ρ_lo) := by
    intro y hy
    dsimp [K]
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos (hρ_lo_pos.trans_le hy.1) _)).ne') (Or.inl ENNReal.ofReal_ne_top)]
    have h_num : ENNReal.ofReal (|u x - u y| ^ p) ≤
        ENNReal.ofReal ((4 * (2 : ℝ) ^ (-(k : ℝ))) ^ p) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow (abs_nonneg _) _ hp0.le
      calc |u x - u y| ≤ 4 * r⁻¹ * dist x y := abs_distCutoff_sub_le_lip hr x y
        _ ≤ 4 * r⁻¹ * ρ_hi := mul_le_mul_of_nonneg_left hy.2.le (by positivity)
        _ = 4 * (2 : ℝ) ^ (-(k : ℝ)) := by dsimp [ρ_hi]; field_simp [hr.ne']
    have h_den1 : (ENNReal.ofReal (dist x y ^ (s * p)))⁻¹ ≤
        (ENNReal.ofReal (ρ_lo ^ (s * p)))⁻¹ := by
      apply ENNReal.inv_le_inv.mpr
      apply ENNReal.ofReal_le_ofReal
      exact Real.rpow_le_rpow hρ_lo_pos.le hy.1 hsp0.le
    have h_den2 : (μ (Metric.ball x (dist x y)))⁻¹ ≤ (μ (Metric.ball x ρ_lo))⁻¹ :=
      ENNReal.inv_le_inv.mpr (measure_mono (Metric.ball_subset_ball hy.1))
    calc (ENNReal.ofReal (dist x y ^ (s * p)))⁻¹ * (μ (Metric.ball x (dist x y)))⁻¹ *
          ENNReal.ofReal (|u x - u y| ^ p)
      _ ≤ (ENNReal.ofReal (ρ_lo ^ (s * p)))⁻¹ * (μ (Metric.ball x ρ_lo))⁻¹ *
            ENNReal.ofReal ((4 * (2 : ℝ) ^ (-(k : ℝ))) ^ p) := by gcongr
      _ = (μ (Metric.ball x ρ_lo))⁻¹ *
            (ENNReal.ofReal ((4 * (2 : ℝ) ^ (-(k : ℝ))) ^ p) *
              (ENNReal.ofReal (ρ_lo ^ (s * p)))⁻¹) := by ring
      _ = (μ (Metric.ball x ρ_lo))⁻¹ *
            ENNReal.ofReal ((4 * (2 : ℝ) ^ (-(k : ℝ))) ^ p / ρ_lo ^ (s * p)) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hρ_lo_pos _)]
  have hμ_lo_ne0 : μ (Metric.ball x ρ_lo) ≠ 0 := (hball_pos x hρ_lo_pos).ne'
  have hμ_lo_top : μ (Metric.ball x ρ_lo) ≠ ⊤ := (hball_fin x hρ_lo_pos).ne
  have h_alg : (4 * (2 : ℝ) ^ (-(k : ℝ))) ^ p / ρ_lo ^ (s * p) * c_μ =
      4 ^ p * 2 ^ (s * p) * c_μ * r ^ (-s * p) * q_near ^ k := by
    dsimp [ρ_lo, q_near]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hr.le]
    have h1 : ((2 : ℝ) ^ (-(k : ℝ) - 1)) ^ (s * p) =
        (2 : ℝ) ^ (-(s * p)) * (2 : ℝ) ^ (-(k : ℝ) * (s * p)) := by
      rw [← Real.rpow_mul zero_le_two,
        show (-(k : ℝ) - 1) * (s * p) = -(s * p) + -(k : ℝ) * (s * p) by ring,
        Real.rpow_add zero_lt_two]
    have h2 : ((2 : ℝ) ^ (-(k : ℝ))) ^ p = (2 : ℝ) ^ (-(k : ℝ) * p) := by
      rw [← Real.rpow_mul zero_le_two]
    have h3 : ((2 : ℝ) ^ (-((1 - s) * p))) ^ k = (2 : ℝ) ^ (-((1 - s) * p) * (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    rw [h1, h2, h3, Real.rpow_neg zero_le_two]
    have h4 : (2 : ℝ) ^ (-(k : ℝ) * p) * ((2 : ℝ) ^ (-(k : ℝ) * (s * p)))⁻¹ =
        (2 : ℝ) ^ (-((1 - s) * p) * (k : ℝ)) := by
      rw [← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
    have h5 : (r ^ (s * p))⁻¹ = r ^ (-s * p) := by rw [← Real.rpow_neg hr.le, ← neg_mul]
    rw [div_eq_mul_inv, mul_inv, mul_inv, h5]
    calc (4 : ℝ) ^ p * (2 : ℝ) ^ (-(k : ℝ) * p) *
          (((2 : ℝ) ^ (s * p))⁻¹⁻¹ * ((2 : ℝ) ^ (-(k : ℝ) * (s * p)))⁻¹ * r ^ (-s * p)) * c_μ
      _ = 4 ^ p * 2 ^ (s * p) * c_μ * r ^ (-s * p) *
            ((2 : ℝ) ^ (-(k : ℝ) * p) * ((2 : ℝ) ^ (-(k : ℝ) * (s * p)))⁻¹) := by
        rw [inv_inv]; ring
      _ = 4 ^ p * 2 ^ (s * p) * c_μ * r ^ (-s * p) *
            (2 : ℝ) ^ (-((1 - s) * p) * (k : ℝ)) := by rw [h4]
  have hnear_meas : MeasurableSet nearShell :=
    (measurableSet_Ici.preimage (measurable_const.dist measurable_id)).inter
      (measurableSet_Iio.preimage (measurable_const.dist measurable_id))
  calc ∫⁻ y in nearShell, K x y ∂μ
    _ ≤ ∫⁻ _ in nearShell,
          ENNReal.ofReal ((4 * (2 : ℝ) ^ (-(k : ℝ))) ^ p / ρ_lo ^ (s * p)) /
            μ (Metric.ball x ρ_lo) ∂μ :=
      setLIntegral_mono' hnear_meas h_pt
    _ = (ENNReal.ofReal ((4 * (2 : ℝ) ^ (-(k : ℝ))) ^ p / ρ_lo ^ (s * p)) /
          μ (Metric.ball x ρ_lo)) * μ nearShell := setLIntegral_const _ _
    _ ≤ (ENNReal.ofReal ((4 * (2 : ℝ) ^ (-(k : ℝ))) ^ p / ρ_lo ^ (s * p)) /
          μ (Metric.ball x ρ_lo)) * (ENNReal.ofReal c_μ * μ (Metric.ball x ρ_lo)) :=
      mul_le_mul_right h_meas_le _
    _ = ENNReal.ofReal ((4 * (2 : ℝ) ^ (-(k : ℝ))) ^ p / ρ_lo ^ (s * p)) *
          ENNReal.ofReal c_μ * ((μ (Metric.ball x ρ_lo))⁻¹ * μ (Metric.ball x ρ_lo)) := by
      rw [div_eq_mul_inv]; ring
    _ = ENNReal.ofReal (4 ^ p * 2 ^ (s * p) * c_μ * r ^ (-s * p) * q_near ^ k) := by
      rw [ENNReal.inv_mul_cancel hμ_lo_ne0 hμ_lo_top, mul_one,
        ← ENNReal.ofReal_mul (by positivity), h_alg]

private lemma cutoff_far_shell_le [SecondCountableTopology X] {μ : Measure X} {c_μ s p : ℝ}
    (hs0 : 0 < s) (hp0 : 0 < p)
    (hball_pos : ∀ (x : X) {ρ : ℝ}, 0 < ρ → 0 < μ (Metric.ball x ρ))
    (hball_fin : ∀ (x : X) {ρ : ℝ}, 0 < ρ → μ (Metric.ball x ρ) < ⊤)
    (hdoub : ∀ (x : X) {ρ : ℝ}, 0 < ρ →
      μ (Metric.ball x (2 * ρ)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x ρ))
    (E : Set X) {r : ℝ} (hr : 0 < r) (x : X) (k : ℕ) :
    let u : X → ℝ := distCutoff E r
    let K : X → X → ℝ≥0∞ := fun x y ↦
      ENNReal.ofReal (|u x - u y| ^ p) /
        (ENNReal.ofReal (dist x y ^ (s * p)) * μ (Metric.ball x (dist x y)))
    let farShell : Set X :=
      {y : X | (2 : ℝ) ^ (k : ℝ) * r ≤ dist x y ∧ dist x y < (2 : ℝ) ^ ((k : ℝ) + 1) * r}
    let q_far : ℝ := (2 : ℝ) ^ (-(s * p))
    (∫⁻ y in farShell, K x y ∂μ) ≤ ENNReal.ofReal (c_μ * r ^ (-s * p) * q_far ^ k) := by
  intro u K farShell q_far
  have hsp0 : 0 < s * p := mul_pos hs0 hp0
  let ρ_lo : ℝ := (2 : ℝ) ^ (k : ℝ) * r
  let ρ_hi : ℝ := (2 : ℝ) ^ ((k : ℝ) + 1) * r
  have hρ_lo_pos : 0 < ρ_lo := by positivity
  have hρ_hi_eq : ρ_hi = 2 * ρ_lo := by
    dsimp [ρ_hi, ρ_lo]; rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
  have h_sub_ball : farShell ⊆ Metric.ball x ρ_hi := fun y hy ↦
    Metric.mem_ball.mpr (by rw [dist_comm]; exact hy.2)
  have h_meas_le : μ farShell ≤ ENNReal.ofReal c_μ * μ (Metric.ball x ρ_lo) := by
    calc μ farShell ≤ μ (Metric.ball x ρ_hi) := measure_mono h_sub_ball
      _ = μ (Metric.ball x (2 * ρ_lo)) := by rw [hρ_hi_eq]
      _ ≤ ENNReal.ofReal c_μ * μ (Metric.ball x ρ_lo) := hdoub x hρ_lo_pos
  have h_pt : ∀ y ∈ farShell,
      K x y ≤ ENNReal.ofReal (1 / ρ_lo ^ (s * p)) / μ (Metric.ball x ρ_lo) := by
    intro y hy
    dsimp [K]
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos (hρ_lo_pos.trans_le hy.1) _)).ne') (Or.inl ENNReal.ofReal_ne_top)]
    have h_num : ENNReal.ofReal (|u x - u y| ^ p) ≤ ENNReal.ofReal 1 := by
      apply ENNReal.ofReal_le_ofReal
      calc |u x - u y| ^ p ≤ (1 : ℝ) ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) (abs_distCutoff_sub_le_one hr x y) hp0.le
        _ = 1 := Real.one_rpow p
    have h_den1 : (ENNReal.ofReal (dist x y ^ (s * p)))⁻¹ ≤
        (ENNReal.ofReal (ρ_lo ^ (s * p)))⁻¹ := by
      apply ENNReal.inv_le_inv.mpr
      apply ENNReal.ofReal_le_ofReal
      exact Real.rpow_le_rpow hρ_lo_pos.le hy.1 hsp0.le
    have h_den2 : (μ (Metric.ball x (dist x y)))⁻¹ ≤ (μ (Metric.ball x ρ_lo))⁻¹ :=
      ENNReal.inv_le_inv.mpr (measure_mono (Metric.ball_subset_ball hy.1))
    calc (ENNReal.ofReal (dist x y ^ (s * p)))⁻¹ * (μ (Metric.ball x (dist x y)))⁻¹ *
          ENNReal.ofReal (|u x - u y| ^ p)
      _ ≤ (ENNReal.ofReal (ρ_lo ^ (s * p)))⁻¹ * (μ (Metric.ball x ρ_lo))⁻¹ * ENNReal.ofReal 1 := by
        gcongr
      _ = (μ (Metric.ball x ρ_lo))⁻¹ *
            (ENNReal.ofReal 1 * (ENNReal.ofReal (ρ_lo ^ (s * p)))⁻¹) := by ring
      _ = (μ (Metric.ball x ρ_lo))⁻¹ * ENNReal.ofReal (1 / ρ_lo ^ (s * p)) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul zero_le_one,
          ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hρ_lo_pos _)]
  have hμ_lo_ne0 : μ (Metric.ball x ρ_lo) ≠ 0 := (hball_pos x hρ_lo_pos).ne'
  have hμ_lo_top : μ (Metric.ball x ρ_lo) ≠ ⊤ := (hball_fin x hρ_lo_pos).ne
  have h_alg : 1 / ρ_lo ^ (s * p) * c_μ = c_μ * r ^ (-s * p) * q_far ^ k := by
    dsimp [ρ_lo, q_far]
    rw [Real.mul_rpow (by positivity) hr.le, div_eq_mul_inv, mul_inv,
      ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
    have h2k : ((2 : ℝ) ^ ((k : ℝ) * (s * p)))⁻¹ = (2 : ℝ) ^ (-(s * p) * (k : ℝ)) := by
      rw [← Real.rpow_neg zero_le_two]; congr 1; ring
    have h5 : (r ^ (s * p))⁻¹ = r ^ (-s * p) := by rw [← Real.rpow_neg hr.le, ← neg_mul]
    rw [h2k, h5]; ring
  have hfar_meas : MeasurableSet farShell :=
    (measurableSet_Ici.preimage (measurable_const.dist measurable_id)).inter
      (measurableSet_Iio.preimage (measurable_const.dist measurable_id))
  calc ∫⁻ y in farShell, K x y ∂μ
    _ ≤ ∫⁻ _ in farShell, ENNReal.ofReal (1 / ρ_lo ^ (s * p)) / μ (Metric.ball x ρ_lo) ∂μ :=
      setLIntegral_mono' hfar_meas h_pt
    _ = (ENNReal.ofReal (1 / ρ_lo ^ (s * p)) / μ (Metric.ball x ρ_lo)) * μ farShell :=
      setLIntegral_const _ _
    _ ≤ (ENNReal.ofReal (1 / ρ_lo ^ (s * p)) / μ (Metric.ball x ρ_lo)) *
          (ENNReal.ofReal c_μ * μ (Metric.ball x ρ_lo)) := mul_le_mul_right h_meas_le _
    _ = ENNReal.ofReal (1 / ρ_lo ^ (s * p)) * ENNReal.ofReal c_μ *
          ((μ (Metric.ball x ρ_lo))⁻¹ * μ (Metric.ball x ρ_lo)) := by rw [div_eq_mul_inv]; ring
    _ = ENNReal.ofReal (c_μ * r ^ (-s * p) * q_far ^ k) := by
      rw [ENNReal.inv_mul_cancel hμ_lo_ne0 hμ_lo_top, mul_one,
        ← ENNReal.ofReal_mul (by positivity), h_alg]

private lemma cutoff_inner_le [SecondCountableTopology X] {μ : Measure X} {c_μ s p : ℝ}
    (hc0 : 0 < c_μ) (hs0 : 0 < s) (hs1 : s < 1) (hp0 : 0 < p)
    (hball_pos : ∀ (x : X) {ρ : ℝ}, 0 < ρ → 0 < μ (Metric.ball x ρ))
    (hball_fin : ∀ (x : X) {ρ : ℝ}, 0 < ρ → μ (Metric.ball x ρ) < ⊤)
    (hdoub : ∀ (x : X) {ρ : ℝ}, 0 < ρ →
      μ (Metric.ball x (2 * ρ)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x ρ))
    (E : Set X) (z : X) {r R : ℝ} (hr : 0 < r) (x : X) :
    let q_near : ℝ := (2 : ℝ) ^ (-((1 - s) * p))
    let q_far : ℝ := (2 : ℝ) ^ (-(s * p))
    let C_in : ℝ := 4 ^ p * 2 ^ (s * p) * c_μ * (1 - q_near)⁻¹ + c_μ * (1 - q_far)⁻¹
    let K : X → X → ℝ≥0∞ := fun x y ↦
      ENNReal.ofReal (|distCutoff E r x - distCutoff E r y| ^ p) /
        (ENNReal.ofReal (dist x y ^ (s * p)) * μ (Metric.ball x (dist x y)))
    (∫⁻ y in Metric.ball z R, K x y ∂μ) ≤ ENNReal.ofReal (C_in * r ^ (-s * p)) := by
  intro q_near q_far C_in K
  have hsp0 : 0 < s * p := mul_pos hs0 hp0
  have h1sp0 : 0 < (1 - s) * p := mul_pos (sub_pos.mpr hs1) hp0
  have hq_near_nonneg : 0 ≤ q_near := Real.rpow_nonneg zero_le_two _
  have hq_near_lt : q_near < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr h1sp0)
  have hq_far_nonneg : 0 ≤ q_far := Real.rpow_nonneg zero_le_two _
  have hq_far_lt : q_far < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hsp0)
  let C_near : ℝ := 4 ^ p * 2 ^ (s * p) * c_μ * (1 - q_near)⁻¹
  let C_far : ℝ := c_μ * (1 - q_far)⁻¹
  have hC_near_pos : 0 < C_near := by
    have : 0 < 1 - q_near := sub_pos.mpr hq_near_lt
    dsimp [C_near]; positivity
  have hC_far_pos : 0 < C_far := by
    have : 0 < 1 - q_far := sub_pos.mpr hq_far_lt
    dsimp [C_far]; positivity
  let nearShell : ℕ → Set X := fun k ↦
    {y : X | (2 : ℝ) ^ (-(k : ℝ) - 1) * r ≤ dist x y ∧ dist x y < (2 : ℝ) ^ (-(k : ℝ)) * r}
  let farShell : ℕ → Set X := fun k ↦
    {y : X | (2 : ℝ) ^ (k : ℝ) * r ≤ dist x y ∧ dist x y < (2 : ℝ) ^ ((k : ℝ) + 1) * r}
  have h_diag : (∫⁻ y in ({x} : Set X), K x y ∂μ) = 0 := by
    have : ∀ y ∈ ({x} : Set X), K x y = 0 := fun y hy ↦ by
      rw [mem_singleton_iff.mp hy]; simp [K, Real.zero_rpow hp0.ne']
    exact setLIntegral_eq_zero (measurableSet_singleton x) this
  have h_sum_near :
      (∑' k : ℕ, ENNReal.ofReal (4 ^ p * 2 ^ (s * p) * c_μ * r ^ (-s * p) * q_near ^ k)) =
        ENNReal.ofReal (C_near * r ^ (-s * p)) := by
    have hsumm : Summable fun k : ℕ ↦ 4 ^ p * 2 ^ (s * p) * c_μ * r ^ (-s * p) * q_near ^ k :=
      (summable_geometric_of_lt_one hq_near_nonneg hq_near_lt).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm,
      tsum_mul_left, tsum_geometric_of_lt_one hq_near_nonneg hq_near_lt]
    dsimp [C_near]; ring_nf
  have h_sum_far : (∑' k : ℕ, ENNReal.ofReal (c_μ * r ^ (-s * p) * q_far ^ k)) =
      ENNReal.ofReal (C_far * r ^ (-s * p)) := by
    have hsumm : Summable fun k : ℕ ↦ c_μ * r ^ (-s * p) * q_far ^ k :=
      (summable_geometric_of_lt_one hq_far_nonneg hq_far_lt).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm,
      tsum_mul_left, tsum_geometric_of_lt_one hq_far_nonneg hq_far_lt]
    dsimp [C_far]; ring_nf
  calc ∫⁻ y in Metric.ball z R, K x y ∂μ
    _ ≤ ∫⁻ y in ({x} ∪ (⋃ k : ℕ, nearShell k) ∪ (⋃ k : ℕ, farShell k)), K x y ∂μ :=
      lintegral_mono_set (cutoff_shell_cover x z hr)
    _ ≤ (∫⁻ y in ({x} : Set X), K x y ∂μ) +
          (∫⁻ y in (⋃ k : ℕ, nearShell k), K x y ∂μ) +
          (∫⁻ y in (⋃ k : ℕ, farShell k), K x y ∂μ) :=
      (lintegral_union_le _ _ _).trans (add_le_add_left (lintegral_union_le _ _ _) _)
    _ ≤ 0 + (∑' k : ℕ, ∫⁻ y in nearShell k, K x y ∂μ) +
          (∑' k : ℕ, ∫⁻ y in farShell k, K x y ∂μ) := by
      rw [h_diag]; gcongr
      · exact lintegral_iUnion_le _ _
      · exact lintegral_iUnion_le _ _
    _ ≤ (∑' k : ℕ, ENNReal.ofReal (4 ^ p * 2 ^ (s * p) * c_μ * r ^ (-s * p) * q_near ^ k)) +
          (∑' k : ℕ, ENNReal.ofReal (c_μ * r ^ (-s * p) * q_far ^ k)) := by
      rw [zero_add]
      exact add_le_add
        (tsum_le_tsum (cutoff_near_shell_le hs0 hp0 hball_pos hball_fin hdoub E hr x))
        (tsum_le_tsum (cutoff_far_shell_le hs0 hp0 hball_pos hball_fin hdoub E hr x))
    _ = ENNReal.ofReal (C_near * r ^ (-s * p)) + ENNReal.ofReal (C_far * r ^ (-s * p)) := by
      rw [h_sum_near, h_sum_far]
    _ = ENNReal.ofReal (C_in * r ^ (-s * p)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; dsimp [C_in, C_near, C_far]; ring

private lemma cutoff_compl_bound [SecondCountableTopology X] {μ : Measure X} [SFinite μ]
    {c_μ s p : ℝ} (hs0 : 0 < s) (hp0 : 0 < p)
    (hball_pos : ∀ (x : X) {ρ : ℝ}, 0 < ρ → 0 < μ (Metric.ball x ρ))
    (hball_fin : ∀ (x : X) {ρ : ℝ}, 0 < ρ → μ (Metric.ball x ρ) < ⊤)
    (hdoub : ∀ (x : X) {ρ : ℝ}, 0 < ρ →
      μ (Metric.ball x (2 * ρ)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x ρ))
    {E : Set X} (hE : E.Nonempty) (z : X) {r R : ℝ} (hr : 0 < r) :
    let u : X → ℝ := distCutoff E r
    let A : Set X := Metric.ball z R ∩ Metric.thickening (r / 4) E
    let K : X → X → ℝ≥0∞ := fun x y ↦
      ENNReal.ofReal (|u x - u y| ^ p) /
        (ENNReal.ofReal (dist x y ^ (s * p)) * μ (Metric.ball x (dist x y)))
    (∫⁻ x in Metric.ball z R \ A, ∫⁻ y in Metric.ball z R, K x y ∂μ ∂μ) ≤
      ENNReal.ofReal c_μ * (∫⁻ x in A, ∫⁻ y in Metric.ball z R, K x y ∂μ ∂μ) := by
  intro u A K
  have hA_meas : MeasurableSet A :=
    Metric.isOpen_ball.measurableSet.inter Metric.isOpen_thickening.measurableSet
  have hK_symm : ∀ x y : X, K y x ≤ ENNReal.ofReal c_μ * K x y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp [K, Real.zero_rpow hp0.ne']
    · have hd_pos : 0 < dist x y := dist_pos.mpr hxy
      have hball_sub : Metric.ball x (dist x y) ⊆ Metric.ball y (2 * dist x y) := by
        intro w hw; rw [Metric.mem_ball] at hw ⊢
        calc dist w y ≤ dist w x + dist x y := dist_triangle w x y
          _ < dist x y + dist x y := add_lt_add_left hw _
          _ = 2 * dist x y := by ring
      have hμ_symm :
          μ (Metric.ball x (dist x y)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball y (dist x y)) :=
        (measure_mono hball_sub).trans (hdoub y hd_pos)
      dsimp [K]
      rw [abs_sub_comm (u y) (u x), dist_comm y x, ENNReal.div_eq_inv_mul,
        ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr
          (Real.rpow_pos_of_pos hd_pos _)).ne') (Or.inl ENNReal.ofReal_ne_top),
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr
          (Real.rpow_pos_of_pos hd_pos _)).ne') (Or.inl ENNReal.ofReal_ne_top)]
      have hμy_ne0 : μ (Metric.ball y (dist x y)) ≠ 0 := (hball_pos y hd_pos).ne'
      have hμy_top : μ (Metric.ball y (dist x y)) ≠ ⊤ := (hball_fin y hd_pos).ne
      have hμx_ne0 : μ (Metric.ball x (dist x y)) ≠ 0 := (hball_pos x hd_pos).ne'
      have hμx_top : μ (Metric.ball x (dist x y)) ≠ ⊤ := (hball_fin x hd_pos).ne
      have hinv_le : (μ (Metric.ball y (dist x y)))⁻¹ ≤
          ENNReal.ofReal c_μ * (μ (Metric.ball x (dist x y)))⁻¹ := by
        calc (μ (Metric.ball y (dist x y)))⁻¹
          _ = (μ (Metric.ball y (dist x y)))⁻¹ *
                (μ (Metric.ball x (dist x y)) * (μ (Metric.ball x (dist x y)))⁻¹) := by
            rw [ENNReal.mul_inv_cancel hμx_ne0 hμx_top, mul_one]
          _ ≤ (μ (Metric.ball y (dist x y)))⁻¹ *
                ((ENNReal.ofReal c_μ * μ (Metric.ball y (dist x y))) *
                  (μ (Metric.ball x (dist x y)))⁻¹) := by gcongr
          _ = ((μ (Metric.ball y (dist x y)))⁻¹ * μ (Metric.ball y (dist x y))) *
                (ENNReal.ofReal c_μ * (μ (Metric.ball x (dist x y)))⁻¹) := by ring
          _ = ENNReal.ofReal c_μ * (μ (Metric.ball x (dist x y)))⁻¹ := by
            rw [ENNReal.inv_mul_cancel hμy_ne0 hμy_top, one_mul]
      calc (ENNReal.ofReal (dist x y ^ (s * p)))⁻¹ * (μ (Metric.ball y (dist x y)))⁻¹ *
            ENNReal.ofReal (|u x - u y| ^ p)
        _ ≤ (ENNReal.ofReal (dist x y ^ (s * p)))⁻¹ *
              (ENNReal.ofReal c_μ * (μ (Metric.ball x (dist x y)))⁻¹) *
              ENNReal.ofReal (|u x - u y| ^ p) := by gcongr
        _ = ENNReal.ofReal c_μ *
              ((ENNReal.ofReal (dist x y ^ (s * p)))⁻¹ * (μ (Metric.ball x (dist x y)))⁻¹ *
                ENNReal.ofReal (|u x - u y| ^ p)) := by ring
  have hu_lip : LipschitzWith (Real.toNNReal (4 * r⁻¹)) u :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact abs_distCutoff_sub_le_lip hr x y
  have hK_meas : Measurable (fun q : X × X ↦ K q.1 q.2) :=
    measurable_fracEnergy_kernel hs0.le hp0.le hu_lip.continuous.measurable
  have h_inner_split : ∀ x ∈ Metric.ball z R \ A,
      (∫⁻ y in Metric.ball z R, K x y ∂μ) ≤ ∫⁻ y in A, K x y ∂μ := by
    intro x hx
    have hx_not_th : x ∉ Metric.thickening (r / 4) E := fun hth ↦ hx.2 ⟨hx.1, hth⟩
    have hux1 : u x = 1 := distCutoff_eq_one_of_not_mem_thickening hE hr hx_not_th
    have hunion : Metric.ball z R ⊆ A ∪ (Metric.ball z R \ A) := by
      intro y hy
      by_cases hyA : y ∈ A
      · exact Or.inl hyA
      · exact Or.inr ⟨hy, hyA⟩
    have hzero : (∫⁻ y in Metric.ball z R \ A, K x y ∂μ) = 0 := by
      refine setLIntegral_eq_zero (Metric.isOpen_ball.measurableSet.diff hA_meas) fun y hy ↦ ?_
      have hy_not_th : y ∉ Metric.thickening (r / 4) E := fun hth ↦ hy.2 ⟨hy.1, hth⟩
      have huy1 : u y = 1 := distCutoff_eq_one_of_not_mem_thickening hE hr hy_not_th
      simp [K, hux1, huy1, Real.zero_rpow hp0.ne']
    calc ∫⁻ y in Metric.ball z R, K x y ∂μ
      _ ≤ ∫⁻ y in A ∪ (Metric.ball z R \ A), K x y ∂μ := lintegral_mono_set hunion
      _ ≤ (∫⁻ y in A, K x y ∂μ) + (∫⁻ y in Metric.ball z R \ A, K x y ∂μ) :=
        lintegral_union_le _ _ _
      _ = ∫⁻ y in A, K x y ∂μ := by rw [hzero, add_zero]
  calc ∫⁻ x in Metric.ball z R \ A, ∫⁻ y in Metric.ball z R, K x y ∂μ ∂μ
    _ ≤ ∫⁻ x in Metric.ball z R \ A, ∫⁻ y in A, K x y ∂μ ∂μ :=
      setLIntegral_mono' (Metric.isOpen_ball.measurableSet.diff hA_meas) h_inner_split
    _ ≤ ∫⁻ x in Metric.ball z R, ∫⁻ y in A, K x y ∂μ ∂μ := lintegral_mono_set sdiff_subset
    _ = ∫⁻ y in A, ∫⁻ x in Metric.ball z R, K x y ∂μ ∂μ :=
      lintegral_lintegral_swap hK_meas.aemeasurable
    _ ≤ ∫⁻ y in A, ∫⁻ x in Metric.ball z R, ENNReal.ofReal c_μ * K y x ∂μ ∂μ :=
      setLIntegral_mono' hA_meas fun y _ ↦ lintegral_mono fun x ↦ hK_symm y x
    _ = ENNReal.ofReal c_μ * ∫⁻ y in A, ∫⁻ x in Metric.ball z R, K y x ∂μ ∂μ := by
      have h_in : ∀ y : X, (∫⁻ x in Metric.ball z R, ENNReal.ofReal c_μ * K y x ∂μ) =
          ENNReal.ofReal c_μ * ∫⁻ x in Metric.ball z R, K y x ∂μ :=
        fun y ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      simp_rw [h_in]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Fractional energy upper bound on `ball z R` for the cutoff function `distCutoff E r`:
`fracEnergy μ s p (ball z R) (distCutoff E r) ≤ C₂ * r ^ (-s * p) * μ (thickening r E ∩ ball z R)`.
-/
theorem cutoff_fracEnergy_le {μ : Measure X} {c_μ s p : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {ρ : ℝ}, 0 < ρ → 0 < μ (Metric.ball x ρ))
    (hball_fin : ∀ (x : X) {ρ : ℝ}, 0 < ρ → μ (Metric.ball x ρ) < ⊤)
    (hdoub : ∀ (x : X) {ρ : ℝ}, 0 < ρ →
      μ (Metric.ball x (2 * ρ)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x ρ))
    (hs0 : 0 < s) (hs1 : s < 1) (hp : 1 < p)
    {E : Set X} (hE : E.Nonempty) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (z : X) {r R : ℝ}, 0 < r →
        fracEnergy μ s p (Metric.ball z R) (distCutoff E r) ≤
          ENNReal.ofReal (C₂ * r ^ (-s * p)) * μ (Metric.thickening r E ∩ Metric.ball z R) := by
  have hc0 : 0 < c_μ := zero_lt_one.trans hcμ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsp0 : 0 < s * p := mul_pos hs0 hp0
  have h1sp0 : 0 < (1 - s) * p := mul_pos (sub_pos.mpr hs1) hp0
  let q_near : ℝ := (2 : ℝ) ^ (-((1 - s) * p))
  let q_far : ℝ := (2 : ℝ) ^ (-(s * p))
  let C_in : ℝ := 4 ^ p * 2 ^ (s * p) * c_μ * (1 - q_near)⁻¹ + c_μ * (1 - q_far)⁻¹
  have hC_in_pos : 0 < C_in := by
    have : 0 < 1 - q_near := sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr h1sp0))
    have : 0 < 1 - q_far := sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hsp0))
    dsimp [C_in]; positivity
  refine ⟨(1 + c_μ) * C_in, by positivity, fun z r R hr ↦ ?_⟩
  let A : Set X := Metric.ball z R ∩ Metric.thickening (r / 4) E
  let K : X → X → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal (|distCutoff E r x - distCutoff E r y| ^ p) /
      (ENNReal.ofReal (dist x y ^ (s * p)) * μ (Metric.ball x (dist x y)))
  have hA_meas : MeasurableSet A :=
    Metric.isOpen_ball.measurableSet.inter Metric.isOpen_thickening.measurableSet
  have hSecondCount : SecondCountableTopology X :=
    secondCountableTopology_of_openBall_doubling hcμ hball_pos hball_fin hdoub z
  have hLocFin : IsLocallyFiniteMeasure μ :=
    ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, hball_fin x zero_lt_one⟩⟩
  have h_inner := fun x : X ↦
    cutoff_inner_le hc0 hs0 hs1 hp0 hball_pos hball_fin hdoub E z (R := R) hr x
  have h_outer_split : fracEnergy μ s p (Metric.ball z R) (distCutoff E r) ≤
      (∫⁻ x in A, ∫⁻ y in Metric.ball z R, K x y ∂μ ∂μ) +
        (∫⁻ x in Metric.ball z R \ A, ∫⁻ y in Metric.ball z R, K x y ∂μ ∂μ) := by
    rw [fracEnergy_def]
    have hunion : Metric.ball z R ⊆ A ∪ (Metric.ball z R \ A) := by
      intro x hx
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr ⟨hx, hxA⟩
    exact (lintegral_mono_set hunion).trans (lintegral_union_le _ _ _)
  have h_compl_bound :=
    cutoff_compl_bound hs0 hp0 hball_pos hball_fin hdoub hE z (R := R) hr
  have hA_sub : A ⊆ Metric.thickening r E ∩ Metric.ball z R := by
    intro x ⟨hxB, hxth⟩
    obtain ⟨w, hwE, hxw⟩ := Metric.mem_thickening_iff.mp hxth
    exact ⟨Metric.mem_thickening_iff.mpr ⟨w, hwE, by linarith⟩, hxB⟩
  calc fracEnergy μ s p (Metric.ball z R) (distCutoff E r)
    _ ≤ (∫⁻ x in A, ∫⁻ y in Metric.ball z R, K x y ∂μ ∂μ) +
          (∫⁻ x in Metric.ball z R \ A, ∫⁻ y in Metric.ball z R, K x y ∂μ ∂μ) := h_outer_split
    _ ≤ (∫⁻ x in A, ∫⁻ y in Metric.ball z R, K x y ∂μ ∂μ) +
          ENNReal.ofReal c_μ * (∫⁻ x in A, ∫⁻ y in Metric.ball z R, K x y ∂μ ∂μ) :=
      add_le_add_right h_compl_bound _
    _ = ENNReal.ofReal (1 + c_μ) * (∫⁻ x in A, ∫⁻ y in Metric.ball z R, K x y ∂μ ∂μ) := by
      rw [ENNReal.ofReal_add zero_le_one hc0.le, ENNReal.ofReal_one, add_mul, one_mul]
    _ ≤ ENNReal.ofReal (1 + c_μ) * (∫⁻ _ in A, ENNReal.ofReal (C_in * r ^ (-s * p)) ∂μ) :=
      mul_le_mul_right (setLIntegral_mono' hA_meas fun x _ ↦ h_inner x) _
    _ = ENNReal.ofReal ((1 + c_μ) * C_in * r ^ (-s * p)) * μ A := by
      rw [setLIntegral_const, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ ENNReal.ofReal ((1 + c_μ) * C_in * r ^ (-s * p)) *
          μ (Metric.thickening r E ∩ Metric.ball z R) :=
      mul_le_mul_right (measure_mono hA_sub) _

end CutoffEnergy

section MainCharacterization

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma upperAssouadCodim_compl_bound {μ : Measure X} {s p C₁ C₂ c : ℝ}
    (hs0 : 0 < s) (hp0 : 0 < p) (hC1_pos : 0 < C₁) (hC2_pos : 0 < C₂)
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / (2 * C₁ * C₂))
    {E : Set X} {z : X} {r R : ℝ} (hr : 0 < r) (hR0 : 0 < R) (hzF0 : z ∈ closure E)
    (hB_fin : μ (Metric.ball z R) < ⊤)
    (h_big_T : ¬ ENNReal.ofReal (1 / 2) * μ (Metric.ball z R) ≤
      μ (Metric.thickening r E ∩ Metric.ball z R))
    (h_hardy_app :
      ∫⁻ x in Metric.ball z R \ truncationSet (closure E) z (R / 8),
        ENNReal.ofReal (|distCutoff (closure E) r x| ^ p) /
          ENNReal.ofReal (Metric.infDist x (truncationSet (closure E) z (R / 8)) ^ (s * p)) ∂μ ≤
        ENNReal.ofReal C₁ * fracEnergy μ s p (Metric.ball z R) (distCutoff (closure E) r))
    (h_cutoff_app :
      fracEnergy μ s p (Metric.ball z R) (distCutoff (closure E) r) ≤
        ENNReal.ofReal (C₂ * r ^ (-s * p)) * μ (Metric.thickening r E ∩ Metric.ball z R)) :
    ENNReal.ofReal (c * (r / R) ^ (s * p)) * μ (Metric.ball z R) ≤
      μ (Metric.thickening r E ∩ Metric.ball z R) := by
  have hsp0 : 0 < s * p := mul_pos hs0 hp0
  have hR8 : 0 < R / 8 := by positivity
  set F0 : Set X := closure E
  set F : Set X := truncationSet F0 z (R / 8)
  obtain ⟨hzF, hF_sub, _⟩ := truncationSet_mem_and_subset isClosed_closure hzF0 hR8
  set B : Set X := Metric.ball z R
  set T : Set X := Metric.thickening r E
  have hT_cl : Metric.thickening r F0 = T := Metric.thickening_closure
  have hT_meas : MeasurableSet T := Metric.isOpen_thickening.measurableSet
  set u : X → ℝ := distCutoff F0 r
  have hBdiff_sub_F : B \ T ⊆ B \ F := by
    intro x ⟨hxB, hxT⟩
    refine ⟨hxB, fun hxF ↦ hxT ?_⟩
    rw [← hT_cl]
    exact Metric.mem_thickening_iff.mpr ⟨x, (hF_sub hxF).1, by simpa using hr⟩
  have hB_le_compl : μ B ≤ ENNReal.ofReal 2 * μ (B \ T) := by
    have h_part : μ (T ∩ B) + μ (B \ T) = μ B := by
      rw [Set.inter_comm]; exact measure_inter_add_sdiff B hT_meas
    have h_2T_le : ENNReal.ofReal 2 * μ (T ∩ B) ≤ μ B := by
      have hmul := mul_le_mul_right (not_le.mp h_big_T).le (ENNReal.ofReal 2)
      rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_two] at hmul
      simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hmul
    have htwo : ENNReal.ofReal (2 : ℝ) = (1 : ℝ≥0∞) + 1 := by norm_num
    have h_2B_le : μ B + μ B ≤ μ B + ENNReal.ofReal 2 * μ (B \ T) := by
      have h1 : μ B + μ B = ENNReal.ofReal 2 * μ (T ∩ B) + ENNReal.ofReal 2 * μ (B \ T) := by
        rw [← mul_add, h_part, htwo, add_mul, one_mul]
      rw [h1]; exact add_le_add_left h_2T_le _
    exact (ENNReal.add_le_add_iff_left hB_fin.ne).mp h_2B_le
  have h_low_est :
      ENNReal.ofReal (R ^ (-(s * p))) * μ (B \ T) ≤
        ENNReal.ofReal (C₁ * C₂ * r ^ (-s * p)) * μ (T ∩ B) := by
    have h_pt_low : ∀ x ∈ B \ T,
        ENNReal.ofReal (R ^ (-(s * p))) ≤
          ENNReal.ofReal (|u x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p)) := by
      intro x hx
      have hx_not_th : x ∉ Metric.thickening r F0 := by rw [hT_cl]; exact hx.2
      have hx_not_th4 : x ∉ Metric.thickening (r / 4) F0 := fun h ↦
        hx_not_th (Metric.thickening_mono (by linarith) F0 h)
      have hux1 : u x = 1 := distCutoff_eq_one_of_not_mem_thickening ⟨z, hzF0⟩ hr hx_not_th4
      have hinf_lt : Metric.infDist x F < R :=
        (Metric.infDist_le_dist_of_mem hzF).trans_lt (Metric.mem_ball.mp hx.1)
      have hden_le :
          ENNReal.ofReal (Metric.infDist x F ^ (s * p)) ≤ ENNReal.ofReal (R ^ (s * p)) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow Metric.infDist_nonneg hinf_lt.le hsp0.le)
      rw [hux1, abs_one, Real.one_rpow, ENNReal.ofReal_one]
      calc ENNReal.ofReal (R ^ (-(s * p)))
        _ = 1 / ENNReal.ofReal (R ^ (s * p)) := by
          rw [one_div, Real.rpow_neg hR0.le,
            ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hR0 _)]
        _ ≤ 1 / ENNReal.ofReal (Metric.infDist x F ^ (s * p)) := ENNReal.div_le_div_left hden_le _
    calc ENNReal.ofReal (R ^ (-(s * p))) * μ (B \ T)
      _ = ∫⁻ _ in B \ T, ENNReal.ofReal (R ^ (-(s * p))) ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in B \ T,
            ENNReal.ofReal (|u x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p)) ∂μ :=
        setLIntegral_mono' (Metric.isOpen_ball.measurableSet.diff hT_meas) h_pt_low
      _ ≤ ∫⁻ x in B \ F,
            ENNReal.ofReal (|u x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p)) ∂μ :=
        lintegral_mono_set hBdiff_sub_F
      _ ≤ ENNReal.ofReal C₁ * fracEnergy μ s p B u := h_hardy_app
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (C₂ * r ^ (-s * p)) * μ (T ∩ B)) :=
        mul_le_mul_right h_cutoff_app _
      _ = ENNReal.ofReal (C₁ * C₂ * r ^ (-s * p)) * μ (T ∩ B) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC1_pos.le, mul_assoc]
  have h_R_bound :
      ENNReal.ofReal (R ^ (-(s * p))) * μ B ≤
        ENNReal.ofReal (2 * C₁ * C₂ * r ^ (-s * p)) * μ (T ∩ B) := by
    calc ENNReal.ofReal (R ^ (-(s * p))) * μ B
      _ ≤ ENNReal.ofReal (R ^ (-(s * p))) * (ENNReal.ofReal 2 * μ (B \ T)) :=
        mul_le_mul_right hB_le_compl _
      _ = ENNReal.ofReal 2 * (ENNReal.ofReal (R ^ (-(s * p))) * μ (B \ T)) := by ring
      _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (C₁ * C₂ * r ^ (-s * p)) * μ (T ∩ B)) :=
        mul_le_mul_right h_low_est _
      _ = ENNReal.ofReal (2 * C₁ * C₂ * r ^ (-s * p)) * μ (T ∩ B) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_two]; congr 2; ring
  have h_mul_c : ENNReal.ofReal (c * r ^ (s * p)) * (ENNReal.ofReal (R ^ (-(s * p))) * μ B) ≤
      ENNReal.ofReal (c * r ^ (s * p)) *
        (ENNReal.ofReal (2 * C₁ * C₂ * r ^ (-s * p)) * μ (T ∩ B)) :=
    mul_le_mul_right h_R_bound (ENNReal.ofReal (c * r ^ (s * p)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at h_mul_c
  have h_lhs_eq : c * r ^ (s * p) * R ^ (-(s * p)) = c * (r / R) ^ (s * p) := by
    rw [Real.div_rpow hr.le hR0.le, div_eq_mul_inv, Real.rpow_neg hR0.le, mul_assoc]
  have h_rhs_le : c * r ^ (s * p) * (2 * C₁ * C₂ * r ^ (-s * p)) ≤ 1 := by
    have h_inv : r ^ (s * p) * r ^ (-s * p) = 1 := by
      have hneg : -s * p = -(s * p) := by ring
      rw [hneg, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
    have h_prod : c * r ^ (s * p) * (2 * C₁ * C₂ * r ^ (-s * p)) = c * (2 * C₁ * C₂) := by
      calc c * r ^ (s * p) * (2 * C₁ * C₂ * r ^ (-s * p))
        _ = c * (2 * C₁ * C₂) * (r ^ (s * p) * r ^ (-s * p)) := by ring
        _ = c * (2 * C₁ * C₂) := by rw [h_inv, mul_one]
    rw [h_prod]
    exact (mul_le_mul_of_nonneg_right hc_le (by positivity)).trans_eq
      (one_div_mul_cancel (by positivity))
  rw [h_lhs_eq] at h_mul_c
  exact h_mul_c.trans ((mul_le_mul_left (ENNReal.ofReal_le_ofReal h_rhs_le) _).trans_eq (by simp))

/-- If `1 < q < p`, `0 < s < 1`, `E` is nonempty, and `E` satisfies the upper Aikawa condition with
exponent `s * q`, then `upperAssouadCodim μ E ≤ s * p`. -/
theorem upperAssouadCodim_le_of_satisfiesUpperAikawa {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {q p s : ℝ} (hq1 : 1 < q) (hqp : q < p) (hs0 : 0 < s) (hs1 : s < 1)
    {E : Set X} (hE_ne : E.Nonempty) (hAik : SatisfiesUpperAikawa μ E (s * q)) :
    upperAssouadCodim μ E ≤ s * p := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hp1 : 1 < p := hq1.trans hqp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hsq0 : 0 < s * q := mul_pos hs0 hq0
  have hsp0 : 0 < s * p := mul_pos hs0 hp0
  have hAik_cl : SatisfiesUpperAikawa μ (closure E) (s * q) :=
    satisfiesUpperAikawa_closure hcμ hball_pos hball_fin hdoub hsq0 hAik
  obtain ⟨C₁, hC1_pos, h_hardy⟩ :=
    local_fractional_hardy hcμ hball_pos hball_fin hdoub hq1 hqp hs0 hs1 isClosed_closure hAik_cl
  obtain ⟨C₂, hC2_pos, h_cutoff⟩ :=
    cutoff_fracEnergy_le hcμ hball_pos hball_fin hdoub hs0 hs1 hp1 hE_ne.closure
  let c : ℝ := min (1 / 2) (1 / (2 * C₁ * C₂))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  rw [upperAssouadCodim_def]
  refine csInf_le ⟨0, fun _ hQ ↦ hQ.1⟩ ⟨hsp0.le, c, hc_pos, fun z hz r R hr hrR hR_bound ↦ ?_⟩
  have hR0 : 0 < R := hr.trans hrR
  have hR8 : 0 < R / 8 := by positivity
  have hR8_bound : ENNReal.ofReal (R / 8) < scaleBound (closure E) := by
    rw [scaleBound_closure]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith : R / 8 ≤ R)) hR_bound
  set F0 : Set X := closure E
  have hzF0 : z ∈ F0 := subset_closure hz
  set F : Set X := truncationSet F0 z (R / 8)
  obtain ⟨_, hF_sub, _⟩ := truncationSet_mem_and_subset isClosed_closure hzF0 hR8
  have h8R8 : 8 * (R / 8) = R := by ring
  set B : Set X := Metric.ball z R
  set T : Set X := Metric.thickening r E
  set u : X → ℝ := distCutoff F0 r
  have hu_lip : LipschitzWith (Real.toNNReal (4 * r⁻¹)) u :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact abs_distCutoff_sub_le_lip hr x y
  have hu_zero : ∀ x ∈ F, u x = 0 := fun x hxF ↦
    distCutoff_eq_zero_of_mem_closure F0 r (subset_closure (hF_sub hxF).1)
  have h_hardy_app := h_hardy hzF0 hR8 hR8_bound hu_lip hu_zero
  rw [h8R8] at h_hardy_app
  have h_cutoff_app := h_cutoff z (R := R) hr
  rw [Metric.thickening_closure] at h_cutoff_app
  by_cases h_big_T : ENNReal.ofReal (1 / 2) * μ B ≤ μ (T ∩ B)
  · have hc_half : c ≤ 1 / 2 := min_le_left _ _
    have hrR_pow : (r / R) ^ (s * p) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hR0).mpr hrR.le) hsp0.le
    have h_lhs_le : c * (r / R) ^ (s * p) ≤ 1 / 2 := by nlinarith
    calc ENNReal.ofReal (c * (r / R) ^ (s * p)) * μ B
      _ ≤ ENNReal.ofReal (1 / 2) * μ B :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal h_lhs_le) _
      _ ≤ μ (T ∩ B) := h_big_T
  · exact upperAssouadCodim_compl_bound hs0 hp0 hC1_pos hC2_pos hc_pos (min_le_right _ _)
      hr hR0 hzF0 (hball_fin z hR0) h_big_T h_hardy_app h_cutoff_app

/-- For every nonempty subset `E` of a metric measure space with a doubling Borel measure, the
upper Assouad codimension `upperAssouadCodim μ E` equals the infimum of all `α > 0` for which `E`
satisfies the upper Aikawa condition with exponent `α`. -/
theorem upperAssouadCodim_eq_sInf_satisfiesUpperAikawa {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {E : Set X} (hE_ne : E.Nonempty) :
    upperAssouadCodim μ E = sInf {α : ℝ | 0 < α ∧ SatisfiesUpperAikawa μ E α} := by
  let A : Set ℝ := {α : ℝ | 0 < α ∧ SatisfiesUpperAikawa μ E α}
  have h_nonneg : 0 ≤ upperAssouadCodim μ E := (upperAssouadCodim_bounds hcμ hdoub E).1
  have hA_ne : A.Nonempty := by
    refine ⟨upperAssouadCodim μ E + 1, by linarith, ?_⟩
    exact satisfiesUpperAikawa_of_upperAssouadCodim_lt hcμ hball_pos hball_fin hdoub
      (by linarith) (by linarith)
  have hA_bdd : BddBelow A := ⟨0, fun _ hα ↦ hα.1.le⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hA_ne fun α hα ↦ ?_
    obtain ⟨hα0, hAik⟩ := hα
    let q : ℝ := max 2 (α + 1)
    have hq1 : 1 < q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hq0 : 0 < q := zero_lt_one.trans hq1
    have hα_lt_q : α < q := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let s : ℝ := α / q
    have hs0 : 0 < s := div_pos hα0 hq0
    have hs1 : s < 1 := (div_lt_one hq0).mpr hα_lt_q
    have hsq : s * q = α := div_mul_cancel₀ α hq0.ne'
    have hAik_sq : SatisfiesUpperAikawa μ E (s * q) := by rwa [hsq]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let p : ℝ := q + ε * q / α
    have hqp : q < p := by dsimp [p]; linarith [show 0 < ε * q / α by positivity]
    have h_le := upperAssouadCodim_le_of_satisfiesUpperAikawa hcμ hball_pos hball_fin hdoub
      hq1 hqp hs0 hs1 hE_ne hAik_sq
    have hsp_eq : s * p = α + ε := by
      dsimp [s, p]
      field_simp [hq0.ne', hα0.ne']
    rwa [hsp_eq] at h_le
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h_mem : upperAssouadCodim μ E + ε ∈ A :=
      ⟨by linarith, satisfiesUpperAikawa_of_upperAssouadCodim_lt hcμ hball_pos hball_fin hdoub
        (by linarith) (by linarith)⟩
    exact csInf_le hA_bdd h_mem

end MainCharacterization

section ConcreteExamples

/-- One-dimensional Lebesgue measure `volume` on `ℝ` satisfies all standing doubling hypotheses
with doubling constant `c_μ = 2`. -/
theorem real_volume_ball_doubling :
    (1 : ℝ) < 2 ∧
      (∀ (x : ℝ) {r : ℝ}, 0 < r → 0 < (volume : Measure ℝ) (Metric.ball x r)) ∧
      (∀ (x : ℝ) {r : ℝ}, 0 < r → (volume : Measure ℝ) (Metric.ball x r) < ⊤) ∧
      (∀ (x : ℝ) {r : ℝ}, 0 < r →
        (volume : Measure ℝ) (Metric.ball x (2 * r)) ≤
          ENNReal.ofReal 2 * (volume : Measure ℝ) (Metric.ball x r)) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro x r hr
    rw [Real.volume_ball]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  · intro x r _
    rw [Real.volume_ball]
    exact ENNReal.ofReal_ne_top.lt_top
  · intro x r _
    rw [Real.volume_ball, Real.volume_ball, ← ENNReal.ofReal_mul zero_le_two]

/-- Non-vacuity check: on `(ℝ, volume)`, the singleton `{0}` has upper Assouad codimension `1`. -/
theorem upperAssouadCodim_real_singleton :
    upperAssouadCodim (volume : Measure ℝ) ({0} : Set ℝ) = 1 := by
  obtain ⟨hcμ, hball_pos, hball_fin, hdoub⟩ := real_volume_ball_doubling
  have h_le : upperAssouadCodim (volume : Measure ℝ) ({0} : Set ℝ) ≤ 1 := by
    rw [upperAssouadCodim_def]
    refine csInf_le ⟨0, fun _ hQ ↦ hQ.1⟩ ⟨zero_le_one, 1, zero_lt_one, ?_⟩
    intro z hz r R hr hrR _
    rw [mem_singleton_iff] at hz
    subst hz
    have hR0 : 0 < R := hr.trans hrR
    have hthick : Metric.thickening r ({(0 : ℝ)} : Set ℝ) = Metric.ball 0 r := by
      ext x; simp
    rw [hthick, inter_eq_left.mpr (Metric.ball_subset_ball hrR.le), Real.volume_ball,
      Real.volume_ball, Real.rpow_one, one_mul,
      ← ENNReal.ofReal_mul (div_nonneg hr.le hR0.le)]
    apply ENNReal.ofReal_le_ofReal
    have heq : (r / R) * (2 * R) = 2 * r := by field_simp [hR0.ne']
    rw [heq]
  have h_ge : 1 ≤ upperAssouadCodim (volume : Measure ℝ) ({0} : Set ℝ) := by
    rw [upperAssouadCodim_def]
    have hne : {Q : ℝ | 0 ≤ Q ∧ ∃ c : ℝ, 0 < c ∧
        ∀ z ∈ ({(0 : ℝ)} : Set ℝ), ∀ r R : ℝ,
          0 < r → r < R → ENNReal.ofReal R < scaleBound ({(0 : ℝ)} : Set ℝ) →
          ENNReal.ofReal (c * (r / R) ^ Q) * (volume : Measure ℝ) (Metric.ball z R) ≤
            (volume : Measure ℝ)
              (Metric.thickening r ({(0 : ℝ)} : Set ℝ) ∩ Metric.ball z R)}.Nonempty := by
      refine ⟨1, zero_le_one, 1, zero_lt_one, fun z hz r R hr hrR _ ↦ ?_⟩
      rw [mem_singleton_iff] at hz; subst hz
      have hR0 : 0 < R := hr.trans hrR
      have hthick : Metric.thickening r ({(0 : ℝ)} : Set ℝ) = Metric.ball 0 r := by
        ext x; simp
      rw [hthick, inter_eq_left.mpr (Metric.ball_subset_ball hrR.le), Real.volume_ball,
        Real.volume_ball, Real.rpow_one, one_mul,
        ← ENNReal.ofReal_mul (div_nonneg hr.le hR0.le)]
      apply ENNReal.ofReal_le_ofReal
      have heq : (r / R) * (2 * R) = 2 * r := by field_simp [hR0.ne']
      rw [heq]
    refine le_csInf hne fun Q hQ ↦ ?_
    obtain ⟨_, c, hc, hQ_est⟩ := hQ
    by_contra! hQ_lt
    have hdiff : 0 < 1 - Q := sub_pos.mpr hQ_lt
    let t : ℝ := min (1 / 2) ((c / 2) ^ (1 / (1 - Q)))
    have ht_pos : 0 < t := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hscale : ENNReal.ofReal 1 < scaleBound ({(0 : ℝ)} : Set ℝ) := by
      rw [scaleBound_def, Metric.ediam_singleton,
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
      have h12 : ENNReal.ofReal 1 < ENNReal.ofReal 2 :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
      refine lt_of_lt_of_le h12 ?_
      have hed : edist (0 : ℝ) 2 = ENNReal.ofReal 2 := by
        rw [edist_dist, Real.dist_eq]; norm_num
      rw [← hed]
      exact Metric.edist_le_ediam_of_mem (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
    have h_app := hQ_est 0 (mem_singleton 0) t 1 ht_pos ht_lt1 hscale
    have hthick : Metric.thickening t ({(0 : ℝ)} : Set ℝ) = Metric.ball 0 t := by
      ext x; simp
    rw [hthick, inter_eq_left.mpr (Metric.ball_subset_ball ht_lt1.le),
      Real.volume_ball, Real.volume_ball, div_one, ← ENNReal.ofReal_mul (by positivity)] at h_app
    have h_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_app
    have h_pow_le : t ^ (1 - Q) ≤ c / 2 := by
      calc t ^ (1 - Q) ≤ ((c / 2) ^ (1 / (1 - Q))) ^ (1 - Q) :=
            Real.rpow_le_rpow ht_pos.le (min_le_right _ _) hdiff.le
        _ = c / 2 := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff.ne', Real.rpow_one]
    have h_split_t : t = t ^ Q * t ^ (1 - Q) := by
      rw [← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_one]
    have h_gt : 2 * t < c * t ^ Q * (2 * 1) := by
      calc 2 * t = 2 * (t ^ Q * t ^ (1 - Q)) := by rw [← h_split_t]
        _ ≤ 2 * (t ^ Q * (c / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h_pow_le (Real.rpow_nonneg ht_pos.le _)) zero_le_two
        _ = c * t ^ Q * 1 := by ring
        _ < c * t ^ Q * (2 * 1) := by nlinarith [show 0 < c * t ^ Q by positivity]
    linarith
  exact le_antisymm h_le h_ge

/-- Non-vacuity check: `upperAssouadCodim_eq_sInf_satisfiesUpperAikawa` applies to `({0} : Set ℝ)`
under Lebesgue measure `volume`, identifying its critical upper Aikawa exponent with `1`. -/
theorem mainTheorem_real_singleton :
    sInf {α : ℝ | 0 < α ∧ SatisfiesUpperAikawa (volume : Measure ℝ) ({0} : Set ℝ) α} = 1 := by
  obtain ⟨hcμ, hball_pos, hball_fin, hdoub⟩ := real_volume_ball_doubling
  rw [← upperAssouadCodim_eq_sInf_satisfiesUpperAikawa hcμ hball_pos hball_fin hdoub
    ⟨0, mem_singleton 0⟩]
  exact upperAssouadCodim_real_singleton

/-- Non-vacuity check: `local_fractional_hardy` applies jointly to `(ℝ, volume, {0})` with `q = 2`,
`p = 3`, and `s = 3 / 4` (since `upperAssouadCodim volume {0} = 1 < (3 / 4) * 2`). -/
theorem local_fractional_hardy_real_singleton :
    ∃ C : ℝ, 0 < C ∧
      ∀ {r : ℝ}, 0 < r →
        ∀ {u : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L u → u 0 = 0 →
          ∫⁻ x in Metric.ball (0 : ℝ) (8 * r) \ ({0} : Set ℝ),
            ENNReal.ofReal (|u x| ^ (3 : ℝ)) /
              ENNReal.ofReal (Metric.infDist x ({0} : Set ℝ) ^ ((3 / 4 : ℝ) * 3)) ∂volume ≤
            ENNReal.ofReal C *
              fracEnergy (volume : Measure ℝ) (3 / 4) 3 (Metric.ball 0 (8 * r)) u := by
  obtain ⟨hcμ, hball_pos, hball_fin, hdoub⟩ := real_volume_ball_doubling
  have hAik : SatisfiesUpperAikawa (volume : Measure ℝ) ({0} : Set ℝ) ((3 / 4 : ℝ) * 2) :=
    satisfiesUpperAikawa_of_upperAssouadCodim_lt hcμ hball_pos hball_fin hdoub
      (by norm_num) (by rw [upperAssouadCodim_real_singleton]; norm_num)
  obtain ⟨C, hC, hHardy⟩ := local_fractional_hardy hcμ hball_pos hball_fin hdoub
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    isClosed_singleton hAik
  refine ⟨C, hC, fun {r} hr {u L} hu hu0 ↦ ?_⟩
  have hF_eq : truncationSet ({0} : Set ℝ) 0 r = ({0} : Set ℝ) := by
    obtain ⟨h0, hsub, _⟩ :=
      truncationSet_mem_and_subset isClosed_singleton (mem_singleton (0 : ℝ)) hr
    exact Subset.antisymm (hsub.trans inter_subset_left) (singleton_subset_iff.mpr h0)
  have hscale : ENNReal.ofReal r < scaleBound ({0} : Set ℝ) := by
    rw [scaleBound_def, Metric.ediam_singleton,
      ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
    have h1 : ENNReal.ofReal r < ENNReal.ofReal (r + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    have hed : edist (0 : ℝ) (r + 1) = ENNReal.ofReal (r + 1) := by
      rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
    exact h1.trans_le (hed ▸ Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _))
  simpa only [hF_eq] using hHardy (mem_singleton (0 : ℝ)) hr hscale hu fun x hx ↦ by
    rw [hF_eq, mem_singleton_iff] at hx; rw [hx, hu0]

end ConcreteExamples

end Papers.arxiv_2311_12748
