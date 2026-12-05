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

public import Papers.arxiv_2311_12748.LocalHardyThickening

/-!
# Local Fractional Hardy Inequality under the Upper Aikawa Condition

Formalization of Theorem 4.2 of *Characterization of the upper Assouad codimension*: the local
fractional Hardy inequality on $B(z, 8r) \setminus F$ for Lipschitz functions vanishing on
$F = \mathrm{truncationSet}(E, z, r)$ when $E$ satisfies the upper Aikawa condition with
exponent $\alpha = sq$.

## Main declarations

- `Papers.arxiv_2311_12748.local_fractional_hardy`: Local fractional Hardy inequality on
  $B(z, 8r) \setminus F$ for Lipschitz functions vanishing on $F = \mathrm{truncationSet}(E, z, r)$
  when $E$ satisfies the upper Aikawa condition with exponent $\alpha = sq$ (Theorem 4.2).

## Source correspondence

- Theorem 4.2 (`\label{p.maz'ya_local}`): `local_fractional_hardy`.
-/

public section

namespace Papers.arxiv_2311_12748

open MeasureTheory Metric Set
open scoped ENNReal NNReal

section LocalHardy

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma abs_sub_trunc_le (u : X → ℝ) (n : ℕ) (x y : X) :
    |max 0 (|u x| - 1 / ((n : ℝ) + 1)) - max 0 (|u y| - 1 / ((n : ℝ) + 1))| ≤ |u x - u y| := by
  set a : ℝ := |u x| - 1 / ((n : ℝ) + 1)
  set b : ℝ := |u y| - 1 / ((n : ℝ) + 1)
  have hmax : |max (0 : ℝ) a - max (0 : ℝ) b| ≤ |a - b| := by
    rw [max_comm (0 : ℝ) a, max_comm (0 : ℝ) b]
    exact abs_max_sub_max_le_abs a b 0
  have hab : |a - b| = |(|u x| - |u y|)| := by congr 1; dsimp [a, b]; ring
  exact (hmax.trans hab.le).trans (abs_abs_sub_abs_le_abs_sub _ _)

/-- Local fractional Hardy inequality on `Metric.ball z (8 * r) \ F` for Lipschitz functions
vanishing on `F = truncationSet E z r`, when `E` is closed and satisfies the upper Aikawa
condition with exponent `s * q`. -/
theorem local_fractional_hardy {μ : Measure X} {c_μ : ℝ} (hcμ : 1 < c_μ)
    (hball_pos : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r))
    (hball_fin : ∀ (x : X) {r : ℝ}, 0 < r → μ (Metric.ball x r) < ⊤)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal c_μ * μ (Metric.ball x r))
    {q p s : ℝ} (hq1 : 1 < q) (hqp : q < p) (hs0 : 0 < s) (hs1 : s < 1)
    {E : Set X} (hE : IsClosed E)
    (hAik : SatisfiesUpperAikawa μ E (s * q)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {z : X}, z ∈ E → ∀ {r : ℝ}, 0 < r →
        ENNReal.ofReal r < scaleBound E →
        ∀ {u : X → ℝ} {L : ℝ≥0}, LipschitzWith L u →
          (∀ x ∈ truncationSet E z r, u x = 0) →
          ∫⁻ x in Metric.ball z (8 * r) \ truncationSet E z r,
            ENNReal.ofReal (|u x| ^ p) /
              ENNReal.ofReal (Metric.infDist x (truncationSet E z r) ^ (s * p)) ∂μ ≤
            ENNReal.ofReal C * fracEnergy μ s p (Metric.ball z (8 * r)) u := by
  obtain ⟨C, hC_pos, h_thick⟩ :=
    local_fractional_hardy_thickening_vanish hcμ hball_pos hball_fin hdoub hq1 hqp hs0 hs1 hE hAik
  refine ⟨C, hC_pos, ?_⟩
  intro z hz r hr hr_bound u L hu hu_zero
  have hp0 : 0 < p := zero_lt_one.trans (hq1.trans hqp)
  have hsp0 : 0 < s * p := mul_pos hs0 hp0
  set F : Set X := truncationSet E z r
  have hzF : z ∈ F := (truncationSet_mem_and_subset hE hz hr).1
  have hF_closed : IsClosed F := isClosed_closure
  set B_8r : Set X := Metric.ball z (8 * r)
  have hB8_meas : MeasurableSet B_8r := Metric.isOpen_ball.measurableSet
  have hB8F_meas : MeasurableSet (B_8r \ F) := hB8_meas.diff hF_closed.measurableSet
  let H_op : (X → ℝ) → X → ℝ≥0∞ := fun w x ↦
    ENNReal.ofReal (|w x| ^ p) / ENNReal.ofReal (Metric.infDist x F ^ (s * p))
  -- Approximate `|u|` from below by `u_n(x) = max(0, |u(x)| - 1 / (n + 1))`
  let u_n : ℕ → X → ℝ := fun n x ↦ max 0 (|u x| - 1 / ((n : ℝ) + 1))
  have hun_lip : ∀ n : ℕ, LipschitzWith L (u_n n) := fun n ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq]
      exact (abs_sub_trunc_le u n x y).trans (hu.dist_le_mul x y)
  have hun_thick : ∀ n : ℕ,
      ∃ τ : ℝ, 0 < τ ∧ ∀ x ∈ Metric.thickening τ F, u_n n x = 0 := by
    intro n
    let τ : ℝ := 1 / (((L : ℝ) + 1) * ((n : ℝ) + 1))
    refine ⟨τ, by positivity, fun x hx ↦ ?_⟩
    obtain ⟨y, hyF, hxy⟩ := Metric.mem_thickening_iff.mp hx
    have hux : |u x| ≤ 1 / ((n : ℝ) + 1) := by
      have h1 : dist (u x) (u y) ≤ (L : ℝ) * dist x y := hu.dist_le_mul x y
      rw [hu_zero y hyF, Real.dist_eq, sub_zero] at h1
      calc |u x| ≤ (L : ℝ) * dist x y := h1
        _ ≤ ((L : ℝ) + 1) * τ := by
          nlinarith [L.coe_nonneg, dist_nonneg (x := x) (y := y)]
        _ = 1 / ((n : ℝ) + 1) := by dsimp [τ]; field_simp
    dsimp [u_n]
    exact max_eq_left (by linarith)
  have hun_energy : ∀ n : ℕ, fracEnergy μ s p B_8r (u_n n) ≤ fracEnergy μ s p B_8r u := by
    intro n
    rw [fracEnergy_def, fracEnergy_def]
    refine setLIntegral_mono' hB8_meas fun x _ ↦ setLIntegral_mono' hB8_meas fun y _ ↦ ?_
    apply ENNReal.div_le_div_right
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_sub_trunc_le u n x y) hp0.le
  have hun_meas : ∀ n : ℕ, Measurable (H_op (u_n n)) := by
    intro n
    have hnum : Measurable fun x : X ↦ ENNReal.ofReal (|u_n n x| ^ p) := by
      have heq : (fun x : X ↦ ENNReal.ofReal (|u_n n x| ^ p)) =
          fun x : X ↦ (ENNReal.ofReal |u_n n x|) ^ p :=
        funext fun x ↦ (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le).symm
      rw [heq]
      exact (ENNReal.continuous_rpow_const (y := p)).measurable.comp
        (ENNReal.measurable_ofReal.comp (hun_lip n).continuous.measurable.norm)
    have hden : Measurable fun x : X ↦ ENNReal.ofReal (Metric.infDist x F ^ (s * p)) := by
      have heq : (fun x : X ↦ ENNReal.ofReal (Metric.infDist x F ^ (s * p))) =
          fun x : X ↦ (ENNReal.ofReal (Metric.infDist x F)) ^ (s * p) :=
        funext fun x ↦ (ENNReal.ofReal_rpow_of_nonneg Metric.infDist_nonneg hsp0.le).symm
      rw [heq]
      exact (ENNReal.continuous_rpow_const (y := s * p)).measurable.comp
        (ENNReal.measurable_ofReal.comp (Metric.continuous_infDist_pt F).measurable)
    exact hnum.div hden
  have hun_tendsto : ∀ x ∈ B_8r \ F,
      Filter.Tendsto (fun n : ℕ ↦ H_op (u_n n) x) Filter.atTop (nhds (H_op u x)) := by
    intro x hx
    have h_abs_tend : Filter.Tendsto (fun n : ℕ ↦ |u_n n x|) Filter.atTop (nhds |u x|) := by
      have h1 :
          Filter.Tendsto (fun n : ℕ ↦ |u x| - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds |u x|) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h2 : Filter.Tendsto (fun n : ℕ ↦ u_n n x) Filter.atTop (nhds (max 0 |u x|)) :=
        tendsto_const_nhds.max h1
      rw [max_eq_right (abs_nonneg _)] at h2
      have heq : (fun n : ℕ ↦ |u_n n x|) = fun n : ℕ ↦ u_n n x :=
        funext fun n ↦ abs_of_nonneg (le_max_left _ _)
      rw [heq]
      exact h2
    have h_num_tend :
        Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (|u_n n x| ^ p)) Filter.atTop
          (nhds (ENNReal.ofReal (|u x| ^ p))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_rpow_const hp0.le).tendsto _ |>.comp h_abs_tend)
    have h_den_pos : ENNReal.ofReal (Metric.infDist x F ^ (s * p)) ≠ 0 := by
      have hinf_pos : 0 < Metric.infDist x F :=
        (hF_closed.notMem_iff_infDist_pos ⟨z, hzF⟩).mp hx.2
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hinf_pos _)).ne'
    dsimp [H_op]
    rw [div_eq_mul_inv]
    simp_rw [div_eq_mul_inv]
    exact ENNReal.Tendsto.mul h_num_tend (Or.inr (ENNReal.inv_ne_top.mpr h_den_pos))
      tendsto_const_nhds (Or.inr ENNReal.ofReal_ne_top)
  have h_liminf_eq : ∀ x ∈ B_8r \ F,
      H_op u x = Filter.liminf (fun n : ℕ ↦ H_op (u_n n) x) Filter.atTop := fun x hx ↦
    (hun_tendsto x hx).liminf_eq.symm
  calc ∫⁻ x in B_8r \ F, H_op u x ∂μ
    _ = ∫⁻ x in B_8r \ F, Filter.liminf (fun n : ℕ ↦ H_op (u_n n) x) Filter.atTop ∂μ :=
      setLIntegral_congr_fun hB8F_meas h_liminf_eq
    _ ≤ Filter.liminf (fun n : ℕ ↦ ∫⁻ x in B_8r \ F, H_op (u_n n) x ∂μ) Filter.atTop :=
      lintegral_liminf_le hun_meas
    _ ≤ ENNReal.ofReal C * fracEnergy μ s p B_8r u := by
      refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n ↦ ?_)
      obtain ⟨τ, hτ, hτ_zero⟩ := hun_thick n
      exact (h_thick hz hr hr_bound (hun_lip n) hτ hτ_zero).trans
        (mul_le_mul_right (hun_energy n) _)

end LocalHardy

end Papers.arxiv_2311_12748
