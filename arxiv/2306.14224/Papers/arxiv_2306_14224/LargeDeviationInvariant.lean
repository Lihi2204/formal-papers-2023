module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stettner, "Long run stochastic
   control problems with general discounting", arXiv:2306.14224,
   https://arxiv.org/abs/2306.14224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14224.LargeDeviationErgodic

/-!
# Invariant Measure Characterization & Strict Positivity off the Invariant Measure (`Section 5`)

Formalization of Lemma `linv` (`\label{linv}`, `Ge.tex` lines 885–887) and Lemma `alem3`
(`\label{alem3}`, `Ge.tex` lines 890–898) of Łukasz Stettner, *Long run stochastic control
problems with general discounting* (`arXiv:2306.14224`).

## Main declarations

- `Papers.«arxiv-2306.14224».linv`: characterization of invariant measures of a Feller Markov
  kernel $K$ via $I(\nu) = 0$ (`\label{linv}`).
- `Papers.«arxiv-2306.14224».alem3_compact` & `alem3_of_satisfiesD1`: strict positivity
  $\inf_{\zeta \in C} I(\zeta) > 0$ on nonempty closed sets $C \subset \mathcal{P}(E)$ avoiding
  the unique invariant measure $\mu$, when $E$ is compact or complete separable metric with
  `\eqref{D.1}` (`\label{alem3}`).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2306_14224

/-! ### 1. Invariant Measure Characterization (`Lemma linv`) -/

section InvariantCharacterization

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

private lemma dvRateFunctional_nonneg (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    (ν : ProbabilityMeasure E) :
    0 ≤ dvRateFunctional K hFeller ν := by
  have : Nonempty {f : E →ᵇ ℝ // IsDVTestFun f} := ⟨⟨1, isDVTestFun_const_one⟩⟩
  by_cases hBdd : BddAbove (Set.range fun f : {f : E →ᵇ ℝ // IsDVTestFun f} ↦
      ∫ x, dvLogRatio K hFeller f.1 f.2 x ∂(ν : Measure E))
  · let f1 : {f : E →ᵇ ℝ // IsDVTestFun f} := ⟨1, isDVTestFun_const_one⟩
    have hzero : ∫ x, dvLogRatio K hFeller f1.1 f1.2 x ∂(ν : Measure E) = 0 := by
      have heq : (dvLogRatio K hFeller f1.1 f1.2 : E → ℝ) = fun _ ↦ 0 := by
        ext x; simp [dvLogRatio_apply, f1]
      rw [heq, integral_zero]
    rw [← hzero]
    exact le_ciSup hBdd f1
  · exact (Real.iSup_of_not_bddAbove hBdd).ge

/-- **Lemma (`\label{linv}`)** (`Ge.tex`, lines 885–887): For a Feller Markov kernel $K$ on a
metric space $E$ and $\nu \in \mathcal{P}(E)$, $I(\nu) = 0$ (with finite supremum) if and only if
$\nu$ is an invariant measure for $K$, i.e., $\int_E (Kg)(x)\,\nu(dx) = \int_E g(x)\,\nu(dx)$ for
all $g \in C_b(E)$. -/
theorem linv (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    (ν : ProbabilityMeasure E) :
    (BddAbove (Set.range fun f : {f : E →ᵇ ℝ // IsDVTestFun f} ↦
        ∫ x, dvLogRatio K hFeller f.1 f.2 x ∂(ν : Measure E)) ∧
      dvRateFunctional K hFeller ν = 0) ↔
      ∀ g : E →ᵇ ℝ, ∫ x, (∫ y, g y ∂K x) ∂(ν : Measure E) = ∫ x, g x ∂(ν : Measure E) := by
  have : Nonempty E := ν.nonempty
  have : Nonempty {f : E →ᵇ ℝ // IsDVTestFun f} := ⟨⟨1, isDVTestFun_const_one⟩⟩
  constructor
  · rintro ⟨hBdd, hI⟩ g
    let B : ℝ := ‖g‖ + 1
    have hB_pos : 0 < B := by dsimp only [B]; linarith [norm_nonneg g]
    let Δ : ℝ := ∫ x, g x ∂(ν : Measure E) - ∫ x, (∫ y, g y ∂K x) ∂(ν : Measure E)
    suffices hΔ_zero : Δ = 0 by
      dsimp only [Δ] at hΔ_zero
      exact (sub_eq_zero.mp hΔ_zero).symm
    by_contra hΔ_ne
    let t : ℝ := (if 0 < Δ then 1 else -1) * min (1 / (2 * B)) (|Δ| / (8 * B ^ 2))
    have ht_abs : |t| = min (1 / (2 * B)) (|Δ| / (8 * B ^ 2)) := by
      dsimp only [t]
      rw [abs_mul, abs_of_nonneg (le_min (by positivity : (0 : ℝ) ≤ _) (by positivity))]
      split_ifs <;> simp
    have ht_pos_abs : 0 < |t| := by
      rw [ht_abs]
      exact lt_min (by positivity) (div_pos (abs_pos.mpr hΔ_ne) (by positivity))
    have htB_le : |t| * B ≤ 1 / 2 := by
      calc
        |t| * B ≤ (1 / (2 * B)) * B :=
          mul_le_mul_of_nonneg_right (ht_abs.le.trans (min_le_left _ _)) hB_pos.le
        _ = 1 / 2 := by field_simp [hB_pos.ne']
    have htΔ_eq : t * Δ = |t| * |Δ| := by
      have hmin0 : 0 ≤ min (1 / (2 * B)) (|Δ| / (8 * B ^ 2)) :=
        le_min (by positivity : (0 : ℝ) ≤ _) (by positivity)
      dsimp only [t]
      split_ifs with hpos
      · rw [one_mul, abs_of_pos hpos,
          abs_of_nonneg (le_min (by positivity : (0 : ℝ) ≤ _) (by positivity))]
      · push Not at hpos
        have hneg : Δ < 0 := lt_of_le_of_ne hpos hΔ_ne
        rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg hmin0, abs_of_neg hneg]
        ring
    let ft : E →ᵇ ℝ := 1 + t • g
    have hft_eval : ∀ x : E, ft x = 1 + t * g x := fun x ↦ by
      dsimp only [ft]
      rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_one, Pi.one_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have htg_abs : ∀ x : E, |t * g x| ≤ 1 / 2 := fun x ↦ by
      rw [abs_mul]
      calc
        |t| * |g x| ≤ |t| * B :=
          mul_le_mul_of_nonneg_left ((g.norm_coe_le_norm x).trans (by dsimp only [B]; linarith))
            (abs_nonneg t)
        _ ≤ 1 / 2 := htB_le
    have hft_ge : ∀ x : E, 1 / 2 ≤ ft x := fun x ↦ by
      rw [hft_eval]; linarith [(abs_le.mp (htg_abs x)).1]
    have hft_div : IsDVTestFun ft := ⟨⟨1 / 2, by norm_num, hft_ge⟩⟩
    have hKft_eval : ∀ x : E, ∫ y, ft y ∂K x = 1 + t * ∫ y, g y ∂K x := by
      intro x
      have heq : (ft : E → ℝ) = fun y ↦ 1 + t * g y := by ext y; exact hft_eval y
      rw [heq, integral_add (integrable_const 1) ((g.integrable _).const_mul t),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    have htKg_abs : ∀ x : E, |t * ∫ y, g y ∂K x| ≤ 1 / 2 := by
      intro x
      rw [abs_mul]
      have hint_le : |∫ y, g y ∂K x| ≤ B := by
        calc
          |∫ y, g y ∂K x| ≤ ∫ y, |g y| ∂K x := abs_integral_le_integral_abs
          _ ≤ ∫ _y, B ∂K x :=
              integral_mono (g.integrable _).abs (integrable_const B) fun y ↦
                (g.norm_coe_le_norm y).trans (by dsimp only [B]; linarith)
          _ = B := by simp
      exact (mul_le_mul_of_nonneg_left hint_le (abs_nonneg t)).trans htB_le
    have hlog_step : ∀ u v : ℝ, |u| ≤ 1 / 2 → |v| ≤ 1 / 2 →
        (u - v) - 2 * u ^ 2 ≤ Real.log (1 + u) - Real.log (1 + v) := by
      intro u v hu hv
      have hu1 : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
      have hv1 : 1 / 2 ≤ 1 + v := by linarith [(abs_le.mp hv).1]
      have hlog_v : Real.log (1 + v) ≤ v := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + v)]
      have hlog_u_inv : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
      have hinv_le : (1 + u)⁻¹ - 1 ≤ -u + 2 * u ^ 2 := by
        rw [sub_le_iff_le_add]
        have hpos1 : 0 < 1 + u := by linarith
        rw [inv_le_iff_one_le_mul₀ hpos1]
        have hcubic : 0 ≤ u ^ 2 * (1 + 2 * u) := mul_nonneg (sq_nonneg u) (by linarith)
        nlinarith
      have hlog_u : u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
        rw [← neg_neg (Real.log (1 + u)), ← Real.log_inv]
        linarith
      linarith
    have hpt_le : ∀ x : E,
        (t * g x - t * ∫ y, g y ∂K x) - 2 * t ^ 2 * B ^ 2 ≤
          dvLogRatio K hFeller ft hft_div x := by
      intro x
      rw [dvLogRatio_apply, Real.log_div (by linarith [hft_ge x])
        (by rw [hKft_eval]; linarith [(abs_le.mp (htKg_abs x)).1]),
        hft_eval, hKft_eval]
      have h1 := hlog_step (t * g x) (t * ∫ y, g y ∂K x) (htg_abs x) (htKg_abs x)
      have hsq : (t * g x) ^ 2 ≤ t ^ 2 * B ^ 2 := by
        have hgx : |g x| ≤ B :=
          (g.norm_coe_le_norm x).trans (by dsimp only [B]; linarith)
        have hgx2 : (g x) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hB_pos]; exact hgx)
        calc
          (t * g x) ^ 2 = t ^ 2 * (g x) ^ 2 := by ring
          _ ≤ t ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hgx2 (sq_nonneg t)
      linarith
    let Kg : E →ᵇ ℝ :=
      { toFun := fun x ↦ ∫ y, g y ∂K x
        continuous_toFun := hFeller g
        map_bounded' := ⟨2 * B, fun x₁ x₂ ↦ by
          have hb : ∀ x : E, |∫ y, g y ∂K x| ≤ B := fun x ↦ by
            calc
              |∫ y, g y ∂K x| ≤ ∫ y, |g y| ∂K x := abs_integral_le_integral_abs
              _ ≤ ∫ _y, B ∂K x :=
                  integral_mono (g.integrable _).abs (integrable_const B) fun y ↦
                    (g.norm_coe_le_norm y).trans (by dsimp only [B]; linarith)
              _ = B := by simp
          rw [Real.dist_eq]
          linarith [abs_sub (∫ y, g y ∂K x₁) (∫ y, g y ∂K x₂), hb x₁, hb x₂]⟩ }
    have hint_ge :
        t * Δ - 2 * t ^ 2 * B ^ 2 ≤
          ∫ x, dvLogRatio K hFeller ft hft_div x ∂(ν : Measure E) := by
      have h_lhs_eq :
          ∫ x, ((t * g x - t * Kg x) - 2 * t ^ 2 * B ^ 2) ∂(ν : Measure E) =
            t * Δ - 2 * t ^ 2 * B ^ 2 := by
        have hsub1 :
            ∫ x, (t * g x - t * Kg x - 2 * t ^ 2 * B ^ 2) ∂(ν : Measure E) =
              (∫ x, (t * g x - t * Kg x) ∂(ν : Measure E)) -
                ∫ _x, 2 * t ^ 2 * B ^ 2 ∂(ν : Measure E) :=
          integral_sub (((g.integrable _).const_mul t).sub ((Kg.integrable _).const_mul t))
            (integrable_const _)
        have hsub2 :
            ∫ x, (t * g x - t * Kg x) ∂(ν : Measure E) =
              (∫ x, t * g x ∂(ν : Measure E)) - ∫ x, t * Kg x ∂(ν : Measure E) :=
          integral_sub ((g.integrable _).const_mul t) ((Kg.integrable _).const_mul t)
        change ∫ x, (t * g x - t * Kg x - 2 * t ^ 2 * B ^ 2) ∂(ν : Measure E) = _
        rw [hsub1, hsub2, integral_const_mul, integral_const_mul,
          integral_const, probReal_univ, one_smul]
        dsimp only [Δ, Kg, BoundedContinuousFunction.coe_mk]
        ring
      rw [← h_lhs_eq]
      exact integral_mono
        ((((g.integrable _).const_mul t).sub ((Kg.integrable _).const_mul t)).sub
          (integrable_const _))
        ((dvLogRatio K hFeller ft hft_div).integrable _) hpt_le
    have hint_le_zero : ∫ x, dvLogRatio K hFeller ft hft_div x ∂(ν : Measure E) ≤ 0 :=
      (le_ciSup hBdd ⟨ft, hft_div⟩).trans_eq hI
    have hquad_le : 2 * t ^ 2 * B ^ 2 ≤ (1 / 4) * (|t| * |Δ|) := by
      have ht_le2 : |t| ≤ |Δ| / (8 * B ^ 2) := ht_abs.le.trans (min_le_right _ _)
      calc
        2 * t ^ 2 * B ^ 2 = 2 * |t| * |t| * B ^ 2 := by rw [← sq_abs t]; ring
        _ ≤ 2 * |t| * (|Δ| / (8 * B ^ 2)) * B ^ 2 := by
            have := mul_le_mul_of_nonneg_left ht_le2 (by positivity : 0 ≤ 2 * |t|)
            nlinarith [sq_nonneg B]
        _ = (1 / 4) * (|t| * |Δ|) := by field_simp [hB_pos.ne']; ring
    have hpos_diff : 0 < t * Δ - 2 * t ^ 2 * B ^ 2 := by
      have hprod_pos : 0 < |t| * |Δ| := mul_pos ht_pos_abs (abs_pos.mpr hΔ_ne)
      linarith
    linarith
  · intro hinv
    have h_all_le : ∀ f : {f : E →ᵇ ℝ // IsDVTestFun f},
        ∫ x, dvLogRatio K hFeller f.1 f.2 x ∂(ν : Measure E) ≤ 0 := by
      intro f
      obtain ⟨a, ha0, hfa⟩ := f.2.pos
      let Kf : E →ᵇ ℝ :=
        { toFun := fun x ↦ ∫ y, f.1 y ∂K x
          continuous_toFun := hFeller f.1
          map_bounded' := ⟨2 * (‖f.1‖ + 1), fun x₁ x₂ ↦ by
            have hb : ∀ x : E, |∫ y, f.1 y ∂K x| ≤ ‖f.1‖ + 1 := fun x ↦ by
              calc
                |∫ y, f.1 y ∂K x| ≤ ∫ y, |f.1 y| ∂K x := abs_integral_le_integral_abs
                _ ≤ ∫ _y, ‖f.1‖ + 1 ∂K x :=
                    integral_mono (f.1.integrable _).abs (integrable_const _) fun y ↦
                      (f.1.norm_coe_le_norm y).trans (by linarith)
                _ = ‖f.1‖ + 1 := by simp
            rw [Real.dist_eq]
            linarith [abs_sub (∫ y, f.1 y ∂K x₁) (∫ y, f.1 y ∂K x₂), hb x₁, hb x₂]⟩ }
      let logf : E →ᵇ ℝ :=
        { toFun := fun x ↦ Real.log (f.1 x)
          continuous_toFun := f.1.continuous.log fun x ↦ (ha0.trans_le (hfa x)).ne'
          map_bounded' := ⟨2 * (|Real.log a| + |Real.log (‖f.1‖ + 1)|), fun x₁ x₂ ↦ by
            have hb : ∀ x : E,
                |Real.log (f.1 x)| ≤ |Real.log a| + |Real.log (‖f.1‖ + 1)| := fun x ↦ by
              rw [abs_le]
              constructor
              · have := Real.log_le_log ha0 (hfa x)
                linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log (‖f.1‖ + 1))]
              · have hfnorm : f.1 x ≤ ‖f.1‖ + 1 :=
                  ((le_abs_self _).trans (f.1.norm_coe_le_norm x)).trans (by linarith)
                have := Real.log_le_log (ha0.trans_le (hfa x)) hfnorm
                linarith [le_abs_self (Real.log (‖f.1‖ + 1)), abs_nonneg (Real.log a)]
            rw [Real.dist_eq]
            linarith [abs_sub (Real.log (f.1 x₁)) (Real.log (f.1 x₂)), hb x₁, hb x₂]⟩ }
      let logKf : E →ᵇ ℝ :=
        { toFun := fun x ↦ Real.log (Kf x)
          continuous_toFun := Kf.continuous.log fun x ↦ (f.2.integral_pos K x).ne'
          map_bounded' := ⟨2 * (|Real.log a| + |Real.log (‖f.1‖ + 1)|), fun x₁ x₂ ↦ by
            have hb : ∀ x : E,
                |Real.log (Kf x)| ≤ |Real.log a| + |Real.log (‖f.1‖ + 1)| := fun x ↦ by
              have hZ_ge : a ≤ Kf x := by
                calc
                  a = ∫ _y, a ∂K x := by simp
                  _ ≤ ∫ y, f.1 y ∂K x := integral_mono (integrable_const a) (f.1.integrable _) hfa
              have hZ_le : Kf x ≤ ‖f.1‖ + 1 := by
                calc
                  ∫ y, f.1 y ∂K x ≤ ∫ _y, ‖f.1‖ + 1 ∂K x :=
                    integral_mono (f.1.integrable _) (integrable_const _) fun y ↦
                      ((le_abs_self _).trans (f.1.norm_coe_le_norm y)).trans (by linarith)
                  _ = ‖f.1‖ + 1 := by simp
              rw [abs_le]
              constructor
              · have h1 := Real.log_le_log ha0 hZ_ge
                linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log (‖f.1‖ + 1))]
              · have h2 := Real.log_le_log (f.2.integral_pos K x) hZ_le
                dsimp only [Kf, BoundedContinuousFunction.coe_mk] at h2 ⊢
                linarith [le_abs_self (Real.log (‖f.1‖ + 1)), abs_nonneg (Real.log a)]
            rw [Real.dist_eq]
            linarith [abs_sub (Real.log (Kf x₁)) (Real.log (Kf x₂)), hb x₁, hb x₂]⟩ }
      have heq_dv : (dvLogRatio K hFeller f.1 f.2 : E → ℝ) = fun x ↦ logf x - logKf x := by
        ext x
        rw [dvLogRatio_apply]
        dsimp only [logf, logKf, Kf, BoundedContinuousFunction.coe_mk]
        exact Real.log_div (ha0.trans_le (hfa x)).ne' (f.2.integral_pos K x).ne'
      rw [heq_dv, integral_sub (logf.integrable _) (logKf.integrable _)]
      have hjensen_pt : ∀ x : E, ∫ y, logf y ∂K x ≤ logKf x := by
        intro x
        have hc₀ : 0 < Kf x := f.2.integral_pos K x
        have hpt : ∀ y : E, logf y - logKf x ≤ f.1 y / Kf x - 1 := by
          intro y
          dsimp only [logf, logKf, BoundedContinuousFunction.coe_mk]
          rw [← Real.log_div (ha0.trans_le (hfa y)).ne' hc₀.ne']
          exact Real.log_le_sub_one_of_pos (div_pos (ha0.trans_le (hfa y)) hc₀)
        have hint_sub : ∫ y, (logf y - logKf x) ∂K x ≤ 0 := by
          calc
            ∫ y, (logf y - logKf x) ∂K x
              ≤ ∫ y, (f.1 y / Kf x - 1) ∂K x :=
                integral_mono ((logf.integrable _).sub (integrable_const _))
                  (((f.1.integrable _).div_const _).sub (integrable_const _)) hpt
            _ = (∫ y, f.1 y ∂K x) / Kf x - 1 := by
                rw [integral_sub ((f.1.integrable _).div_const _) (integrable_const _),
                  integral_div, integral_const, probReal_univ, one_smul]
            _ = 0 := by
                change Kf x / Kf x - 1 = 0
                rw [div_self hc₀.ne', sub_self]
        rw [integral_sub (logf.integrable _) (integrable_const _),
          integral_const, probReal_univ, one_smul] at hint_sub
        linarith
      have hint_jensen :
          ∫ x, (∫ y, logf y ∂K x) ∂(ν : Measure E) ≤ ∫ x, logKf x ∂(ν : Measure E) :=
        integral_mono
          (by
            have hKlog : Continuous (fun x ↦ ∫ y, logf y ∂K x) := hFeller logf
            let Klog : E →ᵇ ℝ :=
              { toFun := fun x ↦ ∫ y, logf y ∂K x
                continuous_toFun := hKlog
                map_bounded' := ⟨2 * ‖logf‖, fun x₁ x₂ ↦ by
                  have hb : ∀ x : E, |∫ y, logf y ∂K x| ≤ ‖logf‖ := fun x ↦ by
                    calc
                      |∫ y, logf y ∂K x| ≤ ∫ y, |logf y| ∂K x := abs_integral_le_integral_abs
                      _ ≤ ∫ _y, ‖logf‖ ∂K x :=
                          integral_mono (logf.integrable _).abs (integrable_const _)
                            (fun y ↦ logf.norm_coe_le_norm y)
                      _ = ‖logf‖ := by simp
                  rw [Real.dist_eq]
                  linarith [abs_sub (∫ y, logf y ∂K x₁) (∫ y, logf y ∂K x₂), hb x₁, hb x₂]⟩ }
            exact Klog.integrable _)
          (logKf.integrable _) hjensen_pt
      have hinv_logf := hinv logf
      change ∫ x, (∫ y, logf y ∂K x) ∂(ν : Measure E) = ∫ x, logf x ∂(ν : Measure E) at hinv_logf
      linarith
    have hBdd : BddAbove (Set.range fun f : {f : E →ᵇ ℝ // IsDVTestFun f} ↦
        ∫ x, dvLogRatio K hFeller f.1 f.2 x ∂(ν : Measure E)) :=
      ⟨0, Set.forall_mem_range.mpr h_all_le⟩
    refine ⟨hBdd, le_antisymm (ciSup_le h_all_le) ?_⟩
    let f1 : {f : E →ᵇ ℝ // IsDVTestFun f} := ⟨1, isDVTestFun_const_one⟩
    have hzero : ∫ x, dvLogRatio K hFeller f1.1 f1.2 x ∂(ν : Measure E) = 0 := by
      have heq : (dvLogRatio K hFeller f1.1 f1.2 : E → ℝ) = fun _ ↦ 0 := by
        ext x; simp [dvLogRatio_apply, f1]
      rw [heq, integral_zero]
    rw [← hzero]
    exact le_ciSup hBdd f1

/-! ### 2. Strict Positivity off the Unique Invariant Measure (`Lemma A.3` / `Lemma alem3`) -/

private lemma alem3_of_compact_sublevel (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    (μ : ProbabilityMeasure E)
    (huniq : ∀ ν : ProbabilityMeasure E,
      (∀ g : E →ᵇ ℝ, ∫ x, (∫ y, g y ∂K x) ∂(ν : Measure E) = ∫ x, g x ∂(ν : Measure E)) →
      ν = μ)
    {C : Set (ProbabilityMeasure E)} (_hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hμ_not_mem : μ ∉ C)
    (hsub_compact : ∀ q : ℝ, 0 < q → IsCompact (dvSublevel K hFeller q)) :
    ∃ q : ℝ, 0 < q ∧ Disjoint C (dvSublevel K hFeller q) := by
  have : Nonempty E := μ.nonempty
  have : Nonempty {f : E →ᵇ ℝ // IsDVTestFun f} := ⟨⟨1, isDVTestFun_const_one⟩⟩
  by_contra hnot
  push Not at hnot
  let S_n : ℕ → Set (ProbabilityMeasure E) :=
    fun n ↦ C ∩ dvSublevel K hFeller (1 / ((n : ℝ) + 1))
  have hSn_closed : ∀ n : ℕ, IsClosed (S_n n) := fun n ↦
    hC_closed.inter (isClosed_dvSublevel K hFeller _)
  have hSn_compact : ∀ n : ℕ, IsCompact (S_n n) := fun n ↦
    (hsub_compact (1 / ((n : ℝ) + 1)) (by positivity)).inter_left hC_closed
  have hSn_anti : Antitone S_n := by
    intro m n hmn ζ ⟨hζC, hζsub⟩
    refine ⟨hζC, fun f ↦ (hζsub f).trans ?_⟩
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact one_div_le_one_div_of_le (by positivity) hle
  have hSn_ne : ∀ n : ℕ, (S_n n).Nonempty := by
    intro n
    have hnd := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    rw [Set.not_disjoint_iff] at hnd
    obtain ⟨ζ, hζC, hζsub⟩ := hnd
    exact ⟨ζ, hζC, hζsub⟩
  obtain ⟨ζ₀, hζ₀_mem⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S_n
      (fun n ↦ hSn_anti (Nat.le_succ n)) hSn_ne (hSn_compact 0) hSn_closed
  rw [Set.mem_iInter] at hζ₀_mem
  have hζ₀_C : ζ₀ ∈ C := (hζ₀_mem 0).1
  have hζ₀_all_le : ∀ f : {f : E →ᵇ ℝ // IsDVTestFun f},
      ∫ x, dvLogRatio K hFeller f.1 f.2 x ∂(ζ₀ : Measure E) ≤ 0 := by
    intro f
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hstep := (hζ₀_mem n).2 f
    have hfrac : 1 / ((n : ℝ) + 1) ≤ ε := by
      have hn1 : 1 / ε < (n : ℝ) + 1 := by linarith
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hn1
      linarith
    linarith
  have hζ₀_bdd : BddAbove (Set.range fun f : {f : E →ᵇ ℝ // IsDVTestFun f} ↦
      ∫ x, dvLogRatio K hFeller f.1 f.2 x ∂(ζ₀ : Measure E)) :=
    ⟨0, Set.forall_mem_range.mpr hζ₀_all_le⟩
  have hζ₀_I : dvRateFunctional K hFeller ζ₀ = 0 :=
    le_antisymm (ciSup_le hζ₀_all_le) (dvRateFunctional_nonneg K hFeller ζ₀)
  have hζ₀_inv := (linv K hFeller ζ₀).mp ⟨hζ₀_bdd, hζ₀_I⟩
  have hζ₀_eq_μ : ζ₀ = μ := huniq ζ₀ hζ₀_inv
  exact hμ_not_mem (hζ₀_eq_μ ▸ hζ₀_C)

/-- **Lemma A.3 (`\label{alem3}`)** (`Ge.tex`, lines 890–898, compact state space): When $E$ is a
compact metric space and $K$ has a unique invariant probability measure $\mu \notin C$ for a
nonempty closed set $C \subset \mathcal{P}(E)$, $\inf_{\zeta \in C} I(\zeta) > 0$ (expressed as
disjointness of $C$ from a positive-level sublevel set `dvSublevel K hFeller q`). -/
theorem alem3_compact [CompactSpace E] (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    (μ : ProbabilityMeasure E)
    (huniq : ∀ ν : ProbabilityMeasure E,
      (∀ g : E →ᵇ ℝ, ∫ x, (∫ y, g y ∂K x) ∂(ν : Measure E) = ∫ x, g x ∂(ν : Measure E)) →
      ν = μ)
    {C : Set (ProbabilityMeasure E)} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hμ_not_mem : μ ∉ C) :
    ∃ q : ℝ, 0 < q ∧ Disjoint C (dvSublevel K hFeller q) :=
  alem3_of_compact_sublevel K hFeller μ huniq hC_ne hC_closed hμ_not_mem
    fun q _ ↦ alem1_compact K hFeller q

/-- **Lemma A.3 (`\label{alem3}`)** (`Ge.tex`, lines 890–898, complete separable metric space under
`\eqref{D.1}`): When $E$ is a complete separable metric space, $K$ satisfies `\eqref{D.1}`, and
$K$ has a unique invariant probability measure $\mu \notin C$ for a nonempty closed set
$C \subset \mathcal{P}(E)$, $\inf_{\zeta \in C} I(\zeta) > 0$. -/
theorem alem3_of_satisfiesD1 [CompleteSpace E] [SecondCountableTopology E]
    (K : Kernel E E) [IsMarkovKernel K]
    (hFeller : ∀ g : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, g y ∂K x))
    {η : ProbabilityMeasure E} {p : E → E → ℝ} {M : ℝ}
    (hD1 : SatisfiesD1 K η p M)
    (μ : ProbabilityMeasure E)
    (huniq : ∀ ν : ProbabilityMeasure E,
      (∀ g : E →ᵇ ℝ, ∫ x, (∫ y, g y ∂K x) ∂(ν : Measure E) = ∫ x, g x ∂(ν : Measure E)) →
      ν = μ)
    {C : Set (ProbabilityMeasure E)} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hμ_not_mem : μ ∉ C) :
    ∃ q : ℝ, 0 < q ∧ Disjoint C (dvSublevel K hFeller q) :=
  alem3_of_compact_sublevel K hFeller μ huniq hC_ne hC_closed hμ_not_mem
    fun q _ ↦ alem1_of_satisfiesD1 K hFeller hD1 q

end InvariantCharacterization

end Papers.arxiv_2306_14224
