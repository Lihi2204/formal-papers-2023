module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17151.Symmetrization

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Metrizable.Basic

/-!
# Quadratic PAC-Bayesian Suprema, Rational Minimax Representation, and Swap-MGF Contraction

This module develops the shared PAC-Bayesian variational and measurability infrastructure for the
random-design (`RandomDesign`) and transductive (`Transductive`) localization bounds in
*"Local Risk Bounds for Statistical Aggregation"* (`arXiv:2306.17151v1`) under standard Lean axioms:

1. **Measurability of unique minimizers on compact boxes**: `measurable_of_unique_minimizer_box`,
   showing that a unique Carathéodory minimizer on $[-b, b]^m$ is Borel-measurable.
2. **Rational minimax representation for concave-quadratic PAC-Bayesian suprema**:
   `pacBayes_concave_quad_eq_ciInf_rat`, expressing
   $\sup_{\rho : D_{\mathrm{KL}}(\rho, \nu) \neq \top} \{\int L\,d\rho - \frac{c}{n}\sum_i
   (f_\rho(X_i) - Y_i)^2 - D_{\mathrm{KL}}(\rho, \nu)\}$ as a countable $\mathbb{Q}^n$-infimum of
   log-partition functions.
3. **Two-sample quadratic PAC-Bayesian supremum, Borel measurability, and swap-MGF bound**:
   `twoSamplePacBayesSup`, `le_twoSamplePacBayesSup`, `twoSamplePacBayesSup_eq_rat`,
   `measurable_twoSamplePacBayesSup_family`, and `twoSamplePacBayesSup_swap_mgf_le_one`.

## Main declarations

- `Papers.arxiv_2306_17151.measurable_of_unique_minimizer_box`,
  `Papers.arxiv_2306_17151.pacBayes_concave_quad_eq_ciInf_rat`.
- `Papers.arxiv_2306_17151.twoSamplePacBayesSup`,
  `Papers.arxiv_2306_17151.le_twoSamplePacBayesSup`,
  `Papers.arxiv_2306_17151.twoSamplePacBayesSup_eq_rat`,
  `Papers.arxiv_2306_17151.measurable_twoSamplePacBayesSup_family`,
  `Papers.arxiv_2306_17151.twoSamplePacBayesSup_swap_mgf_le_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Appendix A.5 (`\label{sec:proof-random-design-localization}`, Lemma 3, lines 2380–2564):
  symmetrization, quadratic-loss contraction, and Donsker–Varadhan + Rademacher Hoeffding MGF bound
  for the localized two-sample empirical-process supremum.
- Appendix A.6 (Theorem 5 proof, lines 2867–2886): coordinate-swap MGF bound for the transductive
  localized two-sample PAC-Bayesian supremum.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

/-! ### 1. Borel Measurability of Unique Minimizers on Compact Boxes -/

section UniqueMinimizerMeasurability

private lemma ciInf_subtype_eq_min_on_compact {X : Type*} [PseudoMetricSpace X] {B D : Set X}
    (hD_sub : D ⊆ B) (hD_dense : B ⊆ closure D) [Nonempty D]
    {g : X → ℝ} (hg : Continuous g) {v₀ : X} (hv₀_mem : v₀ ∈ B)
    (hv₀_min : ∀ v ∈ B, g v₀ ≤ g v) : (⨅ d : D, g d.1) = g v₀ := by
  have hbdd : BddBelow (Set.range fun d : D ↦ g d.1) :=
    ⟨g v₀, by rintro _ ⟨d, rfl⟩; exact hv₀_min d.1 (hD_sub d.2)⟩
  refine le_antisymm ?_ (le_ciInf fun d ↦ hv₀_min d.1 (hD_sub d.2))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := v₀)) ε hε
  obtain ⟨y, hyD, hy_dist⟩ := Metric.mem_closure_iff.mp (hD_dense hv₀_mem) δ hδ_pos
  have hgy : |g y - g v₀| < ε := by simpa [Real.dist_eq] using hδ (dist_comm v₀ y ▸ hy_dist)
  linarith [ciInf_le hbdd ⟨y, hyD⟩, (abs_lt.mp hgy).2]

/-- **Borel measurability of a unique Carathéodory minimizer on $[-b, b]^m$**: if $\Psi(a, v)$ is
measurable in $a$ for each $v \in \mathbb{R}^m$ and continuous in $v$ for each $a$, and $v^\star(a)$
is the unique minimizer of $\Psi(a, \cdot)$ on $[-b, b]^m$, then $v^\star$ is measurable. -/
theorem measurable_of_unique_minimizer_box {A : Type*} [MeasurableSpace A] {m : ℕ} {b : ℝ}
    (hb : 0 ≤ b) {Ψ : A → (Fin m → ℝ) → ℝ} {vStar : A → Fin m → ℝ}
    (hΨ_meas : ∀ v, Measurable (fun a ↦ Ψ a v)) (hΨ_cont : ∀ a, Continuous (Ψ a))
    (hv_mem : ∀ a j, |vStar a j| ≤ b)
    (hv_min : ∀ a v, (∀ j, |v j| ≤ b) →
      Ψ a (vStar a) ≤ Ψ a v ∧ (Ψ a v ≤ Ψ a (vStar a) → v = vStar a)) :
    Measurable vStar := by
  rw [measurable_pi_iff]; intro i; refine measurable_of_Iic fun c ↦ ?_
  by_cases hcb : c < -b
  · have hemp : (fun a ↦ vStar a i) ⁻¹' Set.Iic c = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun a ha ↦ by linarith [(abs_le.mp (hv_mem a i)).1, show vStar a i ≤ c from ha]
    rw [hemp]; exact MeasurableSet.empty
  · push Not at hcb
    let K : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-b) b
    let B : Set (Fin m → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc (-b) (if j = i then min c b else b)
    have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hB_sub_K : B ⊆ K := fun v hv j hj ↦ by
      have hvj := hv j hj; refine ⟨hvj.1, hvj.2.trans ?_⟩; by_cases hji : j = i <;> simp [hji]
    have hB_nonempty : B.Nonempty := ⟨fun _ ↦ -b, fun j _ ↦ by
      refine ⟨le_rfl, ?_⟩
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte]; exact le_min hcb (by linarith)
      · simp only [hji, ↓reduceIte]; linarith⟩
    have hK_nonempty : K.Nonempty := hB_nonempty.mono hB_sub_K
    obtain ⟨DK, hDK_sub, hDK_cnt, hDK_cl⟩ := hK_comp.exists_countable_dense_subset
    obtain ⟨DB, hDB_sub, hDB_cnt, hDB_cl⟩ := hB_comp.exists_countable_dense_subset
    have hDK_ne : DK.Nonempty := by
      rcases hK_nonempty with ⟨x, hx⟩
      obtain ⟨y, hy, _⟩ := Metric.mem_closure_iff.mp (hDK_cl hx) 1 zero_lt_one; exact ⟨y, hy⟩
    have hDB_ne : DB.Nonempty := by
      rcases hB_nonempty with ⟨x, hx⟩
      obtain ⟨y, hy, _⟩ := Metric.mem_closure_iff.mp (hDB_cl hx) 1 zero_lt_one; exact ⟨y, hy⟩
    have : Nonempty DK := hDK_ne.to_subtype; have : Nonempty DB := hDB_ne.to_subtype
    have : Countable DK := hDK_cnt.to_subtype; have : Countable DB := hDB_cnt.to_subtype
    have hK_iff (v : Fin m → ℝ) : v ∈ K ↔ ∀ j, |v j| ≤ b :=
      ⟨fun hv j ↦ abs_le.mpr (hv j (Set.mem_univ j)), fun hv j _ ↦ abs_le.mp (hv j)⟩
    have h_pre_eq : (fun a ↦ vStar a i) ⁻¹' Set.Iic c =
        {a : A | (⨅ d : DB, Ψ a d.1) ≤ (⨅ d : DK, Ψ a d.1)} := by
      ext a
      have hvK : vStar a ∈ K := (hK_iff _).mpr (hv_mem a)
      have hmin_K : ∀ v ∈ K, Ψ a (vStar a) ≤ Ψ a v := fun v hv ↦ (hv_min a v ((hK_iff v).mp hv)).1
      have h_inf_K : (⨅ d : DK, Ψ a d.1) = Ψ a (vStar a) :=
        ciInf_subtype_eq_min_on_compact hDK_sub hDK_cl (hΨ_cont a) hvK hmin_K
      obtain ⟨vB, hvB_mem, hvB_min⟩ := hB_comp.exists_isMinOn hB_nonempty (hΨ_cont a).continuousOn
      have h_inf_B : (⨅ d : DB, Ψ a d.1) = Ψ a vB := ciInf_subtype_eq_min_on_compact
        hDB_sub hDB_cl (hΨ_cont a) hvB_mem (fun v hv ↦ isMinOn_iff.mp hvB_min v hv)
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred, h_inf_K, h_inf_B]
      constructor
      · intro hle
        have hvB' : vStar a ∈ B := fun j _ ↦ by
          obtain ⟨hj1, hj2⟩ := abs_le.mp (hv_mem a j); refine ⟨hj1, ?_⟩
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte]; exact le_min hle hj2
          · simp only [hji, ↓reduceIte]; exact hj2
        exact isMinOn_iff.mp hvB_min (vStar a) hvB'
      · intro hle
        have heq : vB = vStar a := (hv_min a vB ((hK_iff vB).mp (hB_sub_K hvB_mem))).2 hle
        have hvBi := hvB_mem i (Set.mem_univ i)
        simp only [↓reduceIte] at hvBi; rw [← heq]; exact hvBi.2.trans (min_le_left c b)
    rw [h_pre_eq]
    exact measurableSet_le
      (Measurable.iInf fun d ↦ hΨ_meas d.1) (Measurable.iInf fun d ↦ hΨ_meas d.1)
end UniqueMinimizerMeasurability

/-! ### 2. Rational Minimax Formula for Concave-Quadratic PAC-Bayesian Suprema -/

section ConcaveQuadMinimax

private lemma clamp_sq_sub_le {b v x : ℝ} (hb : 0 ≤ b) (hx : |x| ≤ b) :
    (max (-b) (min b v) - x) ^ 2 ≤ (v - x) ^ 2 := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  by_cases hvb : b < v
  · rw [min_eq_left hvb.le, max_eq_right (by linarith)]; nlinarith
  · push Not at hvb; rw [min_eq_right hvb]
    by_cases hvn : v < -b
    · rw [max_eq_left hvn.le]; nlinarith
    · push Not at hvn; rw [max_eq_right hvn]

private lemma abs_sum_two_mul_sub_sq_le {n : ℕ} {b : ℝ} (u Y w : Fin n → ℝ)
    (hu : ∀ i, |u i| ≤ b) :
    |∑ i : Fin n, (2 * w i * (u i - Y i) - (w i) ^ 2)| ≤
      ∑ i : Fin n, (2 * |w i| * (b + |Y i|) + (w i) ^ 2) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have huY : |u i - Y i| ≤ b + |Y i| := by
    have := abs_sub_le (u i) 0 (Y i)
    simp only [sub_zero, zero_sub, abs_neg] at this; linarith [hu i]
  have hs := abs_sub_le (2 * w i * (u i - Y i)) 0 ((w i) ^ 2)
  rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sq] at hs
  nlinarith [mul_le_mul_of_nonneg_left huY (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (abs_nonneg (w i)))]

/-- **Rational minimax representation for concave-quadratic PAC-Bayesian suprema**:
for any probability measure $\nu$ on $\Theta$, bounded measurable $L : \Theta \to \mathbb{R}$,
$c \ge 0$, $b \ge 0$, and $|f_\theta(X_i)| \le b$,
$\sup_{\rho : D_{\mathrm{KL}}(\rho, \nu) \neq \top} \{\int L\,d\rho - \frac{c}{n}\sum_i
(f_\rho(X_i) - Y_i)^2 - D_{\mathrm{KL}}(\rho, \nu)\} = \inf_{r : \mathrm{Fin}\,n \to \mathbb{Q}}
\log \int_\Theta \exp(L(\theta) - \frac{c}{n}\sum_i (2(r_i - Y_i)(f_\theta(X_i) - Y_i) -
(r_i - Y_i)^2))\,d\nu(\theta)$. -/
theorem pacBayes_concave_quad_eq_ciInf_rat {Θ 𝒳 : Type*} [MeasurableSpace Θ] {n : ℕ}
    (ν : Measure Θ) [IsProbabilityMeasure ν] {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (X : Fin n → 𝒳) (Y : Fin n → ℝ) {L : Θ → ℝ} (hL_meas : Measurable L)
    (hL_bdd : ∃ B, ∀ θ, |L θ| ≤ B) {f : Θ → 𝒳 → ℝ}
    (hf_meas : ∀ i, Measurable (fun θ ↦ f θ (X i)))
    (hf_bdd : ∀ θ i, |f θ (X i)| ≤ b) :
    (⨆ ρ : {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤},
      ((∫ θ, L θ ∂ρ.1) - c * ((∑ i : Fin n, (mixturePredictor f ρ.1 (X i) - Y i) ^ 2) / (n : ℝ)) -
        (klDiv ρ.1 ν).toReal)) =
      ⨅ r : Fin n → ℚ, Real.log (∫ θ, Real.exp (L θ - c * ((∑ i : Fin n,
        (2 * ((r i : ℝ) - Y i) * (f θ (X i) - Y i) - ((r i : ℝ) - Y i) ^ 2)) / (n : ℝ))) ∂ν) := by
  have : Nonempty {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤} :=
    ⟨⟨ν, inferInstance, by simp⟩⟩
  obtain ⟨BL, hBL⟩ := hL_bdd
  let H (v : Fin n → ℝ) (θ : Θ) : ℝ :=
    L θ - c * ((∑ i : Fin n, (2 * (v i - Y i) * (f θ (X i) - Y i) - (v i - Y i) ^ 2)) / (n : ℝ))
  let Ψ (v : Fin n → ℝ) : ℝ := Real.log (∫ θ, Real.exp (H v θ) ∂ν)
  have hH_eq (v : Fin n → ℝ) (θ : Θ) :
      H v θ = L θ +
        c * ((∑ i : Fin n, ((v i - f θ (X i)) ^ 2 - (f θ (X i) - Y i) ^ 2)) / (n : ℝ)) := by
    have hsum : (∑ i : Fin n, (2 * (v i - Y i) * (f θ (X i) - Y i) - (v i - Y i) ^ 2)) =
        -∑ i : Fin n, ((v i - f θ (X i)) ^ 2 - (f θ (X i) - Y i) ^ 2) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [H]; rw [hsum]; ring
  have hH_meas (v : Fin n → ℝ) : Measurable (H v) :=
    hL_meas.sub (measurable_const.mul ((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.mul ((hf_meas i).sub measurable_const)).sub measurable_const).div
      measurable_const))
  have hH_bdd (v : Fin n → ℝ) : ∃ C, ∀ θ, |H v θ| ≤ C := by
    let C : ℝ := |BL| + c * ((∑ i : Fin n,
      (2 * |v i - Y i| * (b + |Y i|) + (v i - Y i) ^ 2)) / (n : ℝ))
    refine ⟨C, fun θ ↦ ?_⟩
    have hLθ : |L θ| ≤ |BL| := (hBL θ).trans (le_abs_self BL)
    have hsum := abs_sum_two_mul_sub_sq_le (fun i ↦ f θ (X i)) Y (fun i ↦ v i - Y i) (hf_bdd θ)
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp only [H, C]
    have h2 := abs_sub_le (L θ) 0
      (c * ((∑ i : Fin n, (2 * (v i - Y i) * (f θ (X i) - Y i) - (v i - Y i) ^ 2)) / (n : ℝ)))
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hc, abs_div, abs_of_nonneg hn_nn] at h2
    linarith [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum hn_nn) hc]
  have hH_exp_int (v : Fin n → ℝ) : Integrable (fun θ ↦ Real.exp (H v θ)) ν := by
    obtain ⟨C, hC⟩ := hH_bdd v
    exact Integrable.of_bound (hH_meas v).exp.aestronglyMeasurable (Real.exp C)
      (.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC θ)))
  let obj (ρ : {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤}) : ℝ :=
    (∫ θ, L θ ∂ρ.1) - c * ((∑ i : Fin n, (mixturePredictor f ρ.1 (X i) - Y i) ^ 2) / (n : ℝ)) -
      (klDiv ρ.1 ν).toReal
  have h_obj_le_Ψ (ρ : {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤})
      (v : Fin n → ℝ) : obj ρ ≤ Ψ v := by
    have : IsProbabilityMeasure ρ.1 := ρ.2.1
    have hL_ρ : Integrable L ρ.1 := Integrable.of_bound hL_meas.aestronglyMeasurable BL
      (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hBL θ)
    have hf_ρ (i : Fin n) : Integrable (fun θ ↦ f θ (X i)) ρ.1 :=
      Integrable.of_bound (hf_meas i).aestronglyMeasurable b
        (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hf_bdd θ i)
    obtain ⟨CH, hCH⟩ := hH_bdd v
    have hH_ρ : Integrable (H v) ρ.1 := Integrable.of_bound (hH_meas v).aestronglyMeasurable CH
      (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hCH θ)
    have h_dv := integral_sub_toReal_klDiv_le_log_integral_exp hH_ρ (hH_exp_int v) ρ.2.2
    have h_quad : ∑ i : Fin n, (2 * (v i - Y i) * (mixturePredictor f ρ.1 (X i) - Y i) -
        (v i - Y i) ^ 2) ≤ ∑ i : Fin n, (mixturePredictor f ρ.1 (X i) - Y i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        nlinarith [sq_nonneg ((mixturePredictor f ρ.1 (X i) - Y i) - (v i - Y i))]
    have h_int_H : ∫ θ, H v θ ∂ρ.1 = (∫ θ, L θ ∂ρ.1) - c * ((∑ i : Fin n,
        (2 * (v i - Y i) * (mixturePredictor f ρ.1 (X i) - Y i) - (v i - Y i) ^ 2)) / (n : ℝ)) := by
      have hfY_ρ (i : Fin n) : Integrable (fun θ ↦ f θ (X i) - Y i) ρ.1 :=
        (hf_ρ i).sub (integrable_const (Y i))
      have hmul_ρ (i : Fin n) :
          Integrable (fun θ ↦ 2 * (v i - Y i) * (f θ (X i) - Y i)) ρ.1 :=
        (hfY_ρ i).const_mul (2 * (v i - Y i))
      have hi (i : Fin n) : Integrable
          (fun θ ↦ 2 * (v i - Y i) * (f θ (X i) - Y i) - (v i - Y i) ^ 2) ρ.1 :=
        (hmul_ρ i).sub (integrable_const _)
      have hsum_int : Integrable (fun θ ↦ ∑ i : Fin n,
          (2 * (v i - Y i) * (f θ (X i) - Y i) - (v i - Y i) ^ 2)) ρ.1 :=
        integrable_finsetSum Finset.univ fun i _ ↦ hi i
      dsimp only [H]
      rw [integral_sub hL_ρ ((hsum_int.div_const (n : ℝ)).const_mul c), integral_const_mul,
        integral_div, integral_finsetSum Finset.univ fun i _ ↦ hi i]
      congr 3; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_sub (hmul_ρ i) (integrable_const _), integral_const_mul,
        integral_sub (hf_ρ i) (integrable_const _)]
      simp [mixturePredictor_apply]
    have h_mono := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h_quad (Nat.cast_nonneg n)) hc
    dsimp only [obj, Ψ]
    linarith
  have hobj_bdd : BddAbove (Set.range obj) :=
    ⟨Ψ 0, by rintro _ ⟨ρ, rfl⟩; exact h_obj_le_Ψ ρ 0⟩
  have hΨ_bdd : BddBelow (Set.range fun r : Fin n → ℚ ↦ Ψ (fun i ↦ (r i : ℝ))) :=
    ⟨obj ⟨ν, inferInstance, by simp⟩, by
      rintro _ ⟨r, rfl⟩; exact h_obj_le_Ψ ⟨ν, inferInstance, by simp⟩ _⟩
  refine le_antisymm
    (ciSup_le fun ρ ↦ le_ciInf fun r ↦ h_obj_le_Ψ ρ (fun i ↦ (r i : ℝ))) ?_
  have hΨ_cont : Continuous Ψ := by
    rw [continuous_iff_continuousAt]; intro v₀
    rw [Metric.continuousAt_iff]; intro ε hε
    rcases eq_or_ne n 0 with rfl | hn0
    · refine ⟨1, zero_lt_one, fun v _ ↦ ?_⟩
      have heq : H v = H v₀ := by ext θ; simp [H]
      simp [Ψ, heq, hε]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    let Mv : ℝ := 2 * b + 1 + ∑ i : Fin n, |v₀ i|
    let Lip : ℝ := c * (2 * Mv) + 1
    have hLip_pos : 0 < Lip := by positivity
    let δ : ℝ := min 1 ((ε / 2) / Lip)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (half_pos hε) hLip_pos)
    refine ⟨δ, hδ_pos, fun v hv ↦ ?_⟩
    have hv_lt : ∀ i, |v i - v₀ i| < δ := fun i ↦ by
      simpa [Real.dist_eq] using (dist_pi_lt_iff hδ_pos).mp hv i
    have hH_diff (θ : Θ) : |H v θ - H v₀ θ| ≤ ε / 2 := by
      rw [hH_eq v θ, hH_eq v₀ θ]
      have h_alg : (L θ + c * ((∑ i : Fin n, ((v i - f θ (X i)) ^ 2 - (f θ (X i) - Y i) ^ 2)) /
          (n : ℝ))) - (L θ + c * ((∑ i : Fin n, ((v₀ i - f θ (X i)) ^ 2 - (f θ (X i) - Y i) ^ 2)) /
          (n : ℝ))) = c * ((∑ i : Fin n, ((v i - f θ (X i)) ^ 2 - (v₀ i - f θ (X i)) ^ 2)) /
          (n : ℝ)) := by
        have hsub : (∑ i : Fin n, ((v i - f θ (X i)) ^ 2 - (f θ (X i) - Y i) ^ 2)) -
            (∑ i : Fin n, ((v₀ i - f θ (X i)) ^ 2 - (f θ (X i) - Y i) ^ 2)) =
            ∑ i : Fin n, ((v i - f θ (X i)) ^ 2 - (v₀ i - f θ (X i)) ^ 2) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        calc (L θ + c * ((∑ i : Fin n, ((v i - f θ (X i)) ^ 2 - (f θ (X i) - Y i) ^ 2)) /
              (n : ℝ))) - (L θ + c * ((∑ i : Fin n, ((v₀ i - f θ (X i)) ^ 2 -
              (f θ (X i) - Y i) ^ 2)) / (n : ℝ)))
            = c * (((∑ i : Fin n, ((v i - f θ (X i)) ^ 2 - (f θ (X i) - Y i) ^ 2)) -
                (∑ i : Fin n, ((v₀ i - f θ (X i)) ^ 2 - (f θ (X i) - Y i) ^ 2))) / (n : ℝ)) := by
                ring
          _ = c * ((∑ i : Fin n, ((v i - f θ (X i)) ^ 2 - (v₀ i - f θ (X i)) ^ 2)) /
                (n : ℝ)) := by rw [hsub]
      rw [h_alg, abs_mul, abs_of_nonneg hc, abs_div, abs_of_pos hn_pos]
      have hsum : |∑ i : Fin n, ((v i - f θ (X i)) ^ 2 - (v₀ i - f θ (X i)) ^ 2)| ≤
          (n : ℝ) * (2 * Mv * δ) := by
        calc |∑ i : Fin n, ((v i - f θ (X i)) ^ 2 - (v₀ i - f θ (X i)) ^ 2)|
            ≤ ∑ i : Fin n, |(v i - f θ (X i)) ^ 2 - (v₀ i - f θ (X i)) ^ 2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, (2 * Mv * δ) := Finset.sum_le_sum fun i _ ↦ by
              have hfac : (v i - f θ (X i)) ^ 2 - (v₀ i - f θ (X i)) ^ 2 =
                  (v i + v₀ i - 2 * f θ (X i)) * (v i - v₀ i) := by ring
              rw [hfac, abs_mul]
              have hv0_le : |v₀ i| ≤ ∑ j : Fin n, |v₀ j| :=
                Finset.single_le_sum (f := fun j ↦ |v₀ j|) (fun _ _ ↦ abs_nonneg _)
                  (Finset.mem_univ i)
              have hvi_le : |v i| ≤ |v₀ i| + 1 := by
                have := abs_sub_le (v i) (v₀ i) 0
                simp only [sub_zero] at this
                linarith [(hv_lt i).le, min_le_left 1 ((ε / 2) / Lip)]
              have hsum_abs : |v i + v₀ i - 2 * f θ (X i)| ≤ 2 * Mv := by
                have h1 := abs_sub_le (v i + v₀ i) 0 (2 * f θ (X i))
                have h2 := abs_add_le (v i) (v₀ i)
                simp only [sub_zero, zero_sub, abs_neg, abs_mul,
                  abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
                dsimp only [Mv]; linarith [hf_bdd θ i]
              exact mul_le_mul hsum_abs (hv_lt i).le (abs_nonneg _) (by dsimp only [Mv]; positivity)
          _ = (n : ℝ) * (2 * Mv * δ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc c * (|∑ i : Fin n, ((v i - f θ (X i)) ^ 2 - (v₀ i - f θ (X i)) ^ 2)| / (n : ℝ))
          ≤ c * (((n : ℝ) * (2 * Mv * δ)) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum hn_pos.le) hc
        _ = (c * (2 * Mv)) * δ := by rw [mul_div_cancel_left₀ _ hn_pos.ne']; ring
        _ ≤ Lip * ((ε / 2) / Lip) := mul_le_mul (by dsimp only [Lip]; linarith) (min_le_right _ _)
            hδ_pos.le hLip_pos.le
        _ = ε / 2 := mul_div_cancel₀ _ hLip_pos.ne'
    have hZ_v := integral_exp_pos (hH_exp_int v)
    have hZ_v0 := integral_exp_pos (hH_exp_int v₀)
    have hle1 : ∫ θ, Real.exp (H v θ) ∂ν ≤ Real.exp (ε / 2) * ∫ θ, Real.exp (H v₀ θ) ∂ν := by
      rw [← integral_const_mul]
      refine integral_mono (hH_exp_int v) ((hH_exp_int v₀).const_mul _) fun θ ↦ ?_
      dsimp only; rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hH_diff θ)).2])
    have hle2 : ∫ θ, Real.exp (H v₀ θ) ∂ν ≤ Real.exp (ε / 2) * ∫ θ, Real.exp (H v θ) ∂ν := by
      rw [← integral_const_mul]
      refine integral_mono (hH_exp_int v₀) ((hH_exp_int v).const_mul _) fun θ ↦ ?_
      dsimp only; rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hH_diff θ)).1])
    have hl1 := Real.log_le_log hZ_v hle1
    have hl2 := Real.log_le_log hZ_v0 hle2
    rw [Real.log_mul (Real.exp_pos _).ne' hZ_v0.ne', Real.log_exp] at hl1
    rw [Real.log_mul (Real.exp_pos _).ne' hZ_v.ne', Real.log_exp] at hl2
    rw [Real.dist_eq, abs_lt]
    dsimp only [Ψ] at *; constructor <;> linarith
  let K : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-b) b
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_ne : K.Nonempty := ⟨fun _ ↦ 0, fun _ _ ↦ ⟨by linarith, hb⟩⟩
  obtain ⟨vStar, hvStar_K, hvStar_minK⟩ := hK_comp.exists_isMinOn hK_ne hΨ_cont.continuousOn
  have hvStar_bdd (i : Fin n) : |vStar i| ≤ b := abs_le.mpr (hvStar_K i (Set.mem_univ i))
  have hvStar_min (v : Fin n → ℝ) : Ψ vStar ≤ Ψ v := by
    let vClamp : Fin n → ℝ := fun i ↦ max (-b) (min b (v i))
    have hvC_K : vClamp ∈ K := fun i _ ↦
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left b (v i))⟩
    have hZ_C := integral_exp_pos (hH_exp_int vClamp)
    have hH_le (θ : Θ) : H vClamp θ ≤ H v θ := by
      rw [hH_eq vClamp θ, hH_eq v θ]
      refine add_le_add_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)) hc) _
      exact Finset.sum_le_sum fun i _ ↦
        sub_le_sub_right (clamp_sq_sub_le hb (hf_bdd θ i)) _
    have hΨ_le : Ψ vClamp ≤ Ψ v := Real.log_le_log hZ_C
      (integral_mono (hH_exp_int vClamp) (hH_exp_int v) fun θ ↦ Real.exp_le_exp.mpr (hH_le θ))
    exact (isMinOn_iff.mp hvStar_minK vClamp hvC_K).trans hΨ_le
  have h_inf_le_Ψ : (⨅ r : Fin n → ℚ, Ψ (fun i ↦ (r i : ℝ))) ≤ Ψ vStar := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hΨ_cont.continuousAt (x := vStar)) ε hε
    have hex (i : Fin n) : ∃ qi : ℚ, |(qi : ℝ) - vStar i| < δ / 2 := by
      obtain ⟨qi, h1, h2⟩ := exists_rat_btwn (show vStar i - δ / 2 < vStar i + δ / 2 by linarith)
      exact ⟨qi, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose rVec hrVec using hex
    have hdist : dist (fun i ↦ (rVec i : ℝ)) vStar < δ :=
      (dist_pi_lt_iff hδ_pos).mpr fun i ↦ by
        simpa [Real.dist_eq] using (hrVec i).trans (half_lt_self hδ_pos)
    have hΨ_lt : |Ψ (fun i ↦ (rVec i : ℝ)) - Ψ vStar| < ε := by
      simpa [Real.dist_eq] using hδ hdist
    linarith [ciInf_le hΨ_bdd rVec, (abs_lt.mp hΨ_lt).2]
  refine h_inf_le_Ψ.trans ?_
  let ρStar : Measure Θ := ν.tilted (H vStar)
  have : IsProbabilityMeasure ρStar := isProbabilityMeasure_tilted (hH_exp_int vStar)
  obtain ⟨CH_star, hCH_star⟩ := hH_bdd vStar
  have hH_star_int : Integrable (H vStar) ρStar :=
    Integrable.of_bound (hH_meas vStar).aestronglyMeasurable CH_star
      (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hCH_star θ)
  have h_great := isGreatest_integral_sub_toReal_klDiv_of_integrable (hH_exp_int vStar) hH_star_int
  rcases h_great.1 with ⟨_, ⟨_, _, _⟩, _⟩
  have hkl_star : klDiv ρStar ν ≠ ⊤ := by
    have hZ : Integrable (fun θ ↦ Real.exp (-(1 * (-H vStar) θ))) ν := by
      simpa using hH_exp_int vStar
    have hg_eq : gibbsMeasure ν 1 (-H vStar) = ρStar := gibbsMeasure_one_neg ν (H vStar)
    exact hg_eq ▸ klDiv_gibbsMeasure_self_ne_top hZ (hg_eq ▸ hH_star_int.neg)
  have h_att : ∫ θ, H vStar θ ∂ρStar - (klDiv ρStar ν).toReal = Ψ vStar := by
    have hZ : Integrable (fun θ ↦ Real.exp (-(1 * (-H vStar) θ))) ν := by
      simpa using hH_exp_int vStar
    have hg_eq : gibbsMeasure ν 1 (-H vStar) = ρStar := gibbsMeasure_one_neg ν (H vStar)
    have hself := toReal_klDiv_gibbsMeasure_self hZ (hg_eq ▸ hH_star_int.neg)
    rw [hg_eq, logPartition_def, gibbsPartition_def] at hself
    simp only [Pi.neg_apply, one_mul, neg_neg, integral_neg] at hself
    dsimp only [Ψ]; linarith
  by_cases hcn : c = 0 ∨ n = 0
  · have h_quad_zero : c * ((∑ i : Fin n, (mixturePredictor f ρStar (X i) - Y i) ^ 2) /
        (n : ℝ)) = 0 := by
      rcases hcn with rfl | rfl <;> simp
    have hH_L : H vStar = L := by
      ext θ; rcases hcn with rfl | rfl <;> simp [H]
    have h_eq_obj : obj ⟨ρStar, inferInstance, hkl_star⟩ = Ψ vStar := by
      dsimp only [obj]; rw [h_quad_zero, sub_zero, ← hH_L, h_att]
    rw [← h_eq_obj]
    exact le_ciSup hobj_bdd ⟨ρStar, inferInstance, hkl_star⟩
  · push Not at hcn
    rcases hcn with ⟨hc_ne, hn_ne⟩
    have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc_ne)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne)
    have hfp (i : Fin n) : vStar i = mixturePredictor f ρStar (X i) := by
      set u := mixturePredictor f ρStar (X i)
      have hf_star_int : Integrable (fun θ ↦ f θ (X i)) ρStar :=
        Integrable.of_bound (hf_meas i).aestronglyMeasurable b
          (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hf_bdd θ i)
      let M : ℝ := (c / (n : ℝ)) * (4 * b + 1) + 1
      have hM_pos : 0 < M := by positivity
      have h_ineq : ∀ t : ℝ, |t| ≤ min 1 (1 / M) →
          0 ≤ (2 * c / (n : ℝ)) * t * (vStar i - u) + ((c / (n : ℝ)) + M ^ 2) * t ^ 2 := by
        intro t ht
        have ht1 : |t| ≤ 1 := ht.trans (min_le_left _ _)
        have htM : |t| ≤ 1 / M := ht.trans (min_le_right _ _)
        let vt : Fin n → ℝ := Function.update vStar i (vStar i + t)
        let w (θ : Θ) : ℝ := (c / (n : ℝ)) * (2 * t * (vStar i - f θ (X i)) + t ^ 2)
        have hH_vt (θ : Θ) : H vt θ = H vStar θ + w θ := by
          rw [hH_eq vt θ, hH_eq vStar θ]
          have h_sum_diff : (∑ j : Fin n, ((vt j - f θ (X j)) ^ 2 - (f θ (X j) - Y j) ^ 2)) -
              (∑ j : Fin n, ((vStar j - f θ (X j)) ^ 2 - (f θ (X j) - Y j) ^ 2)) =
              2 * t * (vStar i - f θ (X i)) + t ^ 2 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have her : ∑ j ∈ Finset.univ.erase i,
                ((vt j - f θ (X j)) ^ 2 - (f θ (X j) - Y j) ^ 2) =
                ∑ j ∈ Finset.univ.erase i,
                ((vStar j - f θ (X j)) ^ 2 - (f θ (X j) - Y j) ^ 2) :=
              Finset.sum_congr rfl fun j hj ↦ by
                simp [vt, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [her]; simp only [vt, Function.update_self]; ring
          dsimp only [w]
          have : (∑ j : Fin n, ((vt j - f θ (X j)) ^ 2 - (f θ (X j) - Y j) ^ 2)) =
              (∑ j : Fin n, ((vStar j - f θ (X j)) ^ 2 - (f θ (X j) - Y j) ^ 2)) +
              (2 * t * (vStar i - f θ (X i)) + t ^ 2) := by linarith
          rw [this]; ring
        have hw_abs (θ : Θ) : |w θ| ≤ M * |t| := by
          dsimp only [w]
          rw [abs_mul, abs_of_nonneg (div_nonneg hc hn_pos.le)]
          have hvf : |vStar i - f θ (X i)| ≤ 2 * b := by
            have := abs_sub_le (vStar i) 0 (f θ (X i))
            simp only [sub_zero, zero_sub, abs_neg] at this
            linarith [hvStar_bdd i, hf_bdd θ i]
          have ht2 : t ^ 2 ≤ |t| := by
            rw [← sq_abs t]; nlinarith [abs_nonneg t]
          have h1 : |2 * t * (vStar i - f θ (X i)) + t ^ 2| ≤
              2 * |t| * |vStar i - f θ (X i)| + t ^ 2 := by
            have ha := abs_add_le (2 * t * (vStar i - f θ (X i))) (t ^ 2)
            rwa [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sq] at ha
          have h2 : |2 * t * (vStar i - f θ (X i)) + t ^ 2| ≤ (4 * b + 1) * |t| := by
            nlinarith [abs_nonneg t]
          calc (c / (n : ℝ)) * |2 * t * (vStar i - f θ (X i)) + t ^ 2|
              ≤ (c / (n : ℝ)) * ((4 * b + 1) * |t|) :=
                mul_le_mul_of_nonneg_left h2 (div_nonneg hc hn_pos.le)
            _ ≤ M * |t| := by dsimp only [M]; nlinarith [abs_nonneg t]
        have hw_le1 (θ : Θ) : |w θ| ≤ 1 :=
          (hw_abs θ).trans ((mul_le_mul_of_nonneg_left htM hM_pos.le).trans_eq
            (mul_one_div_cancel hM_pos.ne'))
        have hexp_le (θ : Θ) : Real.exp (w θ) ≤ 1 + w θ + M ^ 2 * t ^ 2 := by
          have htay := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hw_le1 θ))).2
          have hw2 : (w θ) ^ 2 ≤ M ^ 2 * t ^ 2 := by
            calc (w θ) ^ 2 = |w θ| ^ 2 := (sq_abs _).symm
              _ ≤ (M * |t|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hw_abs θ) 2
              _ = M ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]
          linarith
        have hZ_star := integral_exp_pos (hH_exp_int vStar)
        have hZ_vt := integral_exp_pos (hH_exp_int vt)
        have h_min_exp : ∫ θ, Real.exp (H vStar θ) ∂ν ≤ ∫ θ, Real.exp (H vt θ) ∂ν :=
          (Real.log_le_log_iff hZ_star hZ_vt).mp (hvStar_min vt)
        have h_tilt_ge_one : 1 ≤ ∫ θ, Real.exp (w θ) ∂ρStar := by
          dsimp only [ρStar]
          rw [integral_tilted]
          simp_rw [smul_eq_mul, div_mul_eq_mul_div, ← Real.exp_add, ← hH_vt, integral_div]
          exact (one_le_div hZ_star).mpr h_min_exp
        have hw_meas : Measurable w :=
          measurable_const.mul ((measurable_const.mul (measurable_const.sub (hf_meas i))).add
            measurable_const)
        have hw_int : Integrable w ρStar :=
          Integrable.of_bound hw_meas.aestronglyMeasurable 1 (.of_forall fun θ ↦ by
            rw [Real.norm_eq_abs]; exact hw_le1 θ)
        have hexpw_int : Integrable (fun θ ↦ Real.exp (w θ)) ρStar :=
          Integrable.of_bound hw_meas.exp.aestronglyMeasurable (Real.exp 1) (.of_forall fun θ ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hw_le1 θ)))
        have h1w_int : Integrable (fun θ ↦ 1 + w θ) ρStar := (integrable_const 1).add hw_int
        have h_rhs_int : Integrable (fun θ ↦ (1 + w θ) + M ^ 2 * t ^ 2) ρStar :=
          h1w_int.add (integrable_const _)
        have h_int_upper : ∫ θ, Real.exp (w θ) ∂ρStar ≤
            1 + ((2 * c / (n : ℝ)) * t * (vStar i - u) + ((c / (n : ℝ)) + M ^ 2) * t ^ 2) := by
          refine (integral_mono hexpw_int h_rhs_int hexp_le).trans_eq ?_
          have h_int_w : ∫ θ, w θ ∂ρStar =
              (2 * c / (n : ℝ)) * t * (vStar i - u) + (c / (n : ℝ)) * t ^ 2 := by
            have hvf_int : Integrable (fun θ ↦ vStar i - f θ (X i)) ρStar :=
              (integrable_const (vStar i)).sub hf_star_int
            have h2t_int : Integrable (fun θ ↦ 2 * t * (vStar i - f θ (X i))) ρStar :=
              hvf_int.const_mul (2 * t)
            dsimp only [w]
            rw [integral_const_mul, integral_add h2t_int (integrable_const (t ^ 2)),
              integral_const_mul, integral_sub (integrable_const (vStar i)) hf_star_int]
            simp only [integral_const, probReal_univ, one_smul, ← mixturePredictor_apply]
            dsimp only [u]; ring
          rw [integral_add h1w_int (integrable_const _), integral_add (integrable_const 1) hw_int,
            h_int_w]
          simp only [integral_const, probReal_univ, one_smul]; ring
        linarith
      by_contra hne
      set δ₀ := min 1 (1 / M)
      have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (one_div_pos.mpr hM_pos)
      set C2 := (c / (n : ℝ)) + M ^ 2
      have hC2_pos : 0 < C2 := by positivity
      set d := |vStar i - u|
      have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
      let τ : ℝ := min δ₀ ((c / (n : ℝ)) * d / C2)
      have hτ_pos : 0 < τ := lt_min hδ₀_pos (by positivity)
      have hτ_le_δ₀ : τ ≤ δ₀ := min_le_left _ _
      have hτ_le_ratio : C2 * τ ^ 2 ≤ (c / (n : ℝ)) * d * τ := by
        have h1 : C2 * τ ≤ (c / (n : ℝ)) * d := by
          have := mul_le_mul_of_nonneg_left (min_le_right δ₀ ((c / (n : ℝ)) * d / C2)) hC2_pos.le
          rwa [mul_div_cancel₀ _ hC2_pos.ne'] at this
        simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right h1 hτ_pos.le
      have hcdτ_pos : 0 < (c / (n : ℝ)) * d * τ := by positivity
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hd_eq : vStar i - u = -d := by
          dsimp only [d]; rw [abs_of_neg (sub_neg.mpr hlt)]; ring
        have hq := h_ineq τ (by rwa [abs_of_pos hτ_pos])
        have hlin : (2 * c / (n : ℝ)) * τ * (vStar i - u) = -2 * ((c / (n : ℝ)) * d * τ) := by
          rw [hd_eq]; ring
        linarith
      · have hd_eq : vStar i - u = d := (abs_of_pos (sub_pos.mpr hgt)).symm
        have hq := h_ineq (-τ) (by rwa [abs_neg, abs_of_pos hτ_pos])
        have hlin : (2 * c / (n : ℝ)) * (-τ) * (vStar i - u) + C2 * (-τ) ^ 2 =
            -2 * ((c / (n : ℝ)) * d * τ) + C2 * τ ^ 2 := by
          rw [hd_eq]; ring
        linarith
    have h_int_H_star : ∫ θ, H vStar θ ∂ρStar =
        (∫ θ, L θ ∂ρStar) - c * ((∑ i : Fin n,
          (mixturePredictor f ρStar (X i) - Y i) ^ 2) / (n : ℝ)) := by
      have hL_ρ : Integrable L ρStar := Integrable.of_bound hL_meas.aestronglyMeasurable BL
        (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hBL θ)
      have hf_ρ (i : Fin n) : Integrable (fun θ ↦ f θ (X i)) ρStar :=
        Integrable.of_bound (hf_meas i).aestronglyMeasurable b
          (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hf_bdd θ i)
      have hfY_ρ (i : Fin n) : Integrable (fun θ ↦ f θ (X i) - Y i) ρStar :=
        (hf_ρ i).sub (integrable_const (Y i))
      have hmul_ρ (i : Fin n) :
          Integrable (fun θ ↦ 2 * (vStar i - Y i) * (f θ (X i) - Y i)) ρStar :=
        (hfY_ρ i).const_mul _
      have hi (i : Fin n) : Integrable
          (fun θ ↦ 2 * (vStar i - Y i) * (f θ (X i) - Y i) - (vStar i - Y i) ^ 2) ρStar :=
        (hmul_ρ i).sub (integrable_const _)
      have hsum_int : Integrable (fun θ ↦ ∑ i : Fin n,
          (2 * (vStar i - Y i) * (f θ (X i) - Y i) - (vStar i - Y i) ^ 2)) ρStar :=
        integrable_finsetSum Finset.univ fun i _ ↦ hi i
      dsimp only [H]
      rw [integral_sub hL_ρ ((hsum_int.div_const (n : ℝ)).const_mul c), integral_const_mul,
        integral_div, integral_finsetSum Finset.univ fun i _ ↦ hi i]
      congr 3; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_sub (hmul_ρ i) (integrable_const _), integral_const_mul,
        integral_sub (hf_ρ i) (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul, ← mixturePredictor_apply, hfp i]
      ring
    have h_eq_obj : obj ⟨ρStar, inferInstance, hkl_star⟩ = Ψ vStar := by
      dsimp only [obj]; rw [← h_int_H_star, h_att]
    rw [← h_eq_obj]
    exact le_ciSup hobj_bdd ⟨ρStar, inferInstance, hkl_star⟩

end ConcaveQuadMinimax

/-! ### 3. Two-Sample Quadratic PAC-Bayesian Supremum, Measurability, and Swap-MGF Bound -/

section TwoSamplePacBayes

/-- **Two-sample quadratic PAC-Bayesian supremum**
$\sup_{\rho : D_{\mathrm{KL}}(\rho, \nu) \neq \top} \{\kappa_1 ((R_n(S', f_\rho) - R_n(S, f_\rho))
- (R_n(S', g_0) - R_n(S, g_0))) - \kappa_2 \int (\|f_\theta - g_0\|_{n, S}^2 +
\|f_\theta - g_0\|_{n, S'}^2)\,d\rho - D_{\mathrm{KL}}(\rho, \nu)\}$. -/
noncomputable def twoSamplePacBayesSup {Θ 𝒳 : Type*} [MeasurableSpace Θ] {n : ℕ}
    (κ₁ κ₂ : ℝ) (ν : Measure Θ) (f : Θ → 𝒳 → ℝ) (g₀ : 𝒳 → ℝ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) : ℝ :=
  ⨆ ρ : {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤},
    (κ₁ * ((empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (mixturePredictor f ρ.1) -
        empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (mixturePredictor f ρ.1)) -
      (empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) g₀ -
        empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) g₀)) -
      κ₂ * ∫ θ, (empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) +
        empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x)) ∂ρ.1 -
      (klDiv ρ.1 ν).toReal)

/-- Defining formula for `twoSamplePacBayesSup`. -/
theorem twoSamplePacBayesSup_def {Θ 𝒳 : Type*} [MeasurableSpace Θ] {n : ℕ}
    (κ₁ κ₂ : ℝ) (ν : Measure Θ) (f : Θ → 𝒳 → ℝ) (g₀ : 𝒳 → ℝ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    twoSamplePacBayesSup κ₁ κ₂ ν f g₀ p =
      ⨆ ρ : {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤},
        (κ₁ * ((empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (mixturePredictor f ρ.1) -
            empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (mixturePredictor f ρ.1)) -
          (empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) g₀ -
            empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) g₀)) -
          κ₂ * ∫ θ, (empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) +
            empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x)) ∂ρ.1 -
          (klDiv ρ.1 ν).toReal) := by rfl

private lemma abs_mixturePredictor_le {Θ 𝒳 : Type*} [MeasurableSpace Θ] {ρ : Measure Θ}
    [IsProbabilityMeasure ρ] {f : Θ → 𝒳 → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf_bdd : ∀ θ x, |f θ x| ≤ b) (x : 𝒳) :
    |mixturePredictor f ρ x| ≤ b := by
  rw [mixturePredictor_apply]
  by_cases hint : Integrable (fun θ ↦ f θ x) ρ
  · exact (by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun θ ↦ f θ x) :
        |∫ θ, f θ x ∂ρ| ≤ ∫ θ, |f θ x| ∂ρ).trans
      ((integral_mono hint.norm (integrable_const b) fun θ ↦ hf_bdd θ x).trans_eq (by simp))
  · rw [integral_undef hint, abs_zero]; exact hb

private lemma empiricalRisk_le_of_bdd {𝒳 : Type*} {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → ℝ)
    {g : 𝒳 → ℝ} {b : ℝ} (hg : ∀ i, |g (X i)| ≤ b) :
    empiricalRisk X Y g ≤ (∑ i : Fin n, (b + |Y i|) ^ 2) / (n : ℝ) := by
  rw [empiricalRisk_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg n)
  have h1 : |g (X i) - Y i| ≤ b + |Y i| := by
    have := abs_sub_le (g (X i)) 0 (Y i)
    simp only [sub_zero, zero_sub, abs_neg] at this; linarith [hg i]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2

private lemma empiricalNormSq_sub_le {𝒳 : Type*} {n : ℕ} (hn : 0 < n) {b : ℝ}
    (X : Fin n → 𝒳) {u g₀ : 𝒳 → ℝ} (hu : ∀ x, |u x| ≤ b) (hg₀ : ∀ x, |g₀ x| ≤ b) :
    empiricalNormSq X (fun x ↦ u x - g₀ x) ≤ 4 * b ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [empiricalNormSq_def, div_le_iff₀ hn_pos]
  calc ∑ i : Fin n, (u (X i) - g₀ (X i)) ^ 2 ≤ ∑ _i : Fin n, (2 * b) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          have hd : |u (X i) - g₀ (X i)| ≤ 2 * b := by
            have := abs_sub_le (u (X i)) 0 (g₀ (X i))
            simp only [sub_zero, zero_sub, abs_neg] at this
            linarith [hu (X i), hg₀ (X i)]
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    _ = 4 * b ^ 2 * (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma integrable_sq_sub_bdd {Θ 𝒳 : Type*} [MeasurableSpace Θ] {ρ : Measure Θ}
    [IsProbabilityMeasure ρ] {b : ℝ} {f : Θ → 𝒳 → ℝ} {g₀ : 𝒳 → ℝ} (x : 𝒳)
    (hf_meas : Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ, |f θ x| ≤ b) (hg₀ : |g₀ x| ≤ b) :
    Integrable (fun θ ↦ (f θ x - g₀ x) ^ 2) ρ :=
  Integrable.of_bound ((hf_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
    ((2 * b) ^ 2) (.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg (f θ x - g₀ x)), ← sq_abs]
      have hd : |f θ x - g₀ x| ≤ 2 * b := by
        have := abs_sub_le (f θ x) 0 (g₀ x)
        simp only [sub_zero, zero_sub, abs_neg] at this; linarith [hf_bdd θ, hg₀]
      exact pow_le_pow_left₀ (abs_nonneg _) hd 2)

private lemma integrable_empiricalNormSq_sub {Θ 𝒳 : Type*} [MeasurableSpace Θ] {n : ℕ}
    {ρ : Measure Θ} [IsProbabilityMeasure ρ] {b : ℝ} (X : Fin n → 𝒳)
    {f : Θ → 𝒳 → ℝ} {g₀ : 𝒳 → ℝ} (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x))
    (hf_bdd : ∀ θ x, |f θ x| ≤ b) (hg₀_bdd : ∀ x, |g₀ x| ≤ b) :
    Integrable (fun θ ↦ empiricalNormSq X (fun x ↦ f θ x - g₀ x)) ρ := by
  simp_rw [empiricalNormSq_def]
  exact (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_sq_sub_bdd (X i) (hf_meas (X i)) (fun θ ↦ hf_bdd θ (X i))
      (hg₀_bdd (X i))).div_const (n : ℝ)

private lemma twoSamplePacBayes_term_le {Θ 𝒳 : Type*} [MeasurableSpace Θ] {n : ℕ}
    {κ₁ κ₂ b : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hb : 0 ≤ b)
    (ν ρ : Measure Θ) [IsProbabilityMeasure ρ] {f : Θ → 𝒳 → ℝ} (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    (g₀ : 𝒳 → ℝ) (X₁ X₂ : Fin n → 𝒳) (Y₁ Y₂ : Fin n → ℝ) :
    κ₁ * ((empiricalRisk X₂ Y₂ (mixturePredictor f ρ) -
        empiricalRisk X₁ Y₁ (mixturePredictor f ρ)) -
      (empiricalRisk X₂ Y₂ g₀ - empiricalRisk X₁ Y₁ g₀)) -
      κ₂ * ∫ θ, (empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) +
        empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x)) ∂ρ -
      (klDiv ρ ν).toReal ≤
      κ₁ * (((∑ i : Fin n, (b + |Y₂ i|) ^ 2) / (n : ℝ)) + empiricalRisk X₁ Y₁ g₀) := by
  have hR2 := empiricalRisk_le_of_bdd X₂ Y₂ (fun i ↦ abs_mixturePredictor_le (ρ := ρ) hb hf_bdd _)
  have hR1 : 0 ≤ empiricalRisk X₁ Y₁ (mixturePredictor f ρ) := empiricalRisk_nonneg _ _ _
  have hRg2 : 0 ≤ empiricalRisk X₂ Y₂ g₀ := empiricalRisk_nonneg _ _ _
  have hV : 0 ≤ κ₂ * ∫ θ, (empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) +
      empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x)) ∂ρ :=
    mul_nonneg hκ₂ (integral_nonneg fun _ ↦ add_nonneg (empiricalNormSq_nonneg _ _)
      (empiricalNormSq_nonneg _ _))
  nlinarith [ENNReal.toReal_nonneg (a := klDiv ρ ν), mul_le_mul_of_nonneg_left
    (by linarith : (empiricalRisk X₂ Y₂ (mixturePredictor f ρ) -
        empiricalRisk X₁ Y₁ (mixturePredictor f ρ)) -
      (empiricalRisk X₂ Y₂ g₀ - empiricalRisk X₁ Y₁ g₀) ≤
      ((∑ i : Fin n, (b + |Y₂ i|) ^ 2) / (n : ℝ)) + empiricalRisk X₁ Y₁ g₀) hκ₁]

/-- Upper-bound specialization of `twoSamplePacBayesSup` at any posterior $\rho$ with
$D_{\mathrm{KL}}(\rho, \nu) \neq \top$. -/
theorem le_twoSamplePacBayesSup {Θ 𝒳 : Type*} [MeasurableSpace Θ] {n : ℕ}
    {κ₁ κ₂ b : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hb : 0 ≤ b)
    (ν ρ : Measure Θ) [IsProbabilityMeasure ρ] (hkl : klDiv ρ ν ≠ ⊤)
    {f : Θ → 𝒳 → ℝ} (hf_bdd : ∀ θ x, |f θ x| ≤ b) {g₀ : 𝒳 → ℝ}
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    κ₁ * ((empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (mixturePredictor f ρ) -
        empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (mixturePredictor f ρ)) -
      (empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) g₀ -
        empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) g₀)) -
      κ₂ * ∫ θ, (empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) +
        empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x)) ∂ρ -
      (klDiv ρ ν).toReal ≤ twoSamplePacBayesSup κ₁ κ₂ ν f g₀ p := by
  rw [twoSamplePacBayesSup_def]
  have hbnd : BddAbove (Set.range fun
      σ : {σ : Measure Θ // IsProbabilityMeasure σ ∧ klDiv σ ν ≠ ⊤} ↦
      κ₁ * ((empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) (mixturePredictor f σ.1) -
          empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (mixturePredictor f σ.1)) -
        (empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) g₀ -
          empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) g₀)) -
        κ₂ * ∫ θ, (empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) +
          empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x)) ∂σ.1 -
        (klDiv σ.1 ν).toReal) :=
    ⟨κ₁ * (((∑ i : Fin n, (b + |(p.2 i).2|) ^ 2) / (n : ℝ)) +
        empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) g₀), by
      rintro _ ⟨σ, rfl⟩; have := σ.2.1
      exact twoSamplePacBayes_term_le hκ₁ hκ₂ hb ν σ.1 hf_bdd g₀ _ _ _ _⟩
  exact le_ciSup hbnd ⟨ρ, inferInstance, hkl⟩

/-- Rational-linearized log-partition exponent for `twoSamplePacBayesSup`. -/
noncomputable def twoSamplePacBayesRatPot {Θ 𝒳 : Type*} {n : ℕ}
    (κ₁ κ₂ : ℝ) (f : Θ → 𝒳 → ℝ) (g₀ : 𝒳 → ℝ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (q r : Fin n → ℚ) (θ : Θ) : ℝ :=
  κ₁ * (((∑ i : Fin n, (2 * (q i : ℝ) * (f θ (p.2 i).1 - (p.2 i).2) - (q i : ℝ) ^ 2)) / (n : ℝ)) -
      (empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) g₀ -
        empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) g₀)) -
    κ₂ * (empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) +
      empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x)) -
    κ₁ * ((∑ i : Fin n, (2 * ((r i : ℝ) - (p.1 i).2) * (f θ (p.1 i).1 - (p.1 i).2) -
      ((r i : ℝ) - (p.1 i).2) ^ 2)) / (n : ℝ))

/-- Countable `ℚ^n × ℚ^n` minimax representation of `twoSamplePacBayesSup`. -/
theorem twoSamplePacBayesSup_eq_rat {Θ 𝒳 : Type*} [MeasurableSpace Θ] {n : ℕ} (hn : 0 < n)
    {κ₁ κ₂ b : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hb : 0 ≤ b)
    (ν : Measure Θ) [IsProbabilityMeasure ν] {f : Θ → 𝒳 → ℝ}
    (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {g₀ : 𝒳 → ℝ} (hg₀_bdd : ∀ x, |g₀ x| ≤ b)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) :
    twoSamplePacBayesSup κ₁ κ₂ ν f g₀ p =
      ⨆ q : Fin n → ℚ, ⨅ r : Fin n → ℚ,
        Real.log (∫ θ, Real.exp (twoSamplePacBayesRatPot κ₁ κ₂ f g₀ p q r θ) ∂ν) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Sν := {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤}
  have : Nonempty Sν := ⟨⟨ν, inferInstance, by simp⟩⟩
  let X₁ : Fin n → 𝒳 := fun i ↦ (p.1 i).1
  let Y₁ : Fin n → ℝ := fun i ↦ (p.1 i).2
  let X₂ : Fin n → 𝒳 := fun i ↦ (p.2 i).1
  let Y₂ : Fin n → ℝ := fun i ↦ (p.2 i).2
  let Lq (q : Fin n → ℚ) (θ : Θ) : ℝ :=
    κ₁ * (((∑ i : Fin n, (2 * (q i : ℝ) * (f θ (X₂ i) - Y₂ i) - (q i : ℝ) ^ 2)) / (n : ℝ)) -
        (empiricalRisk X₂ Y₂ g₀ - empiricalRisk X₁ Y₁ g₀)) -
      κ₂ * (empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) + empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x))
  let J (ρ : Sν) (q : Fin n → ℚ) : ℝ :=
    (∫ θ, Lq q θ ∂ρ.1) -
      κ₁ * ((∑ i : Fin n, (mixturePredictor f ρ.1 (X₁ i) - Y₁ i) ^ 2) / (n : ℝ)) -
      (klDiv ρ.1 ν).toReal
  have hLq_meas (q : Fin n → ℚ) : Measurable (Lq q) := by
    have hnorm (X : Fin n → 𝒳) :
        Measurable (fun θ ↦ empiricalNormSq X (fun x ↦ f θ x - g₀ x)) := by
      simp_rw [empiricalNormSq_def]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        ((hf_meas (X i)).sub measurable_const).pow_const 2).div measurable_const
    exact (measurable_const.mul (((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.mul ((hf_meas (X₂ i)).sub measurable_const)).sub measurable_const).div
      measurable_const).sub measurable_const)).sub
      (measurable_const.mul ((hnorm X₁).add (hnorm X₂)))
  have hLq_bdd (q : Fin n → ℚ) : ∃ B, ∀ θ, |Lq q θ| ≤ B := by
    let B : ℝ := κ₁ * (((∑ i : Fin n, (2 * |(q i : ℝ)| * (b + |Y₂ i|) + (q i : ℝ) ^ 2)) / (n : ℝ)) +
      |empiricalRisk X₂ Y₂ g₀ - empiricalRisk X₁ Y₁ g₀|) + κ₂ * (8 * b ^ 2)
    refine ⟨B, fun θ ↦ ?_⟩
    have h1 := abs_sum_two_mul_sub_sq_le (fun i ↦ f θ (X₂ i)) Y₂ (fun i ↦ (q i : ℝ))
      (fun i ↦ hf_bdd θ (X₂ i))
    have hV_abs : |κ₂ * (empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) +
        empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x))| ≤ κ₂ * (8 * b ^ 2) := by
      rw [abs_mul, abs_of_nonneg hκ₂, abs_of_nonneg (add_nonneg (empiricalNormSq_nonneg _ _)
        (empiricalNormSq_nonneg _ _))]
      nlinarith [empiricalNormSq_sub_le hn X₁ (hf_bdd θ) hg₀_bdd,
        empiricalNormSq_sub_le hn X₂ (hf_bdd θ) hg₀_bdd]
    have hA_abs : |κ₁ * (((∑ i : Fin n, (2 * (q i : ℝ) * (f θ (X₂ i) - Y₂ i) - (q i : ℝ) ^ 2)) /
        (n : ℝ)) - (empiricalRisk X₂ Y₂ g₀ - empiricalRisk X₁ Y₁ g₀))| ≤
        κ₁ * (((∑ i : Fin n, (2 * |(q i : ℝ)| * (b + |Y₂ i|) + (q i : ℝ) ^ 2)) / (n : ℝ)) +
          |empiricalRisk X₂ Y₂ g₀ - empiricalRisk X₁ Y₁ g₀|) := by
      rw [abs_mul, abs_of_nonneg hκ₁]; refine mul_le_mul_of_nonneg_left ?_ hκ₁
      have hs := abs_sub_le
        ((∑ i : Fin n, (2 * (q i : ℝ) * (f θ (X₂ i) - Y₂ i) - (q i : ℝ) ^ 2)) / (n : ℝ)) 0
        (empiricalRisk X₂ Y₂ g₀ - empiricalRisk X₁ Y₁ g₀)
      simp only [sub_zero, zero_sub, abs_neg, abs_div, abs_of_pos hn_pos] at hs
      linarith [div_le_div_of_nonneg_right h1 hn_pos.le]
    have htot := abs_sub_le
      (κ₁ * (((∑ i : Fin n, (2 * (q i : ℝ) * (f θ (X₂ i) - Y₂ i) - (q i : ℝ) ^ 2)) / (n : ℝ)) -
        (empiricalRisk X₂ Y₂ g₀ - empiricalRisk X₁ Y₁ g₀))) 0
      (κ₂ * (empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) +
        empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x)))
    simp only [sub_zero, zero_sub, abs_neg] at htot; dsimp only [Lq, B]; linarith
  have h_int_Lq (ρ : Sν) (q : Fin n → ℚ) :
      ∫ θ, Lq q θ ∂ρ.1 =
        κ₁ * (((∑ i : Fin n, (2 * (q i : ℝ) * (mixturePredictor f ρ.1 (X₂ i) - Y₂ i) -
            (q i : ℝ) ^ 2)) / (n : ℝ)) - (empiricalRisk X₂ Y₂ g₀ - empiricalRisk X₁ Y₁ g₀)) -
        κ₂ * ∫ θ, (empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) +
          empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x)) ∂ρ.1 := by
    have : IsProbabilityMeasure ρ.1 := ρ.2.1
    have hf_ρ (x : 𝒳) : Integrable (fun θ ↦ f θ x) ρ.1 :=
      Integrable.of_bound (hf_meas x).aestronglyMeasurable b
        (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hf_bdd θ x)
    have hN12_int : Integrable (fun θ ↦ empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) +
        empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x)) ρ.1 :=
      (integrable_empiricalNormSq_sub X₁ hf_meas hf_bdd hg₀_bdd).add
        (integrable_empiricalNormSq_sub X₂ hf_meas hf_bdd hg₀_bdd)
    have hmul_ρ (i : Fin n) : Integrable (fun θ ↦ 2 * (q i : ℝ) * (f θ (X₂ i) - Y₂ i)) ρ.1 :=
      ((hf_ρ (X₂ i)).sub (integrable_const (Y₂ i))).const_mul _
    have hi (i : Fin n) : Integrable
        (fun θ ↦ 2 * (q i : ℝ) * (f θ (X₂ i) - Y₂ i) - (q i : ℝ) ^ 2) ρ.1 :=
      (hmul_ρ i).sub (integrable_const _)
    have hsum_int : Integrable
        (fun θ ↦ ∑ i : Fin n, (2 * (q i : ℝ) * (f θ (X₂ i) - Y₂ i) - (q i : ℝ) ^ 2)) ρ.1 :=
      integrable_finsetSum Finset.univ fun i _ ↦ hi i
    have hA_int : Integrable (fun θ ↦ ((∑ i : Fin n,
        (2 * (q i : ℝ) * (f θ (X₂ i) - Y₂ i) - (q i : ℝ) ^ 2)) / (n : ℝ)) -
        (empiricalRisk X₂ Y₂ g₀ - empiricalRisk X₁ Y₁ g₀)) ρ.1 :=
      (hsum_int.div_const (n : ℝ)).sub (integrable_const _)
    dsimp only [Lq]
    rw [integral_sub (hA_int.const_mul κ₁) (hN12_int.const_mul κ₂),
      integral_const_mul, integral_const_mul,
      integral_sub (hsum_int.div_const (n : ℝ)) (integrable_const _),
      integral_div, integral_finsetSum Finset.univ fun i _ ↦ hi i]
    simp only [integral_const, probReal_univ, one_smul]
    congr 4; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sub (hmul_ρ i) (integrable_const _),
      integral_const_mul, integral_sub (hf_ρ (X₂ i)) (integrable_const _)]
    simp [mixturePredictor_apply]
  have hJ_le (ρ : Sν) (q : Fin n → ℚ) : J ρ q ≤
      κ₁ * ((empiricalRisk X₂ Y₂ (mixturePredictor f ρ.1) -
          empiricalRisk X₁ Y₁ (mixturePredictor f ρ.1)) -
        (empiricalRisk X₂ Y₂ g₀ - empiricalRisk X₁ Y₁ g₀)) -
        κ₂ * ∫ θ, (empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) +
          empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x)) ∂ρ.1 -
        (klDiv ρ.1 ν).toReal := by
    dsimp only [J]; rw [h_int_Lq ρ q, empiricalRisk_def X₂ Y₂ (mixturePredictor f ρ.1),
      empiricalRisk_def X₁ Y₁ (mixturePredictor f ρ.1)]
    have hle : ∑ i : Fin n,
        (2 * (q i : ℝ) * (mixturePredictor f ρ.1 (X₂ i) - Y₂ i) - (q i : ℝ) ^ 2) ≤
        ∑ i : Fin n, (mixturePredictor f ρ.1 (X₂ i) - Y₂ i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        nlinarith [sq_nonneg ((mixturePredictor f ρ.1 (X₂ i) - Y₂ i) - (q i : ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hn_pos.le) hκ₁]
  have h_sup_q (ρ : Sν) :
      (κ₁ * ((empiricalRisk X₂ Y₂ (mixturePredictor f ρ.1) -
          empiricalRisk X₁ Y₁ (mixturePredictor f ρ.1)) -
        (empiricalRisk X₂ Y₂ g₀ - empiricalRisk X₁ Y₁ g₀)) -
        κ₂ * ∫ θ, (empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) +
          empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x)) ∂ρ.1 -
        (klDiv ρ.1 ν).toReal) = ⨆ q : Fin n → ℚ, J ρ q := by
    have h_sq_sum : ∑ i : Fin n, (mixturePredictor f ρ.1 (X₂ i) - Y₂ i) ^ 2 =
        ⨆ q : Fin n → ℚ, ∑ i : Fin n,
          (2 * (q i : ℝ) * (mixturePredictor f ρ.1 (X₂ i) - Y₂ i) - (q i : ℝ) ^ 2) := by
      simp_rw [sq_eq_ciSup_rat]
      exact sum_ciSup_rat_eq _ fun i ↦ ⟨(mixturePredictor f ρ.1 (X₂ i) - Y₂ i) ^ 2, fun q ↦ by
        nlinarith [sq_nonneg ((mixturePredictor f ρ.1 (X₂ i) - Y₂ i) - (q : ℝ))]⟩
    have hJ_bdd : BddAbove (Set.range (J ρ)) := ⟨_, by rintro _ ⟨q, rfl⟩; exact hJ_le ρ q⟩
    refine le_antisymm ?_ (ciSup_le (hJ_le ρ))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hκ₁0 : κ₁ = 0
    · subst hκ₁0
      have heq : J ρ 0 = 0 * ((empiricalRisk X₂ Y₂ (mixturePredictor f ρ.1) -
            empiricalRisk X₁ Y₁ (mixturePredictor f ρ.1)) -
          (empiricalRisk X₂ Y₂ g₀ - empiricalRisk X₁ Y₁ g₀)) -
          κ₂ * ∫ θ, (empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) +
            empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x)) ∂ρ.1 -
          (klDiv ρ.1 ν).toReal := by dsimp only [J]; rw [h_int_Lq ρ 0]; ring
      linarith [le_ciSup hJ_bdd 0]
    · have hκ₁_pos : 0 < κ₁ := lt_of_le_of_ne hκ₁ (Ne.symm hκ₁0)
      obtain ⟨q₀, hq₀⟩ := exists_lt_of_lt_ciSup (sub_lt_self
        (⨆ q : Fin n → ℚ, ∑ i : Fin n,
          (2 * (q i : ℝ) * (mixturePredictor f ρ.1 (X₂ i) - Y₂ i) - (q i : ℝ) ^ 2))
        (show 0 < (n : ℝ) * (ε / κ₁) by positivity))
      rw [← h_sq_sum] at hq₀
      have hdiv := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq₀.le hn_pos.le) hκ₁
      have h_alg : κ₁ * (((∑ i : Fin n, (mixturePredictor f ρ.1 (X₂ i) - Y₂ i) ^ 2) -
          (n : ℝ) * (ε / κ₁)) / (n : ℝ)) =
          κ₁ * empiricalRisk X₂ Y₂ (mixturePredictor f ρ.1) - ε := by
        rw [empiricalRisk_def, sub_div, mul_sub, mul_div_cancel_left₀ _ hn_pos.ne',
          mul_div_cancel₀ _ hκ₁_pos.ne']
      have hJ_q0 : J ρ q₀ =
          κ₁ * (((∑ i : Fin n, (2 * (q₀ i : ℝ) * (mixturePredictor f ρ.1 (X₂ i) - Y₂ i) -
              (q₀ i : ℝ) ^ 2)) / (n : ℝ)) -
            empiricalRisk X₁ Y₁ (mixturePredictor f ρ.1) -
            (empiricalRisk X₂ Y₂ g₀ - empiricalRisk X₁ Y₁ g₀)) -
          κ₂ * ∫ θ, (empiricalNormSq X₁ (fun x ↦ f θ x - g₀ x) +
            empiricalNormSq X₂ (fun x ↦ f θ x - g₀ x)) ∂ρ.1 -
          (klDiv ρ.1 ν).toReal := by
        dsimp only [J]; rw [h_int_Lq ρ q₀, empiricalRisk_def X₁ Y₁ (mixturePredictor f ρ.1)]; ring
      linarith [le_ciSup hJ_bdd q₀]
  let M_unif : ℝ := κ₁ * (((∑ i : Fin n, (b + |Y₂ i|) ^ 2) / (n : ℝ)) + empiricalRisk X₁ Y₁ g₀)
  have hJ_unif (ρ : Sν) (q : Fin n → ℚ) : J ρ q ≤ M_unif := by
    have := ρ.2.1
    exact (hJ_le ρ q).trans (twoSamplePacBayes_term_le hκ₁ hκ₂ hb ν ρ.1 hf_bdd g₀ X₁ X₂ Y₁ Y₂)
  have h_comm : (⨆ ρ : Sν, ⨆ q : Fin n → ℚ, J ρ q) = ⨆ q : Fin n → ℚ, ⨆ ρ : Sν, J ρ q := by
    refine le_antisymm
      (ciSup_le fun ρ ↦ ciSup_le fun q ↦
        (le_ciSup ⟨M_unif, by rintro _ ⟨ρ', rfl⟩; exact hJ_unif ρ' q⟩ ρ).trans
          (le_ciSup ⟨M_unif, by rintro _ ⟨q', rfl⟩; exact ciSup_le (fun ρ' ↦ hJ_unif ρ' q')⟩ q))
      (ciSup_le fun q ↦ ciSup_le fun ρ ↦
        (le_ciSup ⟨M_unif, by rintro _ ⟨q', rfl⟩; exact hJ_unif ρ q'⟩ q).trans
          (le_ciSup ⟨M_unif, by rintro _ ⟨ρ', rfl⟩; exact ciSup_le (fun q' ↦ hJ_unif ρ' q')⟩ ρ))
  rw [twoSamplePacBayesSup_def,
    show (⨆ ρ : Sν, (κ₁ * ((empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2)
        (mixturePredictor f ρ.1) -
      empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) (mixturePredictor f ρ.1)) -
      (empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) g₀ -
        empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) g₀)) -
      κ₂ * ∫ θ, (empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) +
        empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x)) ∂ρ.1 -
      (klDiv ρ.1 ν).toReal)) = ⨆ ρ : Sν, ⨆ q : Fin n → ℚ, J ρ q from iSup_congr h_sup_q,
    h_comm]
  congr 1; ext q
  dsimp only [J]
  rw [pacBayes_concave_quad_eq_ciInf_rat ν hκ₁ hb X₁ Y₁ (hLq_meas q) (hLq_bdd q)
    (fun i ↦ hf_meas (X₁ i)) (fun θ i ↦ hf_bdd θ (X₁ i))]
  rfl

/-- Preservation of nonnegative kernel `lintegral` measurability under exponential tilting by a
pointwise-in-$a$ bounded measurable potential. -/
theorem measurable_lintegral_tilted_family {A Θ : Type*} [MeasurableSpace A] [MeasurableSpace Θ]
    {π : A → Measure Θ} (hπ_prob : ∀ a, IsProbabilityMeasure (π a))
    (hπ_meas : ∀ G : A → Θ → ℝ≥0∞, Measurable (Function.uncurry G) →
      Measurable (fun a ↦ ∫⁻ θ, G a θ ∂(π a)))
    {w : A → Θ → ℝ} (hw_meas : Measurable (Function.uncurry w))
    (hw_bdd : ∀ a, ∃ C, ∀ θ, |w a θ| ≤ C) :
    ∀ G : A → Θ → ℝ≥0∞, Measurable (Function.uncurry G) →
      Measurable (fun a ↦ ∫⁻ θ, G a θ ∂((π a).tilted (w a))) := by
  intro G hG_meas
  have hZ_int (a : A) : Integrable (fun θ ↦ Real.exp (w a θ)) (π a) := by
    have := hπ_prob a
    obtain ⟨C, hC⟩ := hw_bdd a
    have hm : Measurable (w a) := hw_meas.comp (measurable_const.prodMk measurable_id)
    exact Integrable.of_bound hm.exp.aestronglyMeasurable (Real.exp C) (.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC θ)))
  let Z (a : A) : ℝ := (∫⁻ θ, ENNReal.ofReal (Real.exp (w a θ)) ∂(π a)).toReal
  have hZ_meas : Measurable Z :=
    ENNReal.measurable_toReal.comp (hπ_meas (fun a θ ↦ ENNReal.ofReal (Real.exp (w a θ)))
      (ENNReal.measurable_ofReal.comp hw_meas.exp))
  have hZ_eq (a : A) : ∫ θ, Real.exp (w a θ) ∂(π a) = Z a := by
    dsimp only [Z]
    rw [← ofReal_integral_eq_lintegral_ofReal (hZ_int a) (.of_forall fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  have h_eq : (fun a ↦ ∫⁻ θ, G a θ ∂((π a).tilted (w a))) =
      fun a ↦ ∫⁻ θ, ENNReal.ofReal (Real.exp (w a θ) / Z a) * G a θ ∂(π a) := by
    ext a; rw [lintegral_tilted, hZ_eq a]
  rw [h_eq]
  exact hπ_meas _ ((ENNReal.measurable_ofReal.comp
    (hw_meas.exp.div (hZ_meas.comp measurable_fst))).mul hG_meas)

private lemma measurable_twoSamplePacBayesRatPot_theta {Θ 𝒳 : Type*} [MeasurableSpace Θ] {n : ℕ}
    (κ₁ κ₂ : ℝ) {f : Θ → 𝒳 → ℝ} (hf_x : ∀ x, Measurable (fun θ ↦ f θ x)) (g₀ : 𝒳 → ℝ)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (q r : Fin n → ℚ) :
    Measurable (twoSamplePacBayesRatPot κ₁ κ₂ f g₀ p q r) := by
  have hnorm (X : Fin n → 𝒳) :
      Measurable (fun θ ↦ empiricalNormSq X (fun u ↦ f θ u - g₀ u)) := by
    simp_rw [empiricalNormSq_def]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hf_x (X i)).sub measurable_const).pow_const 2).div measurable_const
  exact ((measurable_const.mul (((Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.mul ((hf_x (p.2 i).1).sub measurable_const)).sub measurable_const).div
    measurable_const).sub measurable_const)).sub
    (measurable_const.mul ((hnorm (fun i ↦ (p.1 i).1)).add (hnorm (fun i ↦ (p.2 i).1))))).sub
    (measurable_const.mul ((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.mul ((hf_x (p.1 i).1).sub measurable_const)).sub measurable_const).div
      measurable_const))

private lemma integrable_exp_twoSamplePacBayesRatPot {Θ 𝒳 : Type*} [MeasurableSpace Θ] {n : ℕ}
    (hn : 0 < n) {κ₁ κ₂ b : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (ν : Measure Θ) [IsProbabilityMeasure ν] {f : Θ → 𝒳 → ℝ}
    (hf_x : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {g₀ : 𝒳 → ℝ} (hg₀_bdd : ∀ x, |g₀ x| ≤ b)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)) (q r : Fin n → ℚ) :
    Integrable (fun θ ↦ Real.exp (twoSamplePacBayesRatPot κ₁ κ₂ f g₀ p q r θ)) ν := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm := measurable_twoSamplePacBayesRatPot_theta κ₁ κ₂ hf_x g₀ p q r
  let C : ℝ := κ₁ * (((∑ i : Fin n,
        (2 * |(q i : ℝ)| * (b + |(p.2 i).2|) + (q i : ℝ) ^ 2)) / (n : ℝ)) +
      |empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) g₀ -
        empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) g₀|) +
    κ₂ * (8 * b ^ 2) +
    κ₁ * ((∑ i : Fin n, (2 * |(r i : ℝ) - (p.1 i).2| * (b + |(p.1 i).2|) +
      ((r i : ℝ) - (p.1 i).2) ^ 2)) / (n : ℝ))
  refine Integrable.of_bound hm.exp.aestronglyMeasurable (Real.exp C) (.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  dsimp only [twoSamplePacBayesRatPot, C]
  have hq_div := div_le_div_of_nonneg_right
    (abs_sum_two_mul_sub_sq_le (fun i ↦ f θ (p.2 i).1) (fun i ↦ (p.2 i).2)
      (fun i ↦ (q i : ℝ)) (fun i ↦ hf_bdd θ (p.2 i).1)) hn_pos.le
  have hr_div := div_le_div_of_nonneg_right
    (abs_sum_two_mul_sub_sq_le (fun i ↦ f θ (p.1 i).1) (fun i ↦ (p.1 i).2)
      (fun i ↦ (r i : ℝ) - (p.1 i).2) (fun i ↦ hf_bdd θ (p.1 i).1)) hn_pos.le
  set A1 := ((∑ i : Fin n, (2 * (q i : ℝ) * (f θ (p.2 i).1 - (p.2 i).2) - (q i : ℝ) ^ 2)) /
    (n : ℝ))
  set A2 := empiricalRisk (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2) g₀ -
    empiricalRisk (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2) g₀
  set V := empiricalNormSq (fun i ↦ (p.1 i).1) (fun x ↦ f θ x - g₀ x) +
    empiricalNormSq (fun i ↦ (p.2 i).1) (fun x ↦ f θ x - g₀ x)
  set R1 := (∑ i : Fin n, (2 * ((r i : ℝ) - (p.1 i).2) * (f θ (p.1 i).1 - (p.1 i).2) -
    ((r i : ℝ) - (p.1 i).2) ^ 2)) / (n : ℝ)
  have ht1 := abs_sub_le (κ₁ * (A1 - A2) - κ₂ * V) 0 (κ₁ * R1)
  have ht2 := abs_sub_le (κ₁ * (A1 - A2)) 0 (κ₂ * V)
  have ht3 := abs_sub_le A1 0 A2
  have hV_nn : 0 ≤ V := add_nonneg (empiricalNormSq_nonneg _ _) (empiricalNormSq_nonneg _ _)
  simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hκ₁, abs_of_nonneg hκ₂,
    abs_of_nonneg hV_nn] at ht1 ht2 ht3
  have hA1 : |A1| ≤ (∑ i : Fin n, (2 * |(q i : ℝ)| * (b + |(p.2 i).2|) + (q i : ℝ) ^ 2)) /
      (n : ℝ) := by rw [abs_div, abs_of_pos hn_pos]; exact hq_div
  have hR1 : |R1| ≤ (∑ i : Fin n, (2 * |(r i : ℝ) - (p.1 i).2| * (b + |(p.1 i).2|) +
      ((r i : ℝ) - (p.1 i).2) ^ 2)) / (n : ℝ) := by
    rw [abs_div, abs_of_pos hn_pos]; exact hr_div
  nlinarith [empiricalNormSq_sub_le hn (fun i ↦ (p.1 i).1) (hf_bdd θ) hg₀_bdd,
    empiricalNormSq_sub_le hn (fun i ↦ (p.2 i).1) (hf_bdd θ) hg₀_bdd,
    mul_le_mul_of_nonneg_left hR1 hκ₁, mul_le_mul_of_nonneg_left ht3 hκ₁,
    mul_le_mul_of_nonneg_left hA1 hκ₁]

/-- **Borel measurability of `twoSamplePacBayesSup`** for measurable sample pairs, reference
predictors, and kernel probability measures. -/
theorem measurable_twoSamplePacBayesSup_family {A Θ 𝒳 : Type*} [MeasurableSpace A]
    [MeasurableSpace Θ] [MeasurableSpace 𝒳] {n : ℕ} (hn : 0 < n)
    {κ₁ κ₂ b : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hb : 0 ≤ b)
    {ν : A → Measure Θ} (hν_prob : ∀ a, IsProbabilityMeasure (ν a))
    (hν_meas : ∀ G : A → Θ → ℝ≥0∞, Measurable (Function.uncurry G) →
      Measurable (fun a ↦ ∫⁻ θ, G a θ ∂(ν a)))
    {f : Θ → 𝒳 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {g₀ : A → 𝒳 → ℝ} (hg₀_bdd : ∀ a x, |g₀ a x| ≤ b)
    {p : A → (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ)} (hp_meas : Measurable p)
    (hg₀_meas1 : ∀ i, Measurable (fun a ↦ g₀ a ((p a).1 i).1))
    (hg₀_meas2 : ∀ i, Measurable (fun a ↦ g₀ a ((p a).2 i).1)) :
    Measurable (fun a ↦ twoSamplePacBayesSup κ₁ κ₂ (ν a) f (g₀ a) (p a)) := by
  have hf_x (x : 𝒳) : Measurable (fun θ ↦ f θ x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  have h_eq : (fun a ↦ twoSamplePacBayesSup κ₁ κ₂ (ν a) f (g₀ a) (p a)) =
      fun a ↦ ⨆ q : Fin n → ℚ, ⨅ r : Fin n → ℚ,
        Real.log (∫ θ, Real.exp (twoSamplePacBayesRatPot κ₁ κ₂ f (g₀ a) (p a) q r θ) ∂(ν a)) := by
    ext a
    have := hν_prob a
    exact twoSamplePacBayesSup_eq_rat hn hκ₁ hκ₂ hb (ν a) hf_x hf_bdd (hg₀_bdd a) (p a)
  rw [h_eq]
  refine Measurable.iSup fun q ↦ Measurable.iInf fun r ↦ ?_
  have hp1_x (i : Fin n) : Measurable (fun a ↦ ((p a).1 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp (measurable_fst.comp hp_meas))
  have hp1_y (i : Fin n) : Measurable (fun a ↦ ((p a).1 i).2) :=
    measurable_snd.comp ((measurable_pi_apply i).comp (measurable_fst.comp hp_meas))
  have hp2_x (i : Fin n) : Measurable (fun a ↦ ((p a).2 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp (measurable_snd.comp hp_meas))
  have hp2_y (i : Fin n) : Measurable (fun a ↦ ((p a).2 i).2) :=
    measurable_snd.comp ((measurable_pi_apply i).comp (measurable_snd.comp hp_meas))
  have hf_p1 (i : Fin n) : Measurable (fun x : A × Θ ↦ f x.2 ((p x.1).1 i).1) :=
    hf_meas.comp (measurable_snd.prodMk ((hp1_x i).comp measurable_fst))
  have hf_p2 (i : Fin n) : Measurable (fun x : A × Θ ↦ f x.2 ((p x.1).2 i).1) :=
    hf_meas.comp (measurable_snd.prodMk ((hp2_x i).comp measurable_fst))
  have hRg1 : Measurable (fun a ↦ empiricalRisk (fun i ↦ ((p a).1 i).1)
      (fun i ↦ ((p a).1 i).2) (g₀ a)) := by
    simp_rw [empiricalRisk_def]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hg₀_meas1 i).sub (hp1_y i)).pow_const 2).div measurable_const
  have hRg2 : Measurable (fun a ↦ empiricalRisk (fun i ↦ ((p a).2 i).1)
      (fun i ↦ ((p a).2 i).2) (g₀ a)) := by
    simp_rw [empiricalRisk_def]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hg₀_meas2 i).sub (hp2_y i)).pow_const 2).div measurable_const
  have hN1 : Measurable (fun x : A × Θ ↦
      empiricalNormSq (fun i ↦ ((p x.1).1 i).1) (fun u ↦ f x.2 u - g₀ x.1 u)) := by
    simp_rw [empiricalNormSq_def]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hf_p1 i).sub ((hg₀_meas1 i).comp measurable_fst)).pow_const 2).div measurable_const
  have hN2 : Measurable (fun x : A × Θ ↦
      empiricalNormSq (fun i ↦ ((p x.1).2 i).1) (fun u ↦ f x.2 u - g₀ x.1 u)) := by
    simp_rw [empiricalNormSq_def]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hf_p2 i).sub ((hg₀_meas2 i).comp measurable_fst)).pow_const 2).div measurable_const
  have hH_meas : Measurable (Function.uncurry
      (fun (a : A) (θ : Θ) ↦ twoSamplePacBayesRatPot κ₁ κ₂ f (g₀ a) (p a) q r θ)) := by
    have hq_sum : Measurable (fun x : A × Θ ↦
        (∑ i : Fin n, (2 * (q i : ℝ) * (f x.2 ((p x.1).2 i).1 - ((p x.1).2 i).2) -
          (q i : ℝ) ^ 2)) / (n : ℝ)) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_const.mul ((hf_p2 i).sub ((hp2_y i).comp measurable_fst))).sub
          measurable_const).div measurable_const
    have hr_sum : Measurable (fun x : A × Θ ↦
        (∑ i : Fin n, (2 * ((r i : ℝ) - ((p x.1).1 i).2) *
            (f x.2 ((p x.1).1 i).1 - ((p x.1).1 i).2) -
          ((r i : ℝ) - ((p x.1).1 i).2) ^ 2)) / (n : ℝ)) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (((measurable_const.mul (measurable_const.sub ((hp1_y i).comp measurable_fst))).mul
          ((hf_p1 i).sub ((hp1_y i).comp measurable_fst))).sub
          ((measurable_const.sub ((hp1_y i).comp measurable_fst)).pow_const 2))).div
        measurable_const
    exact ((measurable_const.mul (hq_sum.sub ((hRg2.sub hRg1).comp measurable_fst))).sub
      (measurable_const.mul (hN1.add hN2))).sub (measurable_const.mul hr_sum)
  have h_int_eq : (fun a ↦ Real.log
        (∫ θ, Real.exp (twoSamplePacBayesRatPot κ₁ κ₂ f (g₀ a) (p a) q r θ) ∂(ν a))) =
      fun a ↦ Real.log (∫⁻ θ, ENNReal.ofReal
        (Real.exp (twoSamplePacBayesRatPot κ₁ κ₂ f (g₀ a) (p a) q r θ)) ∂(ν a)).toReal := by
    ext a
    have := hν_prob a
    have hZ := integrable_exp_twoSamplePacBayesRatPot hn hκ₁ hκ₂ (ν a) hf_x hf_bdd
      (hg₀_bdd a) (p a) q r
    congr 1
    rw [← ofReal_integral_eq_lintegral_ofReal hZ (.of_forall fun _ ↦ (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  rw [h_int_eq]
  exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp
    (hν_meas _ (ENNReal.measurable_ofReal.comp hH_meas.exp)))

private lemma sum_bool_not_pac {n : ℕ} (G : (Fin n → Bool) → ℝ) :
    (∑ ε : Fin n → Bool, G (fun i ↦ !(ε i))) = ∑ ε : Fin n → Bool, G ε :=
  Fintype.sum_equiv ⟨fun ε i ↦ !(ε i), fun ε i ↦ !(ε i), fun ε ↦ by ext i; simp,
    fun ε ↦ by ext i; simp⟩ _ _ (fun _ ↦ rfl)

private lemma rademacher_mgf_pacBayes_one_sample {Θ 𝒳 : Type*} [MeasurableSpace Θ] {n : ℕ}
    (hn : 0 < n) {κ₁ κ₂ b : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hb : 0 ≤ b)
    (h_cond : 16 * b ^ 2 * κ₁ ^ 2 ≤ (n : ℝ) * κ₂)
    (ν : Measure Θ) [IsProbabilityMeasure ν] {f : Θ → 𝒳 → ℝ}
    (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {g₀ : 𝒳 → ℝ} (hg₀_bdd : ∀ x, |g₀ x| ≤ b)
    (s : Fin n → 𝒳 × ℝ) (hs : ∀ i, |(s i).2| ≤ b) :
    (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
      Real.exp (⨆ ρ : {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤},
        (((2 * κ₁) / (n : ℝ)) * ∑ i : Fin n, rademacherSign (ε i) *
            ((mixturePredictor f ρ.1 (s i).1 - (s i).2) ^ 2 - (g₀ (s i).1 - (s i).2) ^ 2) -
          ((2 * κ₂) / (n : ℝ)) * ∑ i : Fin n, (∫ θ, (f θ (s i).1 - g₀ (s i).1) ^ 2 ∂ρ.1) -
          (klDiv ρ.1 ν).toReal)) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Sν := {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤}
  have : Nonempty Sν := ⟨⟨ν, inferInstance, by simp⟩⟩
  let a_pen (ρ : Sν) : ℝ :=
    -((2 * κ₂) / (n : ℝ)) * ∑ i : Fin n, (∫ θ, (f θ (s i).1 - g₀ (s i).1) ^ 2 ∂ρ.1) -
      (klDiv ρ.1 ν).toReal
  let ψ_i (i : Fin n) (ρ : Sν) : ℝ :=
    ((2 * κ₁) / (n : ℝ)) *
      ((mixturePredictor f ρ.1 (s i).1 - (s i).2) ^ 2 - (g₀ (s i).1 - (s i).2) ^ 2)
  let g_i (i : Fin n) (ρ : Sν) : ℝ :=
    ((2 * κ₁) / (n : ℝ)) * (mixturePredictor f ρ.1 (s i).1 - g₀ (s i).1)
  have ha_bdd : BddAbove (Set.range a_pen) := ⟨0, by
    rintro _ ⟨ρ, rfl⟩
    have h1 : 0 ≤ ((2 * κ₂) / (n : ℝ)) *
        ∑ i : Fin n, (∫ θ, (f θ (s i).1 - g₀ (s i).1) ^ 2 ∂ρ.1) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    dsimp only [a_pen]; linarith [ENNReal.toReal_nonneg (a := klDiv ρ.1 ν)]⟩
  have hg_bdd (i : Fin n) : ∃ C, ∀ ρ : Sν, |g_i i ρ| ≤ C := ⟨((2 * κ₁) / (n : ℝ)) * (2 * b),
    fun ρ ↦ by
      have : IsProbabilityMeasure ρ.1 := ρ.2.1
      dsimp only [g_i]; rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := abs_sub_le (mixturePredictor f ρ.1 (s i).1) 0 (g₀ (s i).1)
      simp only [sub_zero, zero_sub, abs_neg] at this
      linarith [abs_mixturePredictor_le (ρ := ρ.1) hb hf_bdd (s i).1, hg₀_bdd (s i).1]⟩
  have h_zero (i : Fin n) (ρ : Sν) : |ψ_i i ρ| ≤ (4 * b) * |g_i i ρ| := by
    have : IsProbabilityMeasure ρ.1 := ρ.2.1; dsimp only [ψ_i, g_i]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    have hlip := abs_sq_sub_sq_le (abs_mixturePredictor_le (ρ := ρ.1) hb hf_bdd (s i).1)
      (hg₀_bdd (s i).1) (hs i)
    nlinarith [mul_le_mul_of_nonneg_left hlip (show 0 ≤ (2 * κ₁) / (n : ℝ) by positivity)]
  have h_lip (i : Fin n) (ρ ρ' : Sν) : |ψ_i i ρ - ψ_i i ρ'| ≤ (4 * b) * |g_i i ρ - g_i i ρ'| := by
    have : IsProbabilityMeasure ρ.1 := ρ.2.1; have : IsProbabilityMeasure ρ'.1 := ρ'.2.1
    dsimp only [ψ_i, g_i]
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    have hlip := abs_sq_sub_sq_le (abs_mixturePredictor_le (ρ := ρ.1) hb hf_bdd (s i).1)
      (abs_mixturePredictor_le (ρ := ρ'.1) hb hf_bdd (s i).1) (hs i)
    nlinarith [mul_le_mul_of_nonneg_left hlip (show 0 ≤ (2 * κ₁) / (n : ℝ) by positivity)]
  have hR_eq (ε : Fin n → Bool) :
      (⨆ ρ : Sν, (((2 * κ₁) / (n : ℝ)) * ∑ i : Fin n, rademacherSign (ε i) *
            ((mixturePredictor f ρ.1 (s i).1 - (s i).2) ^ 2 - (g₀ (s i).1 - (s i).2) ^ 2) -
          ((2 * κ₂) / (n : ℝ)) * ∑ i : Fin n, (∫ θ, (f θ (s i).1 - g₀ (s i).1) ^ 2 ∂ρ.1) -
          (klDiv ρ.1 ν).toReal)) =
        ⨆ ρ : Sν, (a_pen ρ + ∑ i : Fin n, rademacherSign (ε i) * ψ_i i ρ) := by
    dsimp only [a_pen, ψ_i]; congr 1; ext ρ; rw [Finset.mul_sum]
    have : (∑ i : Fin n, ((2 * κ₁) / (n : ℝ)) * (rademacherSign (ε i) *
          ((mixturePredictor f ρ.1 (s i).1 - (s i).2) ^ 2 - (g₀ (s i).1 - (s i).2) ^ 2))) =
        ∑ i : Fin n, rademacherSign (ε i) * (((2 * κ₁) / (n : ℝ)) *
          ((mixturePredictor f ρ.1 (s i).1 - (s i).2) ^ 2 - (g₀ (s i).1 - (s i).2) ^ 2)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this]; ring
  rw [show (∑ ε : Fin n → Bool,
        Real.exp (⨆ ρ : Sν, (((2 * κ₁) / (n : ℝ)) * ∑ i : Fin n, rademacherSign (ε i) *
            ((mixturePredictor f ρ.1 (s i).1 - (s i).2) ^ 2 - (g₀ (s i).1 - (s i).2) ^ 2) -
          ((2 * κ₂) / (n : ℝ)) * ∑ i : Fin n, (∫ θ, (f θ (s i).1 - g₀ (s i).1) ^ 2 ∂ρ.1) -
          (klDiv ρ.1 ν).toReal))) =
      ∑ ε : Fin n → Bool,
        Real.exp (⨆ ρ : Sν, (a_pen ρ + ∑ i : Fin n, rademacherSign (ε i) * ψ_i i ρ)) from
    Finset.sum_congr rfl fun ε _ ↦ congrArg Real.exp (hR_eq ε)]
  refine (talagrand_mgf_contraction_sup_bool ha_bdd hg_bdd h_zero h_lip).trans ?_
  let h_lin (ε : Fin n → Bool) (θ : Θ) : ℝ :=
    ((8 * b * κ₁) / (n : ℝ)) *
        ∑ i : Fin n, rademacherSign (ε i) * (f θ (s i).1 - g₀ (s i).1) -
      ((2 * κ₂) / (n : ℝ)) * ∑ i : Fin n, (f θ (s i).1 - g₀ (s i).1) ^ 2
  have hh_lin_meas (ε : Fin n → Bool) : Measurable (h_lin ε) :=
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((hf_meas (s i).1).sub measurable_const))).sub
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        ((hf_meas (s i).1).sub measurable_const).pow_const 2))
  have hh_lin_bdd (ε : Fin n → Bool) : ∃ C, ∀ θ, |h_lin ε θ| ≤ C := by
    refine ⟨16 * b ^ 2 * κ₁ + 8 * b ^ 2 * κ₂, fun θ ↦ ?_⟩
    have hs1 : |∑ i : Fin n, rademacherSign (ε i) * (f θ (s i).1 - g₀ (s i).1)| ≤
        (n : ℝ) * (2 * b) := by
      calc |∑ i : Fin n, rademacherSign (ε i) * (f θ (s i).1 - g₀ (s i).1)|
          ≤ ∑ _i : Fin n, (2 * b) := (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ by
                rw [abs_mul, abs_rademacherSign, one_mul]
                have := abs_sub_le (f θ (s i).1) 0 (g₀ (s i).1)
                simp only [sub_zero, zero_sub, abs_neg] at this
                linarith [hf_bdd θ (s i).1, hg₀_bdd (s i).1])
        _ = (n : ℝ) * (2 * b) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs2 : ∑ i : Fin n, (f θ (s i).1 - g₀ (s i).1) ^ 2 ≤ (n : ℝ) * (4 * b ^ 2) := by
      have h := empiricalNormSq_sub_le hn (fun i ↦ (s i).1) (hf_bdd θ) hg₀_bdd
      rw [empiricalNormSq_def, div_le_iff₀ hn_pos] at h; linarith
    have hsq_nn : 0 ≤ ∑ i : Fin n, (f θ (s i).1 - g₀ (s i).1) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [h_lin]
    have ht := abs_sub_le (((8 * b * κ₁) / (n : ℝ)) *
        ∑ i : Fin n, rademacherSign (ε i) * (f θ (s i).1 - g₀ (s i).1)) 0
      (((2 * κ₂) / (n : ℝ)) * ∑ i : Fin n, (f θ (s i).1 - g₀ (s i).1) ^ 2)
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ (8 * b * κ₁) / (n : ℝ) by positivity),
      abs_of_nonneg (show 0 ≤ (2 * κ₂) / (n : ℝ) by positivity), abs_of_nonneg hsq_nn] at ht
    have hm1 : ((8 * b * κ₁) / (n : ℝ)) *
        |∑ i : Fin n, rademacherSign (ε i) * (f θ (s i).1 - g₀ (s i).1)| ≤ 16 * b ^ 2 * κ₁ :=
      (mul_le_mul_of_nonneg_left hs1 (by positivity)).trans_eq (by field_simp; ring)
    have hm2 : ((2 * κ₂) / (n : ℝ)) * ∑ i : Fin n, (f θ (s i).1 - g₀ (s i).1) ^ 2 ≤
        8 * b ^ 2 * κ₂ :=
      (mul_le_mul_of_nonneg_left hs2 (by positivity)).trans_eq (by field_simp; ring)
    linarith
  have hexp_lin_int (ε : Fin n → Bool) : Integrable (fun θ ↦ Real.exp (h_lin ε θ)) ν := by
    obtain ⟨C, hC⟩ := hh_lin_bdd ε
    exact Integrable.of_bound (hh_lin_meas ε).exp.aestronglyMeasurable (Real.exp C)
      (.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC θ)))
  have h_sup_eval (ε : Fin n → Bool) :
      Real.exp (⨆ ρ : Sν, (a_pen ρ + (4 * b) * ∑ i : Fin n, rademacherSign (ε i) * g_i i ρ)) =
        ∫ θ, Real.exp (h_lin ε θ) ∂ν := by
    have h_lin_ρ (ρ : Sν) :
        a_pen ρ + (4 * b) * ∑ i : Fin n, rademacherSign (ε i) * g_i i ρ =
          ∫ θ, h_lin ε θ ∂ρ.1 - (klDiv ρ.1 ν).toReal := by
      have : IsProbabilityMeasure ρ.1 := ρ.2.1
      have hf_ρ (i : Fin n) : Integrable (fun θ ↦ f θ (s i).1) ρ.1 :=
        Integrable.of_bound (hf_meas (s i).1).aestronglyMeasurable b
          (.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hf_bdd θ (s i).1)
      have hrad_ρ (i : Fin n) :
          Integrable (fun θ ↦ rademacherSign (ε i) * (f θ (s i).1 - g₀ (s i).1)) ρ.1 :=
        ((hf_ρ i).sub (integrable_const _)).const_mul _
      have hsq_ρ (i : Fin n) : Integrable (fun θ ↦ (f θ (s i).1 - g₀ (s i).1) ^ 2) ρ.1 :=
        integrable_sq_sub_bdd (s i).1 (hf_meas (s i).1) (fun θ ↦ hf_bdd θ (s i).1)
          (hg₀_bdd (s i).1)
      have h1_int : Integrable
          (fun θ ↦ ∑ i : Fin n, rademacherSign (ε i) * (f θ (s i).1 - g₀ (s i).1)) ρ.1 :=
        integrable_finsetSum Finset.univ fun i _ ↦ hrad_ρ i
      have h2_int : Integrable (fun θ ↦ ∑ i : Fin n, (f θ (s i).1 - g₀ (s i).1) ^ 2) ρ.1 :=
        integrable_finsetSum Finset.univ fun i _ ↦ hsq_ρ i
      have hg_sum : ∑ i : Fin n, rademacherSign (ε i) * g_i i ρ =
          ((2 * κ₁) / (n : ℝ)) *
            ∑ i : Fin n, rademacherSign (ε i) * (mixturePredictor f ρ.1 (s i).1 - g₀ (s i).1) := by
        dsimp only [g_i]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h_term1 : ∑ i : Fin n, ∫ θ, rademacherSign (ε i) * (f θ (s i).1 - g₀ (s i).1) ∂ρ.1 =
          ∑ i : Fin n, rademacherSign (ε i) * (mixturePredictor f ρ.1 (s i).1 - g₀ (s i).1) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_const_mul, integral_sub (hf_ρ i) (integrable_const _)]
          simp [mixturePredictor_apply]
      rw [hg_sum]; dsimp only [h_lin, a_pen]
      rw [integral_sub (h1_int.const_mul _) (h2_int.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_finsetSum Finset.univ fun i _ ↦ hrad_ρ i,
        integral_finsetSum Finset.univ fun i _ ↦ hsq_ρ i, h_term1]
      ring
    simp_rw [h_lin_ρ]
    have h_dv := sup_integral_sub_toReal_klDiv_eq_log_integral_exp (π := ν)
      (hh_lin_meas ε) (hh_lin_bdd ε)
    have h_img : (Set.range fun ρ : Sν ↦ ∫ θ, h_lin ε θ ∂ρ.1 - (klDiv ρ.1 ν).toReal) =
        (fun ρ : Measure Θ ↦ ∫ θ, h_lin ε θ ∂ρ - (klDiv ρ ν).toReal) ''
          {ρ : Measure Θ | IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤} := by
      ext y; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred]
      exact ⟨fun ⟨⟨x, hx1, hx2⟩, hy⟩ ↦ ⟨x, ⟨hx1, hx2⟩, hy⟩,
        fun ⟨x, ⟨hx1, hx2⟩, hy⟩ ↦ ⟨⟨x, hx1, hx2⟩, hy⟩⟩
    rw [iSup, h_img, h_dv, Real.exp_log (integral_exp_pos (hexp_lin_int ε))]
  simp_rw [h_sup_eval]
  rw [← integral_finsetSum Finset.univ fun ε _ ↦ hexp_lin_int ε, ← integral_const_mul]
  refine (integral_mono ((integrable_finsetSum Finset.univ fun ε _ ↦ hexp_lin_int ε).const_mul _)
    (integrable_const 1) fun θ ↦ ?_).trans_eq (by simp)
  dsimp only [h_lin]
  let d_pen : ℝ := ((2 * κ₂) / (n : ℝ)) * ∑ i : Fin n, (f θ (s i).1 - g₀ (s i).1) ^ 2
  let c_vec (i : Fin n) : ℝ := ((8 * b * κ₁) / (n : ℝ)) * (f θ (s i).1 - g₀ (s i).1)
  have h_split_exp : (∑ ε : Fin n → Bool,
        Real.exp (((8 * b * κ₁) / (n : ℝ)) *
            ∑ i : Fin n, rademacherSign (ε i) * (f θ (s i).1 - g₀ (s i).1) -
          ((2 * κ₂) / (n : ℝ)) * ∑ i : Fin n, (f θ (s i).1 - g₀ (s i).1) ^ 2)) =
      Real.exp (-d_pen) *
        ∑ ε : Fin n → Bool, Real.exp (∑ i : Fin n, rademacherSign (ε i) * c_vec i) := by
    rw [Finset.mul_sum (s := Finset.univ)
      (f := fun ε : Fin n → Bool ↦ Real.exp (∑ i : Fin n, rademacherSign (ε i) * c_vec i))]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [← Real.exp_add]; congr 1
    simp only [c_vec, d_pen]
    have hmul : (8 * b * κ₁ / (n : ℝ)) *
          ∑ i : Fin n, rademacherSign (ε i) * (f θ (s i).1 - g₀ (s i).1) =
        ∑ i : Fin n, rademacherSign (ε i) *
          ((8 * b * κ₁ / (n : ℝ)) * (f θ (s i).1 - g₀ (s i).1)) := by
      rw [Finset.mul_sum (s := Finset.univ)
        (f := fun i : Fin n ↦ rademacherSign (ε i) * (f θ (s i).1 - g₀ (s i).1))]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [h_split_exp, show (1 / 2 ^ n : ℝ) * (Real.exp (-d_pen) *
      ∑ ε : Fin n → Bool, Real.exp (∑ i : Fin n, rademacherSign (ε i) * c_vec i)) =
      Real.exp (-d_pen) * ((1 / 2 ^ n : ℝ) *
        ∑ ε : Fin n → Bool, Real.exp (∑ i : Fin n, rademacherSign (ε i) * c_vec i)) by ring]
  refine (mul_le_mul_of_nonneg_left (sum_exp_rademacherSign_le c_vec) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]; refine Real.exp_le_one_iff.mpr ?_
  have hc_sq : (1 / 2 : ℝ) * ∑ i : Fin n, (c_vec i) ^ 2 =
      ((32 * b ^ 2 * κ₁ ^ 2) / (n : ℝ) ^ 2) * ∑ i : Fin n, (f θ (s i).1 - g₀ (s i).1) ^ 2 := by
    dsimp only [c_vec]
    rw [show ∑ i : Fin n, (((8 * b * κ₁) / (n : ℝ)) * (f θ (s i).1 - g₀ (s i).1)) ^ 2 =
        ((64 * b ^ 2 * κ₁ ^ 2) / (n : ℝ) ^ 2) * ∑ i : Fin n, (f θ (s i).1 - g₀ (s i).1) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  rw [hc_sq]; dsimp only [d_pen]
  have h_coef : (32 * b ^ 2 * κ₁ ^ 2) / (n : ℝ) ^ 2 ≤ (2 * κ₂) / (n : ℝ) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]; nlinarith
  have h_sum_nn : 0 ≤ ∑ i : Fin n, (f θ (s i).1 - g₀ (s i).1) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (f θ (s i).1 - g₀ (s i).1)
  nlinarith [mul_le_mul_of_nonneg_right h_coef h_sum_nn]

/-- **Pointwise coordinate-swap MGF contraction bound** for `twoSamplePacBayesSup`: whenever
$|f_\theta(x)| \le b$, $|g_0(x)| \le b$, $|Y_i|, |Y'_i| \le b$, $\kappa_1, \kappa_2 \ge 0$, and
$16 b^2 \kappa_1^2 \le n \kappa_2$,
$\frac{1}{2^n}\sum_{\varepsilon : \mathrm{Fin}\,n \to \mathrm{Bool}}
\exp(\mathrm{twoSamplePacBayesSup}\;\kappa_1\;\kappa_2\;\nu\;f\;g_0\;(\mathrm{coordSwap}\;
\varepsilon\;p)) \le 1$. -/
theorem twoSamplePacBayesSup_swap_mgf_le_one {Θ 𝒳 : Type*} [MeasurableSpace Θ] {n : ℕ}
    (hn : 0 < n) {κ₁ κ₂ b : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hb : 0 ≤ b)
    (h_cond : 16 * b ^ 2 * κ₁ ^ 2 ≤ (n : ℝ) * κ₂)
    (ν : Measure Θ) [IsProbabilityMeasure ν] {f : Θ → 𝒳 → ℝ}
    (hf_meas : ∀ x, Measurable (fun θ ↦ f θ x)) (hf_bdd : ∀ θ x, |f θ x| ≤ b)
    {g₀ : 𝒳 → ℝ} (hg₀_bdd : ∀ x, |g₀ x| ≤ b)
    (p : (Fin n → 𝒳 × ℝ) × (Fin n → 𝒳 × ℝ))
    (hY₁ : ∀ i, |(p.1 i).2| ≤ b) (hY₂ : ∀ i, |(p.2 i).2| ≤ b) :
    (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
      Real.exp (twoSamplePacBayesSup κ₁ κ₂ ν f g₀ (coordSwap ε p)) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Sν := {ρ : Measure Θ // IsProbabilityMeasure ρ ∧ klDiv ρ ν ≠ ⊤}
  have : Nonempty Sν := ⟨⟨ν, inferInstance, by simp⟩⟩
  let h_loss (ρ : Sν) (z : 𝒳 × ℝ) : ℝ :=
    (mixturePredictor f ρ.1 z.1 - z.2) ^ 2 - (g₀ z.1 - z.2) ^ 2
  let φ_var (ρ : Sν) (z : 𝒳 × ℝ) : ℝ := ∫ θ, (f θ z.1 - g₀ z.1) ^ 2 ∂ρ.1
  let R_one (ε : Fin n → Bool) (s : Fin n → 𝒳 × ℝ) : ℝ :=
    ⨆ ρ : Sν, (((2 * κ₁) / (n : ℝ)) * ∑ i : Fin n, rademacherSign (ε i) * h_loss ρ (s i) -
      ((2 * κ₂) / (n : ℝ)) * ∑ i : Fin n, φ_var ρ (s i) - (klDiv ρ.1 ν).toReal)
  have hh_bdd (ρ : Sν) (z : 𝒳 × ℝ) (hz : |z.2| ≤ b) : |h_loss ρ z| ≤ 8 * b ^ 2 := by
    have : IsProbabilityMeasure ρ.1 := ρ.2.1
    have hlip := abs_sq_sub_sq_le
      (abs_mixturePredictor_le (ρ := ρ.1) hb hf_bdd z.1) (hg₀_bdd z.1) hz
    have hd : |mixturePredictor f ρ.1 z.1 - g₀ z.1| ≤ 2 * b := by
      have := abs_sub_le (mixturePredictor f ρ.1 z.1) 0 (g₀ z.1)
      simp only [sub_zero, zero_sub, abs_neg] at this
      linarith [abs_mixturePredictor_le (ρ := ρ.1) hb hf_bdd z.1, hg₀_bdd z.1]
    dsimp only [h_loss]; nlinarith
  have hR_bdd (ε : Fin n → Bool) (s : Fin n → 𝒳 × ℝ) (hs : ∀ i, |(s i).2| ≤ b) :
      BddAbove (Set.range fun ρ : Sν ↦
        ((2 * κ₁) / (n : ℝ)) * ∑ i : Fin n, rademacherSign (ε i) * h_loss ρ (s i) -
          ((2 * κ₂) / (n : ℝ)) * ∑ i : Fin n, φ_var ρ (s i) - (klDiv ρ.1 ν).toReal) := by
    refine ⟨16 * κ₁ * b ^ 2, ?_⟩; rintro _ ⟨ρ, rfl⟩
    have hsum : ∑ i : Fin n, rademacherSign (ε i) * h_loss ρ (s i) ≤ (n : ℝ) * (8 * b ^ 2) := by
      calc ∑ i : Fin n, rademacherSign (ε i) * h_loss ρ (s i)
          ≤ ∑ i : Fin n, |rademacherSign (ε i) * h_loss ρ (s i)| :=
            Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ ≤ ∑ _i : Fin n, (8 * b ^ 2) := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_rademacherSign, one_mul]; exact hh_bdd ρ (s i) (hs i)
        _ = (n : ℝ) * (8 * b ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ((2 * κ₁) / (n : ℝ)) * ∑ i : Fin n, rademacherSign (ε i) * h_loss ρ (s i) ≤
        16 * κ₁ * b ^ 2 :=
      (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp; ring)
    have h2 : 0 ≤ ((2 * κ₂) / (n : ℝ)) * ∑ i : Fin n, φ_var ρ (s i) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    nlinarith [ENNReal.toReal_nonneg (a := klDiv ρ.1 ν)]
  have h_normSq_sum (ρ : Sν) (s : Fin n → 𝒳 × ℝ) :
      ∫ θ, empiricalNormSq (fun i ↦ (s i).1) (fun x ↦ f θ x - g₀ x) ∂ρ.1 =
        (∑ i : Fin n, φ_var ρ (s i)) / (n : ℝ) := by
    have : IsProbabilityMeasure ρ.1 := ρ.2.1
    simp_rw [empiricalNormSq_def, integral_div]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_sq_sub_bdd (s i).1 (hf_meas (s i).1) (fun θ ↦ hf_bdd θ (s i).1) (hg₀_bdd (s i).1)]
  have h_pt_split (ε : Fin n → Bool) :
      Real.exp (twoSamplePacBayesSup κ₁ κ₂ ν f g₀ (coordSwap ε p)) ≤
        (1 / 2 : ℝ) * Real.exp (R_one ε p.2) +
          (1 / 2 : ℝ) * Real.exp (R_one (fun i ↦ !(ε i)) p.1) := by
    have h_sup_le : twoSamplePacBayesSup κ₁ κ₂ ν f g₀ (coordSwap ε p) ≤
        (1 / 2 : ℝ) * R_one ε p.2 + (1 / 2 : ℝ) * R_one (fun i ↦ !(ε i)) p.1 := by
      rw [twoSamplePacBayesSup_def]; refine ciSup_le fun ρ ↦ ?_
      have : IsProbabilityMeasure ρ.1 := ρ.2.1
      have h_diff : (empiricalRisk (fun i ↦ ((coordSwap ε p).2 i).1)
            (fun i ↦ ((coordSwap ε p).2 i).2) (mixturePredictor f ρ.1) -
          empiricalRisk (fun i ↦ ((coordSwap ε p).1 i).1)
            (fun i ↦ ((coordSwap ε p).1 i).2) (mixturePredictor f ρ.1)) -
          (empiricalRisk (fun i ↦ ((coordSwap ε p).2 i).1) (fun i ↦ ((coordSwap ε p).2 i).2) g₀ -
            empiricalRisk (fun i ↦ ((coordSwap ε p).1 i).1) (fun i ↦ ((coordSwap ε p).1 i).2) g₀) =
          (∑ i : Fin n, rademacherSign (ε i) * h_loss ρ (p.2 i)) / (n : ℝ) +
            (∑ i : Fin n, rademacherSign (!(ε i)) * h_loss ρ (p.1 i)) / (n : ℝ) := by
        simp_rw [empiricalRisk_def]
        rw [← sub_div, ← sub_div, ← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib, ← add_div, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [h_loss]
        cases hc : ε i <;> simp [coordSwap_def, hc, rademacherSign_def] <;> ring
      have h_vsum : ∫ θ, (empiricalNormSq (fun i ↦ ((coordSwap ε p).1 i).1) (fun x ↦ f θ x - g₀ x) +
          empiricalNormSq (fun i ↦ ((coordSwap ε p).2 i).1) (fun x ↦ f θ x - g₀ x)) ∂ρ.1 =
          (∑ i : Fin n, φ_var ρ (p.1 i)) / (n : ℝ) +
            (∑ i : Fin n, φ_var ρ (p.2 i)) / (n : ℝ) := by
        rw [integral_add (integrable_empiricalNormSq_sub _ hf_meas hf_bdd hg₀_bdd)
            (integrable_empiricalNormSq_sub _ hf_meas hf_bdd hg₀_bdd),
          h_normSq_sum ρ (coordSwap ε p).1, h_normSq_sum ρ (coordSwap ε p).2,
          ← add_div, ← Finset.sum_add_distrib, ← add_div, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases hc : ε i <;> simp [coordSwap_def, hc]; ring
      rw [h_diff, h_vsum]
      have hA := le_ciSup (hR_bdd ε p.2 hY₂) ρ
      have hB := le_ciSup (hR_bdd (fun i ↦ !(ε i)) p.1 hY₁) ρ
      have h_id : κ₁ * ((∑ i : Fin n, rademacherSign (ε i) * h_loss ρ (p.2 i)) / (n : ℝ) +
            (∑ i : Fin n, rademacherSign (!(ε i)) * h_loss ρ (p.1 i)) / (n : ℝ)) -
          κ₂ * ((∑ i : Fin n, φ_var ρ (p.1 i)) / (n : ℝ) +
            (∑ i : Fin n, φ_var ρ (p.2 i)) / (n : ℝ)) - (klDiv ρ.1 ν).toReal =
          (1 / 2 : ℝ) * (((2 * κ₁) / (n : ℝ)) *
              ∑ i : Fin n, rademacherSign (ε i) * h_loss ρ (p.2 i) -
            ((2 * κ₂) / (n : ℝ)) * ∑ i : Fin n, φ_var ρ (p.2 i) - (klDiv ρ.1 ν).toReal) +
          (1 / 2 : ℝ) * (((2 * κ₁) / (n : ℝ)) *
              ∑ i : Fin n, rademacherSign (!(ε i)) * h_loss ρ (p.1 i) -
            ((2 * κ₂) / (n : ℝ)) * ∑ i : Fin n, φ_var ρ (p.1 i) - (klDiv ρ.1 ν).toReal) := by ring
      rw [h_id]; linarith
    have hconv := convexOn_exp.2 (Set.mem_univ (R_one ε p.2))
      (Set.mem_univ (R_one (fun i ↦ !(ε i)) p.1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    exact (Real.exp_le_exp.mpr h_sup_le).trans hconv
  calc (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool,
        Real.exp (twoSamplePacBayesSup κ₁ κ₂ ν f g₀ (coordSwap ε p))
      ≤ (1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool, ((1 / 2 : ℝ) * Real.exp (R_one ε p.2) +
          (1 / 2 : ℝ) * Real.exp (R_one (fun i ↦ !(ε i)) p.1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ h_pt_split ε) (by positivity)
    _ = (1 / 2 : ℝ) * ((1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool, Real.exp (R_one ε p.2)) +
          (1 / 2 : ℝ) * ((1 / 2 ^ n : ℝ) * ∑ ε : Fin n → Bool, Real.exp (R_one ε p.1)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_bool_not_pac (fun ε ↦ Real.exp (R_one ε p.1))]; ring
    _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (rademacher_mgf_pacBayes_one_sample hn hκ₁ hκ₂ hb h_cond ν
          hf_meas hf_bdd hg₀_bdd p.2 hY₂) (by positivity))
        (mul_le_mul_of_nonneg_left (rademacher_mgf_pacBayes_one_sample hn hκ₁ hκ₂ hb h_cond ν
          hf_meas hf_bdd hg₀_bdd p.1 hY₁) (by positivity))
    _ = 1 := by norm_num

end TwoSamplePacBayes
end Papers.arxiv_2306_17151
