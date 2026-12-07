module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingding Li, Chao Zhang, "On the solutions
   of nonlocal 1-Laplacian equation with $L^1$-data", arXiv:2311.00218v1,
   https://arxiv.org/abs/2311.00218, DOI: https://doi.org/10.3934/dcds.2023148. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalPLaplacian.RenormalizedExistence

import Papers.arxiv_2311_00218.Defs
import PaperLib.Analysis.FractionalPLaplacian.WspMollification
import PaperLib.Analysis.Sobolev.FractionalEmbedding
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Section 3 Counterexamples and Disproofs for `arXiv:2311.00218v1`

Formal disproofs of Section 3 claims in Dingding Li and Chao Zhang, *On the solutions of nonlocal
1-Laplacian equation with `L¹`-data* (`arXiv:2311.00218v1`), under standard Lean axioms:

* `erratum_pro_3_2_phi_top`: disproof of Eq. (3.7) (`main.tex:468–473`), showing `Φ(k, 0) = ⊤` on
  `E × E` when `volume Ω < ⊤`, `u = 0` a.e. on `Ωᶜ`, and `0 < volume {x ∈ Ω | k < u x}`.
* `erratum_pro_3_2_global_false` (with `erratum_pro_3_2_nonvacuous`): disproof of Proposition 3.3
  (`main.tex:429–442`) on `Ω = ball 0 1`, `f = 1` for `p > 1`, `0 < s < 1`, `s * p ^ 2 < dim E`.
* `isRenormalizedFracPLaplaceSol_of_isWeakFracPLaplaceSol`: weak solutions of `(-Δ)_p^s u = f`
  (`1 < p`, `0 < s < 1`, `f ∈ L¹(Ω)`) are renormalized solutions.
* `erratum_rem_after_3_4_unbounded`: disproof of Remark 3.6 (`main.tex:639–641`),
  constructing `c₀ > 0`, `p n → 1⁺`, and nonnegative renormalized solutions `u n` on `ball 0 1`
  with `∫_Ω |u n| ^ q → ∞` for every `1 ≤ q`.
* `erratum_rem_3_3_one_dim_false`: disproof of Remark 3.4 (`main.tex:508–511`) over `p ∈ (1, 2)`
  when `dim E = 1` and `1 / 2 < s < 1` (requiring the `s * p < dim E` range).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00218

open Bornology Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Disproof of Proposition 3.3 and Eq. (3.7) on `E × E` -/

private lemma volume_univ_eq_top [Nontrivial E] :
    (volume : Measure E) Set.univ = ⊤ := by
  by_contra hne
  have hb_r : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  let m : ℝ := max 1 ((volume : Measure E).real Set.univ /
    (volume : Measure E).real (ball (0 : E) 1) + 1)
  have hm_pow : m ≤ m ^ Module.finrank ℝ E :=
    le_self_pow₀ (le_max_left _ _) (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have hle := ENNReal.toReal_mono hne (measure_mono (subset_univ (ball (0 : E) m)))
  rw [Measure.addHaar_ball _ _ (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def, ← measureReal_def] at hle
  have hmul : (volume : Measure E).real Set.univ < m * (volume : Measure E).real (ball (0 : E) 1) :=
    (div_lt_iff₀ hb_r).mp ((lt_add_one _).trans_le (le_max_right _ _))
  linarith [mul_le_mul_of_nonneg_right hm_pow hb_r.le]

private lemma exists_nat_inv_add_one_pos_measure_ball {u : E → ℝ} (hu_nn : ∀ x, 0 ≤ u x)
    (hu_nz : ¬ (u =ᵐ[volume.restrict (ball (0 : E) 1)] 0)) :
    ∃ n : ℕ, 0 < (volume : Measure E) {x ∈ ball (0 : E) 1 | ((n : ℝ) + 1)⁻¹ ≤ u x} := by
  by_contra hnone; push Not at hnone
  have hunion : {x ∈ ball (0 : E) 1 | 0 < u x} =
      ⋃ n : ℕ, {x ∈ ball (0 : E) 1 | ((n : ℝ) + 1)⁻¹ ≤ u x} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨hxB, hux⟩ ↦ ?_, fun ⟨n, hxB, hux⟩ ↦ ⟨hxB, lt_of_lt_of_le (by positivity) hux⟩⟩
    let ⟨n, hn⟩ := exists_nat_one_div_lt hux
    exact ⟨n, hxB, by simpa only [one_div] using hn.le⟩
  refine hu_nz (ae_iff.mpr ?_)
  rw [Measure.restrict_apply' isOpen_ball.measurableSet]
  refine measure_mono_null ?_
    (hunion ▸ measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hnone n))
  rintro x ⟨hne, hxB⟩; exact ⟨hxB, lt_of_le_of_ne (hu_nn x) (Ne.symm hne)⟩

/-- **Disproof of Proposition 3.3 / Eq. (3.7) (`main.tex:468–473`)**: when `Ω` is measurable with
`volume Ω < ⊤`, `u = 0` a.e. on `Ωᶜ`, and `volume {x ∈ Ω | k < u x} > 0` for `k > 0`, the global
set `{z : E × E | 0 < |u z.1 - u z.2| ^ p / ‖z.1 - z.2‖ ^ (N + s * p) ∧ k < max (u z.1) (u z.2)}`
has infinite product measure. -/
theorem erratum_pro_3_2_phi_top [Nontrivial E] {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hΩ_fin : (volume : Measure E) Ω < ⊤) (p s : ℝ) {u : E → ℝ}
    (hu_compl : ∀ᵐ x ∂volume.restrict Ωᶜ, u x = 0) {k : ℝ} (hk : 0 < k)
    (hpos : 0 < (volume : Measure E) {x ∈ Ω | k < u x}) :
    ((volume : Measure E).prod (volume : Measure E))
      {z : E × E |
        0 < |u z.1 - u z.2| ^ p / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) ∧
          k < max (u z.1) (u z.2)} = ⊤ := by
  have hB_top : (volume : Measure E) ({x : E | u x = 0} ∩ Ωᶜ) = ⊤ := by
    rw [← Measure.restrict_apply' hΩ.compl]; refine top_unique ?_
    have hle : (volume.restrict Ωᶜ) Set.univ ≤
        (volume.restrict Ωᶜ) {x : E | u x = 0} + (volume.restrict Ωᶜ) {x : E | u x ≠ 0} :=
      (measure_mono fun x _ ↦ by by_cases hx : u x = 0 <;> [exact Or.inl hx; exact Or.inr hx]).trans
        (measure_union_le _ _)
    rwa [Measure.restrict_apply_univ, measure_compl hΩ hΩ_fin.ne, volume_univ_eq_top,
      ENNReal.top_sub hΩ_fin.ne, ae_iff.mp hu_compl, add_zero] at hle
  have hsub : {x ∈ Ω | k < u x} ×ˢ ({x : E | u x = 0} ∩ Ωᶜ) ⊆ {z : E × E |
      0 < |u z.1 - u z.2| ^ p / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) ∧
        k < max (u z.1) (u z.2)} := by
    rintro ⟨x, y⟩ ⟨⟨hxΩ, hkx⟩, hy0, hyΩc⟩
    have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hyΩc (h ▸ hxΩ))
    exact ⟨div_pos (Real.rpow_pos_of_pos (by
        rw [hy0, sub_zero, abs_of_pos (hk.trans hkx)]; exact hk.trans hkx) p)
      (Real.rpow_pos_of_pos hnorm _), hkx.trans_le (le_max_left _ _)⟩
  exact top_unique ((by rw [Measure.prod_prod, hB_top, ENNReal.mul_top hpos.ne'] :
    ((volume : Measure E).prod (volume : Measure E))
      ({x ∈ Ω | k < u x} ×ˢ ({x : E | u x = 0} ∩ Ωᶜ)) = ⊤) ▸ measure_mono hsub)

/-- Unconditional witness showing Eq. (3.7) (`main.tex:468–473`) fails on `Ω = ball (0 : E) 1`,
`f = 1`: for any `1 < p` and `0 < s < 1`, there exist a nonnegative renormalized solution `u`
vanishing outside `Ω` and a level `k > 0` with `Φ(k, 0) = ⊤`. -/
theorem erratum_pro_3_2_phi_top_exists [Nontrivial E] {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s)
    (hs1 : s < 1) :
    ∃ (u : E → ℝ) (k : ℝ), Measurable u ∧ (∀ x, 0 ≤ u x) ∧
      (∀ x ∈ (ball (0 : E) 1)ᶜ, u x = 0) ∧
      IsRenormalizedFracPLaplaceSol p s (ball (0 : E) 1) (fun _ ↦ 1) u ∧ 0 < k ∧
      ((volume : Measure E).prod (volume : Measure E))
        {z : E × E |
          0 < |u z.1 - u z.2| ^ p / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) ∧
            k < max (u z.1) (u z.2)} = ⊤ := by
  obtain ⟨u, hu_m, hu_nn, hu_compl, hu_sol, hu_nz⟩ :=
    exists_not_ae_eq_zero_isRenormalizedFracPLaplaceSol_ball (E := E) hp hs0 hs1
  obtain ⟨n₀, hS_pos⟩ := exists_nat_inv_add_one_pos_measure_ball hu_nn hu_nz
  set k : ℝ := ((n₀ : ℝ) + 1)⁻¹ / 2
  have hk : 0 < k := by positivity
  have hpos_lt : 0 < (volume : Measure E) {x ∈ ball (0 : E) 1 | k < u x} :=
    hS_pos.trans_le (measure_mono fun x hx ↦ ⟨hx.1,
      lt_of_lt_of_le (half_lt_self (by positivity)) hx.2⟩)
  exact ⟨u, k, hu_m, hu_nn, hu_compl, hu_sol, hk, erratum_pro_3_2_phi_top isOpen_ball.measurableSet
    measure_ball_lt_top p s ((ae_restrict_mem isOpen_ball.measurableSet.compl).mono hu_compl)
    hk hpos_lt⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Non-vacuity witness for the parameter assumptions of `erratum_pro_3_2_global_false` in any
nontrivial finite-dimensional inner product space `E`. -/
theorem erratum_pro_3_2_nonvacuous [Nontrivial E] :
    ∃ s p : ℝ, 0 < s ∧ s < 1 ∧ 1 < p ∧ s * p ^ 2 < (Module.finrank ℝ E : ℝ) :=
  ⟨1 / 4, 3 / 2, by norm_num, by norm_num, by norm_num, by
    linarith [show (1 : ℝ) ≤ Module.finrank ℝ E from
      Nat.one_le_cast.mpr (Module.finrank_pos (R := ℝ) (M := E))]⟩

/-- **Disproof of Proposition 3.3 (`main.tex:429–442`)**: on `Ω = Metric.ball (0 : E) 1` with
`f = 1`, for any `p > 1` and `0 < s < 1` satisfying `s * p ^ 2 < Module.finrank ℝ E`, there is a
nonnegative renormalized solution `u` vanishing outside `Ω` for which the global `E × E`
Marcinkiewicz tail bound fails. -/
theorem erratum_pro_3_2_global_false [Nontrivial E] {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s)
    (hs1 : s < 1) (hsp2 : s * p ^ 2 < (Module.finrank ℝ E : ℝ)) :
    ∃ u : E → ℝ, Measurable u ∧ (∀ x, 0 ≤ u x) ∧ (∀ x ∈ (ball (0 : E) 1)ᶜ, u x = 0) ∧
      IsRenormalizedFracPLaplaceSol p s (ball (0 : E) 1) (fun _ ↦ 1) u ∧
      ¬ ∃ C : ℝ, ∀ h : ℝ, 0 < h →
        ((volume : Measure E).prod (volume : Measure E))
          {z : E × E | h < |u z.1 - u z.2| /
            ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) / p + s)} ≤
          ENNReal.ofReal
            (C * h ^ ((Module.finrank ℝ E : ℝ) * (1 - p) / ((Module.finrank ℝ E : ℝ) - s))) := by
  obtain ⟨u, hu_m, hu_nn, hu_compl, hu_sol, hu_nz⟩ :=
    exists_not_ae_eq_zero_isRenormalizedFracPLaplaceSol_ball (E := E) hp hs0 hs1
  refine ⟨u, hu_m, hu_nn, hu_compl, hu_sol, ?_⟩; rintro ⟨C, hC⟩
  obtain ⟨n₀, hS_pos⟩ := exists_nat_inv_add_one_pos_measure_ball hu_nn hu_nz
  set δ : ℝ := ((n₀ : ℝ) + 1)⁻¹; have hδ : 0 < δ := by positivity
  set S : Set E := {x ∈ ball (0 : E) 1 | δ ≤ u x}
  have hS_lt : (volume : Measure E) S < ⊤ :=
    (measure_mono fun _ (hx : _ ∈ S) ↦ hx.1).trans_lt measure_ball_lt_top
  set d : ℕ := Module.finrank ℝ E; set N : ℝ := (d : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hp0 : 0 < p := zero_lt_one.trans hp
  set α : ℝ := N / p + s; have hα : 0 < α := by positivity
  have hNs : 0 < N - s := by linarith
  set β : ℝ := N * (1 - p) / (N - s); set γ : ℝ := β + N / α
  have hγ : 0 < γ := by
    rw [show γ = N * (N - s * p ^ 2) / ((N + s * p) * (N - s)) by
      dsimp only [γ, β, α]; field_simp [hp0.ne', hNs.ne', (by positivity : N + s * p ≠ 0)]; ring]
    exact div_pos (mul_pos (by linarith) (sub_pos.mpr hsp2)) (by positivity)
  have hB1_r : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set c₁ : ℝ := (volume : Measure E).real S * (volume : Measure E).real (ball (0 : E) 1) *
    (1 / 2) * (1 / 2 : ℝ) ^ d * δ ^ (N / α)
  have hc₁ : 0 < c₁ := mul_pos (mul_pos (mul_pos (mul_pos
    (ENNReal.toReal_pos hS_pos.ne' hS_lt.ne) hB1_r) (by norm_num)) (by positivity)) (by positivity)
  set h₀ : ℝ := δ / (3 : ℝ) ^ α; have hh₀ : 0 < h₀ := by positivity
  have hkey : ∀ h : ℝ, 0 < h → h ≤ h₀ → c₁ ≤ C * h ^ γ := fun h hh hhh₀ ↦ by
    set R : ℝ := (δ / h) ^ (1 / α)
    have hR3 : 3 ≤ R := by
      have h3_le : (3 : ℝ) ^ α ≤ δ / h := (le_div_iff₀ hh).mpr <|
        (mul_le_mul_of_nonneg_left hhh₀ (Real.rpow_nonneg (by norm_num) _)).trans_eq
          (mul_div_cancel₀ δ (Real.rpow_pos_of_pos (by norm_num) α).ne')
      have := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h3_le (one_div_pos.mpr hα).le
      rwa [← Real.rpow_mul (by norm_num), mul_one_div_cancel hα.ne', Real.rpow_one] at this
    set B_h : Set E := ball (0 : E) (R - 1) \ ball (0 : E) 1
    have hsub_tail : S ×ˢ B_h ⊆ {z : E × E | h < |u z.1 - u z.2| / ‖z.1 - z.2‖ ^ α} := by
      rintro ⟨x, y⟩ ⟨⟨hxB, hux⟩, hyR, hyB⟩
      have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hyB (heq ▸ hxB))
      have hxy_lt : ‖x - y‖ < R := (norm_sub_le x y).trans_lt
        (by linarith [mem_ball_zero_iff.mp hxB, mem_ball_zero_iff.mp hyR])
      have hpow_lt : ‖x - y‖ ^ α < δ / h := (Real.rpow_lt_rpow hxy_pos.le hxy_lt hα).trans_eq <| by
        dsimp only [R]; rw [← Real.rpow_mul (div_pos hδ hh).le, one_div_mul_cancel hα.ne',
          Real.rpow_one]
      have hdiv_lt : h < δ / ‖x - y‖ ^ α := by
        rw [show h = δ / (δ / h) by field_simp [hδ.ne', hh.ne']]
        exact div_lt_div_of_pos_left hδ (Real.rpow_pos_of_pos hxy_pos α) hpow_lt
      refine hdiv_lt.trans_le (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hxy_pos.le _))
      rw [hu_compl y hyB, sub_zero, abs_of_nonneg (hδ.le.trans hux)]; exact hux
    have hmeas_le := (measure_mono hsub_tail).trans (hC h hh); rw [Measure.prod_prod] at hmeas_le
    have hBh_eq : (volume : Measure E).real B_h =
        ((R - 1) ^ d - 1) * (volume : Measure E).real (ball (0 : E) 1) := by
      have hsub_b : ball (0 : E) 1 ⊆ ball (0 : E) (R - 1) := ball_subset_ball (by linarith)
      rw [measureReal_def,
        measure_sdiff hsub_b isOpen_ball.nullMeasurableSet measure_ball_lt_top.ne,
        ENNReal.toReal_sub_of_le (measure_mono hsub_b) measure_ball_lt_top.ne,
        Measure.addHaar_ball _ (0 : E) (by linarith : 0 ≤ R - 1), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (by linarith : 0 ≤ R - 1) d), ← measureReal_def]; ring
    have hpow_lb : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ d * R ^ d ≤ (R - 1) ^ d - 1 := by
      have h2_le_pow : (2 : ℝ) ≤ (R - 1) ^ d := (pow_one 2).symm.le.trans
        ((pow_le_pow_right₀ (by norm_num) Module.finrank_pos).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith) d))
      have hhalf := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith : R / 2 ≤ R - 1) d)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [show (1 / 2 : ℝ) * (R / 2) ^ d = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ d * R ^ d by
        simp only [one_div, inv_pow, div_pow]; ring] at hhalf
      linarith
    have hR_eq : R ^ d = δ ^ (N / α) * h ^ (-(N / α)) := by
      rw [← Real.rpow_natCast R d]; dsimp only [R, N]
      rw [← Real.rpow_mul (div_pos hδ hh).le, one_div_mul_eq_div,
        Real.div_rpow hδ.le hh.le, div_eq_mul_inv, ← Real.rpow_neg hh.le]
    have hBh_lb : (volume : Measure E).real (ball (0 : E) 1) * (1 / 2) * (1 / 2 : ℝ) ^ d *
        δ ^ (N / α) * h ^ (-(N / α)) ≤ (volume : Measure E).real B_h := by
      rw [hBh_eq, mul_assoc _ (δ ^ (N / α)), ← hR_eq]; nlinarith [hpow_lb, hB1_r]
    have hCh_pos : 0 < C * h ^ β := ENNReal.ofReal_pos.mp (lt_of_lt_of_le (ENNReal.mul_pos
      hS_pos.ne' (ENNReal.toReal_pos_iff.mp (lt_of_lt_of_le (by positivity) hBh_lb)).1.ne')
      hmeas_le)
    have hreal_le := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      ENNReal.toReal_ofReal hCh_pos.le] at hreal_le
    have hcomb : c₁ * h ^ (-(N / α)) ≤ C * h ^ β := by
      have hmul := mul_le_mul_of_nonneg_left hBh_lb
        (measureReal_nonneg : 0 ≤ (volume : Measure E).real S)
      dsimp only [c₁]; linarith
    calc c₁ = (c₁ * h ^ (-(N / α))) * h ^ (N / α) := by
          rw [mul_assoc, ← Real.rpow_add hh, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ (C * h ^ β) * h ^ (N / α) :=
          mul_le_mul_of_nonneg_right hcomb (Real.rpow_pos_of_pos hh _).le
      _ = C * h ^ γ := by rw [mul_assoc, ← Real.rpow_add hh]
  rcases le_or_gt C 0 with hC0 | hC0
  · linarith [hkey h₀ hh₀ le_rfl, mul_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg hh₀.le γ)]
  · set h₁ : ℝ := min h₀ ((c₁ / (2 * C)) ^ (1 / γ))
    have hh₁ : 0 < h₁ := lt_min hh₀ (Real.rpow_pos_of_pos (by positivity) _)
    have hpow_le : h₁ ^ γ ≤ c₁ / (2 * C) :=
      (Real.rpow_le_rpow hh₁.le (min_le_right _ _) hγ.le).trans_eq <| by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
    linarith [hkey h₁ hh₁ (min_le_left _ _), (show C * h₁ ^ γ ≤ c₁ / 2 from
      (mul_le_mul_of_nonneg_left hpow_le hC0.le).trans_eq (by field_simp [hC0.ne']))]

/-! ### 2. Weak Solutions Are Renormalized Solutions -/

private lemma abs_symmTrunc_diff_sub_le {h : ℝ} (hh : 0 ≤ h) (a b : ℝ) :
    |(PDE.symmTrunc (h + 1) a - PDE.symmTrunc h a) -
      (PDE.symmTrunc (h + 1) b - PDE.symmTrunc h b)| ≤ |a - b| := by
  have hmono : ∀ k x y : ℝ, y ≤ x →
      0 ≤ PDE.symmTrunc k x - PDE.symmTrunc k y ∧
        PDE.symmTrunc k x - PDE.symmTrunc k y ≤ x - y := fun k x y hyx ↦ by
    simp only [PDE.symmTrunc_def, min_def, max_def]; split_ifs <;> constructor <;> linarith
  have hid : ∀ t : ℝ, PDE.symmTrunc (h + 1) t - PDE.symmTrunc h t =
      PDE.symmTrunc 1 (t - PDE.symmTrunc h t) := fun t ↦ by
    simp only [PDE.symmTrunc_def, min_def, max_def]; split_ifs <;> linarith
  rw [hid a, hid b]
  wlog hba : b ≤ a generalizing a b
  · simpa only [abs_sub_comm] using this b a (le_of_not_ge hba)
  have h2 := hmono h a b hba
  have h1 := hmono 1 (a - PDE.symmTrunc h a) (b - PDE.symmTrunc h b) (by linarith)
  rw [abs_of_nonneg h1.1, abs_of_nonneg (sub_nonneg.mpr hba)]; linarith

/-- Every weak solution `u ∈ W_0^{s,p}(Ω)` of `(-Δ)_p^s u = f` (`1 < p`, `0 < s < 1`,
`f ∈ L¹(Ω)`) is a renormalized solution. -/
theorem isRenormalizedFracPLaplaceSol_of_isWeakFracPLaplaceSol [Nontrivial E] {p s : ℝ}
    (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set E} {f u : E → ℝ}
    (hf : IntegrableOn f Ω volume) (hu : IsWeakFracPLaplaceSol p s Ω f u) :
    IsRenormalizedFracPLaplaceSol p s Ω f u := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hu_m : AEMeasurable u volume := memWspZero_aemeasurable hu.memWspZero
  let u' : E → ℝ := hu_m.mk u
  refine isRenormalizedFracPLaplaceSol_iff.mpr
    ⟨fun k hk ↦ memWspZero_symmTrunc hp0.le hk.le hu.memWspZero,
     fun h hh ↦ (integrableOn_and_setIntegral_levelJumpRegion_le hp hu hf hh).1,
     ?_, ?_, ?_⟩
  · have hA_meas : ∀ h : ℝ, MeasurableSet {x : E | h < |u' x|} :=
      fun _ ↦ hu_m.measurable_mk.norm measurableSet_Ioi
    have h_ind : Tendsto (fun h : ℝ ↦ ∫ x in Ω,
        ({x : E | h < |u' x|}.indicator fun y ↦ |f y|) x ∂volume) atTop (𝓝 0) := by
      rw [← integral_zero (G := ℝ) (μ := volume.restrict Ω)]
      exact tendsto_integral_filter_of_dominated_convergence (fun x ↦ |f x|)
        (Eventually.of_forall fun h ↦ hf.abs.aestronglyMeasurable.indicator (hA_meas h))
        (Eventually.of_forall fun h ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : h < |u' x| <;> simp [hx, abs_abs])
        hf.abs (Eventually.of_forall fun x ↦
          tendsto_atTop_of_eventually_const (i₀ := |u' x|) fun h hh ↦ by simp [not_lt.mpr hh])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ind
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦
        by positivity)) ((eventually_ge_atTop (0 : ℝ)).mono fun h hh ↦ ?_)
    refine (integrableOn_and_setIntegral_levelJumpRegion_le hp hu hf hh).2.trans_eq ?_
    rw [setIntegral_indicator (hA_meas h)]
    exact setIntegral_congr_set
      (hu_m.ae_eq_mk.mono fun x hx ↦ by simp only [mem_inter_iff, mem_ofPred_eq, u', hx])
  · have hbound : Integrable (fun z : E × E ↦ |fracDiffQuot p s u z| ^ p) (volume.prod volume) := by
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using ((memLp_fracDiffQuot_iff hp0 s
        hu_m).mpr hu.memWspZero.memWsp_univ.gagliardoEnergy_ne_top).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    let d_u : ℝ → E → ℝ := fun h x ↦ PDE.symmTrunc (h + 1) (u x) - PDE.symmTrunc h (u x)
    have hd_wsp : ∀ h : ℝ, 0 ≤ h → MemWspZero p s Ω (d_u h) := fun h hh ↦
      (memWspZero_symmTrunc hp0.le (by linarith) hu.memWspZero).sub hp.le
        (memWspZero_symmTrunc hp0.le hh hu.memWspZero)
    have h_int_tend : Tendsto (fun h : ℝ ↦
        ∫ z : E × E, |fracDiffQuot p s (d_u h) z| ^ p ∂((volume : Measure E).prod volume))
        atTop (𝓝 0) := by
      rw [← integral_zero (G := ℝ) (μ := (volume : Measure E).prod (volume : Measure E))]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun z : E × E ↦ |fracDiffQuot p s u z| ^ p)
        ((eventually_ge_atTop (0 : ℝ)).mono fun h hh ↦
          let hml := (memLp_fracDiffQuot_iff hp0 s (memWspZero_aemeasurable (hd_wsp h hh))).mpr
            (hd_wsp h hh).memWsp_univ.gagliardoEnergy_ne_top
          (hml.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable)
        ((eventually_ge_atTop (0 : ℝ)).mono fun h hh ↦ Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
          simp only [fracDiffQuot_def, abs_div]
          exact div_le_div_of_nonneg_right (abs_symmTrunc_diff_sub_le hh (u z.1) (u z.2))
            (abs_nonneg _))
        hbound (Eventually.of_forall fun z ↦
          tendsto_atTop_of_eventually_const (i₀ := max |u z.1| |u z.2|) fun h hh ↦ by
            have hd0 : ∀ y : ℝ, |y| ≤ h → PDE.symmTrunc (h + 1) y - PDE.symmTrunc h y = 0 :=
              fun y hy ↦ sub_eq_zero.mpr <| (PDE.symmTrunc_eq_self (hy.trans (by linarith))).trans
                (PDE.symmTrunc_eq_self hy).symm
            simp [fracDiffQuot_def, d_u, hd0 (u z.1) ((le_max_left _ _).trans hh),
              hd0 (u z.2) ((le_max_right _ _).trans hh), Real.zero_rpow hp0.ne'])
    have hc0 := (Real.continuous_rpow_const (one_div_pos.mpr hp0).le).tendsto 0
    rw [Real.zero_rpow (one_div_pos.mpr hp0).ne'] at hc0
    refine (hc0.comp h_int_tend).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun h hh ↦ ?_)
    have hself := integral_fracPLaplaceIntegrand_self hp (memWspZero_aemeasurable (hd_wsp h hh))
      (hd_wsp h hh).memWsp_univ.gagliardoEnergy_ne_top
    rw [integral_congr_ae (Eventually.of_forall fun z ↦
      fracPLaplaceIntegrand_self_eq_abs_fracDiffQuot_rpow hp s (d_u h) z)] at hself
    dsimp only [Function.comp_def]
    rw [hself, ← Real.rpow_mul (gagliardoSeminorm_nonneg _ _ _ _),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  · intro φ S hφ_cd hφ_cpt hφ_sub hS_cpt ⟨L, hS_lip⟩
    let g : ℝ → ℝ := fun t ↦ S t - S 0
    have hg_lip : ∀ a b : ℝ, |g a - g b| ≤ (L : ℝ) * |a - b| :=
      fun a b ↦ by simpa [g, Real.dist_eq] using hS_lip.dist_le_mul a b
    have hu_lp := hu.memWspZero.memWsp_univ.memLp
    have hg_lp : MemLp (fun x ↦ g (u x)) (ENNReal.ofReal p) (volume.restrict Set.univ) :=
      (hu_lp.norm.const_smul (L : ℝ)).mono'
        ((hS_lip.continuous.sub continuous_const).comp_aestronglyMeasurable
          hu_lp.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          simpa [g, Real.norm_eq_abs, smul_eq_mul] using hg_lip (u x) 0)
    have hg_mem : MemWsp p s Set.univ (fun x ↦ g (u x)) :=
      (memWsp_iff p s Set.univ _).mpr ⟨hg_lp, ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
          hu.memWspZero.memWsp_univ.gagliardoEnergy_ne_top)
        (gagliardoEnergy_comp_le_of_lipschitz hp0.le s Set.univ L.coe_nonneg hg_lip u)⟩
    have hsum_mem : MemWsp p s Set.univ (fun x ↦ S (u x) * φ x) := by
      rw [show (fun x ↦ S (u x) * φ x) = (fun x ↦ φ x * g (u x)) + fun x ↦ S 0 * φ x from
        funext fun x ↦ by simp [g]; ring]
      exact (memWsp_mul_of_contDiff_hasCompactSupport hp.le hs0 hs1 hg_mem hφ_cd hφ_cpt).add hp.le
        ((memWsp_univ_of_contDiff_hasCompactSupport (E := E) hp.le hs0 hs1 hφ_cd hφ_cpt).smul
          hp0.le (S 0))
    have hw : MemWspZero p s Ω (fun x ↦ S (u x) * φ x) := (memWspZero_iff p s Ω _).mpr ⟨hsum_mem,
      ((ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hφ_sub)
        (ae_restrict_mem (isClosed_tsupport φ).measurableSet.compl))).mono fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport hx]⟩
    exact ⟨(integrable_fracPLaplaceIntegrand hp hu_m (memWspZero_aemeasurable hw)
      hu.memWspZero.memWsp_univ.gagliardoEnergy_ne_top
      hw.memWsp_univ.gagliardoEnergy_ne_top).integrableOn,
      hu.integrableOn hw, hu.setIntegral_eq hw⟩

/-! ### 3. Unboundedness of `{u_p}` in `L^q(Ω)` (Remark 3.6) -/

private lemma memWspZero_indicator_ball_one [Nontrivial E] {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s)
    (hsp : s * p < 1) :
    MemWspZero p s (ball (0 : E) 1) ((ball (0 : E) 1).indicator fun _ ↦ (1 : ℝ)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let B₁ : Set E := ball (0 : E) 1; let χ : E → ℝ := B₁.indicator fun _ ↦ (1 : ℝ)
  have hFin : IsFiniteMeasure (volume.restrict B₁) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hlp : MemLp χ (ENNReal.ofReal p) (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet).mpr
      (memLp_const 1)
  have hcompl : ∀ᵐ x ∂volume.restrict B₁ᶜ, χ x = 0 :=
    (ae_restrict_mem isOpen_ball.measurableSet.compl).mono fun _ hx ↦ indicator_of_notMem hx _
  set d : ℕ := Module.finrank ℝ E; set α : ℝ := (d : ℝ) + p * s
  have hps_pos : 0 < p * s := mul_pos hp0 hs0
  set I₀ : ℝ := ∫ v in (closedBall (0 : E) 1)ᶜ, ‖v‖ ^ (-α) ∂volume
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg isClosed_closedBall.measurableSet.compl
    fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have h_compl_r : ∀ r : ℝ, 0 < r →
      ∫⁻ v in (closedBall (0 : E) r)ᶜ, ‖v‖ₑ ^ (-α) ∂volume =
        ENNReal.ofReal (I₀ * r ^ (-(p * s))) := fun r hr ↦ by
    have hsmul_set : r • (closedBall (0 : E) 1)ᶜ = (closedBall (0 : E) r)ᶜ := by
      ext v; simp only [mem_smul_set, mem_compl_iff, mem_closedBall_zero_iff, not_le]
      refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun hv ↦ ⟨r⁻¹ • v, ?_, smul_inv_smul₀ hr.ne' v⟩⟩
      · subst h; simpa [norm_smul, Real.norm_of_nonneg hr.le, lt_mul_iff_one_lt_right hr] using hw
      · simpa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), one_lt_inv_mul₀ hr] using hv
    have hcomp := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure E))
      (fun v : E ↦ ‖v‖ ^ (-α)) (closedBall (0 : E) 1)ᶜ hr
    rw [hsmul_set, show ∫ v in (closedBall (0 : E) 1)ᶜ, ‖r • v‖ ^ (-α) ∂volume = r ^ (-α) * I₀ by
        rw [show (fun v : E ↦ ‖r • v‖ ^ (-α)) = fun v ↦ r ^ (-α) * ‖v‖ ^ (-α) from funext fun v ↦
          by rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _)],
          integral_const_mul], smul_eq_mul] at hcomp
    have hInt_r : IntegrableOn (fun v : E ↦ ‖v‖ ^ (-α)) (closedBall (0 : E) r)ᶜ volume :=
      (integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume) hr).mpr
        (by dsimp only [α, d]; linarith)
    have hval_r : ∫ v in (closedBall (0 : E) r)ᶜ, ‖v‖ ^ (-α) ∂volume = I₀ * r ^ (-(p * s)) := by
      have h1 : r ^ d * (r ^ (-α) * I₀) = ∫ v in (closedBall (0 : E) r)ᶜ, ‖v‖ ^ (-α) ∂volume := by
        rw [hcomp, mul_inv_cancel_left₀ (pow_pos hr d).ne']
      rw [← h1, ← Real.rpow_natCast r d, ← mul_assoc, ← Real.rpow_add hr, mul_comm _ I₀]
      congr 2; dsimp only [α]; ring
    rw [← hval_r, ofReal_integral_eq_lintegral_ofReal hInt_r
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr_ae ((ae_restrict_mem isClosed_closedBall.measurableSet.compl).mono
      fun v hv ↦ ?_)
    dsimp only; rw [← ENNReal.ofReal_rpow_of_pos
      (hr.trans (by simpa [mem_closedBall_zero_iff] using hv)), ofReal_norm]
  have h1_int : IntegrableOn (fun x : E ↦ (1 - ‖x‖) ^ (-(p * s))) B₁ volume := by
    have hii : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(p * s))) volume 0 1 := by
      simpa only [sub_self, sub_zero] using ((intervalIntegral.intervalIntegrable_rpow'
        (by linarith [mul_comm s p] : -1 < -(p * s)) (a := 0) (b := 1)).comp_sub_left 1).symm
    refine (integrableOn_fun_norm_addHaar (volume : Measure E) (r := 1)
      (f := fun t : ℝ ↦ (1 - t) ^ (-(p * s)))).mpr <|
      Integrable.mono (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hii).mono_set
        Ioo_subset_Ioc_self) ((measurable_id.pow_const (d - 1)).smul
        ((measurable_const.sub measurable_id).pow_const _)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht1 _),
      abs_of_nonneg (Real.rpow_nonneg ht1 _), abs_of_nonneg (pow_nonneg ht.1.le _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht1 _) (pow_le_one₀ ht.1.le ht.2.le)
  have houter_lt : ∫⁻ x in B₁, ∫⁻ y in B₁ᶜ, ‖x - y‖ₑ ^ (-α) ∂volume ∂volume < ⊤ := by
    have hle_pt : ∀ x ∈ B₁, ∫⁻ y in B₁ᶜ, ‖x - y‖ₑ ^ (-α) ∂volume ≤
        ENNReal.ofReal (I₀ * (2 : ℝ) ^ (p * s)) * ENNReal.ofReal ((1 - ‖x‖) ^ (-(p * s))) := by
      intro x hxB; have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hxB
      have hsub : B₁ᶜ ⊆ (closedBall x ((1 - ‖x‖) / 2))ᶜ := fun y hy hyc ↦ by
        rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hy
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hyc
        linarith [show ‖y‖ ≤ ‖x‖ + ‖x - y‖ from by simpa [norm_sub_rev] using norm_add_le x (y - x)]
      have h2 : ∫⁻ y in (closedBall x ((1 - ‖x‖) / 2))ᶜ, ‖x - y‖ₑ ^ (-α) ∂volume =
          ∫⁻ v in (closedBall (0 : E) ((1 - ‖x‖) / 2))ᶜ, ‖v‖ₑ ^ (-α) ∂volume := by
        rw [← lintegral_indicator isClosed_closedBall.measurableSet.compl,
          ← lintegral_indicator isClosed_closedBall.measurableSet.compl,
          ← lintegral_sub_left_eq_self (μ := (volume : Measure E))
            ((closedBall (0 : E) ((1 - ‖x‖) / 2))ᶜ.indicator fun v ↦ ‖v‖ₑ ^ (-α)) x]
        exact lintegral_congr fun y ↦ by
          simp [Set.indicator, mem_closedBall, dist_eq_norm, norm_sub_rev]
      refine ((lintegral_mono_set hsub).trans_eq h2).trans_eq ((h_compl_r _ (by linarith)).trans ?_)
      rw [← ENNReal.ofReal_mul (mul_nonneg hI₀_nn (by positivity)),
        Real.div_rpow (by linarith) (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]; congr 1; ring
    have hint_rhs : ∫⁻ x in B₁, ENNReal.ofReal ((1 - ‖x‖) ^ (-(p * s))) ∂volume < ⊤ :=
      (ofReal_integral_eq_lintegral_ofReal h1_int
        ((ae_restrict_mem isOpen_ball.measurableSet).mono fun x hx ↦
          Real.rpow_nonneg (by linarith [mem_ball_zero_iff.mp hx]) _)).symm ▸
        ENNReal.ofReal_lt_top
    refine (setLIntegral_mono' isOpen_ball.measurableSet hle_pt).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_rhs
  have hgag : gagliardoEnergy p s Set.univ χ < ⊤ := by
    let F : E × E → ℝ≥0∞ := (B₁ ×ˢ B₁ᶜ).indicator fun z ↦ ‖z.1 - z.2‖ₑ ^ (-α)
    have hmF : Measurable F := ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const
      _).indicator (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet.compl)
    have hpt : ∀ z : E × E, ‖χ z.1 - χ z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ α ≤ F z + F z.swap := by
      rintro ⟨x, y⟩; by_cases hx : x ∈ B₁ <;> by_cases hy : y ∈ B₁
      · simp [χ, hx, hy, ENNReal.zero_rpow_of_pos hp0]
      · dsimp only [F]; rw [indicator_of_mem (mem_prod.mpr ⟨hx, hy⟩),
          indicator_of_notMem (by simp [hx])]
        simp [χ, hx, hy, div_eq_mul_inv, ← ENNReal.rpow_neg]
      · dsimp only [F]; rw [indicator_of_notMem (by simp [hx]),
          indicator_of_mem (mem_prod.mpr ⟨hy, hx⟩)]
        simp [χ, hx, hy, div_eq_mul_inv, ← ENNReal.rpow_neg, eNorm_sub_rev]
      · simp [χ, hx, hy, ENNReal.zero_rpow_of_pos hp0]
    have hF_eq : ∫⁻ z : E × E, F z ∂((volume : Measure E).prod volume) =
        ∫⁻ x in B₁, ∫⁻ y in B₁ᶜ, ‖x - y‖ₑ ^ (-α) ∂volume ∂volume := by
      rw [lintegral_prod _ hmF.aemeasurable, ← lintegral_indicator isOpen_ball.measurableSet]
      refine lintegral_congr fun x ↦ ?_; dsimp only [B₁]
      by_cases hx : x ∈ ball (0 : E) 1
      · rw [indicator_of_mem hx, ← lintegral_indicator isOpen_ball.measurableSet.compl]
        exact lintegral_congr fun y ↦ by
          by_cases hy : y ∈ (ball (0 : E) 1)ᶜ <;> simp [F, B₁, hx, hy]
      · simp [F, B₁, hx]
    have hF_swap : ∫⁻ z : E × E, F z.swap ∂((volume : Measure E).prod volume) =
        ∫⁻ z : E × E, F z ∂((volume : Measure E).prod volume) :=
      (lintegral_prod_symm' _ (hmF.comp measurable_swap)).trans
        (lintegral_prod _ hmF.aemeasurable).symm
    have hmχ : Measurable χ := measurable_const.indicator isOpen_ball.measurableSet
    have hmK : Measurable fun z : E × E ↦ ‖χ z.1 - χ z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ α :=
      (((hmχ.comp measurable_fst).sub (hmχ.comp measurable_snd)).eNorm.pow_const p).div
        ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const α)
    rw [gagliardoEnergy_def, Measure.restrict_univ, ← lintegral_prod _ hmK.aemeasurable]
    exact (lintegral_mono hpt).trans_lt <| by
      rw [lintegral_add_left hmF, hF_swap, hF_eq]
      exact ENNReal.add_lt_top.mpr ⟨houter_lt, houter_lt⟩
  exact (memWspZero_iff p s B₁ χ).mpr ⟨(memWsp_iff p s Set.univ χ).mpr ⟨hlp, hgag.ne⟩, hcompl⟩

private lemma ae_le_const_of_isWeakFracPLaplaceSol_ball_const [Nontrivial E] {p s c₀ : ℝ}
    (hp : 1 < p) (hs0 : 0 < s) (hsp : s * p < 1) (hc₀ : 0 ≤ c₀) {u : E → ℝ}
    (hu : IsWeakFracPLaplaceSol p s (ball (0 : E) 1) (fun _ ↦ c₀) u) :
    ∃ M : ℝ, 0 ≤ M ∧ u ≤ᵐ[volume] fun _ ↦ M := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let B₁ : Set E := ball (0 : E) 1; let B₂ : Set E := ball (0 : E) 3 \ ball (0 : E) 2
  let d : ℕ := Module.finrank ℝ E
  have hB2_pos : 0 < (volume : Measure E).real B₂ := by
    have hsub : ball (0 : E) 2 ⊆ ball (0 : E) 3 := ball_subset_ball (by norm_num)
    have hB1_r : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
    rw [measureReal_def, measure_sdiff hsub isOpen_ball.nullMeasurableSet measure_ball_lt_top.ne,
      ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne,
      Measure.addHaar_ball _ (0 : E) (by norm_num : (0 : ℝ) ≤ 3),
      Measure.addHaar_ball _ (0 : E) (by norm_num : (0 : ℝ) ≤ 2), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ← measureReal_def, ← sub_mul]
    exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num)
      (Module.finrank_pos (R := ℝ) (M := E)).ne')) hB1_r
  let c₁ : ℝ := (volume : Measure E).real B₂ / (4 : ℝ) ^ ((d : ℝ) + p * s)
  have hc₁ : 0 < c₁ := by positivity
  let M : ℝ := max 1 ((c₀ / c₁) ^ (1 / (p - 1))); have hM0 : 0 ≤ M := by positivity
  have hM_pow : c₀ ≤ M ^ (p - 1) * c₁ := (div_le_iff₀ hc₁).mp <|
    (Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hc₀ hc₁.le) _) (le_max_right _ _)
      (sub_pos.mpr hp).le).trans_eq' (by rw [← Real.rpow_mul (div_nonneg hc₀ hc₁.le),
        one_div_mul_cancel (sub_pos.mpr hp).ne', Real.rpow_one])
  let χ : E → ℝ := B₁.indicator fun _ ↦ (1 : ℝ); let w : E → ℝ := M • χ
  have hw_mem : MemWspZero p s B₁ w := (memWspZero_indicator_ball_one hp.le hs0 hsp).smul hp0.le M
  let v : E → ℝ := fun x ↦ max (u x - w x) 0
  have hv_mem : MemWspZero p s B₁ v := memWspZero_posPart hp0.le (hu.memWspZero.sub hp.le hw_mem)
  have hv_m : AEMeasurable v volume := memWspZero_aemeasurable hv_mem
  have hint_u := integrable_fracPLaplaceIntegrand hp (memWspZero_aemeasurable hu.memWspZero) hv_m
    hu.memWspZero.memWsp_univ.gagliardoEnergy_ne_top hv_mem.memWsp_univ.gagliardoEnergy_ne_top
  have hint_w := integrable_fracPLaplaceIntegrand hp (memWspZero_aemeasurable hw_mem) hv_m
    hw_mem.memWsp_univ.gagliardoEnergy_ne_top hv_mem.memWsp_univ.gagliardoEnergy_ne_top
  have hv_compl : ∀ᵐ x ∂volume.restrict B₁ᶜ, v x = 0 := hv_mem.ae_eq_zero_compl
  have hv_ae_nn : ∀ᵐ z ∂(volume.prod volume), 0 ≤ fracPLaplaceIntegrand p s w v z := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
        (ν := (volume : Measure E))).ae (ae_imp_of_ae_restrict hv_compl),
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
        (ν := (volume : Measure E))).ae (ae_imp_of_ae_restrict hv_compl)] with ⟨x, y⟩ hx hy
    rw [fracPLaplaceIntegrand_eq_porosityPhi]
    refine div_nonneg ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    by_cases hxB : x ∈ B₁ <;> by_cases hyB : y ∈ B₁
    · simp [w, χ, hxB, hyB]
    · rw [show w x - w y = M by simp [w, χ, hxB, hyB], hy hyB, sub_zero]
      exact mul_nonneg (PaperLib.PDE.porosityPhi_nonneg_iff.mpr hM0) (le_max_right _ _)
    · rw [show w x - w y = -M by simp [w, χ, hxB, hyB], hx hxB, zero_sub,
        PaperLib.PDE.porosityPhi_neg, neg_mul_neg]
      exact mul_nonneg (PaperLib.PDE.porosityPhi_nonneg_iff.mpr hM0) (le_max_right _ _)
    · simp [w, χ, hxB, hyB]
  have hFin_B1 : IsFiniteMeasure (volume.restrict B₁) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hv_int_B1 : IntegrableOn v B₁ volume :=
    hv_mem.memWsp.memLp.integrable (ENNReal.ofReal_le_ofReal hp.le |>.trans_eq' ENNReal.ofReal_one)
  have hset_ge : M ^ (p - 1) * c₁ * ∫ x in B₁, v x ∂volume ≤
      ∫ z in B₁ ×ˢ B₂, fracPLaplaceIntegrand p s w v z ∂(volume.prod volume) := by
    let k : ℝ := M ^ (p - 1) / (4 : ℝ) ^ ((d : ℝ) + p * s)
    let G : E × E → ℝ := fun z ↦ k * v z.1
    have hG_int : IntegrableOn G (B₁ ×ˢ B₂) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact ((hv_int_B1.mul_prod (integrableOn_const (C := (1 : ℝ))
        (hs := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top |>.ne))).const_mul _).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [G]; rw [mul_one])
    have hG_eq : ∫ z in B₁ ×ˢ B₂, G z ∂(volume.prod volume) =
        M ^ (p - 1) * c₁ * ∫ x in B₁, v x ∂volume := by
      rw [show (fun z : E × E ↦ G z) = fun z ↦ v z.1 * k from funext fun _ ↦ mul_comm _ _,
        setIntegral_prod_mul v (fun _ : E ↦ k) B₁ B₂, setIntegral_const, smul_eq_mul]
      dsimp only [c₁, k]; ring
    rw [← hG_eq]; refine setIntegral_mono_ae_restrict hG_int hint_w.integrableOn ?_
    filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.prod
        (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)),
      ae_restrict_of_ae ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E))
        (ν := (volume : Measure E))).ae (ae_imp_of_ae_restrict hv_compl))] with
        ⟨x, y⟩ ⟨hxB, hy2, hy1⟩ hy0
    have hyB1 : y ∉ B₁ := fun hy ↦ hy1 (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hy)
    have hnorm4 : ‖x - y‖ ≤ 4 :=
      (norm_sub_le x y).trans (by linarith [mem_ball_zero_iff.mp hxB, mem_ball_zero_iff.mp hy2])
    have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hyB1 (h ▸ hxB))
    rw [fracPLaplaceIntegrand_eq_porosityPhi, show w x - w y = M by simp [w, χ, hxB, hyB1],
      hy0 hyB1, sub_zero, PaperLib.PDE.porosityPhi_eq_rpow_of_nonneg (sub_pos.mpr hp) hM0]
    dsimp only [G, k]; rw [div_mul_eq_mul_div, mul_comm (M ^ (p - 1))]
    exact div_le_div_of_nonneg_left (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hM0 _))
      (Real.rpow_pos_of_pos hnorm_pos _) (Real.rpow_le_rpow (norm_nonneg _) hnorm4 (by positivity))
  have hlow_w : c₀ * ∫ x in B₁, v x ∂volume ≤
      ∫ z, fracPLaplaceIntegrand p s w v z ∂(volume.prod volume) :=
    (mul_le_mul_of_nonneg_right hM_pow (setIntegral_nonneg isOpen_ball.measurableSet
      fun _ _ ↦ le_max_right _ _)).trans (hset_ge.trans (setIntegral_le_integral hint_w hv_ae_nn))
  have heq_u : ∫ z, fracPLaplaceIntegrand p s u v z ∂(volume.prod volume) =
      c₀ * ∫ x in B₁, v x ∂volume := by rw [hu.integral_eq hv_mem, integral_const_mul]
  have hnonneg := fracPLaplaceIntegrand_sub_posPart_nonneg hp s u w
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnonneg)
    (hint_u.sub hint_w)).mp (le_antisymm (by rw [integral_sub hint_u hint_w]; linarith)
      (integral_nonneg hnonneg))
  have hdiag_null : (volume.prod volume) {z : E × E | z.1 = z.2} = 0 := by
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    simp [show ∀ x : E, Prod.mk x ⁻¹' {z : E × E | z.1 = z.2} = {x} from
      fun x ↦ by ext y; simp [eq_comm]]
  have hw_gag_zero : gagliardoEnergy p s Set.univ v = 0 := by
    rw [gagliardoEnergy_univ_eq_lintegral_fracDiffQuot hp0 s hv_m]
    refine (lintegral_eq_zero_iff' ((aemeasurable_fracDiffQuot p s hv_m).eNorm.pow_const p)).mpr ?_
    filter_upwards [hae_zero, compl_mem_ae_iff.mpr hdiag_null] with z hz0 hzne
    have hvd := (fracPLaplaceIntegrand_sub_posPart_eq_zero_iff hp s u w hzne).mp
      (by simpa [v] using hz0)
    simp [fracDiffQuot_def, v, hvd, ENNReal.zero_rpow_of_pos hp0]
  have hv_le_poinc := integral_abs_rpow_le_gagliardoSeminorm_rpow_of_memWspZero
    (isBounded_ball (x := (0 : E)) (r := 1)) hp.le hs0 hv_mem
  rw [gagliardoSeminorm_def, hw_gag_zero, ENNReal.toReal_zero,
    Real.zero_rpow (one_div_pos.mpr hp0).ne', Real.zero_rpow hp0.ne', mul_zero] at hv_le_poinc
  have hv_ae_on : ∀ᵐ x ∂volume.restrict B₁, v x = 0 := by
    have hv_int_pow : IntegrableOn (fun x ↦ |v x| ^ p) B₁ volume := by
      rw [IntegrableOn]; simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
        hv_mem.memWsp.memLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top
    exact ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) hv_int_pow).mp (le_antisymm hv_le_poinc
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))).mono fun x hx ↦
      by_contra fun hne ↦ by
        simp only [Pi.zero_apply] at hx; linarith [Real.rpow_pos_of_pos (abs_pos.mpr hne) p]
  refine ⟨M, hM0, ?_⟩
  filter_upwards [ae_imp_of_ae_restrict hv_ae_on, ae_imp_of_ae_restrict hv_compl] with x h1 h2
  have hvx : v x = 0 := by by_cases hx : x ∈ B₁ <;> [exact h1 hx; exact h2 hx]
  have hwx : w x ≤ M := by dsimp only [w, χ]; by_cases hx : x ∈ B₁ <;> simp [hx, hM0]
  linarith [(le_max_left (u x - w x) 0).trans_eq hvx]

private lemma gagliardoSeminorm_le_of_Icc [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {φ : E → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ) :
    ∃ M : ℝ, 0 < M ∧ ∀ p : ℝ, 1 ≤ p → p ≤ 2 → gagliardoSeminorm p s Set.univ φ ≤ M := by
  have hmem1 := memWsp_univ_of_contDiff_hasCompactSupport (E := E) le_rfl hs0 hs1 hφ_cd hφ_cpt
  have hmem2 := memWsp_univ_of_contDiff_hasCompactSupport (E := E) (by norm_num : (1 : ℝ) ≤ 2)
    hs0 hs1 hφ_cd hφ_cpt
  set E₁ := gagliardoEnergy 1 s Set.univ φ; set E₂ := gagliardoEnergy 2 s Set.univ φ
  refine ⟨1 + E₁.toReal + E₂.toReal, by positivity, fun p hp1 hp2 ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hm : AEMeasurable φ volume := hφ_cd.continuous.measurable.aemeasurable
  have hpt : ∀ z : E × E,
      ‖fracDiffQuot p s φ z‖ₑ ^ p ≤
        ‖fracDiffQuot 1 s φ z‖ₑ ^ (1 : ℝ) + ‖fracDiffQuot 2 s φ z‖ₑ ^ (2 : ℝ) := by
    rintro ⟨x, y⟩; by_cases hxy : x = y
    · subst hxy; simp [fracDiffQuot_def, ENNReal.zero_rpow_of_pos hp0]
    · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      let a : ℝ≥0∞ := ‖φ x - φ y‖ₑ / ‖x - y‖ₑ ^ s
      let d_N : ℝ≥0∞ := ‖x - y‖ₑ ^ (Module.finrank ℝ E : ℝ)
      have hrw : ∀ r : ℝ, 0 < r → ‖fracDiffQuot r s φ (x, y)‖ₑ ^ r = a ^ r / d_N := fun r hr ↦ by
        have hden : 0 < ‖x - y‖ ^ (((Module.finrank ℝ E : ℝ) + r * s) / r) :=
          Real.rpow_pos_of_pos hnorm_pos _
        have hne0 : ‖x - y‖ₑ ≠ 0 := (eNorm_pos.mpr (sub_ne_zero.mpr hxy)).ne'
        have hs_pos : 0 < ‖x - y‖ₑ ^ s :=
          ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne0) eNorm_lt_top.ne
        have hs_top : ‖x - y‖ₑ ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0.le eNorm_lt_top.ne
        rw [fracDiffQuot_def, Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hden,
          ENNReal.ofReal_div_of_pos hden, ← Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_rpow_of_pos hnorm_pos, ofReal_norm, ENNReal.div_rpow_of_nonneg _ _ hr.le,
          ← ENNReal.rpow_mul, div_mul_cancel₀ _ hr.ne', ENNReal.rpow_add _ _ hne0 eNorm_lt_top.ne,
          mul_comm r s, ENNReal.rpow_mul, mul_comm (‖x - y‖ₑ ^ (Module.finrank ℝ E : ℝ)),
          div_eq_mul_inv, ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos hs_pos hs_top).ne')
            (Or.inl (ENNReal.rpow_ne_top_of_nonneg hr.le hs_top)),
          ← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv, ← ENNReal.div_rpow_of_nonneg _ _ hr.le]
      rw [hrw p hp0, hrw 1 zero_lt_one, hrw 2 zero_lt_two]
      have ha_pow : a ^ p ≤ a ^ (1 : ℝ) + a ^ (2 : ℝ) := (le_total a 1).elim
        (fun ha1 ↦ (ENNReal.rpow_le_rpow_of_exponent_ge ha1 hp1).trans le_self_add)
        (fun ha1 ↦ (ENNReal.rpow_le_rpow_of_exponent_le ha1 hp2).trans le_add_self)
      exact (ENNReal.div_le_div_right ha_pow _).trans_eq ENNReal.add_div
  have hE_le : gagliardoEnergy p s Set.univ φ ≤ E₁ + E₂ := by
    dsimp only [E₁, E₂]
    rw [gagliardoEnergy_univ_eq_lintegral_fracDiffQuot hp0 s hm,
      gagliardoEnergy_univ_eq_lintegral_fracDiffQuot zero_lt_one s hm,
      gagliardoEnergy_univ_eq_lintegral_fracDiffQuot zero_lt_two s hm,
      ← lintegral_add_left' ((aemeasurable_fracDiffQuot 1 s hm).eNorm.pow_const 1)]
    exact lintegral_mono hpt
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hmem1.gagliardoEnergy_ne_top, hmem2.gagliardoEnergy_ne_top⟩) hE_le
  rw [ENNReal.toReal_add hmem1.gagliardoEnergy_ne_top hmem2.gagliardoEnergy_ne_top] at htr
  have hbase : 1 ≤ 1 + E₁.toReal + E₂.toReal := by
    linarith [ENNReal.toReal_nonneg (a := E₁), ENNReal.toReal_nonneg (a := E₂)]
  rw [gagliardoSeminorm_def]
  exact (Real.rpow_le_rpow ENNReal.toReal_nonneg (by linarith) (one_div_pos.mpr hp0).le).trans
    ((Real.rpow_le_rpow_of_exponent_le hbase ((div_le_one hp0).mpr hp1)).trans_eq
      (Real.rpow_one _))

/-- **Disproof of Remark 3.6 (`main.tex:639–641`)**: for any `[Nontrivial E]`
and `0 < s < 1`, there exist a positive constant datum `f ≡ c₀ > 0`, a sequence `p n → 1⁺` with
`s * p n < Module.finrank ℝ E`, and nonnegative renormalized solutions `u n` on
`Ω = Metric.ball (0 : E) 1` vanishing outside `Ω`, such that for every `1 ≤ q`
(in particular every `1 ≤ q < N / (N - s)`), `∫_Ω |u n| ^ q → ∞` and hence `{u n}` is unbounded
in `L^q(Ω)`. -/
theorem erratum_rem_after_3_4_unbounded [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (c₀ : ℝ) (p : ℕ → ℝ) (u : ℕ → E → ℝ),
      0 < c₀ ∧ (∀ n, 1 < p n) ∧ (∀ n, s * p n < (Module.finrank ℝ E : ℝ)) ∧
      Tendsto p atTop (𝓝 1) ∧
      (∀ n, Measurable (u n) ∧ (∀ x, 0 ≤ u n x) ∧ (∀ x ∈ (ball (0 : E) 1)ᶜ, u n x = 0) ∧
        IsRenormalizedFracPLaplaceSol (p n) s (ball (0 : E) 1) (fun _ ↦ c₀) (u n)) ∧
      ∀ q : ℝ, 1 ≤ q →
        (∀ n, IntegrableOn (fun x ↦ |u n x| ^ q) (ball (0 : E) 1) volume) ∧
        Tendsto (fun n ↦ ∫ x in ball (0 : E) 1, |u n x| ^ q ∂volume) atTop atTop ∧
          ¬ ∃ B : ℝ, ∀ n : ℕ, ∫ x in ball (0 : E) 1, |u n x| ^ q ∂volume ≤ B := by
  let B₁ : Set E := ball (0 : E) 1
  let ψ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨M_ψ, hMψ_pos, hMψ_bd⟩ :=
    gagliardoSeminorm_le_of_Icc (E := E) hs0 hs1 ψ.contDiff ψ.hasCompactSupport
  have hψ_wsp0 : ∀ {r : ℝ}, 1 ≤ r → MemWspZero r s B₁ (ψ : E → ℝ) := fun {r} hr ↦
    (isW1InftyZero_of_contDiff_tsupport_subset ψ.contDiff ψ.hasCompactSupport
      (by rw [ψ.tsupport_eq]; exact closedBall_subset_ball (by norm_num))).memWspZero
      isOpen_ball.measurableSet isBounded_ball hr hs0 hs1
  have hFin_B1 : IsFiniteMeasure (volume.restrict B₁) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hψ_int : IntegrableOn (ψ : E → ℝ) B₁ volume :=
    (hψ_wsp0 le_rfl).memWsp.memLp.integrable (by simp)
  let I_ψ : ℝ := ∫ x in B₁, (ψ : E → ℝ) x ∂volume
  have h1_int_B1 : IntegrableOn (fun _ : E ↦ (1 : ℝ)) B₁ volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hIψ_pos : 0 < I_ψ := by
    have hsub : ball (0 : E) (1 / 4) ⊆ B₁ := ball_subset_ball (by norm_num)
    have hvol : 0 < (volume : Measure E).real (ball (0 : E) (1 / 4)) :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : E) (by norm_num)).ne'
        measure_ball_lt_top.ne
    have h14 : (volume : Measure E).real (ball (0 : E) (1 / 4)) ≤
        ∫ x in ball (0 : E) (1 / 4), (ψ : E → ℝ) x ∂volume :=
      (setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hψ_int.mono_set hsub) isOpen_ball.measurableSet
        fun x hx ↦ (ψ.one_of_mem_closedBall (ball_subset_closedBall hx)).ge).trans_eq' (by simp)
    linarith [setIntegral_mono_set hψ_int (Eventually.of_forall fun _ ↦ ψ.nonneg)
      hsub.eventuallySubset]
  let c₀ : ℝ := max 1 (2 * M_ψ / I_ψ)
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc₀_ge : 2 * M_ψ ≤ c₀ * I_ψ := (div_le_iff₀ hIψ_pos).mp (le_max_right _ _)
  let δ_s : ℝ := min 1 ((1 / s - 1) / 2)
  have hδs_pos : 0 < δ_s := lt_min zero_lt_one (by linarith [(one_lt_div hs0).mpr hs1])
  have hδs1 : δ_s ≤ 1 := min_le_left _ _
  let p : ℕ → ℝ := fun n ↦ 1 + δ_s / ((n : ℝ) + 1)
  have hp1 : ∀ n, 1 < p n := fun n ↦ lt_add_of_pos_right 1 (div_pos hδs_pos (by positivity))
  have hp2 : ∀ n, p n ≤ 2 := fun n ↦ by
    dsimp only [p]; linarith [(div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr
      (hδs1.trans (by linarith [Nat.cast_nonneg (α := ℝ) n]))]
  have hsp1 : ∀ n, s * p n < 1 := fun n ↦ by
    have hpn : p n ≤ 1 + (1 / s - 1) / 2 := by
      dsimp only [p]; linarith [div_le_self hδs_pos.le
        (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ n + 1),
        (min_le_right 1 ((1 / s - 1) / 2) : δ_s ≤ (1 / s - 1) / 2)]
    linarith [(mul_le_mul_of_nonneg_left hpn hs0.le).trans_eq
      (show s * (1 + (1 / s - 1) / 2) = (s + 1) / 2 by field_simp [hs0.ne']; ring)]
  have hspN : ∀ n, s * p n < (Module.finrank ℝ E : ℝ) := fun n ↦
    (hsp1 n).trans_le (by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E))
  have hp_tend : Tendsto p atTop (𝓝 1) := by
    simpa [p] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  have hchoose : ∀ n : ℕ, ∃ u_n : E → ℝ, Measurable u_n ∧ (∀ x, 0 ≤ u_n x) ∧
      (∀ x ∈ B₁ᶜ, u_n x = 0) ∧ IsWeakFracPLaplaceSol (p n) s B₁ (fun _ ↦ c₀) u_n := fun n ↦ by
    obtain ⟨v_n, hv_m, hv_compl, hv_sol⟩ := exists_isWeakFracPLaplaceSol (Ω := B₁) (hp1 n) hs0
      isOpen_ball.measurableSet (isBounded_ball (x := (0 : E)) (r := 1)) (memLp_const c₀)
    exact ⟨fun x ↦ max (v_n x) 0, hv_m.max measurable_const, fun _ ↦ le_max_right _ _,
      fun x hx ↦ by simp [hv_compl x hx], hv_sol.congr_ae EventuallyEq.rfl
        ((ae_nonneg_of_isWeakFracPLaplaceSol (hp1 n) hs0 isBounded_ball hv_sol
          (Eventually.of_forall fun _ ↦ hc₀_pos.le)).mono fun _ hx ↦ (max_eq_left hx).symm)⟩
  choose u hu_m hu_nn hu_compl hu_weak using hchoose
  have hu_L1_lb : ∀ n : ℕ, (2 : ℝ) ^ (p n / (p n - 1)) / c₀ ≤ ∫ x in B₁, |u n x| ∂volume := by
    intro n; have hp_n1 : 0 < p n - 1 := sub_pos.mpr (hp1 n)
    have hψ_mem := hψ_wsp0 (hp1 n).le
    have hholder := abs_setIntegral_fracPLaplaceIntegrand_le (hp1 n) (nonlocalComplement B₁)
      (memWspZero_aemeasurable (hu_weak n).memWspZero) (memWspZero_aemeasurable hψ_mem)
      (hu_weak n).memWspZero.memWsp_univ.gagliardoEnergy_ne_top
      hψ_mem.memWsp_univ.gagliardoEnergy_ne_top
    rw [(hu_weak n).setIntegral_eq hψ_mem] at hholder; simp only [integral_const_mul] at hholder
    have hle_sn : 2 * M_ψ ≤ (gagliardoSeminorm (p n) s Set.univ (u n)) ^ (p n - 1) * M_ψ :=
      (hc₀_ge.trans (le_abs_self _)).trans (hholder.trans (mul_le_mul_of_nonneg_left
        (hMψ_bd (p n) (hp1 n).le (hp2 n)) (Real.rpow_nonneg (gagliardoSeminorm_nonneg _ _ _ _) _)))
    have hpow_ge : (2 : ℝ) ^ (p n / (p n - 1)) ≤
        (gagliardoSeminorm (p n) s Set.univ (u n)) ^ p n :=
      (Real.rpow_le_rpow (by norm_num) (le_of_mul_le_mul_right hle_sn hMψ_pos)
        (div_pos (zero_lt_one.trans (hp1 n)) hp_n1).le).trans_eq <| by
        rw [← Real.rpow_mul (gagliardoSeminorm_nonneg _ _ _ _), mul_div_cancel₀ _ hp_n1.ne']
    have hu_eq : (gagliardoSeminorm (p n) s Set.univ (u n)) ^ p n =
        c₀ * ∫ x in B₁, |u n x| ∂volume := by
      rw [← integral_fracPLaplaceIntegrand_self (hp1 n) (memWspZero_aemeasurable
          (hu_weak n).memWspZero) (hu_weak n).memWspZero.memWsp_univ.gagliardoEnergy_ne_top,
        (hu_weak n).integral_eq (hu_weak n).memWspZero, integral_const_mul]
      simp_rw [abs_of_nonneg (hu_nn n _)]
    exact (div_le_iff₀ hc₀_pos).mpr (by rw [mul_comm]; exact hpow_ge.trans_eq hu_eq)
  have hint_rpow : ∀ r : ℝ, 0 ≤ r → ∀ n, IntegrableOn (fun x ↦ |u n x| ^ r) B₁ volume := by
    intro r hr n; obtain ⟨M, hM0, huM⟩ := ae_le_const_of_isWeakFracPLaplaceSol_ball_const
      (hp1 n) hs0 (hsp1 n) hc₀_pos.le (hu_weak n)
    exact Integrable.mono (integrableOn_const (hs := measure_ball_lt_top.ne) (C := M ^ r))
      ((continuous_abs.measurable.comp (hu_m n)).pow_const r).aestronglyMeasurable.restrict
      ((ae_restrict_of_ae huM).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          Real.norm_of_nonneg (Real.rpow_nonneg hM0 _), abs_of_nonneg (hu_nn n x)]
        exact Real.rpow_le_rpow (hu_nn n x) hx hr)
  refine ⟨c₀, p, u, hc₀_pos, hp1, hspN, hp_tend,
    fun n ↦ ⟨hu_m n, hu_nn n, hu_compl n, isRenormalizedFracPLaplaceSol_of_isWeakFracPLaplaceSol
      (hp1 n) hs0 hs1 (integrableOn_const (hs := measure_ball_lt_top.ne)) (hu_weak n)⟩,
    fun q hq ↦ ?_⟩
  have htend_exp : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (p n / (p n - 1)) / c₀) atTop atTop :=
    ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp (hp_tend.pos_mul_atTop zero_lt_one
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using hp_tend.sub_const 1,
          Eventually.of_forall fun n ↦ sub_pos.mpr (hp1 n)⟩)))).atTop_div_const hc₀_pos
  have htend_q : Tendsto (fun n ↦ ∫ x in B₁, |u n x| ^ q ∂volume) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_)
      (htend_exp.atTop_add (tendsto_const_nhds (x := -((volume : Measure E).real B₁))))
    have hint_q := hint_rpow q (zero_le_one.trans hq) n
    have h_le : ∫ x in B₁, |u n x| ∂volume ≤
        (volume : Measure E).real B₁ + ∫ x in B₁, |u n x| ^ q ∂volume := by
      rw [show (volume : Measure E).real B₁ = ∫ _ in B₁, (1 : ℝ) ∂volume by simp,
        ← integral_add h1_int_B1 hint_q]
      refine integral_mono (Integrable.congr (hint_rpow 1 zero_le_one n)
          (Eventually.of_forall fun _ ↦ Real.rpow_one _)) (h1_int_B1.add hint_q) fun x ↦ ?_
      rcases le_total |u n x| 1 with hx1 | hx1
      · linarith [Real.rpow_nonneg (abs_nonneg (u n x)) q]
      · linarith [show |u n x| ≤ |u n x| ^ q by
          simpa using Real.rpow_le_rpow_of_exponent_le hx1 hq]
    linarith [hu_L1_lb n]
  exact ⟨hint_rpow q (zero_le_one.trans hq), htend_q, fun ⟨B, hB⟩ ↦ by
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend_q (B + 1)).exists; linarith [hB n]⟩

/-! ### 4. Necessity of `s * p < dim E` in Remark 3.4 -/

/-- **Disproof of Remark 3.4 (`main.tex:508–511`) over `p ∈ (1, 2)` when `dim E = 1`, `s > 1/2`**:
for any `1`-dimensional real inner product space `E` and `1 / 2 < s < 1`, there exist
`p ∈ Set.Ioo (1 : ℝ) 2` and a nonnegative renormalized solution `u` to `(-Δ)_p^s u = 1` on
`Ω = Metric.ball (0 : E) 1` vanishing outside `Ω` for which the Proposition 3.3 / Remark 3.4
level-set bound fails for every `C₀ : ℝ`. -/
theorem erratum_rem_3_3_one_dim_false [Nontrivial E] (hN : Module.finrank ℝ E = 1)
    {s : ℝ} (hs12 : 1 / 2 < s) (hs1 : s < 1) :
    ∃ p ∈ Set.Ioo (1 : ℝ) 2, ∃ u : E → ℝ,
      Measurable u ∧ (∀ x, 0 ≤ u x) ∧ (∀ x ∈ (ball (0 : E) 1)ᶜ, u x = 0) ∧
      IsRenormalizedFracPLaplaceSol p s (ball (0 : E) 1) (fun _ ↦ 1) u ∧
      ¬ ∃ C₀ : ℝ, ∀ k : ℝ, 0 < k →
        volume {x ∈ ball (0 : E) 1 | k < |u x|} ≤
          ENNReal.ofReal (C₀ * k ^ ((Module.finrank ℝ E : ℝ) * (1 - p) /
            ((Module.finrank ℝ E : ℝ) - s * p))) := by
  have hs0 : 0 < s := by linarith
  set p : ℝ := (1 / s + 2) / 2
  have h1s_gt : 1 < 1 / s := one_lt_one_div hs0 hs1
  have h1s_lt2 : 1 / s < 2 := by rw [div_lt_iff₀ hs0]; linarith
  have hp_mem : p ∈ Set.Ioo (1 : ℝ) 2 :=
    ⟨by dsimp only [p]; linarith, by dsimp only [p]; linarith⟩
  have hsp : 1 < s * p := by
    have : s * p = (1 + 2 * s) / 2 := by dsimp only [p]; field_simp [hs0.ne']
    linarith
  obtain ⟨u, hu_m, hu_nn, hu_compl, hu_sol, hu_nz⟩ :=
    exists_not_ae_eq_zero_isRenormalizedFracPLaplaceSol_ball (E := E) hp_mem.1 hs0 hs1
  refine ⟨p, hp_mem, u, hu_m, hu_nn, hu_compl, hu_sol, ?_⟩
  rintro ⟨C₀, hC₀⟩
  obtain ⟨n₀, hn₀⟩ := exists_nat_inv_add_one_pos_measure_ball hu_nn hu_nz
  set k₀ : ℝ := ((n₀ : ℝ) + 1)⁻¹ / 2
  have hk₀ : 0 < k₀ := by positivity
  have hpos_k₀ : 0 < (volume : Measure E) {x ∈ ball (0 : E) 1 | k₀ < |u x|} :=
    hn₀.trans_le (measure_mono fun x hx ↦ ⟨hx.1, by
      rw [abs_of_nonneg (hu_nn x)]
      exact lt_of_lt_of_le (half_lt_self (by positivity)) hx.2⟩)
  set α : ℝ := (Module.finrank ℝ E : ℝ) * (1 - p) / ((Module.finrank ℝ E : ℝ) - s * p)
  have hα_pos : 0 < α := by
    dsimp only [α]; rw [hN, Nat.cast_one, one_mul]
    exact div_pos_of_neg_of_neg (sub_neg.mpr hp_mem.1) (sub_neg.mpr hsp)
  have hk_tend : Tendsto (fun n : ℕ ↦ k₀ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hpow_tend : Tendsto (fun n : ℕ ↦ (k₀ / ((n : ℝ) + 1)) ^ α) atTop (𝓝 0) := by
    rw [← Real.zero_rpow hα_pos.ne']
    exact ((Real.continuous_rpow_const hα_pos.le).tendsto 0).comp hk_tend
  have htend :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C₀ * (k₀ / ((n : ℝ) + 1)) ^ α)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (by simpa using (tendsto_const_nhds (x := C₀)).mul hpow_tend)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hpos_k₀)).exists
  have hkn_pos : 0 < k₀ / ((n : ℝ) + 1) := by positivity
  have hkn_le : k₀ / ((n : ℝ) + 1) ≤ k₀ :=
    div_le_self hk₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsub : {x ∈ ball (0 : E) 1 | k₀ < |u x|} ⊆
      {x ∈ ball (0 : E) 1 | k₀ / ((n : ℝ) + 1) < |u x|} := fun x hx ↦
    ⟨hx.1, lt_of_le_of_lt hkn_le hx.2⟩
  exact absurd ((measure_mono hsub).trans (hC₀ (k₀ / ((n : ℝ) + 1)) hkn_pos)) (not_le_of_gt hn)

private example :
    ∃ p ∈ Set.Ioo (1 : ℝ) 2, ∃ u : ℝ → ℝ,
      Measurable u ∧ (∀ x, 0 ≤ u x) ∧ (∀ x ∈ (ball (0 : ℝ) 1)ᶜ, u x = 0) ∧
      IsRenormalizedFracPLaplaceSol p (3 / 4) (ball (0 : ℝ) 1) (fun _ ↦ 1) u ∧
      ¬ ∃ C₀ : ℝ, ∀ k : ℝ, 0 < k →
        volume {x ∈ ball (0 : ℝ) 1 | k < |u x|} ≤
          ENNReal.ofReal (C₀ * k ^ ((Module.finrank ℝ ℝ : ℝ) * (1 - p) /
            ((Module.finrank ℝ ℝ : ℝ) - (3 / 4 : ℝ) * p))) :=
  erratum_rem_3_3_one_dim_false (E := ℝ) (by simp) (s := 3 / 4) (by norm_num) (by norm_num)

end Papers.arxiv_2311_00218
