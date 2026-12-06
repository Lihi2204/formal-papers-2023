module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariia O. Savchenko, Igor I. Skrypnik,
   Yevgeniia A. Yevgenieva, "A note on the weak Harnack inequality for unbounded minimizers of
   elliptic functionals with generalized Orlicz growth", arXiv:2304.04499,
   https://arxiv.org/abs/2304.04499, DOI: https://doi.org/10.1007/s10231-025-01553-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Papers.arxiv_2304_04499.Defs
import PaperLib.Analysis.Sobolev.LocalClustering
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # Section 2.1: Local Clustering Lemma and Ball Geometry

Formalizes Lemma 2.1 of Savchenko–Skrypnik–Yevgenieva (`arXiv:2304.04499`):
- `dist_add_le_of_ball_subset_ball`, `ball_eight_subset_of_subset_ball_eight`: Euclidean ball
  containment helpers.
- `lem2_1_counterexample`: counterexample to the unclamped `\bar r` formula when `K > 0` is small.
- `lem2_1_repaired`: repaired cube local clustering via `MeasureTheory.localClustering_openCube`.
- `lem2_1_ball`: ball local clustering via `MeasureTheory.localClustering_ball`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_04499

open MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology Gradient

/-! ## Geometry Helpers -/

/-- If `ball xBar r ⊆ ball ρCenter ρ` and `r > 0`, then `dist xBar ρCenter + r ≤ ρ`. -/
lemma dist_add_le_of_ball_subset_ball {n : ℕ} [NeZero n]
    {xBar ρCenter : EuclideanSpace ℝ (Fin n)} {r ρ : ℝ}
    (hr : 0 < r) (hsub : ball xBar r ⊆ ball ρCenter ρ) :
    dist xBar ρCenter + r ≤ ρ := by
  by_contra hlt
  push Not at hlt
  have hρ : 0 < ρ := dist_nonneg.trans_lt (mem_ball.mp (hsub (mem_ball_self hr)))
  by_cases hsame : xBar = ρCenter
  · subst hsame
    simp only [dist_self, zero_add] at hlt
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let p : EuclideanSpace ℝ (Fin n) := xBar + ((r + ρ) / 2) • e₀
    have hp1 : p ∈ ball xBar r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hp2 := mem_ball.mp (hsub hp1)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg (by positivity)] at hp2
    linarith
  · let d := dist xBar ρCenter
    have hd : 0 < d := dist_pos.mpr hsame
    let t := r - min (r / 2) ((d + r - ρ) / 2)
    have ht0 : 0 < t := by linarith [min_le_left (r / 2) ((d + r - ρ) / 2)]
    have htr : t < r := by
      have : 0 < min (r / 2) ((d + r - ρ) / 2) := lt_min (half_pos hr) (by linarith)
      linarith
    have hdt : ρ < d + t := by linarith [min_le_right (r / 2) ((d + r - ρ) / 2)]
    let p : EuclideanSpace ℝ (Fin n) := xBar + (t / d) • (xBar - ρCenter)
    have hp1 : p ∈ ball xBar r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      exact (div_mul_cancel₀ t hd.ne').trans_lt htr
    have hp2 := mem_ball.mp (hsub hp1)
    have hsub_eq : p - ρCenter = (1 + t / d) • (xBar - ρCenter) := by
      dsimp only [p]; module
    rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_of_nonneg (by positivity),
      ← dist_eq_norm, show (1 + t / d) * d = d + t by field_simp [hd.ne']] at hp2
    linarith

/-- If `ball xBar r ⊆ ball ρCenter ρ` and `ball ρCenter (8 * ρ) ⊆ Ω`, then
`ball xBar (8 * r) ⊆ Ω`. -/
lemma ball_eight_subset_of_subset_ball_eight {n : ℕ} [NeZero n]
    {xBar ρCenter : EuclideanSpace ℝ (Fin n)} {r ρ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hr : 0 < r) (hsub : ball xBar r ⊆ ball ρCenter ρ) (hΩ : ball ρCenter (8 * ρ) ⊆ Ω) :
    ball xBar (8 * r) ⊆ Ω := fun y hy => hΩ <| by
  have hdr := dist_add_le_of_ball_subset_ball hr hsub
  have hrρ : r ≤ ρ := (le_add_of_nonneg_left (dist_nonneg : 0 ≤ dist xBar ρCenter)).trans hdr
  rw [mem_ball] at hy ⊢
  linarith [dist_triangle y xBar ρCenter]

/-! ## Section 2.1: Local Clustering Lemma (Lemma 2.1) -/

/-- Counterexample for Lemma 2.1: without clamping `K` to `max K 1` (and requiring
`K_{\bar r}(\bar x) ⊆ K_r(y)`), the stated `\bar r = δ α² ((1 - ξ) ν / K) r` can exceed `r` so
`K_{\bar r}(\bar x)` exits `K_r(y)` and violates the density bound for every `xBar ∈ K_r(y)`. -/
theorem lem2_1_counterexample {n : ℕ} [NeZero n] {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ (y : EuclideanSpace ℝ (Fin n)) (r : ℝ) (u : W1p volume ⊤ 1) (k α K ξ ν : ℝ),
      0 < r ∧ 0 < k ∧ α ∈ Ioo 0 1 ∧ 0 < K ∧ ξ ∈ Ioo 0 1 ∧ ν ∈ Ioo 0 1 ∧
      (∫ x in (openCube y.ofLp (r / 2) : Set (EuclideanSpace ℝ (Fin n))),
        max (k - W1p.value u x) 0 +
          ‖{x | W1p.value u x < k}.indicator (W1p.gradient u) x‖ ∂volume ≤ K * k * r ^ (n - 1)) ∧
      α * volume.real (openCube y.ofLp (r / 2) : Set (EuclideanSpace ℝ (Fin n))) ≤
        (volume.restrict (openCube y.ofLp (r / 2) : Set (EuclideanSpace ℝ (Fin n)))).real
          {x | k ≤ W1p.value u x} ∧
      let rBar : ℝ := δ * α ^ 2 * ((1 - ξ) * ν / K) * r
      ∀ xBar ∈ (openCube y.ofLp (r / 2) : Set (EuclideanSpace ℝ (Fin n))),
        ¬ ((openCube xBar.ofLp (rBar / 2) : Set (EuclideanSpace ℝ (Fin n))) ⊆
            (openCube y.ofLp (r / 2) : Set (EuclideanSpace ℝ (Fin n)))) ∧
        (volume.restrict (openCube xBar.ofLp (rBar / 2) : Set (EuclideanSpace ℝ (Fin n)))).real
            {x | ξ * k ≤ W1p.value u x} <
          (1 - ν) * volume.real
            (openCube xBar.ofLp (rBar / 2) : Set (EuclideanSpace ℝ (Fin n))) := by
  let Q₁ : Opens (EuclideanSpace ℝ (Fin n)) := openCube 0 (1 / 2)
  let Q₂ : Opens (EuclideanSpace ℝ (Fin n)) := openCube 0 1
  have hcl_sub : closure (Q₁ : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Q₂ : Set _) := by
    intro x hx
    have hset : {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z.ofLp i| ≤ (1 / 2 : ℝ)} =
        ⋂ i : Fin n, {z | |z.ofLp i| ≤ (1 / 2 : ℝ)} := by ext; simp
    have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z.ofLp i| ≤ (1 / 2 : ℝ)} := by
      rw [hset]
      exact isClosed_iInter fun i =>
        isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ => ℝ) i)) continuous_const
    have hcl_eq : closure (Q₁ : Set (EuclideanSpace ℝ (Fin n))) ⊆
        {z | ∀ i, |z.ofLp i| ≤ (1 / 2 : ℝ)} :=
      closure_minimal (fun z hz i => by
        simpa [Q₁] using ((mem_openCube_iff_forall (by norm_num : (0 : ℝ) < 1 / 2)).mp hz i).le)
        hclosed
    rw [mem_openCube_iff_forall zero_lt_one]
    intro i
    simpa only [Pi.zero_apply, sub_zero] using (hcl_eq hx i).trans_lt (by norm_num)
  have hcomp : IsCompact (closure (Q₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
    (isBounded_openCube 0 (1 / 2)).isCompact_closure
  obtain ⟨ψ, hψ_cd, hψ_rng, hψ_one, hψ_supp, hψ_tsupp⟩ :=
    hcomp.exists_contDiff_cutoff Q₂.isOpen hcl_sub
  obtain ⟨u, hu_val, hu_grad, _, _⟩ := W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
    (mu := volume) (p := 1) (hψ_cd.of_le (by simp)) hψ_supp
  let K : ℝ := δ * (1 / 2 : ℝ) ^ 2 * ((1 - 1 / 2 : ℝ) * (1 / 2)) / 8
  have hK : 0 < K := by positivity
  have hu_top : W1p.value u =ᵐ[volume.restrict (Q₁ : Set _)] ψ := ae_restrict_of_ae hu_val
  have hQ₁_val : ∀ᵐ x ∂volume.restrict (Q₁ : Set _), W1p.value u x = 1 := by
    filter_upwards [hu_top, ae_restrict_mem Q₁.isOpen.measurableSet] with x hxu hxQ
    exact hxu.trans (interior_subset (hψ_one (subset_closure hxQ)))
  refine ⟨0, 1, u, 1, 1 / 2, K, 1 / 2, 1 / 2, zero_lt_one, zero_lt_one,
    ⟨by norm_num, by norm_num⟩, hK, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ?_, ?_, fun xBar _ => ?_⟩
  · have hzero : ∫ x in (Q₁ : Set _),
        max (1 - W1p.value u x) 0 +
          ‖{x | W1p.value u x < 1}.indicator (W1p.gradient u) x‖ ∂volume = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hQ₁_val] with x hxv
      simp [hxv]
    have hq_eq : (openCube (0 : EuclideanSpace ℝ (Fin n)).ofLp (1 / 2 : ℝ) :
        Set (EuclideanSpace ℝ (Fin n))) = (Q₁ : Set (EuclideanSpace ℝ (Fin n))) := by
      simp [Q₁, WithLp.ofLp_zero]
    rw [hq_eq, hzero]
    simp only [one_pow, mul_one]
    exact hK.le
  · have hQ₁_ge : {x | (1 : ℝ) ≤ W1p.value u x} =ᵐ[volume.restrict (Q₁ : Set _)] univ := by
      filter_upwards [hQ₁_val] with x hxv
      simp [hxv]
    have hq_eq : (openCube (0 : EuclideanSpace ℝ (Fin n)).ofLp (1 / 2 : ℝ) :
        Set (EuclideanSpace ℝ (Fin n))) = (Q₁ : Set (EuclideanSpace ℝ (Fin n))) := by
      simp [Q₁, WithLp.ofLp_zero]
    rw [hq_eq, measureReal_congr hQ₁_ge, measureReal_restrict_apply_univ]
    linarith [measureReal_nonneg (μ := volume) (s := (Q₁ : Set (EuclideanSpace ℝ (Fin n))))]
  · have hrBar : δ * (1 / 2 : ℝ) ^ 2 * ((1 - 1 / 2 : ℝ) * (1 / 2) / K) * 1 = 8 := by
      dsimp only [K]; field_simp [hδ0.ne']
    rw [hrBar]
    let QBar : Set (EuclideanSpace ℝ (Fin n)) := (openCube xBar.ofLp (8 / 2 : ℝ) : Set _)
    have hvol_QBar : volume.real QBar = (8 : ℝ) ^ n := by
      rw [measureReal_def, volume_openCube xBar.ofLp (by norm_num),
        ENNReal.toReal_ofReal (by positivity)]
      norm_num
    have hvol_Q₂ : volume.real (Q₂ : Set (EuclideanSpace ℝ (Fin n))) = (2 : ℝ) ^ n := by
      rw [measureReal_def, volume_openCube (0 : Fin n → ℝ) zero_lt_one,
        ENNReal.toReal_ofReal (by positivity)]
      norm_num
    have hvol_Q₁ : volume.real (Q₁ : Set (EuclideanSpace ℝ (Fin n))) = (1 : ℝ) ^ n := by
      rw [measureReal_def, volume_openCube (0 : Fin n → ℝ) (by norm_num),
        ENNReal.toReal_ofReal (by positivity)]
      norm_num
    have hq_eq : (openCube (0 : EuclideanSpace ℝ (Fin n)).ofLp (1 / 2 : ℝ) :
        Set (EuclideanSpace ℝ (Fin n))) = (Q₁ : Set (EuclideanSpace ℝ (Fin n))) := by
      simp [Q₁, WithLp.ofLp_zero]
    refine ⟨fun hsub => ?_, ?_⟩
    · rw [hq_eq] at hsub
      have hmono := measureReal_mono hsub
        ((isBounded_openCube 0 (1 / 2)).measure_lt_top (μ := volume)).ne
      rw [hvol_QBar, hvol_Q₁] at hmono
      have h8n : (1 : ℝ) ^ n < 8 ^ n :=
        pow_lt_pow_left₀ (by norm_num) zero_le_one (NeZero.ne n)
      linarith
    · have hsub_Q₂ : QBar ∩ {x | (1 / 2 : ℝ) * 1 ≤ W1p.value u x} =ᵐ[volume]
          (QBar ∩ {x | (1 / 2 : ℝ) * 1 ≤ ψ x}) := by
        filter_upwards [hu_val] with x hx
        simp [hx]
      have hsubset : QBar ∩ {x | (1 / 2 : ℝ) * 1 ≤ ψ x} ⊆ (Q₂ : Set _) := fun x ⟨_, hx⟩ => by
        apply hψ_tsupp; refine subset_tsupport ψ fun h0 => ?_
        simp only [mem_ofPred_eq] at hx; linarith
      have hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
        (Lp.stronglyMeasurable (W1p.value u)).measurable
      have hfin : IsFiniteMeasure (volume.restrict QBar) :=
        isFiniteMeasure_restrict.2 (isBounded_openCube xBar.ofLp (8 / 2 : ℝ)).measure_lt_top.ne
      rw [measureReal_restrict_apply (measurableSet_le measurable_const hm_u), inter_comm,
        measureReal_congr hsub_Q₂]
      refine ((measureReal_mono hsubset
        ((isBounded_openCube 0 1).measure_lt_top (μ := volume)).ne).trans_eq
          hvol_Q₂).trans_lt ?_
      rw [hvol_QBar, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      have h28 : (2 : ℝ) ^ n * 4 ≤ (8 : ℝ) ^ n := by
        rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (NeZero.ne n)) (by positivity)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      linarith

/-- **Lemma 2.1 (repaired cube local clustering)**: with `K` clamped to `max K 1`,
`W^{1,1}` local clustering produces an interior subcube `K_{\bar r}(\bar x) ⊆ K_r(y)` with
controlled density for all `k ∈ ℝ` (for `k < 0` the norm bound is vacuous, and for `k = 0` it
forces `u ≥ 0` a.e. on `K_r(y)`). -/
theorem lem2_1_repaired {n : ℕ} [NeZero n] :
    ∃ δ ∈ Ioo (0 : ℝ) 1,
      ∀ (y : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
        ∀ (u : W1p volume (openCube y.ofLp (r / 2)) 1) {k α K ξ ν : ℝ},
          α ∈ Ioo 0 1 → 0 < K → ξ ∈ Ioo 0 1 → ν ∈ Ioo 0 1 →
          (∫ x in (openCube y.ofLp (r / 2) : Set (EuclideanSpace ℝ (Fin n))),
            max (k - W1p.value u x) 0 +
              ‖{x | W1p.value u x < k}.indicator (W1p.gradient u) x‖ ∂volume ≤
              K * k * r ^ (n - 1)) →
          α * volume.real (openCube y.ofLp (r / 2) : Set (EuclideanSpace ℝ (Fin n))) ≤
            (volume.restrict (openCube y.ofLp (r / 2) : Set (EuclideanSpace ℝ (Fin n)))).real
              {x | k ≤ W1p.value u x} →
          let rBar : ℝ := δ * α ^ 2 * ((1 - ξ) * ν / max K 1) * r
          ∃ xBar ∈ (openCube y.ofLp (r / 2) : Set (EuclideanSpace ℝ (Fin n))),
            (openCube xBar.ofLp (rBar / 2) : Set (EuclideanSpace ℝ (Fin n))) ⊆
              (openCube y.ofLp (r / 2) : Set (EuclideanSpace ℝ (Fin n))) ∧
            (1 - ν) * volume.real
                (openCube xBar.ofLp (rBar / 2) : Set (EuclideanSpace ℝ (Fin n))) ≤
              (volume.restrict
                (openCube xBar.ofLp (rBar / 2) : Set (EuclideanSpace ℝ (Fin n)))).real
                {x | ξ * k ≤ W1p.value u x} := by
  obtain ⟨δ, hδ0, hδ1, hcube⟩ := MeasureTheory.localClustering_openCube (n := n)
  refine ⟨δ, ⟨hδ0, hδ1⟩, fun y r hr u k α K ξ ν hα hK hξ hν hw11 hmeas => ?_⟩
  let Q : Set (EuclideanSpace ℝ (Fin n)) := (openCube y.ofLp (r / 2) : Set _)
  have hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (Lp.stronglyMeasurable (W1p.value u)).measurable
  have hint_pos : IntegrableOn (fun x => max (k - W1p.value u x) 0) Q volume := by
    have hsub : IntegrableOn (fun x => k - W1p.value u x) Q volume :=
      (integrableOn_const (isBounded_openCube _ _).measure_lt_top.ne).sub
        (memLp_one_iff_integrable.mp (Lp.memLp (W1p.value u)))
    exact hsub.pos_part
  have hint_ind : IntegrableOn (fun x => ‖{x | W1p.value u x < k}.indicator (W1p.gradient u) x‖)
      Q volume := by
    refine ((memLp_one_iff_integrable.mp (Lp.memLp (W1p.gradient u))).norm).mono'
      (((Lp.aestronglyMeasurable (W1p.gradient u)).indicator
        (measurableSet_lt hm_u measurable_const)).norm) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_indicator_eq_indicator_norm]
    exact indicator_le_self' (fun _ _ => norm_nonneg _) x
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk
  · exfalso
    have h_int_nn : 0 ≤ ∫ x in Q, max (k - W1p.value u x) 0 +
        ‖{x | W1p.value u x < k}.indicator (W1p.gradient u) x‖ ∂volume :=
      integral_nonneg fun x => add_nonneg (le_max_right _ _) (norm_nonneg _)
    have h_rhs_neg : K * k * r ^ (n - 1) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hK hk_neg) (pow_pos hr _)
    linarith
  · have hint_sum : IntegrableOn (fun x => max ((0 : ℝ) - W1p.value u x) 0 +
        ‖{x | W1p.value u x < 0}.indicator (W1p.gradient u) x‖) Q volume :=
      hint_pos.add hint_ind
    have h_int_eq : ∫ x in Q, max ((0 : ℝ) - W1p.value u x) 0 +
        ‖{x | W1p.value u x < 0}.indicator (W1p.gradient u) x‖ ∂volume = 0 :=
      le_antisymm (by simpa using hw11)
        (integral_nonneg fun _ => add_nonneg (le_max_right _ _) (norm_nonneg _))
    have h_ae_zero : ∀ᵐ x ∂volume.restrict Q,
        max ((0 : ℝ) - W1p.value u x) 0 +
          ‖{x | W1p.value u x < 0}.indicator (W1p.gradient u) x‖ = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun _ => add_nonneg (le_max_right _ _) (norm_nonneg _)) hint_sum).mp h_int_eq
    have hu_nn : ∀ᵐ x ∂volume.restrict Q, (0 : ℝ) ≤ W1p.value u x := by
      filter_upwards [h_ae_zero] with x hx
      have hmax0 : max ((0 : ℝ) - W1p.value u x) 0 ≤ 0 := by
        linarith [norm_nonneg ({x | W1p.value u x < 0}.indicator (W1p.gradient u) x)]
      linarith [le_max_left ((0 : ℝ) - W1p.value u x) 0]
    let rBar : ℝ := δ * α ^ 2 * ((1 - ξ) * ν / max K 1) * r
    have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ.2
    have hmaxK : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h_coeff_pos : 0 < δ * α ^ 2 * ((1 - ξ) * ν / max K 1) :=
      mul_pos (mul_pos hδ0 (sq_pos_of_pos hα.1)) (div_pos (mul_pos h1ξ hν.1) hmaxK)
    have h_coeff_lt : δ * α ^ 2 * ((1 - ξ) * ν / max K 1) < 1 := by
      have hα2 : α ^ 2 < 1 := pow_lt_one₀ hα.1.le hα.2 (by norm_num)
      have hξν : (1 - ξ) * ν < 1 :=
        (mul_lt_of_lt_one_left hν.1 (by linarith [hξ.1])).trans hν.2
      have hdiv : (1 - ξ) * ν / max K 1 < 1 :=
        (div_lt_one hmaxK).mpr (hξν.trans_le (le_max_right _ _))
      have h1 : δ * α ^ 2 < 1 :=
        (mul_lt_of_lt_one_left (sq_pos_of_pos hα.1) hδ1).trans hα2
      exact (mul_lt_of_lt_one_left (div_pos (mul_pos h1ξ hν.1) hmaxK) h1).trans hdiv
    have hrBar_pos : 0 < rBar := mul_pos h_coeff_pos hr
    have hrBar_lt : rBar < r := mul_lt_of_lt_one_left hr h_coeff_lt
    let QBar : Set (EuclideanSpace ℝ (Fin n)) := (openCube y.ofLp (rBar / 2) : Set _)
    have hsub : QBar ⊆ Q := fun x hx =>
      (mem_openCube_iff_forall (half_pos hr)).mpr fun i =>
        ((mem_openCube_iff_forall (half_pos hrBar_pos)).mp hx i).trans_le (by linarith)
    have hy_mem : y ∈ Q := (mem_openCube_iff_forall (half_pos hr)).mpr fun i => by
      simpa using half_pos hr
    refine ⟨y, hy_mem, hsub, ?_⟩
    have hu_nn_QBar : ∀ᵐ x ∂volume.restrict QBar, ξ * (0 : ℝ) ≤ W1p.value u x := by
      simpa [mul_zero] using ae_restrict_of_ae_restrict_of_subset hsub hu_nn
    have h_univ : {x | ξ * (0 : ℝ) ≤ W1p.value u x} =ᵐ[volume.restrict QBar] univ := by
      filter_upwards [hu_nn_QBar] with x hx
      simpa only [mul_zero, mem_ofPred_eq, mem_univ, iff_true] using hx
    rw [measureReal_congr h_univ, measureReal_restrict_apply_univ]
    exact mul_le_of_le_one_left measureReal_nonneg (by linarith [hν.1])
  · have hgrad_le : ∫ x in Q ∩ {x | W1p.value u x < k}, ‖W1p.gradient u x‖ ∂volume ≤
        K * k * (2 * (r / 2)) ^ (n - 1) := by
      rw [show 2 * (r / 2) = r by ring, inter_comm,
        ← Measure.restrict_restrict (measurableSet_lt hm_u measurable_const),
        ← integral_indicator (measurableSet_lt hm_u measurable_const)]
      have h_eq : (fun x => {x | W1p.value u x < k}.indicator (fun y => ‖W1p.gradient u y‖) x) =
          fun x => ‖{x | W1p.value u x < k}.indicator (W1p.gradient u) x‖ := by
        ext x; rw [norm_indicator_eq_indicator_norm]
      rw [h_eq]
      refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hint_pos.add hint_ind)
        (.of_forall fun x => le_add_of_nonneg_left (le_max_right _ _))).trans hw11
    have hrBar : δ * α ^ 2 * ((1 - ξ) * ν / max K 1) * (r / 2) =
        (δ * α ^ 2 * ((1 - ξ) * ν / max K 1) * r) / 2 := by ring
    simpa only [hrBar] using hcube y.ofLp (half_pos hr) u hk hα hK hξ hν hgrad_le hmeas

/-- **Lemma 2.1 (ball version)**: local clustering on Euclidean balls from
`MeasureTheory.localClustering_ball`. -/
theorem lem2_1_ball {n : ℕ} [NeZero n] :
    ∃ δ ∈ Ioo (0 : ℝ) 1,
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin n))} (y : EuclideanSpace ℝ (Fin n)) {r : ℝ},
        0 < r → ball y r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ∀ (u : W1p volume Ω 1) {k α K ξ ν : ℝ},
          0 < k → α ∈ Ioo 0 1 → 0 < K → ξ ∈ Ioo 0 1 → ν ∈ Ioo 0 1 →
          (∫ x in ball y r ∩ {x | W1p.value u x < k},
            ‖W1p.gradient u x‖ ∂volume ≤ K * k * r ^ (n - 1)) →
          α * volume.real (ball y (r / 2)) ≤
            (volume.restrict (ball y (r / 2))).real {x | k ≤ W1p.value u x} →
          let rBar : ℝ := δ * α ^ 2 * ((1 - ξ) * ν / max K 1) * r
          ∃ xBar ∈ ball y r,
            ball xBar rBar ⊆ ball y r ∧
            (1 - ν) * volume.real (ball xBar rBar) ≤
              (volume.restrict (ball xBar rBar)).real {x | ξ * k ≤ W1p.value u x} := by
  obtain ⟨δ, hδ0, hδ1, hball⟩ := MeasureTheory.localClustering_ball (n := n)
  exact ⟨δ, ⟨hδ0, hδ1⟩, fun {Ω} y r hr hsub u k α K ξ ν hk hα hK hξ hν hgrad hmeas =>
    hball y hr hsub u hk hα hK hξ hν hgrad hmeas⟩

end Papers.arxiv_2304_04499
