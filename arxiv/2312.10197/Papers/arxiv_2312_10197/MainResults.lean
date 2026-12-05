module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Matt Jacobs, "Optimal
   Transport of Linear Systems over Equilibrium Measures", arXiv:2312.10197 (v1),
   https://arxiv.org/abs/2312.10197v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2312_10197.OptimalControl

import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.OptimalTransport.Duality.Attainment
import TauCeti.MeasureTheory.OptimalTransport.Twist.StrictConvex

/-!
# Main Optimal Transport Results for LTI Systems over Equilibrium Measures

This module formalizes Section 3 of Elamvazhuthi and Jacobs
(`arXiv:2312.10197v1`), establishing:
1. **Strictly convex displacement costs on $\mathbb{R}^p$ (Santambrogio 2015, Theorem 1.17)**:
   `exists_unique_mongeOptimalMap_of_strictConvexOn` and `santambrogio_thm1_17_mongeOptimalMap`.
2. **Translation invariance and strict convexity of the equilibrium optimal control cost**:
   `optimalControlCost_eq_of_sub_eq_of_mem_equilibriumSubspace` and
   `exists_strictConvexOn_equilibriumCost`.
3. **Existence and uniqueness of Monge optimal transport maps over equilibrium measures**:
   `exists_unique_mongeOptimalMap_equilibrium`.

## Main declarations

- `Papers.arxiv_2312_10197.exists_unique_mongeOptimalMap_of_strictConvexOn`
- `Papers.arxiv_2312_10197.santambrogio_thm1_17_mongeOptimalMap`
- `Papers.arxiv_2312_10197.optimalControlCost_eq_of_sub_eq_of_mem_equilibriumSubspace`
- `Papers.arxiv_2312_10197.exists_strictConvexOn_equilibriumCost`
- `Papers.arxiv_2312_10197.exists_unique_mongeOptimalMap_equilibrium`

## Source correspondence

Formalizes Section 3 (`\label{sec:asys}`, lines 227–343) of
`autosam.tex` (`arXiv:2312.10197v1`):
- Lines 230–237 (`\label{thm:clot}`, Santambrogio 2015, Theorem 1.17):
  `exists_unique_mongeOptimalMap_of_strictConvexOn`, `santambrogio_thm1_17_mongeOptimalMap`.
- Lines 267–322:
  `optimalControlCost_eq_of_sub_eq_of_mem_equilibriumSubspace`,
  `exists_strictConvexOn_equilibriumCost`.
- Lines 325–343:
  `exists_unique_mongeOptimalMap_equilibrium`.

## Formalization Notes

None in the statements formalized here (in the proof of Proposition `\ref{prop:cvx}`, lines
286–319 of `autosam.tex`, the displayed convex combination weights swap $\alpha$ and $1 - \alpha$
between lines 287 and 318 and write $c(\alpha x_0 + (1-\alpha)x_1, \alpha x_0 + (1-\alpha)x_1)$ in
place of $c(\alpha x_0 + (1-\alpha)x_1, \alpha y_0 + (1-\alpha)y_1)$;
`exists_strictConvexOn_equilibriumCost` formalizes the intended inequality with consistent weights
$\alpha$ and $1 - \alpha$).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2312_10197

/-! ### Santambrogio Theorem 1.17 for strictly convex displacement costs -/

private lemma locallyLipschitzOn_to_lipschitzOnWith_of_isCompact {E : Type*} [MetricSpace E]
    {f : E → ℝ} {S : Set E} (hf : LocallyLipschitzOn univ f) (hS : IsCompact S) :
    ∃ K : ℝ≥0, LipschitzOnWith K f S := by
  rcases S.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, fun _ hx ↦ False.elim hx⟩
  have hloc : ∀ z : S,
      ∃ (Kz : ℝ≥0) (Uz : Set E), IsOpen Uz ∧ (z : E) ∈ Uz ∧ LipschitzOnWith Kz f Uz := by
    intro z
    obtain ⟨Kz, tz, htz, hLipz⟩ := hf (mem_univ (z : E))
    rw [nhdsWithin_univ] at htz
    obtain ⟨Uz, hUz_sub, hUz_open, hzU⟩ := mem_nhds_iff.mp htz
    exact ⟨Kz, Uz, hUz_open, hzU, hLipz.mono hUz_sub⟩
  choose! K U hU hzU hLipU using hloc
  obtain ⟨F, hcov⟩ := hS.elim_finite_subcover U hU fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hzU ⟨x, hx⟩⟩
  let K₀ : ℝ≥0 := F.sup K
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hS (fun z : F ↦ hU z.1)
    (fun x hx ↦ let ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hcov hx); mem_iUnion.mpr ⟨⟨z, hzF⟩, hxz⟩)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (hf.continuousOn.mono (subset_univ S))
  let C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right C 0
  let K_tot : ℝ≥0 := max K₀ ⟨2 * C₀ / δ, by positivity⟩
  refine ⟨K_tot, ?_⟩
  rw [← Real.toNNReal_coe (r := K_tot)]
  refine LipschitzOnWith.of_dist_le' fun x hx y hy ↦ ?_
  by_cases hxy : dist x y < δ
  · obtain ⟨⟨z, hzF⟩, hball⟩ := hleb x hx
    have hdist := ((hLipU z).weaken (Finset.le_sup hzF)).dist_le_mul
      x (hball (Metric.mem_ball_self hδ_pos))
      y (hball (by simpa [Metric.mem_ball, dist_comm] using hxy))
    exact hdist.trans (mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg)
  · push Not at hxy
    have hxC : ‖f x‖ ≤ C₀ := (hC x hx).trans (le_max_left C 0)
    have hyC : ‖f y‖ ≤ C₀ := (hC y hy).trans (le_max_left C 0)
    have hdist_le : dist (f x) (f y) ≤ 2 * C₀ :=
      (dist_le_norm_add_norm (f x) (f y)).trans (by linarith)
    have hdiv : 2 * C₀ / δ ≤ (K_tot : ℝ) :=
      NNReal.coe_le_coe.mpr (le_max_right K₀ ⟨2 * C₀ / δ, by positivity⟩)
    calc
      dist (f x) (f y) ≤ 2 * C₀ := hdist_le
      _ = (2 * C₀ / δ) * δ := by field_simp [hδ_pos.ne']
      _ ≤ (K_tot : ℝ) * dist x y := mul_le_mul hdiv hxy hδ_pos.le (NNReal.coe_nonneg K_tot)

private lemma bddBelow_iInf_sub_on_compact {p : ℕ} {h' : EuclideanSpace ℝ (Fin p) → ℝ}
    (hh'_cont : Continuous h') {L : Set (EuclideanSpace ℝ (Fin p))} (hL : IsCompact L)
    (hL_ne : L.Nonempty) {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {Cψ : ℝ}
    (hψ_bdd : ∀ y, |ψ y| ≤ Cψ) (x : EuclideanSpace ℝ (Fin p)) :
    BddBelow (range fun y : L ↦ h' (x - y) - ψ y) := by
  obtain ⟨y_min, _, hy_min⟩ := hL.exists_isMinOn hL_ne
    (hh'_cont.comp (continuous_const.sub continuous_id)).continuousOn
  refine ⟨h' (x - y_min) - Cψ, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 : h' (x - y_min) ≤ h' (x - y) := hy_min y.2
  have h2 : ψ y ≤ Cψ := (le_abs_self (ψ y)).trans (hψ_bdd y)
  linarith

private lemma locallyLipschitzOn_iInf_sub_of_isCompact {p : ℕ} {h' : EuclideanSpace ℝ (Fin p) → ℝ}
    (hh' : LocallyLipschitzOn univ h') {L : Set (EuclideanSpace ℝ (Fin p))}
    (hL : IsCompact L) (hL_ne : L.Nonempty) {ψ : EuclideanSpace ℝ (Fin p) → ℝ} {Cψ : ℝ}
    (hψ_bdd : ∀ y, |ψ y| ≤ Cψ) :
    LocallyLipschitzOn univ (fun x ↦ ⨅ y : L, (h' (x - y) - ψ y)) := by
  have hh'_cont : Continuous h' := continuousOn_univ.mp hh'.continuousOn
  have : Nonempty L := hL_ne.to_subtype
  intro x₀ _
  let B : Set (EuclideanSpace ℝ (Fin p)) := Metric.closedBall x₀ 1
  let S : Set (EuclideanSpace ℝ (Fin p)) :=
    (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ q.1 - q.2) '' (B ×ˢ L)
  have hS : IsCompact S :=
    ((isCompact_closedBall x₀ 1).prod hL).image (continuous_fst.sub continuous_snd)
  obtain ⟨K, hLipS⟩ := locallyLipschitzOn_to_lipschitzOnWith_of_isCompact hh' hS
  refine ⟨K, B, ?_, ?_⟩
  · rw [nhdsWithin_univ]
    exact Metric.closedBall_mem_nhds x₀ zero_lt_one
  rw [← Real.toNNReal_coe (r := K)]
  refine LipschitzOnWith.of_dist_le' fun x₁ hx₁ x₂ hx₂ ↦ ?_
  have hle_symm : ∀ u ∈ B, ∀ v ∈ B,
      (⨅ y : L, (h' (u - y) - ψ y)) ≤ (⨅ y : L, (h' (v - y) - ψ y)) + (K : ℝ) * dist u v := by
    intro u hu v hv
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun y ↦ ?_
    have hdist : dist (h' (u - y)) (h' (v - y)) ≤ (K : ℝ) * dist u v := by
      simpa [dist_sub_right] using hLipS.dist_le_mul (u - y) ⟨(u, y), ⟨hu, y.2⟩, rfl⟩
        (v - y) ⟨(v, y), ⟨hv, y.2⟩, rfl⟩
    have h1 := ciInf_le (bddBelow_iInf_sub_on_compact hh'_cont hL hL_ne hψ_bdd u) y
    linarith [le_abs_self (h' (u - y) - h' (v - y)), Real.dist_eq (h' (u - y)) (h' (v - y))]
  have h12 := hle_symm x₁ hx₁ x₂ hx₂
  have h21 := dist_comm x₂ x₁ ▸ hle_symm x₂ hx₂ x₁ hx₁
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma exists_bound_psi_of_dualFeasible {X Y : Type*} [Nonempty X] [Nonempty Y]
    {c₀ : X × Y → ℝ} {M : ℝ} (hc₀_nonneg : ∀ z, 0 ≤ c₀ z) (hc₀_le : ∀ z, c₀ z ≤ M)
    {φ : X → ℝ} {ψ : Y → ℝ} (hfeas : ∀ x y, φ x + ψ y ≤ c₀ (x, y))
    (hψ_eq : ∀ y, ψ y = ⨅ x, (c₀ (x, y) - φ x)) :
    ∃ Cψ : ℝ, ∀ y, |ψ y| ≤ Cψ := by
  let x₀ : X := Classical.arbitrary X
  let y₀ : Y := Classical.arbitrary Y
  have hψ_upper : ∀ y, ψ y ≤ M - φ x₀ := fun y ↦ by linarith [hfeas x₀ y, hc₀_le (x₀, y)]
  have hφ_upper : ∀ x, φ x ≤ M - ψ y₀ := fun x ↦ by linarith [hfeas x y₀, hc₀_le (x, y₀)]
  have hψ_lower : ∀ y, ψ y₀ - M ≤ ψ y := fun y ↦ by
    rw [hψ_eq y]
    exact le_ciInf fun x ↦ by linarith [hc₀_nonneg (x, y), hφ_upper x]
  refine ⟨max (M - φ x₀) (M - ψ y₀), fun y ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hψ_lower y, le_max_right (M - φ x₀) (M - ψ y₀)]
  · exact (hψ_upper y).trans (le_max_left _ _)

/-- **Santambrogio Theorem 1.17** for strictly convex displacement costs
$c(x, y) = h(x - y)$ on $\mathbb{R}^p$: if $h : \mathbb{R}^p \to \mathbb{R}$ is strictly convex
and $\mu, \nu$ are Borel probability measures with compact supports and $\mu \ll \mathrm{Leb}$,
then there exists a measurable Monge optimal transport map $T$ from $\mu$ to $\nu$, unique
$\mu$-almost everywhere. -/
theorem exists_unique_mongeOptimalMap_of_strictConvexOn {p : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → ℝ} (hh : StrictConvexOn ℝ univ h)
    {μ ν : Measure (EuclideanSpace ℝ (Fin p))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_supp : IsCompact μ.support) (hν_supp : IsCompact ν.support)
    (hμ_ac : μ ≪ (volume : Measure (EuclideanSpace ℝ (Fin p)))) :
    ∃ T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p),
      Measurable T ∧
      IsMongeOptimalMap (fun z ↦ h (z.1 - z.2)) μ ν T ∧
      ∀ S, IsMongeOptimalMap (fun z ↦ h (z.1 - z.2)) μ ν S → S =ᵐ[μ] T := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin p)) := μ.support
  let L : Set (EuclideanSpace ℝ (Fin p)) := ν.support
  have hK_ne : K.Nonempty := μ.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hL_ne : L.Nonempty := ν.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  have : Nonempty L := hL_ne.to_subtype
  have hKL : IsCompact (K ×ˢ L) := hμ_supp.prod hν_supp
  have hh_cont : Continuous h := continuousOn_univ.mp (hh.convexOn.continuousOn isOpen_univ)
  have hc_cont : Continuous
      (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ h (z.1 - z.2)) :=
    hh_cont.comp (continuous_fst.sub continuous_snd)
  obtain ⟨z_min, _, hm_min⟩ := hKL.exists_isMinOn (hK_ne.prod hL_ne) hc_cont.continuousOn
  obtain ⟨z_max, _, hM_max⟩ := hKL.exists_isMaxOn (hK_ne.prod hL_ne) hc_cont.continuousOn
  let m₀ : ℝ := h (z_min.1 - z_min.2)
  let M : ℝ := max 0 (h (z_max.1 - z_max.2) - m₀)
  let h' : EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦ h z - m₀
  have hh' : StrictConvexOn ℝ univ h' := by
    refine ⟨convex_univ, fun x _ y _ hxy α β hα hβ hαβ ↦ ?_⟩
    have hlt := hh.2 (mem_univ x) (mem_univ y) hxy hα hβ hαβ
    dsimp only [h']; simp only [smul_eq_mul] at hlt ⊢
    linarith [show α * m₀ + β * m₀ = m₀ by linear_combination m₀ * hαβ]
  let c₀ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) → ℝ :=
    fun z ↦ max 0 (min M (h' (z.1 - z.2)))
  have hc₀_cont : Continuous c₀ :=
    continuous_const.max (continuous_const.min (hc_cont.sub continuous_const))
  have hc₀_nonneg : ∀ z, 0 ≤ c₀ z := fun _ ↦ le_max_left 0 _
  have hc₀_le : ∀ z, c₀ z ≤ M := fun _ ↦ max_le (le_max_left 0 _) (min_le_left M _)
  have hc₀_eq_on : ∀ z ∈ K ×ˢ L, c₀ z = h' (z.1 - z.2) := by
    intro z hz
    have h0 : 0 ≤ h' (z.1 - z.2) := sub_nonneg.mpr (hm_min hz)
    have hM : h' (z.1 - z.2) ≤ M := (sub_le_sub_right (hM_max hz) m₀).trans (le_max_right _ _)
    simp only [c₀, min_eq_right hM, max_eq_right h0]
  obtain ⟨π, φ, ψ, hcert, -, hψ_eq⟩ :=
    TauCeti.exists_isDualCertificate_of_continuous (μ := μ) (ν := ν) hc₀_cont hc₀_nonneg
      ⟨M, forall_mem_range.2 hc₀_le⟩
  have hfeas_c₀ : ∀ x y, φ x + ψ y ≤ c₀ (x, y) :=
    (TauCeti.dualFeasible_ofReal_iff hc₀_nonneg φ ψ).1 hcert.dualFeasible
  obtain ⟨Cψ, hψ_bdd⟩ := exists_bound_psi_of_dualFeasible hc₀_nonneg hc₀_le hfeas_c₀ hψ_eq
  have hh'_cont : Continuous h' := hh_cont.sub continuous_const
  let φ₁ : EuclideanSpace ℝ (Fin p) → ℝ := fun x ↦ ⨅ y : L, (h' (x - y) - ψ y)
  let Φ : EuclideanSpace ℝ (Fin p) → EReal := fun x ↦ (φ₁ x : EReal)
  let Ψ : EuclideanSpace ℝ (Fin p) → EReal := fun y ↦ if y ∈ L then (ψ y : EReal) else ⊥
  have hφ₁_le : ∀ x y, y ∈ L → φ₁ x + ψ y ≤ h' (x - y) := fun x y hy ↦ by
    have hle : φ₁ x ≤ h' (x - (⟨y, hy⟩ : L)) - ψ y :=
      ciInf_le (bddBelow_iInf_sub_on_compact hh'_cont hν_supp hL_ne hψ_bdd x) ⟨y, hy⟩
    linarith
  have hfeas_ΦΨ : ∀ x y, Φ x + Ψ y ≤ (h' (x - y) : EReal) := by
    intro x y
    dsimp only [Φ, Ψ]
    split_ifs with hy
    · rw [← EReal.coe_add, EReal.coe_le_coe_iff]; exact hφ₁_le x y hy
    · rw [EReal.add_bot]; exact bot_le
  have hφ_le_φ₁ : ∀ x ∈ K, φ x ≤ φ₁ x := fun x hx ↦ le_ciInf fun y ↦ by
    have hc : c₀ (x, y) = h' (x - y) := hc₀_eq_on (x, y) ⟨hx, y.2⟩
    linarith [hfeas_c₀ x y]
  have hπ_supp : ∀ᵐ z ∂π, z ∈ K ×ˢ L := by
    have hK0 : π (Prod.fst ⁻¹' Kᶜ) = 0 := by
      rw [← Measure.map_apply measurable_fst hμ_supp.isClosed.measurableSet.compl]
      exact hcert.toIsCoupling.fst_eq ▸ Measure.measure_compl_support
    have hL0 : π (Prod.snd ⁻¹' Lᶜ) = 0 := by
      rw [← Measure.map_apply measurable_snd hν_supp.isClosed.measurableSet.compl]
      exact hcert.toIsCoupling.snd_eq ▸ Measure.measure_compl_support
    exact (ae_iff.mpr hK0).and (ae_iff.mpr hL0)
  have hcon_ΦΨ : ∀ᵐ z ∂π, z ∈ TauCeti.contactSet (fun w ↦ h' (w.1 - w.2)) Φ Ψ := by
    filter_upwards [hcert.ae_mem_dualContactSet, hπ_supp] with z hz_con hz_KL
    have hc_eq : c₀ z = h' (z.1 - z.2) := hc₀_eq_on z hz_KL
    have hsum_c₀ : φ z.1 + ψ z.2 = c₀ z := by
      have htr := TauCeti.toReal_eq_of_mem_dualContactSet hz_con
      rw [ENNReal.toReal_ofReal (hc₀_nonneg z)] at htr
      exact htr.symm
    rw [TauCeti.mem_contactSet_iff]
    dsimp only [Φ, Ψ]
    split_ifs with hzL
    · rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
      linarith [hφ_le_φ₁ z.1 hz_KL.1, hφ₁_le z.1 z.2 hz_KL.2]
    · exact False.elim (hzL hz_KL.2)
  have hφ₁_lip : LocallyLipschitzOn univ φ₁ :=
    locallyLipschitzOn_iInf_sub_of_isCompact
      (by simpa only [interior_univ] using hh'.convexOn.locallyLipschitzOn_interior)
      hν_supp hL_ne hψ_bdd
  have hΦ_diff : ∀ᵐ x ∂μ,
      (∀ᶠ x' in 𝓝 x, Φ x' ≠ ⊥) ∧ DifferentiableAt ℝ (fun x' ↦ (Φ x').toReal) x := by
    have hvol : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin p))), DifferentiableAt ℝ φ₁ x := by
      filter_upwards [hφ₁_lip.ae_differentiableAt_of_mem isOpen_univ] with x hx
      exact hx (mem_univ x)
    filter_upwards [hμ_ac.ae_le hvol] with x hx
    exact ⟨.of_forall fun _ ↦ EReal.coe_ne_bot _, hx⟩
  have : IsFiniteMeasure π := hcert.toIsCoupling.isFiniteMeasure
  obtain ⟨T, hT_meas, hT_law, hπ_eq, -⟩ :=
    hcert.toIsCoupling.exists_graphPlan_of_ae_mem_contactSet_of_strictConvexOn
      hh' hfeas_ΦΨ hΦ_diff hcon_ΦΨ
  have hmap_supp : ∀ S : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p),
      IsTransportMap μ ν S → ∀ᵐ x ∂μ, (x, S x) ∈ K ×ˢ L := by
    intro S hS_law
    have hS_map : μ.map S = ν := hS_law.2
    have hL_ae : μ (S ⁻¹' Lᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hS_law.1 hν_supp.isClosed.measurableSet.compl,
        hS_map]
      exact Measure.measure_compl_support
    exact (ae_iff.mpr Measure.support_mem_ae).and (ae_iff.mpr hL_ae)
  have hT_law' : IsTransportMap μ ν T := isTransportMap_iff_hasLaw.mpr hT_law
  have hT_int : Integrable (fun x ↦ h (x - T x)) μ := by
    refine Integrable.of_bound
      (hh_cont.measurable.comp (measurable_id.sub hT_meas)).aestronglyMeasurable
      (max |m₀| |h (z_max.1 - z_max.2)|) ?_
    filter_upwards [hmap_supp T hT_law'] with x hxKL
    have hlo : m₀ ≤ h (x - T x) := hm_min hxKL
    have hhi : h (x - T x) ≤ h (z_max.1 - z_max.2) := hM_max hxKL
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le m₀, le_max_left |m₀| |h (z_max.1 - z_max.2)|],
      by linarith [le_abs_self (h (z_max.1 - z_max.2)), le_max_right |m₀| |h (z_max.1 - z_max.2)|]⟩
  have hdual_rel : ∀ S, IsTransportMap μ ν S → Integrable (fun x ↦ h (x - S x)) μ →
      Integrable (fun x ↦ φ x + ψ (S x)) μ ∧
        Integrable (fun x ↦ h (x - S x) - m₀) μ ∧
        ((fun x ↦ φ x + ψ (S x)) ≤ᵐ[μ] fun x ↦ h (x - S x) - m₀) ∧
        ∫ x, (φ x + ψ (S x)) ∂μ = (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν) ∧
        ∫ x, (h (x - S x) - m₀) ∂μ = mongeObjective (fun z ↦ h (z.1 - z.2)) μ S - m₀ := by
    intro S hS_law hS_int
    have hS_map : μ.map S = ν := hS_law.2
    have hψS_int : Integrable (fun x ↦ ψ (S x)) μ :=
      (integrable_map_measure (hS_map.symm ▸ hcert.integrable_right.aestronglyMeasurable)
        hS_law.1).mp (hS_map.symm ▸ hcert.integrable_right)
    have hψS_eq : ∫ x, ψ (S x) ∂μ = ∫ y, ψ y ∂ν := by
      rw [← integral_map hS_law.1 (hS_map.symm ▸ hcert.integrable_right.aestronglyMeasurable),
        hS_map]
    have hae_le : (fun x ↦ φ x + ψ (S x)) ≤ᵐ[μ] fun x ↦ h (x - S x) - m₀ := by
      filter_upwards [hmap_supp S hS_law] with x hxKL
      have h1 := hfeas_c₀ x (S x)
      rwa [hc₀_eq_on (x, S x) hxKL] at h1
    refine ⟨hcert.integrable_left.add hψS_int, hS_int.sub (integrable_const m₀), hae_le, ?_, ?_⟩
    · rw [integral_add hcert.integrable_left hψS_int, hψS_eq]
    · rw [integral_sub hS_int (integrable_const m₀), integral_const, probReal_univ, one_smul,
        mongeObjective_def]
  have hobj_ge : ∀ S, IsTransportMap μ ν S → Integrable (fun x ↦ h (x - S x)) μ →
      (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν) + m₀ ≤ mongeObjective (fun z ↦ h (z.1 - z.2)) μ S := by
    intro S hS_law hS_int
    obtain ⟨hsum_int, hsub_int, hae_le, hint_sum, hint_sub⟩ := hdual_rel S hS_law hS_int
    linarith [integral_mono_ae hsum_int hsub_int hae_le]
  have hT_obj_eq :
      (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν) + m₀ = mongeObjective (fun z ↦ h (z.1 - z.2)) μ T := by
    obtain ⟨_, _, _, hint_sum, hint_sub⟩ := hdual_rel T hT_law' hT_int
    have hT_c₀_con : ∀ᵐ x ∂μ,
        (x, T x) ∈ TauCeti.dualContactSet (fun z ↦ ENNReal.ofReal (c₀ z)) φ ψ := by
      have hcon := hcert.ae_mem_dualContactSet
      rw [hπ_eq] at hcon
      exact TauCeti.ae_of_ae_graphPlan hT_meas.aemeasurable hcon
    have hae_eq : (fun x ↦ φ x + ψ (T x)) =ᵐ[μ] fun x ↦ h (x - T x) - m₀ := by
      filter_upwards [hmap_supp T hT_law', hT_c₀_con] with x hxKL hxcon
      have htr := TauCeti.toReal_eq_of_mem_dualContactSet hxcon
      rw [ENNReal.toReal_ofReal (hc₀_nonneg (x, T x)), hc₀_eq_on (x, T x) hxKL] at htr
      exact htr.symm
    linarith [integral_congr_ae hae_eq]
  refine ⟨T, hT_meas, ⟨hT_law', hT_int, fun S hS_law hS_int ↦ ?_⟩, fun S hS_opt ↦ ?_⟩
  · exact hT_obj_eq ▸ hobj_ge S hS_law hS_int
  · rcases hS_opt with ⟨hS_law, hS_int, hS_min⟩
    have hS_le_T := hS_min T hT_law' hT_int
    have hT_le_S := hT_obj_eq ▸ hobj_ge S hS_law hS_int
    obtain ⟨hsum_int, hsub_int, hae_le, hint_sum, hint_sub⟩ := hdual_rel S hS_law hS_int
    have hae_eq := (integral_eq_iff_of_ae_le hsum_int hsub_int hae_le).mp (by linarith)
    let ψ₀ := hcert.integrable_right.aemeasurable.mk ψ
    have hψ_ae_ψ₀ : ψ =ᵐ[ν] ψ₀ := hcert.integrable_right.aemeasurable.ae_eq_mk
    have hP₀_meas : MeasurableSet
        {z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) |
          z.2 ∈ L ∧ φ₁ z.1 + ψ₀ z.2 = h' (z.1 - z.2)} :=
      (hν_supp.isClosed.measurableSet.preimage measurable_snd).inter
        (measurableSet_eq_fun
          (((continuousOn_univ.mp hφ₁_lip.continuousOn).measurable.comp measurable_fst).add
            (hcert.integrable_right.aemeasurable.measurable_mk.comp measurable_snd))
          (hh'_cont.measurable.comp (measurable_fst.sub measurable_snd)))
    have hP₀_ae_μ : ∀ᵐ x ∂μ, S x ∈ L ∧ φ₁ x + ψ₀ (S x) = h' (x - S x) := by
      filter_upwards [hmap_supp S hS_law, hae_eq,
        ae_of_ae_map hS_law.1 (hS_law.2 ▸ hψ_ae_ψ₀)] with x hxKL hxeq hψx
      exact ⟨hxKL.2, by linarith [hφ_le_φ₁ x hxKL.1, hφ₁_le x (S x) hxKL.2]⟩
    have hgraph_coupling : TauCeti.IsCoupling (TauCeti.graphPlan S μ) μ ν :=
      TauCeti.isCoupling_graphPlan (isTransportMap_iff_hasLaw.mp hS_law)
    have hcon_graph : ∀ᵐ z ∂TauCeti.graphPlan S μ,
        z ∈ TauCeti.contactSet (fun w ↦ h' (w.1 - w.2)) Φ Ψ := by
      filter_upwards [(TauCeti.ae_graphPlan_iff hS_law.1 hP₀_meas).2 hP₀_ae_μ,
        ae_of_ae_map measurable_snd.aemeasurable (hgraph_coupling.snd_eq ▸ hψ_ae_ψ₀)]
        with z ⟨hzL, hzeq⟩ hψz
      rw [TauCeti.mem_contactSet_iff]
      dsimp only [Φ, Ψ]
      split_ifs
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
      linarith
    have hgraph_eq : TauCeti.graphPlan S μ = TauCeti.graphPlan T μ := by
      rw [← hπ_eq]
      exact hgraph_coupling.eq_of_ae_mem_contactSet_of_strictConvexOn
        hcert.toIsCoupling hh' hfeas_ΦΨ hΦ_diff hcon_graph hcon_ΦΨ
    exact (TauCeti.graphPlan_eq_graphPlan_iff hS_law.1 hT_meas.aemeasurable).1 hgraph_eq

/-- Corollary matching the exact statement of Santambrogio (2015), Theorem 1.17
for $\mathcal{P}_2(\mathbb{R}^p)$ measures with compact supports and Lebesgue densities. -/
theorem santambrogio_thm1_17_mongeOptimalMap {p : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → ℝ} (hh : StrictConvexOn ℝ univ h)
    {μ ν : Measure (EuclideanSpace ℝ (Fin p))}
    (hμ_p2 : IsP2Measure μ) (hν_p2 : IsP2Measure ν)
    (hμ_supp : IsCompact μ.support) (hν_supp : IsCompact ν.support)
    (hμ_ac : μ ≪ (volume : Measure (EuclideanSpace ℝ (Fin p))))
    (hν_ac : ν ≪ (volume : Measure (EuclideanSpace ℝ (Fin p)))) :
    ∃ T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p),
      Measurable T ∧
      IsMongeOptimalMap (fun z ↦ h (z.1 - z.2)) μ ν T ∧
      ∀ S, IsMongeOptimalMap (fun z ↦ h (z.1 - z.2)) μ ν S → S =ᵐ[μ] T := by
  have _ := hμ_p2.2; have _ := hν_p2.2; have _ := hν_ac
  have : IsProbabilityMeasure μ := hμ_p2.1
  have : IsProbabilityMeasure ν := hν_p2.1
  exact exists_unique_mongeOptimalMap_of_strictConvexOn hh hμ_supp hν_supp hμ_ac

/-! ### Translation invariance and strict convexity of the equilibrium optimal control cost -/

private lemma optimalControlCost_le_of_sub_eq_of_mem_equilibriumSubspace {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hctrl : Matrix.IsControllable A B) (hL : SatisfiesRunningCostAssumption A L)
    {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d)}
    (hx₁ : x₁ ∈ equilibriumSubspace A) (hx₂ : x₂ ∈ equilibriumSubspace A)
    (hdiff : x₁ - y₁ = x₂ - y₂) :
    optimalControlCost A B L x₂ y₂ ≤ optimalControlCost A B L x₁ y₁ := by
  obtain ⟨γ₀, u₀, hopt₀, hcost₀⟩ := exists_isOptimalControlPair hctrl hL x₁ y₁
  obtain ⟨hadm₀, hint₀, _⟩ := isOptimalControlPair_iff.mp hopt₀
  obtain ⟨hu₀, hγ₀_duh, hγ₀_end⟩ := isAdmissiblePair_iff_duhamel.mp hadm₀
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ γ₀ t - x₁ + x₂
  have hduh_shift : ∀ t : ℝ,
      duhamelTrajectory A B x₁ u₀ t - x₁ + x₂ = duhamelTrajectory A B x₂ u₀ t := by
    intro t
    apply WithLp.ofLp_injective 2
    change (duhamelTrajectory A B x₁ u₀ t).ofLp - x₁.ofLp + x₂.ofLp =
      (duhamelTrajectory A B x₂ u₀ t).ofLp
    rw [ofLp_duhamelTrajectory, ofLp_duhamelTrajectory,
      exp_smul_mulVec_of_mem_equilibriumSubspace hx₁ t,
      exp_smul_mulVec_of_mem_equilibriumSubspace hx₂ t]
    abel
  have hadm : IsAdmissiblePair A B x₂ y₂ γ u₀ := by
    rw [isAdmissiblePair_iff_duhamel]
    refine ⟨hu₀, fun t ht ↦ ?_, ?_⟩
    · simp only [γ]; rw [hγ₀_duh t ht, hduh_shift t]
    · rw [← hduh_shift 1, hγ₀_end, show y₁ - x₁ + x₂ = y₂ - (x₁ - y₁ - (x₂ - y₂)) by abel,
        hdiff, sub_self, sub_zero]
  have hL_eq : ∀ t : ℝ, L (γ t, u₀ t) = L (γ₀ t, u₀ t) := fun t ↦ by
    rw [show γ t = γ₀ t + (x₂ - x₁) by simp only [γ]; abel, hL.2.2 _ (u₀ t),
      projEquilibriumOrth_add_of_mem (γ₀ t) (Submodule.sub_mem _ hx₂ hx₁),
      ← hL.2.2 (γ₀ t) (u₀ t)]
  calc
    optimalControlCost A B L x₂ y₂ ≤ trajectoryCost L γ u₀ :=
      optimalControlCost_le_trajectoryCost (bddBelow_optimalControlCost hL x₂ y₂) hadm
        (by simpa only [hL_eq] using hint₀)
    _ = trajectoryCost L γ₀ u₀ := by simp only [trajectoryCost_def, hL_eq]
    _ = optimalControlCost A B L x₁ y₁ := hcost₀.symm

/-- Translation invariance of the point-to-point optimal control cost along the equilibrium
subspace $E = \ker A$: whenever $x_1, x_2 \in E$ and $x_1 - y_1 = x_2 - y_2$,
$c(x_1, y_1) = c(x_2, y_2)$. -/
theorem optimalControlCost_eq_of_sub_eq_of_mem_equilibriumSubspace {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hctrl : Matrix.IsControllable A B) (hL : SatisfiesRunningCostAssumption A L)
    {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin d)}
    (hx₁ : x₁ ∈ equilibriumSubspace A) (hx₂ : x₂ ∈ equilibriumSubspace A)
    (hdiff : x₁ - y₁ = x₂ - y₂) :
    optimalControlCost A B L x₁ y₁ = optimalControlCost A B L x₂ y₂ :=
  le_antisymm
    (optimalControlCost_le_of_sub_eq_of_mem_equilibriumSubspace hctrl hL hx₂ hx₁ hdiff.symm)
    (optimalControlCost_le_of_sub_eq_of_mem_equilibriumSubspace hctrl hL hx₁ hx₂ hdiff)

/-- **Proposition 3.4**: under controllability of $(A, B)$ and
`SatisfiesRunningCostAssumption`, there exists a strictly convex function $h : E \to \mathbb{R}$
on the equilibrium subspace $E = \ker A$ such that $c(x, y) = h(x - y)$ for all $x, y \in E$. -/
theorem exists_strictConvexOn_equilibriumCost {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hctrl : Matrix.IsControllable A B) (hL : SatisfiesRunningCostAssumption A L) :
    ∃ h : equilibriumSubspace A → ℝ,
      StrictConvexOn ℝ univ h ∧
      ∀ x y : equilibriumSubspace A,
        optimalControlCost A B L (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) =
          h (x - y) := by
  let h : equilibriumSubspace A → ℝ := fun z ↦ optimalControlCost A B L z 0
  refine ⟨h, ⟨convex_univ, ?_⟩, fun x y ↦ ?_⟩
  · intro z₀ _ z₁ _ hz_ne α β hα hβ hαβ
    have hβ_eq : β = 1 - α := eq_sub_of_add_eq' hαβ
    subst hβ_eq
    have hα_lt : α < 1 := by linarith
    obtain ⟨γ₀, u₀, hopt₀, hcost₀⟩ := exists_isOptimalControlPair hctrl hL z₀ 0
    obtain ⟨γ₁, u₁, hopt₁, hcost₁⟩ := exists_isOptimalControlPair hctrl hL z₁ 0
    obtain ⟨hadm₀, hint₀, _⟩ := isOptimalControlPair_iff.mp hopt₀
    obtain ⟨hadm₁, hint₁, _⟩ := isOptimalControlPair_iff.mp hopt₁
    obtain ⟨lam, hlam, hconv_cost⟩ := trajectoryCost_convex_combination_le (B := B) hL
    obtain ⟨hint_α, hineq⟩ := hconv_cost hadm₀ hint₀ hadm₁ hint₁ ⟨hα, hα_lt⟩
    have hadm_α : IsAdmissiblePair A B
        ((α • z₀ + (1 - α) • z₁ : equilibriumSubspace A) : EuclideanSpace ℝ (Fin d)) 0
        (fun t ↦ α • γ₀ t + (1 - α) • γ₁ t) (α • u₀ + (1 - α) • u₁) := by
      have hadm_raw := hadm₀.smul_add_smul hadm₁ α (1 - α)
      have h0 : α • (0 : EuclideanSpace ℝ (Fin d)) + (1 - α) • 0 = 0 := by simp
      simpa only [Submodule.coe_add, Submodule.coe_smul, h0] using hadm_raw
    have hle_α : h (α • z₀ + (1 - α) • z₁) ≤
        trajectoryCost L (fun t ↦ α • γ₀ t + (1 - α) • γ₁ t) (α • u₀ + (1 - α) • u₁) :=
      optimalControlCost_le_trajectoryCost (bddBelow_optimalControlCost hL _ _) hadm_α hint_α
    have hint_pos : 0 < ∫ t in Ioc (0 : ℝ) 1, ‖u₀ t - u₁ t‖ ^ 2 := by
      by_contra hnot
      push Not at hnot
      have hu_sub : MemLp (u₀ - u₁) 2 (volume.restrict (Ioc 0 1)) :=
        (isAdmissiblePair_iff.mp hadm₀).2.1.sub (isAdmissiblePair_iff.mp hadm₁).2.1
      have hae_sq : (fun t ↦ ‖u₀ t - u₁ t‖ ^ 2) =ᵐ[volume.restrict (Ioc 0 1)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
          ((memLp_two_iff_integrable_sq_norm hu_sub.aestronglyMeasurable).mp hu_sub)).mp
          (le_antisymm hnot (integral_nonneg fun _ ↦ sq_nonneg _))
      have hu_ae : u₀ =ᵐ[volume.restrict (Ioc 0 1)] u₁ :=
        hae_sq.mono fun _ ht ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))
      have heq_ofLp : (z₀ : EuclideanSpace ℝ (Fin d)).ofLp =
          (z₁ : EuclideanSpace ℝ (Fin d)).ofLp := by
        have h0' := endpoint_eq_of_isAdmissiblePair hadm₀
        have h1' := endpoint_eq_of_isAdmissiblePair hadm₁
        rw [show NormedSpace.exp A *ᵥ (z₀ : EuclideanSpace ℝ (Fin d)).ofLp =
              (z₀ : EuclideanSpace ℝ (Fin d)).ofLp by
            simpa using exp_smul_mulVec_of_mem_equilibriumSubspace z₀.2 1] at h0'
        rw [show NormedSpace.exp A *ᵥ (z₁ : EuclideanSpace ℝ (Fin d)).ofLp =
              (z₁ : EuclideanSpace ℝ (Fin d)).ofLp by
            simpa using exp_smul_mulVec_of_mem_equilibriumSubspace z₁.2 1] at h1'
        have hint_ae : (∫ s in (0 : ℝ)..1,
            NormedSpace.exp ((1 - s) • A) *ᵥ (B *ᵥ (u₀ s).ofLp)) =
            ∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 - s) • A) *ᵥ (B *ᵥ (u₁ s).ofLp) := by
          have hcongr := duhamelTrajectory_congr_ae A B 0 hu_ae 1 (right_mem_Icc.mpr zero_le_one)
          simpa [ofLp_duhamelTrajectory] using congrArg WithLp.ofLp hcongr
        rw [hint_ae] at h0'
        exact add_right_cancel (h0'.symm.trans h1')
      exact hz_ne (Subtype.ext (WithLp.ofLp_injective 2 heq_ofLp))
    simp only [h, smul_eq_mul, hcost₀, hcost₁] at hle_α hineq ⊢
    linarith [mul_pos (show 0 < α * (1 - α) * lam / 2 by positivity) hint_pos]
  · exact optimalControlCost_eq_of_sub_eq_of_mem_equilibriumSubspace hctrl hL
      x.2 (x - y).2 (by simp)

/-! ### Main theorem: existence and uniqueness of Monge optimal maps over equilibrium measures -/

/-- **Main Theorem 3.5**: for a controllable LTI system $(A, B)$, running
cost $L$ satisfying `SatisfiesRunningCostAssumption`, a linear equivalence
$R : E \xrightarrow{\sim} \mathbb{R}^p$, and equilibrium measures
$\mu, \nu \in \mathcal{P}_2^{\mathrm{eq}}(\mathbb{R}^d)$ whose projected pushforwards
$\tilde{\mu} = R_\#(P_E)_\#\mu$ and $\tilde{\nu} = R_\#(P_E)_\#\nu$ have compact supports with
$\tilde{\mu} \ll \mathrm{Leb}$, there exists a measurable Monge optimal transport map $T$ from
$\mu$ to $\nu$ for the optimal control cost
$c(x, y) = \inf_{(\gamma, u)} \int_0^1 L(\gamma, u)\,dt$, unique $\mu$-almost everywhere. -/
theorem exists_unique_mongeOptimalMap_equilibrium {d m p : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hctrl : Matrix.IsControllable A B) (hL : SatisfiesRunningCostAssumption A L)
    (R : equilibriumSubspace A ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsEquilibriumMeasure A μ) (hν : IsEquilibriumMeasure A ν)
    (hμ_proj_supp : IsCompact (pushforwardMeasure
      (fun x ↦ R ⟨projEquilibrium A x, projEquilibrium_mem A x⟩) μ).support)
    (hν_proj_supp : IsCompact (pushforwardMeasure
      (fun x ↦ R ⟨projEquilibrium A x, projEquilibrium_mem A x⟩) ν).support)
    (hμ_proj_ac : pushforwardMeasure
      (fun x ↦ R ⟨projEquilibrium A x, projEquilibrium_mem A x⟩) μ ≪
      (volume : Measure (EuclideanSpace ℝ (Fin p)))) :
    ∃ T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Measurable T ∧
      IsMongeOptimalMap (fun z ↦ optimalControlCost A B L z.1 z.2) μ ν T ∧
      ∀ S, IsMongeOptimalMap (fun z ↦ optimalControlCost A B L z.1 z.2) μ ν S → S =ᵐ[μ] T := by
  let Φ_R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) :=
    fun x ↦ R ⟨projEquilibrium A x, projEquilibrium_mem A x⟩
  let Ψ_R : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ ((R.symm z : equilibriumSubspace A) : EuclideanSpace ℝ (Fin d))
  have hΦ_meas : Measurable Φ_R :=
    (R.toContinuousLinearEquiv.continuous.comp
      ((projEquilibrium A).continuous.subtype_mk (projEquilibrium_mem A))).measurable
  have hΨ_meas : Measurable Ψ_R :=
    (continuous_subtype_val.comp R.symm.toContinuousLinearEquiv.continuous).measurable
  have hΦΨ : ∀ z, Φ_R (Ψ_R z) = z := fun z ↦ by
    have hproj : (⟨projEquilibrium A (Ψ_R z), projEquilibrium_mem A (Ψ_R z)⟩ :
        equilibriumSubspace A) = R.symm z :=
      Subtype.ext (projEquilibrium_eq_self_of_mem (R.symm z).2)
    simp only [Φ_R, hproj, LinearEquiv.apply_symm_apply]
  have hΨΦ_of_mem : ∀ {x}, x ∈ equilibriumSubspace A → Ψ_R (Φ_R x) = x := fun {x} hx ↦ by
    have hproj : (⟨projEquilibrium A x, projEquilibrium_mem A x⟩ :
        equilibriumSubspace A) = ⟨x, hx⟩ :=
      Subtype.ext (projEquilibrium_eq_self_of_mem hx)
    simp only [Ψ_R, Φ_R, hproj, LinearEquiv.symm_apply_apply]
  obtain ⟨h, hh_strict, hc_eq_h⟩ := exists_strictConvexOn_equilibriumCost hctrl hL
  let h_proj : EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦ h (R.symm z)
  have hh_proj_strict : StrictConvexOn ℝ univ h_proj := by
    refine ⟨convex_univ, fun x _ y _ hxy α β hα hβ hαβ ↦ ?_⟩
    have hlt := hh_strict.2 (mem_univ (R.symm x)) (mem_univ (R.symm y))
      (fun heq ↦ hxy (R.symm.injective heq)) hα hβ hαβ
    simpa only [h_proj, map_add, map_smul] using hlt
  let μ_proj := pushforwardMeasure Φ_R μ
  let ν_proj := pushforwardMeasure Φ_R ν
  have : IsProbabilityMeasure μ := hμ.1.1
  have : IsProbabilityMeasure ν := hν.1.1
  have : IsProbabilityMeasure μ_proj :=
    ⟨by simp [μ_proj, pushforwardMeasure_def, Measure.map_apply hΦ_meas MeasurableSet.univ]⟩
  have : IsProbabilityMeasure ν_proj :=
    ⟨by simp [ν_proj, pushforwardMeasure_def, Measure.map_apply hΦ_meas MeasurableSet.univ]⟩
  obtain ⟨T_proj, hT_proj_meas, hT_proj_opt, hT_proj_uniq⟩ :=
    exists_unique_mongeOptimalMap_of_strictConvexOn hh_proj_strict hμ_proj_supp hν_proj_supp
      hμ_proj_ac
  have hcost_bridge : ∀ {x y : EuclideanSpace ℝ (Fin d)},
      x ∈ equilibriumSubspace A → y ∈ equilibriumSubspace A →
      optimalControlCost A B L x y = h_proj (Φ_R x - Φ_R y) := by
    intro x y hx hy
    have hRx : Φ_R x = R ⟨x, hx⟩ := congrArg R (Subtype.ext (projEquilibrium_eq_self_of_mem hx))
    have hRy : Φ_R y = R ⟨y, hy⟩ := congrArg R (Subtype.ext (projEquilibrium_eq_self_of_mem hy))
    rw [hc_eq_h ⟨x, hx⟩ ⟨y, hy⟩]
    simp only [h_proj, hRx, hRy, ← map_sub, LinearEquiv.symm_apply_apply]
  have hmap_back : ∀ {ρ : Measure (EuclideanSpace ℝ (Fin d))},
      IsEquilibriumMeasure A ρ → (ρ.map Φ_R).map Ψ_R = ρ := by
    intro ρ hρ
    rw [Measure.map_map hΨ_meas hΦ_meas]
    have hae_id : (Ψ_R ∘ Φ_R) =ᵐ[ρ] id := by
      filter_upwards [ae_mem_equilibriumSubspace_of_isEquilibriumMeasure hρ] with x hx
      exact hΨΦ_of_mem hx
    rw [Measure.map_congr hae_id, Measure.map_id]
  have hμ_proj_map_Ψ : μ_proj.map Ψ_R = μ := hmap_back hμ
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ Ψ_R (T_proj (Φ_R x))
  have hT_meas : Measurable T := hΨ_meas.comp (hT_proj_meas.comp hΦ_meas)
  have hT_law : IsTransportMap μ ν T := by
    refine ⟨hT_meas.aemeasurable, ?_⟩
    rw [pushforwardMeasure_def, show T = Ψ_R ∘ (T_proj ∘ Φ_R) from rfl,
      ← Measure.map_map hΨ_meas (hT_proj_meas.comp hΦ_meas), ← Measure.map_map hT_proj_meas hΦ_meas]
    change (μ_proj.map T_proj).map Ψ_R = ν
    rw [show μ_proj.map T_proj = ν_proj from hT_proj_opt.1.2]
    exact hmap_back hν
  have hae_T_cost : (fun x ↦ optimalControlCost A B L x (T x)) =ᵐ[μ]
      fun x ↦ h_proj (Φ_R x - T_proj (Φ_R x)) := by
    filter_upwards [ae_mem_equilibriumSubspace_of_isEquilibriumMeasure hμ] with x hx
    rw [hcost_bridge hx (R.symm (T_proj (Φ_R x))).2]
    change h_proj (Φ_R x - Φ_R (Ψ_R (T_proj (Φ_R x)))) = h_proj (Φ_R x - T_proj (Φ_R x))
    rw [hΦΨ]
  have hT_int : Integrable (fun x ↦ optimalControlCost A B L x (T x)) μ :=
    ((integrable_map_measure hT_proj_opt.2.1.aestronglyMeasurable
      hΦ_meas.aemeasurable).mp hT_proj_opt.2.1).congr hae_T_cost.symm
  have hT_obj : mongeObjective (fun z ↦ optimalControlCost A B L z.1 z.2) μ T =
      mongeObjective (fun z ↦ h_proj (z.1 - z.2)) μ_proj T_proj := by
    have hT_proj_aem : AEStronglyMeasurable (fun z ↦ h_proj (z - T_proj z)) (μ.map Φ_R) :=
      hT_proj_opt.2.1.aestronglyMeasurable
    change ∫ x, optimalControlCost A B L x (T x) ∂μ = ∫ z, h_proj (z - T_proj z) ∂(μ.map Φ_R)
    rw [integral_map hΦ_meas.aemeasurable hT_proj_aem]
    exact integral_congr_ae hae_T_cost
  have hpush_S : ∀ S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      IsTransportMap μ ν S → Integrable (fun x ↦ optimalControlCost A B L x (S x)) μ →
      IsTransportMap μ_proj ν_proj (fun z ↦ Φ_R (S (Ψ_R z))) ∧
        Integrable (fun z ↦ h_proj (z - Φ_R (S (Ψ_R z)))) μ_proj ∧
        mongeObjective (fun z ↦ optimalControlCost A B L z.1 z.2) μ S =
          mongeObjective (fun z ↦ h_proj (z.1 - z.2)) μ_proj (fun z ↦ Φ_R (S (Ψ_R z))) := by
    intro S hS_law hS_int
    have hS_map : μ.map S = ν := hS_law.2
    have hS_aem_map : AEMeasurable S (μ_proj.map Ψ_R) := hμ_proj_map_Ψ.symm ▸ hS_law.1
    have hS_proj_aem : AEMeasurable (fun z ↦ Φ_R (S (Ψ_R z))) μ_proj :=
      hΦ_meas.comp_aemeasurable (hS_aem_map.comp_aemeasurable' hΨ_meas.aemeasurable)
    have hS_proj_law : IsTransportMap μ_proj ν_proj (fun z ↦ Φ_R (S (Ψ_R z))) := by
      refine ⟨hS_proj_aem, ?_⟩
      have hcomp : (fun z ↦ Φ_R (S (Ψ_R z))) = (Φ_R ∘ S) ∘ Ψ_R := rfl
      rw [pushforwardMeasure_def, hcomp, ← AEMeasurable.map_map_of_aemeasurable
        (hΦ_meas.comp_aemeasurable hS_aem_map) hΨ_meas.aemeasurable,
        hμ_proj_map_Ψ, ← AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable hS_law.1,
        hS_map]
      rfl
    have hS_int_aem : AEStronglyMeasurable (fun x ↦ optimalControlCost A B L x (S x))
        (μ_proj.map Ψ_R) := hμ_proj_map_Ψ.symm ▸ hS_int.aestronglyMeasurable
    have hae_S_mem : ∀ᵐ x ∂μ, S x ∈ equilibriumSubspace A :=
      ae_of_ae_map hS_law.1 (hS_map ▸ ae_mem_equilibriumSubspace_of_isEquilibriumMeasure hν)
    have hae_cost_eq : (fun z ↦ optimalControlCost A B L (Ψ_R z) (S (Ψ_R z))) =ᵐ[μ_proj]
        fun z ↦ h_proj (z - Φ_R (S (Ψ_R z))) := by
      filter_upwards [ae_of_ae_map hΨ_meas.aemeasurable
        (hμ_proj_map_Ψ.symm ▸ hae_S_mem)] with z hzS
      rw [hcost_bridge (R.symm z).2 hzS, hΦΨ z]
    refine ⟨hS_proj_law,
      ((integrable_map_measure hS_int_aem hΨ_meas.aemeasurable).mp
        (hμ_proj_map_Ψ.symm ▸ hS_int)).congr hae_cost_eq, ?_⟩
    rw [mongeObjective_def, mongeObjective_def, ← integral_congr_ae hae_cost_eq,
      ← integral_map hΨ_meas.aemeasurable hS_int_aem, hμ_proj_map_Ψ]
  refine ⟨T, hT_meas, ⟨hT_law, hT_int, fun S hS_law hS_int ↦ ?_⟩, fun S hS_opt ↦ ?_⟩
  · obtain ⟨hS_proj_law, hS_proj_int, hS_obj_eq⟩ := hpush_S S hS_law hS_int
    rw [hT_obj, hS_obj_eq]
    exact hT_proj_opt.2.2 _ hS_proj_law hS_proj_int
  · rcases hS_opt with ⟨hS_law, hS_int, hS_min⟩
    have hS_map : μ.map S = ν := hS_law.2
    obtain ⟨hS_proj_law, hS_proj_int, hS_obj_eq⟩ := hpush_S S hS_law hS_int
    have hS_proj_ae_T_proj : (fun z ↦ Φ_R (S (Ψ_R z))) =ᵐ[μ_proj] T_proj :=
      hT_proj_uniq _ ⟨hS_proj_law, hS_proj_int, fun R' hR'_law hR'_int ↦ by
        linarith [hS_obj_eq, hS_min T hT_law hT_int, hT_obj,
          hT_proj_opt.2.2 R' hR'_law hR'_int]⟩
    let S_proj₀ := hS_proj_law.1.mk (fun z ↦ Φ_R (S (Ψ_R z)))
    have hS_proj_ae_S_proj₀ : (fun z ↦ Φ_R (S (Ψ_R z))) =ᵐ[μ_proj] S_proj₀ :=
      hS_proj_law.1.ae_eq_mk
    filter_upwards [ae_mem_equilibriumSubspace_of_isEquilibriumMeasure hμ,
      ae_of_ae_map hS_law.1 (hS_map ▸ ae_mem_equilibriumSubspace_of_isEquilibriumMeasure hν),
      ae_of_ae_map hΦ_meas.aemeasurable hS_proj_ae_S_proj₀,
      ae_of_ae_map hΦ_meas.aemeasurable
        (hS_proj_ae_S_proj₀.symm.trans hS_proj_ae_T_proj)] with x hx hxS hS_proj_x hT_proj_x
    have heq : Φ_R (S x) = T_proj (Φ_R x) := by
      nth_rw 1 [← hΨΦ_of_mem hx]
      rw [hS_proj_x, hT_proj_x]
    exact (hΨΦ_of_mem hxS).symm.trans (congrArg Ψ_R heq)

end Papers.arxiv_2312_10197
