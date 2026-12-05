module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique G. Alvarado, Louisa Catalano, Tomás
   Merchán, Lisa Naples, "Asymptotics of maximum distance minimizers", arXiv:2309.08055,
   https://arxiv.org/abs/2309.08055, DOI: https://doi.org/10.1007/s10231-026-01702-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.OneLipschitzContent
public import PaperLib.Topology.MetricSpace.HausdorffLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Topology.MetricSpace.Arclength.Basic
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Core Definitions and Elementary Measure Bounds for Maximum Distance Minimizers

This module formalizes the foundational definitions, monotonicity and scaling APIs, parameterized
variation counterparts, Hölder and bi-Hölder curve classes, dyadic scale functions, and elementary
diameter lower bounds for the Maximum Distance Problem (MDP) in `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `Papers.arxiv_2309_08055.IsRectifiableCurve`: nonempty compact connected subsets of `ℝⁿ` with
  finite `1`-dimensional Hausdorff measure `μH[1] Γ < ⊤`.
- `Papers.arxiv_2309_08055.mdpAdmissible`, `Papers.arxiv_2309_08055.mdpInfimum`,
  `Papers.arxiv_2309_08055.IsMaxDistMinimizer`: admissible rectifiable curves covering `E` within
  closed radius `r` (`Metric.cthickening r Γ`), the MDP infimum `Λ(E, r)`, and `r`-maximum distance
  minimizers `Γ*_r`.
- `Papers.arxiv_2309_08055.atspInfimum`: the Analyst's Traveling Salesman Problem infimum over
  rectifiable curves containing `E`.
- `Papers.arxiv_2309_08055.curveLength`, `Papers.arxiv_2309_08055.IsLipschitzCurve`,
  `Papers.arxiv_2309_08055.paramMdpInfimum`: parameterized curve length `ℓ(γ)` via total
  variation on `[0, 1]`, Lipschitz curves on `[0, 1]`, and parameterized MDP infimum `Λ̂(E, r)`.
- `Papers.arxiv_2309_08055.IsHolderCurveWith`, `Papers.arxiv_2309_08055.IsBiHolderCurveWith`,
  `Papers.arxiv_2309_08055.appropriateScale`: `α`-Hölder curves, `(α, β)`-bi-Hölder curves on
  `[0, 1]`, and the `r`-appropriate scale `k_η(r) = -log_{2^η}(r)`.
- `Papers.arxiv_2309_08055.isMaxDistMinimizer_segment_union_closedBall`,
  `Papers.arxiv_2309_08055.diam_le_mdpInfimum_cthickening`,
  `Papers.arxiv_2309_08055.sub_two_mul_le_mdpInfimum`: optimality of `[a, b]` for two closed
  `r`-balls and resulting diameter lower bounds for `Λ(B(E, r), r)` and `Λ(E, r)`.

## Source correspondence

Formalizes definitions and elementary bounds from `arXiv:2309.08055`
(`AsymptoticsPaper.tex`):
- Section 1 (`\label{sec: intro}`, lines 315–338):
  `IsRectifiableCurve`, `mdpAdmissible`, `mdpInfimum`, `IsMaxDistMinimizer`,
  `cthickening_eq_setOf_infDist_le`, `cthickening_eq_setOf_exists_dist_le`,
  `subset_cthickening_iff_directedHausdorffDist_le`.
- Section 2 (`\label{sec: MDP_ATP}`, lines 421–448): `atspInfimum`,
  `mdpInfimum_cthickening_antitone`, `mdpInfimum_cthickening_le_atspInfimum`,
  `mdpInfimum_le_atspInfimum`, `IsMaxDistMinimizer.image_closedBallProj`.
- Section 3 (`\label{sec: MDP Holder}`, lines 490–501): `IsHolderCurveWith`,
  `IsBiHolderCurveWith`, `IsBiHolderCurveWith.alpha_le_one`.
- Section 3.1 (`\label{lem: minimizerof2balls}`, lines 534–563) and
  `\label{rem:general case B(E,r) to E}` (lines 820–823):
  `isMaxDistMinimizer_segment_union_closedBall`,
  `isMaxDistMinimizer_segment_union_closedBall_fin_one`,
  `mdpInfimum_union_closedBall`, `diam_le_mdpInfimum_cthickening`,
  `sub_two_mul_le_mdpInfimum`, `half_diam_le_mdpInfimum`.
- Section 3 (`\label{parameterized MDP}`, lines 714–740): `curveLength`, `IsLipschitzCurve`,
  `paramMdpInfimum`, `appropriateScale`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_08055

open Set Metric MeasureTheory MeasureTheory.Measure Bornology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

/-! ### Closed `r`-neighborhoods, Hausdorff excess, and ball projection -/

/-- For a nonempty set `A ⊆ ℝⁿ` and `0 ≤ r`, the closed `r`-thickening `Metric.cthickening r A`
coincides with `{x | Metric.infDist x A ≤ r}`. -/
theorem cthickening_eq_setOf_infDist_le {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    Metric.cthickening r A = {x | Metric.infDist x A ≤ r} := by
  ext x
  exact TauCeti.mem_cthickening_iff_infDist_le hA hr

/-- For a compact set `A ⊆ ℝⁿ` and `0 ≤ r`, the closed `r`-thickening `Metric.cthickening r A`
coincides with `{x | ∃ y ∈ A, dist x y ≤ r}`. -/
theorem cthickening_eq_setOf_exists_dist_le {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsCompact A) {r : ℝ} (hr : 0 ≤ r) :
    Metric.cthickening r A = {x | ∃ y ∈ A, dist x y ≤ r} := by
  ext x
  simp [hA.cthickening_eq_biUnion_closedBall hr, Metric.mem_closedBall]

private theorem preimage_inv_smul_eq {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦ c⁻¹ • x) ⁻¹' S = c • S := by
  ext x
  simp only [mem_preimage, Set.mem_smul_set]
  exact ⟨fun hx ↦ ⟨c⁻¹ • x, hx, smul_inv_smul₀ hc x⟩,
    fun ⟨y, hy, hxy⟩ ↦ hxy ▸ (inv_smul_smul₀ hc y).symm ▸ hy⟩

private theorem cthickening_smul_subset {n : ℕ} {c : ℝ} (hc : 0 < c) (r : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    Metric.cthickening (c * r) (c • E) ⊆ c • Metric.cthickening r E := by
  have hc0 : c ≠ 0 := hc.ne'
  have hlip : LipschitzWith ‖c⁻¹‖₊ (fun x : EuclideanSpace ℝ (Fin n) ↦ c⁻¹ • x) :=
    lipschitzWith_smul c⁻¹
  have hsub := hlip.cthickening_preimage_subset_preimage_cthickening (R := r) E
  rw [preimage_inv_smul_eq hc0, preimage_inv_smul_eq hc0] at hsub
  have hrad : r / (‖c⁻¹‖₊ : ℝ) = c * r := by
    rw [coe_nnNorm, norm_inv, Real.norm_of_nonneg hc.le, div_inv_eq_mul, mul_comm]
  rwa [hrad] at hsub

/-- Positive scalar dilation commutes with `Metric.cthickening` on `ℝⁿ`. -/
theorem cthickening_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (r : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    Metric.cthickening (c * r) (c • E) = c • Metric.cthickening r E := by
  have hc0 : c ≠ 0 := hc.ne'
  refine Subset.antisymm (cthickening_smul_subset hc r E) ?_
  have hsub := smul_set_mono (a := c)
    (cthickening_smul_subset (inv_pos.mpr hc) (c * r) (c • E))
  rwa [inv_mul_cancel_left₀ hc0, inv_smul_smul₀ hc0, smul_inv_smul₀ hc0] at hsub

/-- Isometric equivalences commute with `Metric.cthickening`. -/
theorem cthickening_image_isometryEquiv {n m : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    Metric.cthickening r (e '' E) = e '' Metric.cthickening r E := by
  have h1 : ∀ {k l : ℕ} (f : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin l))
      (S : Set (EuclideanSpace ℝ (Fin k))),
      Metric.cthickening r (f '' S) ⊆ f '' Metric.cthickening r S := by
    intro k l f S
    have hpre : ∀ T : Set (EuclideanSpace ℝ (Fin k)), f.symm ⁻¹' T = f '' T := by
      intro T; ext z; constructor
      · exact fun hz ↦ ⟨f.symm z, hz, f.apply_symm_apply z⟩
      · rintro ⟨x, hx, rfl⟩; change f.symm (f x) ∈ T; rwa [f.symm_apply_apply]
    have hsub := f.symm.isometry.lipschitzWith.cthickening_preimage_subset_preimage_cthickening
      (R := r) S
    rwa [hpre, hpre, NNReal.coe_one, div_one] at hsub
  refine Subset.antisymm (h1 e E) ?_
  have hsymm : e.symm '' (e '' E) = E := by
    ext x; exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzx⟩ ↦ hzx ▸ (e.symm_apply_apply z).symm ▸ hz,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  have himg : ∀ T : Set (EuclideanSpace ℝ (Fin m)), e '' (e.symm '' T) = T := by
    intro T; ext y; exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzy⟩ ↦ hzy ▸ (e.apply_symm_apply z).symm ▸ hz,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  calc
    e '' Metric.cthickening r E
      = e '' Metric.cthickening r (e.symm '' (e '' E)) := by rw [hsymm]
    _ ⊆ e '' (e.symm '' Metric.cthickening r (e '' E)) := image_mono (h1 e.symm (e '' E))
    _ = Metric.cthickening r (e '' E) := himg _

/-- In `ℝⁿ`, if `0 ≤ r₁ ≤ r₂` and `Metric.cthickening r₁ E ⊆ Metric.cthickening r₁ Γ`, then
`Metric.cthickening r₂ E ⊆ Metric.cthickening r₂ Γ`. -/
theorem cthickening_subset_cthickening_of_le {n : ℕ}
    {E Γ : Set (EuclideanSpace ℝ (Fin n))} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hsub : Metric.cthickening r₁ E ⊆ Metric.cthickening r₁ Γ) :
    Metric.cthickening r₂ E ⊆ Metric.cthickening r₂ Γ := by
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · simp
  have hΓne : Γ.Nonempty := by
    rcases hEne with ⟨e₀, he₀⟩
    have hmem : e₀ ∈ Metric.cthickening r₁ Γ := hsub (self_subset_cthickening E he₀)
    by_contra hΓ
    rw [not_nonempty_iff_eq_empty] at hΓ
    simp [hΓ] at hmem
  intro y hy
  have hr₂ : 0 ≤ r₂ := hr₁.trans hr
  rw [TauCeti.mem_cthickening_iff_infDist_le hEne hr₂] at hy
  rw [TauCeti.mem_cthickening_iff_infDist_le hΓne hr₂]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt : infDist y E < r₂ + ε := hy.trans_lt (lt_add_of_pos_right r₂ hε)
  obtain ⟨e, he, hye⟩ := (infDist_lt_iff hEne).mp hlt
  rcases le_or_gt (dist y e) r₁ with hle | hgt
  · have hy₁ : y ∈ Metric.cthickening r₁ Γ := hsub (mem_cthickening_of_dist_le y e r₁ E he hle)
    exact ((TauCeti.mem_cthickening_iff_infDist_le hΓne hr₁).mp hy₁).trans_lt
      (hr.trans_lt (lt_add_of_pos_right r₂ hε))
  · have hdpos : 0 < dist y e := hr₁.trans_lt hgt
    let t : ℝ := r₁ / dist y e
    let z : EuclideanSpace ℝ (Fin n) := e + t • (y - e)
    have ht_nonneg : 0 ≤ t := div_nonneg hr₁ hdpos.le
    have ht_lt_one : t < 1 := (div_lt_one hdpos).mpr hgt
    have hze : dist z e = r₁ := by
      rw [dist_eq_norm, show z - e = t • (y - e) by simp [z], norm_smul,
        Real.norm_of_nonneg ht_nonneg, ← dist_eq_norm, div_mul_cancel₀ r₁ hdpos.ne']
    have hzΓ : infDist z Γ ≤ r₁ :=
      (TauCeti.mem_cthickening_iff_infDist_le hΓne hr₁).mp
        (hsub (mem_cthickening_of_dist_le z e r₁ E he hze.le))
    have hyz : dist y z = dist y e - r₁ := by
      have hsub_eq : y - z = (1 - t) • (y - e) := by
        simp only [z, sub_smul, one_smul]
        abel
      rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_lt_one.le),
        ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ r₁ hdpos.ne']
    calc
      infDist y Γ ≤ infDist z Γ + dist y z := infDist_le_infDist_add_dist
      _ ≤ r₁ + (dist y e - r₁) := add_le_add hzΓ hyz.le
      _ = dist y e := by ring
      _ < r₂ + ε := hye

/-- If `E ⊆ Metric.cthickening r Γ` with `Γ` nonempty and `0 ≤ r`, then the directed Hausdorff
excess `Metric.directedHausdorffDist E Γ` is at most `r`. -/
theorem directedHausdorffDist_le_of_subset_cthickening {n : ℕ}
    {E Γ : Set (EuclideanSpace ℝ (Fin n))} (hΓ : Γ.Nonempty) {r : ℝ} (hr : 0 ≤ r)
    (hsub : E ⊆ Metric.cthickening r Γ) :
    Metric.directedHausdorffDist E Γ ≤ r := by
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · simpa using hr
  · rw [Metric.directedHausdorffDist_def]
    refine csSup_le (hEne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (TauCeti.mem_cthickening_iff_infDist_le hΓ hr).mp (hsub hx)

/-- For bounded `E ⊆ ℝⁿ`, nonempty `Γ ⊆ ℝⁿ`, and `0 ≤ r`, inclusion `E ⊆ Metric.cthickening r Γ`
is equivalent to `Metric.directedHausdorffDist E Γ ≤ r`. -/
theorem subset_cthickening_iff_directedHausdorffDist_le {n : ℕ}
    {E Γ : Set (EuclideanSpace ℝ (Fin n))} (hE : IsBounded E) (hΓ : Γ.Nonempty) {r : ℝ}
    (hr : 0 ≤ r) :
    E ⊆ Metric.cthickening r Γ ↔ Metric.directedHausdorffDist E Γ ≤ r := by
  refine ⟨directedHausdorffDist_le_of_subset_cthickening hΓ hr, fun hle x hx ↦ ?_⟩
  rw [TauCeti.mem_cthickening_iff_infDist_le hΓ hr]
  have hbdd : BddAbove ((fun z ↦ infDist z Γ) '' E) := by
    rcases hΓ with ⟨p, hp⟩
    obtain ⟨R, hR⟩ := hE.subset_closedBall p
    refine ⟨max R 0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (infDist_le_dist_of_mem hp).trans ((mem_closedBall.mp (hR hz)).trans (le_max_left R 0))
  exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans hle

/-- For nonempty `E ⊆ ℝⁿ` and `0 ≤ r`, the directed Hausdorff excess from `Metric.cthickening r E`
to `E` is at most `r`. -/
theorem directedHausdorffDist_cthickening_le {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : E.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    Metric.directedHausdorffDist (Metric.cthickening r E) E ≤ r :=
  directedHausdorffDist_le_of_subset_cthickening hE hr Subset.rfl

/-- Nearest-point projection `MeasureTheory.closedBallProj c R` onto a closed ball of nonnegative
radius `R` in a real inner product space is `1`-Lipschitz. -/
theorem lipschitzWith_closedBallProj {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : V) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (MeasureTheory.closedBallProj c R) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq := MeasureTheory.norm_sq_closedBallProj_sub_le_inner (c₀ := c) hR y z
  have hcs := real_inner_le_norm (y - z)
    (MeasureTheory.closedBallProj c R y - MeasureTheory.closedBallProj c R z)
  have h0 : 0 ≤ ‖MeasureTheory.closedBallProj c R y - MeasureTheory.closedBallProj c R z‖ :=
    norm_nonneg _
  nlinarith [norm_nonneg (y - z)]

/-! ### Rectifiable curves -/

/-- A subset `Γ ⊆ ℝⁿ` is a rectifiable curve (continuum of finite length) if it is nonempty,
compact, connected, and has finite `1`-dimensional Hausdorff measure `μH[1] Γ < ⊤`. -/
def IsRectifiableCurve {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Γ.Nonempty ∧ IsCompact Γ ∧ IsConnected Γ ∧ μH[1] Γ < ⊤

/-- Definitional unfolding of `IsRectifiableCurve`. -/
theorem isRectifiableCurve_def {n : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin n))) :
    IsRectifiableCurve Γ = (Γ.Nonempty ∧ IsCompact Γ ∧ IsConnected Γ ∧ μH[1] Γ < ⊤) := by
  rfl

@[simp, grind =]
theorem isRectifiableCurve_iff {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))} :
    IsRectifiableCurve Γ ↔ Γ.Nonempty ∧ IsCompact Γ ∧ IsConnected Γ ∧ μH[1] Γ < ⊤ := by
  rfl

namespace IsRectifiableCurve

section
variable {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}

theorem nonempty (h : IsRectifiableCurve Γ) : Γ.Nonempty := h.1
theorem isCompact (h : IsRectifiableCurve Γ) : IsCompact Γ := h.2.1
theorem isConnected (h : IsRectifiableCurve Γ) : IsConnected Γ := h.2.2.1
theorem isPreconnected (h : IsRectifiableCurve Γ) : IsPreconnected Γ := h.isConnected.isPreconnected
theorem hausdorffMeasure_lt_top (h : IsRectifiableCurve Γ) : μH[1] Γ < ⊤ := h.2.2.2
theorem hausdorffMeasure_ne_top (h : IsRectifiableCurve Γ) : μH[1] Γ ≠ ⊤ := h.2.2.2.ne
theorem isClosed (h : IsRectifiableCurve Γ) : IsClosed Γ := h.isCompact.isClosed
theorem isBounded (h : IsRectifiableCurve Γ) : IsBounded Γ := h.isCompact.isBounded
end

end IsRectifiableCurve

/-- For any preconnected set `Γ ⊆ ℝⁿ`, points `x, y ∈ Γ`, and `1`-Lipschitz real-valued map `f`
on `Γ`, `ENNReal.ofReal |f y - f x| ≤ μH[1] Γ`. -/
theorem ofReal_abs_sub_le_hausdorffMeasure_of_lipschitzOnWith {n : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin n))} (hΓ : IsPreconnected Γ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Γ) (hy : y ∈ Γ) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LipschitzOnWith 1 f Γ) :
    ENNReal.ofReal |f y - f x| ≤ μH[1] Γ := by
  have hstep {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Γ) (hv : v ∈ Γ) (huv : f u ≤ f v) :
      ENNReal.ofReal (f v - f u) ≤ μH[1] Γ := by
    have hsub : Set.Icc (f u) (f v) ⊆ f '' Γ :=
      (hΓ.image f hf.continuousOn).Icc_subset (mem_image_of_mem f hu) (mem_image_of_mem f hv)
    calc
      ENNReal.ofReal (f v - f u) = volume (Set.Icc (f u) (f v)) := (Real.volume_Icc).symm
      _ = μH[1] (Set.Icc (f u) (f v)) := hausdorffMeasure_real.symm ▸ rfl
      _ ≤ μH[1] (f '' Γ) := measure_mono hsub
      _ ≤ (1 : ℝ≥0∞) ^ (1 : ℝ) * μH[1] Γ := hf.hausdorffMeasure_image_le zero_le_one
      _ = μH[1] Γ := by simp
  rcases le_total (f x) (f y) with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hstep hx hy hxy
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hstep hy hx hyx

namespace IsRectifiableCurve

/-- For any two points `x, y` on a rectifiable curve `Γ`, `edist x y ≤ μH[1] Γ`. -/
theorem edist_le_hausdorffMeasure {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : IsRectifiableCurve Γ) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Γ) (hy : y ∈ Γ) :
    edist x y ≤ μH[1] Γ := by
  have hlip : LipschitzOnWith 1 (dist x) Γ :=
    (LipschitzWith.dist_right x).lipschitzOnWith
  simpa [edist_dist] using
    ofReal_abs_sub_le_hausdorffMeasure_of_lipschitzOnWith hΓ.isPreconnected hx hy hlip

/-- For any two points `x, y` on a rectifiable curve `Γ`, `dist x y ≤ (μH[1] Γ).toReal`. -/
theorem dist_le_toReal_hausdorffMeasure {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : IsRectifiableCurve Γ) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Γ) (hy : y ∈ Γ) :
    dist x y ≤ (μH[1] Γ).toReal := by
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hΓ.hausdorffMeasure_ne_top, ← edist_dist]
  exact hΓ.edist_le_hausdorffMeasure hx hy

/-- The diameter of a rectifiable curve `Γ` is bounded above by `(μH[1] Γ).toReal`. -/
theorem diam_le_toReal_hausdorffMeasure {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : IsRectifiableCurve Γ) :
    Metric.diam Γ ≤ (μH[1] Γ).toReal :=
  Metric.diam_le_of_forall_dist_le ENNReal.toReal_nonneg fun _ hx _ hy ↦
    hΓ.dist_le_toReal_hausdorffMeasure hx hy

end IsRectifiableCurve

/-- Every singleton `{x}` in `ℝⁿ` is a rectifiable curve (with `μH[1] {x} = 0`). -/
theorem isRectifiableCurve_singleton {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    IsRectifiableCurve ({x} : Set (EuclideanSpace ℝ (Fin n))) := by
  have := nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin n)) one_pos
  exact ⟨singleton_nonempty x, isCompact_singleton, isConnected_singleton, by simp⟩

/-- Every closed line segment `segment ℝ a b` in `ℝⁿ` is a rectifiable curve. -/
theorem isRectifiableCurve_segment {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    IsRectifiableCurve (segment ℝ a b) := by
  have hcomp : IsCompact (segment ℝ a b) := by
    rw [← affineSegment_eq_segment]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous (P := EuclideanSpace ℝ (Fin n)))
  refine ⟨⟨a, left_mem_segment ℝ a b⟩, hcomp,
    (convex_segment a b).isConnected ⟨a, left_mem_segment ℝ a b⟩, ?_⟩
  rw [hausdorffMeasure_segment]
  exact edist_lt_top a b

/-- The image of a nonempty closed interval `Set.Icc a b` (`a ≤ b`) under a `K`-Lipschitz map into
`ℝⁿ` is a rectifiable curve. -/
theorem isRectifiableCurve_image_Icc_of_lipschitzOnWith {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    {K : ℝ≥0} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : LipschitzOnWith K γ (Set.Icc a b)) :
    IsRectifiableCurve (γ '' Set.Icc a b) := by
  refine ⟨(nonempty_Icc.mpr hab).image γ, isCompact_Icc.image_of_continuousOn hγ.continuousOn,
    (isConnected_Icc hab).image γ hγ.continuousOn, ?_⟩
  refine (hγ.hausdorffMeasure_image_le zero_le_one).trans_lt ?_
  rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

namespace IsRectifiableCurve

/-- The union of two intersecting rectifiable curves in `ℝⁿ` is a rectifiable curve. -/
theorem union {n : ℕ} {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin n))} (h₁ : IsRectifiableCurve Γ₁)
    (h₂ : IsRectifiableCurve Γ₂) (h₁₂ : (Γ₁ ∩ Γ₂).Nonempty) :
    IsRectifiableCurve (Γ₁ ∪ Γ₂) :=
  ⟨h₁.nonempty.mono subset_union_left, h₁.isCompact.union h₂.isCompact,
    IsConnected.union h₁₂ h₁.isConnected h₂.isConnected,
    (measure_union_le Γ₁ Γ₂).trans_lt
      (ENNReal.add_lt_top.mpr ⟨h₁.hausdorffMeasure_lt_top, h₂.hausdorffMeasure_lt_top⟩)⟩

/-- The image of a rectifiable curve under a `K`-Lipschitz-on-`Γ` map is a rectifiable curve. -/
theorem image_of_lipschitzOnWith {n m : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : IsRectifiableCurve Γ) {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : LipschitzOnWith K f Γ) :
    IsRectifiableCurve (f '' Γ) := by
  refine ⟨hΓ.nonempty.image f, hΓ.isCompact.image_of_continuousOn hf.continuousOn,
    hΓ.isConnected.image f hf.continuousOn, ?_⟩
  refine (hf.hausdorffMeasure_image_le zero_le_one).trans_lt ?_
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hΓ.hausdorffMeasure_lt_top

/-- The image of a rectifiable curve under a globally `K`-Lipschitz map is a rectifiable curve. -/
theorem image_of_lipschitzWith {n m : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : IsRectifiableCurve Γ) {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : LipschitzWith K f) :
    IsRectifiableCurve (f '' Γ) :=
  hΓ.image_of_lipschitzOnWith hf.lipschitzOnWith

/-- Projecting a rectifiable curve onto a closed ball of nonnegative radius yields a rectifiable
curve. -/
theorem image_closedBallProj {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : IsRectifiableCurve Γ) (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) :
    IsRectifiableCurve (MeasureTheory.closedBallProj c R '' Γ) :=
  hΓ.image_of_lipschitzWith (lipschitzWith_closedBallProj c hR)

/-- Scalar dilation `c • Γ` preserves `IsRectifiableCurve`. -/
theorem smul {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))} (hΓ : IsRectifiableCurve Γ) (c : ℝ) :
    IsRectifiableCurve (c • Γ) := by
  simpa only [Set.image_smul] using hΓ.image_of_lipschitzWith (lipschitzWith_smul c)

/-- Affine homothety preserves `IsRectifiableCurve`. -/
theorem homothety {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))} (hΓ : IsRectifiableCurve Γ)
    (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    IsRectifiableCurve (AffineMap.homothety x c '' Γ) := by
  have hlip : LipschitzWith ‖c‖₊
      (AffineMap.homothety x c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    simp [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, dist_eq_norm, ← smul_sub, norm_smul]
  exact hΓ.image_of_lipschitzWith hlip

/-- Isometric equivalences preserve `IsRectifiableCurve`. -/
theorem image_isometryEquiv {n m : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : IsRectifiableCurve Γ) (e : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin m)) :
    IsRectifiableCurve (e '' Γ) :=
  hΓ.image_of_lipschitzWith e.isometry.lipschitzWith

end IsRectifiableCurve

/-- Nearest-point projection onto `Metric.closedBall c R` (`0 ≤ R`) does not increase `μH[1]`. -/
theorem hausdorffMeasure_image_closedBallProj_le {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 ≤ R) (Γ : Set (EuclideanSpace ℝ (Fin n))) :
    μH[1] (MeasureTheory.closedBallProj c R '' Γ) ≤ μH[1] Γ := by
  simpa using (lipschitzWith_closedBallProj c hR).hausdorffMeasure_image_le zero_le_one Γ

/-! ### Admissible curves, MDP infimum `Λ(E, r)`, and `r`-maximum distance minimizers -/

/-- The class of admissible curves for the Maximum Distance Problem for `E ⊆ ℝⁿ` at radius `r`:
rectifiable curves `Γ` whose closed `r`-neighborhood `Metric.cthickening r Γ` contains `E`. -/
def mdpAdmissible {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Set (Set (EuclideanSpace ℝ (Fin n))) :=
  {Γ | IsRectifiableCurve Γ ∧ E ⊆ Metric.cthickening r Γ}

/-- Definitional unfolding of `mdpAdmissible`. -/
theorem mdpAdmissible_def {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    mdpAdmissible E r = {Γ | IsRectifiableCurve Γ ∧ E ⊆ Metric.cthickening r Γ} := by
  rfl

@[simp, grind =]
theorem mem_mdpAdmissible_iff {n : ℕ} {E Γ : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ} :
    Γ ∈ mdpAdmissible E r ↔ IsRectifiableCurve Γ ∧ E ⊆ Metric.cthickening r Γ := by
  rfl

/-- `mdpAdmissible E r` is antitone in the target set `E`. -/
theorem mdpAdmissible_anti_set {n : ℕ} {E₁ E₂ : Set (EuclideanSpace ℝ (Fin n))} (hE : E₁ ⊆ E₂)
    (r : ℝ) : mdpAdmissible E₂ r ⊆ mdpAdmissible E₁ r :=
  fun _ ⟨hΓ, hsub⟩ ↦ ⟨hΓ, hE.trans hsub⟩

/-- `mdpAdmissible E r` is monotone in the radius `r`. -/
theorem mdpAdmissible_mono_radius {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : mdpAdmissible E r₁ ⊆ mdpAdmissible E r₂ :=
  fun _ ⟨hΓ, hsub⟩ ↦ ⟨hΓ, hsub.trans (cthickening_mono hr _)⟩

private theorem isRectifiableCurve_starSegments {n : ℕ} (p₀ : EuclideanSpace ℝ (Fin n))
    (F : Finset (EuclideanSpace ℝ (Fin n))) :
    IsRectifiableCurve (insert p₀ (⋃ x ∈ F, segment ℝ p₀ x)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using isRectifiableCurve_singleton p₀
  | @insert a F _ ih =>
    have heq : insert p₀ (⋃ x ∈ insert a F, segment ℝ p₀ x) =
        segment ℝ p₀ a ∪ insert p₀ (⋃ x ∈ F, segment ℝ p₀ x) := by
      ext y
      simp only [Finset.mem_insert, mem_insert_iff, mem_iUnion, mem_union]
      constructor
      · rintro (hy0 | ⟨x, rfl | hxF, hy⟩)
        · exact Or.inl (hy0 ▸ left_mem_segment ℝ p₀ a)
        · exact Or.inl hy
        · exact Or.inr (Or.inr ⟨x, hxF, hy⟩)
      · rintro (hy | hy0 | ⟨x, hxF, hy⟩)
        · exact Or.inr ⟨a, Or.inl rfl, hy⟩
        · exact Or.inl hy0
        · exact Or.inr ⟨x, Or.inr hxF, hy⟩
    rw [heq]
    exact (isRectifiableCurve_segment p₀ a).union ih ⟨p₀, left_mem_segment ℝ p₀ a, mem_insert _ _⟩

/-- For any bounded set `E ⊆ ℝⁿ` and positive radius `0 < r`, `mdpAdmissible E r` is nonempty. -/
theorem mdpAdmissible_nonempty_of_isBounded {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsBounded E) {r : ℝ} (hr : 0 < r) :
    (mdpAdmissible E r).Nonempty := by
  have htb : TotallyBounded E := hE.isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨t, -, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded htb r hr
  let F := htf.toFinset
  refine ⟨insert 0 (⋃ x ∈ F, segment ℝ 0 x), isRectifiableCurve_starSegments 0 F, ?_⟩
  intro y hy
  rcases mem_iUnion₂.mp (hcov hy) with ⟨x, hxt, hyx⟩
  have hxΓ : x ∈ insert (0 : EuclideanSpace ℝ (Fin n)) (⋃ z ∈ F, segment ℝ 0 z) :=
    mem_insert_of_mem _ (mem_biUnion (htf.mem_toFinset.mpr hxt) (right_mem_segment ℝ 0 x))
  exact mem_cthickening_of_dist_le y x r _ hxΓ (mem_ball.mp hyx).le

/-- If `E` is contained in some rectifiable curve, then `mdpAdmissible E r` is nonempty for all
`r : ℝ`. -/
theorem mdpAdmissible_nonempty_of_subset {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ) (r : ℝ) :
    (mdpAdmissible E r).Nonempty := by
  rcases hE with ⟨Γ, hΓ, hsub⟩
  exact ⟨Γ, hΓ, hsub.trans (self_subset_cthickening Γ)⟩

/-- The Maximum Distance Problem infimum `Λ(E, r)` for `E ⊆ ℝⁿ` and radius `r`, defined as the
infimum of `(μH[1] Γ).toReal` over all admissible rectifiable curves `Γ ∈ mdpAdmissible E r`. -/
noncomputable def mdpInfimum {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) : ℝ :=
  sInf ((fun Γ ↦ (μH[1] Γ).toReal) '' mdpAdmissible E r)

/-- Definitional unfolding of `mdpInfimum`. -/
theorem mdpInfimum_def {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    mdpInfimum E r = sInf ((fun Γ ↦ (μH[1] Γ).toReal) '' mdpAdmissible E r) := by
  rfl

private theorem bddBelow_image_mdpAdmissible {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    BddBelow ((fun Γ ↦ (μH[1] Γ).toReal) '' mdpAdmissible E r) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, rfl⟩
  exact ENNReal.toReal_nonneg

/-- `mdpInfimum E r` is nonnegative for all `E` and `r`. -/
theorem mdpInfimum_nonneg {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    0 ≤ mdpInfimum E r :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ ENNReal.toReal_nonneg

/-- Admissible rectifiable curves `Γ` give upper bounds `mdpInfimum E r ≤ (μH[1] Γ).toReal`. -/
theorem mdpInfimum_le_of_mem {n : ℕ} {E Γ : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ}
    (hΓ : IsRectifiableCurve Γ) (hE : E ⊆ Metric.cthickening r Γ) :
    mdpInfimum E r ≤ (μH[1] Γ).toReal :=
  csInf_le (bddBelow_image_mdpAdmissible E r) ⟨Γ, ⟨hΓ, hE⟩, rfl⟩

@[simp]
theorem mdpInfimum_empty {n : ℕ} (r : ℝ) :
    mdpInfimum (∅ : Set (EuclideanSpace ℝ (Fin n))) r = 0 := by
  have := nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin n)) one_pos
  refine le_antisymm ?_ (mdpInfimum_nonneg ∅ r)
  have hle := mdpInfimum_le_of_mem (E := ∅) (r := r)
    (isRectifiableCurve_singleton (0 : EuclideanSpace ℝ (Fin n))) (empty_subset _)
  simpa only [measure_singleton, ENNReal.toReal_zero] using hle

@[simp]
theorem mdpInfimum_singleton {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    mdpInfimum ({x} : Set (EuclideanSpace ℝ (Fin n))) r = 0 := by
  have := nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin n)) one_pos
  refine le_antisymm ?_ (mdpInfimum_nonneg {x} r)
  have hle := mdpInfimum_le_of_mem (r := r) (isRectifiableCurve_singleton x)
    (self_subset_cthickening {x})
  simpa only [measure_singleton, ENNReal.toReal_zero] using hle

/-- For `0 ≤ r`, the MDP infimum of a single closed ball `Metric.closedBall x r` vanishes. -/
theorem mdpInfimum_closedBall {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    mdpInfimum (Metric.closedBall x r) r = 0 := by
  have := nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin n)) one_pos
  refine le_antisymm ?_ (mdpInfimum_nonneg _ r)
  have hsub :
      Metric.closedBall x r ⊆ Metric.cthickening r ({x} : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [cthickening_singleton x hr]
  have hle := mdpInfimum_le_of_mem (isRectifiableCurve_singleton x) hsub
  simpa only [measure_singleton, ENNReal.toReal_zero] using hle

/-- Characterization of lower bounds `c ≤ mdpInfimum E r` when `mdpAdmissible E r` is nonempty. -/
theorem le_mdpInfimum_iff {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))} {r c : ℝ}
    (hne : (mdpAdmissible E r).Nonempty) :
    c ≤ mdpInfimum E r ↔
      ∀ Γ, IsRectifiableCurve Γ → E ⊆ Metric.cthickening r Γ → c ≤ (μH[1] Γ).toReal := by
  rw [mdpInfimum_def, le_csInf_iff (bddBelow_image_mdpAdmissible E r) (hne.image _)]
  constructor
  · intro h Γ hΓ hEΓ
    exact h _ ⟨Γ, ⟨hΓ, hEΓ⟩, rfl⟩
  · rintro h _ ⟨Γ, ⟨hΓ, hEΓ⟩, rfl⟩
    exact h Γ hΓ hEΓ

/-- Characterization of lower bounds `c ≤ mdpInfimum E r` for bounded `E` and `0 < r`. -/
theorem le_mdpInfimum_iff_of_isBounded {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsBounded E) {r c : ℝ} (hr : 0 < r) :
    c ≤ mdpInfimum E r ↔
      ∀ Γ, IsRectifiableCurve Γ → E ⊆ Metric.cthickening r Γ → c ≤ (μH[1] Γ).toReal :=
  le_mdpInfimum_iff (mdpAdmissible_nonempty_of_isBounded hE hr)

/-- Characterization of strict upper bounds `mdpInfimum E r < c` for bounded `E` and `0 < r`. -/
theorem mdpInfimum_lt_iff_of_isBounded {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsBounded E) {r c : ℝ} (hr : 0 < r) :
    mdpInfimum E r < c ↔
      ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Metric.cthickening r Γ ∧ (μH[1] Γ).toReal < c := by
  rw [mdpInfimum_def, csInf_lt_iff (bddBelow_image_mdpAdmissible E r)
    ((mdpAdmissible_nonempty_of_isBounded hE hr).image _)]
  constructor
  · rintro ⟨_, ⟨Γ, ⟨hΓ, hEΓ⟩, rfl⟩, hlt⟩
    exact ⟨Γ, hΓ, hEΓ, hlt⟩
  · rintro ⟨Γ, hΓ, hEΓ, hlt⟩
    exact ⟨_, ⟨Γ, ⟨hΓ, hEΓ⟩, rfl⟩, hlt⟩

/-- Set monotonicity of `mdpInfimum`: if `E₁ ⊆ E₂`, `E₂` is bounded, and `0 < r`, then
`mdpInfimum E₁ r ≤ mdpInfimum E₂ r`. -/
theorem mdpInfimum_mono_set {n : ℕ} {E₁ E₂ : Set (EuclideanSpace ℝ (Fin n))} (hsub : E₁ ⊆ E₂)
    (hE₂ : IsBounded E₂) {r : ℝ} (hr : 0 < r) :
    mdpInfimum E₁ r ≤ mdpInfimum E₂ r :=
  csInf_le_csInf (bddBelow_image_mdpAdmissible E₁ r)
    ((mdpAdmissible_nonempty_of_isBounded hE₂ hr).image _)
    (image_mono (mdpAdmissible_anti_set hsub r))

/-- Radius antitonicity of `mdpInfimum`: for bounded `E` and `0 < r₁ ≤ r₂`,
`mdpInfimum E r₂ ≤ mdpInfimum E r₁`. -/
theorem mdpInfimum_antitone_radius {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hE : IsBounded E) :
    mdpInfimum E r₂ ≤ mdpInfimum E r₁ :=
  csInf_le_csInf (bddBelow_image_mdpAdmissible E r₂)
    ((mdpAdmissible_nonempty_of_isBounded hE hr₁).image _)
    (image_mono (mdpAdmissible_mono_radius E hr))

/-- Admissible curves for `Metric.cthickening r₁ E` at radius `r₁` remain admissible for
`Metric.cthickening r₂ E` at radius `r₂` whenever `0 ≤ r₁ ≤ r₂`. -/
theorem mdpAdmissible_cthickening_mono {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    mdpAdmissible (Metric.cthickening r₁ E) r₁ ⊆ mdpAdmissible (Metric.cthickening r₂ E) r₂ :=
  fun _ ⟨hΓ, hsub⟩ ↦ ⟨hΓ, cthickening_subset_cthickening_of_le hr₁ hr hsub⟩

/-- Neighborhood-MDP antitonicity: for bounded `E ⊆ ℝⁿ` and `0 < r₁ ≤ r₂`,
`mdpInfimum (Metric.cthickening r₂ E) r₂ ≤ mdpInfimum (Metric.cthickening r₁ E) r₁`. -/
theorem mdpInfimum_cthickening_antitone {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsBounded E) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    mdpInfimum (Metric.cthickening r₂ E) r₂ ≤ mdpInfimum (Metric.cthickening r₁ E) r₁ :=
  csInf_le_csInf (bddBelow_image_mdpAdmissible _ r₂)
    ((mdpAdmissible_nonempty_of_isBounded hE.cthickening hr₁).image _)
    (image_mono (mdpAdmissible_cthickening_mono E hr₁.le hr))

private theorem toReal_hausdorffMeasure_smul {n : ℕ} {c : ℝ} (hc : 0 < c)
    (Γ : Set (EuclideanSpace ℝ (Fin n))) :
    (μH[1] (c • Γ)).toReal = c * (μH[1] Γ).toReal := by
  rw [Measure.hausdorffMeasure_smul₀ zero_le_one hc.ne', NNReal.rpow_one, ENNReal.smul_def,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm, Real.norm_of_nonneg hc.le]

/-- Positive scaling homogeneity of `mdpInfimum`: for `0 < c`,
`mdpInfimum (c • E) (c * r) = c * mdpInfimum E r`. -/
theorem mdpInfimum_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (E : Set (EuclideanSpace ℝ (Fin n)))
    (r : ℝ) :
    mdpInfimum (c • E) (c * r) = c * mdpInfimum E r := by
  have hc0 : c ≠ 0 := hc.ne'
  have himg : ((fun Γ' ↦ (μH[1] Γ').toReal) '' mdpAdmissible (c • E) (c * r)) =
      c • ((fun Γ ↦ (μH[1] Γ).toReal) '' mdpAdmissible E r) := by
    ext v
    simp only [mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨Γ', ⟨hΓ', hsub⟩, rfl⟩
      refine ⟨(μH[1] (c⁻¹ • Γ')).toReal, ⟨c⁻¹ • Γ', ⟨hΓ'.smul c⁻¹, ?_⟩, rfl⟩, ?_⟩
      · have hsub' : c⁻¹ • (c • E) ⊆ c⁻¹ • Metric.cthickening (c * r) Γ' :=
          smul_set_mono hsub
        rwa [inv_smul_smul₀ hc0, ← cthickening_smul (inv_pos.mpr hc),
          inv_mul_cancel_left₀ hc0] at hsub'
      · rw [toReal_hausdorffMeasure_smul (inv_pos.mpr hc), mul_inv_cancel_left₀ hc0]
    · rintro ⟨_, ⟨Γ, ⟨hΓ, hsub⟩, rfl⟩, rfl⟩
      refine ⟨c • Γ, ⟨hΓ.smul c, ?_⟩, toReal_hausdorffMeasure_smul hc Γ⟩
      rw [cthickening_smul hc]
      exact smul_set_mono hsub
  rw [mdpInfimum_def, himg, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul, mdpInfimum_def]

/-- Isometric invariance of `mdpInfimum` under `IsometryEquiv`. -/
theorem mdpInfimum_image_isometryEquiv {n m : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin m))
    (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    mdpInfimum (e '' E) r = mdpInfimum E r := by
  have himg : ((fun Γ' ↦ (μH[1] Γ').toReal) '' mdpAdmissible (e '' E) r) =
      ((fun Γ ↦ (μH[1] Γ).toReal) '' mdpAdmissible E r) := by
    ext v
    simp only [mem_image]
    constructor
    · rintro ⟨Γ', ⟨hΓ', hsub⟩, rfl⟩
      refine ⟨e.symm '' Γ', ⟨hΓ'.image_isometryEquiv e.symm, ?_⟩, ?_⟩
      · calc
          E = e.symm '' (e '' E) := by
            ext x; exact ⟨fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩,
              fun ⟨_, ⟨z, hz, rfl⟩, hzx⟩ ↦ hzx ▸ (e.symm_apply_apply z).symm ▸ hz⟩
          _ ⊆ e.symm '' Metric.cthickening r Γ' := image_mono hsub
          _ = Metric.cthickening r (e.symm '' Γ') :=
            (cthickening_image_isometryEquiv e.symm r Γ').symm
      · rw [e.symm.hausdorffMeasure_image]
    · rintro ⟨Γ, ⟨hΓ, hsub⟩, rfl⟩
      refine ⟨e '' Γ, ⟨hΓ.image_isometryEquiv e, ?_⟩, ?_⟩
      · rw [cthickening_image_isometryEquiv]
        exact image_mono hsub
      · rw [e.hausdorffMeasure_image]
  rw [mdpInfimum_def, himg, mdpInfimum_def]

/-- Homothety scaling of `mdpInfimum`: for `0 < c`,
`mdpInfimum (AffineMap.homothety x c '' E) (c * r) = c * mdpInfimum E r`. -/
theorem mdpInfimum_homothety {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c)
    (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    mdpInfimum (AffineMap.homothety x c '' E) (c * r) = c * mdpInfimum E r := by
  have heq : AffineMap.homothety x c '' E =
      IsometryEquiv.vaddConst x '' (c • ((IsometryEquiv.vaddConst x).symm '' E)) := by
    ext y
    simp only [mem_image, Set.mem_smul_set, IsometryEquiv.vaddConst_apply,
      IsometryEquiv.vaddConst_symm_apply, vadd_eq_add, vsub_eq_sub]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨c • (z - x), ⟨z - x, ⟨z, hz, rfl⟩, rfl⟩,
        by simp [AffineMap.homothety_apply, add_comm]⟩
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact ⟨z, hz, by simp [AffineMap.homothety_apply, add_comm]⟩
  rw [heq, mdpInfimum_image_isometryEquiv, mdpInfimum_smul hc, mdpInfimum_image_isometryEquiv]

/-- A set `Γ ⊆ ℝⁿ` is an `r`-maximum distance minimizer of `E` (`Γ*_r`) if `Γ` is a rectifiable
curve, `E ⊆ Metric.cthickening r Γ`, and `(μH[1] Γ).toReal = mdpInfimum E r`. -/
def IsMaxDistMinimizer {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsRectifiableCurve Γ ∧ E ⊆ Metric.cthickening r Γ ∧ (μH[1] Γ).toReal = mdpInfimum E r

/-- Definitional unfolding of `IsMaxDistMinimizer`. -/
theorem isMaxDistMinimizer_def {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin n))) :
    IsMaxDistMinimizer E r Γ =
      (IsRectifiableCurve Γ ∧ E ⊆ Metric.cthickening r Γ ∧ (μH[1] Γ).toReal = mdpInfimum E r) := by
  rfl

@[simp, grind =]
theorem isMaxDistMinimizer_iff {n : ℕ} {E Γ : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ} :
    IsMaxDistMinimizer E r Γ ↔
      IsRectifiableCurve Γ ∧ E ⊆ Metric.cthickening r Γ ∧ (μH[1] Γ).toReal = mdpInfimum E r := by
  rfl

namespace IsMaxDistMinimizer

section
variable {n : ℕ} {E Γ : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ}

theorem isRectifiableCurve (h : IsMaxDistMinimizer E r Γ) : IsRectifiableCurve Γ := h.1
theorem subset_cthickening (h : IsMaxDistMinimizer E r Γ) : E ⊆ Metric.cthickening r Γ := h.2.1
theorem toReal_hausdorffMeasure_eq (h : IsMaxDistMinimizer E r Γ) :
    (μH[1] Γ).toReal = mdpInfimum E r := h.2.2
theorem mem_mdpAdmissible (h : IsMaxDistMinimizer E r Γ) : Γ ∈ mdpAdmissible E r := ⟨h.1, h.2.1⟩
end

end IsMaxDistMinimizer

/-- Variational characterization of `IsMaxDistMinimizer`: `Γ` is an `r`-maximum distance minimizer
of `E` if and only if `Γ` is admissible and `μH[1] Γ ≤ μH[1] Γ'` for every admissible `Γ'`. -/
theorem isMaxDistMinimizer_iff_forall_le {n : ℕ} {E Γ : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ} :
    IsMaxDistMinimizer E r Γ ↔
      IsRectifiableCurve Γ ∧ E ⊆ Metric.cthickening r Γ ∧
        ∀ Γ', IsRectifiableCurve Γ' → E ⊆ Metric.cthickening r Γ' → μH[1] Γ ≤ μH[1] Γ' := by
  refine ⟨fun ⟨hΓ, hE, heq⟩ ↦ ⟨hΓ, hE, fun Γ' hΓ' hEΓ' ↦ ?_⟩, fun ⟨hΓ, hE, hle⟩ ↦ ⟨hΓ, hE, ?_⟩⟩
  · rw [← ENNReal.toReal_le_toReal hΓ.hausdorffMeasure_ne_top hΓ'.hausdorffMeasure_ne_top, heq]
    exact mdpInfimum_le_of_mem hΓ' hEΓ'
  · refine le_antisymm ?_ (mdpInfimum_le_of_mem hΓ hE)
    rw [le_mdpInfimum_iff ⟨Γ, hΓ, hE⟩]
    intro Γ' hΓ' hEΓ'
    exact (ENNReal.toReal_le_toReal hΓ.hausdorffMeasure_ne_top hΓ'.hausdorffMeasure_ne_top).mpr
      (hle Γ' hΓ' hEΓ')

/-- If `E ⊆ Metric.closedBall c R` (`0 ≤ R`) and `E ⊆ Metric.cthickening r Γ`, then projecting `Γ`
onto `Metric.closedBall c R` preserves `r`-coverage of `E`. -/
theorem subset_cthickening_image_closedBallProj {n : ℕ} {E Γ : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {R r : ℝ} (hR : 0 ≤ R) (hER : E ⊆ Metric.closedBall c R)
    (hEΓ : E ⊆ Metric.cthickening r Γ) :
    E ⊆ Metric.cthickening r (MeasureTheory.closedBallProj c R '' Γ) := by
  have hlip := lipschitzWith_closedBallProj c hR
  intro y hy
  rw [mem_cthickening_iff]
  have hy_fix : MeasureTheory.closedBallProj c R y = y :=
    MeasureTheory.closedBallProj_eq_self_of_mem (hER hy)
  have hed : infEDist y (MeasureTheory.closedBallProj c R '' Γ) ≤ infEDist y Γ := by
    rw [infEDist]
    refine le_iInf₂ fun p hp ↦ ?_
    refine (infEDist_le_edist_of_mem (mem_image_of_mem _ hp)).trans ?_
    calc
      edist y (MeasureTheory.closedBallProj c R p)
        = edist (MeasureTheory.closedBallProj c R y) (MeasureTheory.closedBallProj c R p) := by
          rw [hy_fix]
      _ ≤ 1 * edist y p := hlip.edist_le_mul y p
      _ = edist y p := one_mul _
  exact hed.trans (hEΓ hy)

/-- The image of any set under `MeasureTheory.closedBallProj c R` (`0 ≤ R`) is contained in
`Metric.closedBall c R`. -/
theorem closedBallProj_image_subset_closedBall {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 ≤ R) (Γ : Set (EuclideanSpace ℝ (Fin n))) :
    MeasureTheory.closedBallProj c R '' Γ ⊆ Metric.closedBall c R := by
  rintro _ ⟨y, _, rfl⟩
  exact MeasureTheory.closedBallProj_mem_closedBall hR y

/-- Ball-projection truncation of minimizers: if `Γ` is an `r`-maximum distance minimizer of `E`
and `E ⊆ Metric.closedBall c R` (`0 ≤ R`), then `MeasureTheory.closedBallProj c R '' Γ` is also an
`r`-maximum distance minimizer of `E` (and lies inside `Metric.closedBall c R`). -/
theorem IsMaxDistMinimizer.image_closedBallProj {n : ℕ} {E Γ : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℝ} (hΓ : IsMaxDistMinimizer E r Γ) {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 ≤ R)
    (hER : E ⊆ Metric.closedBall c R) :
    IsMaxDistMinimizer E r (MeasureTheory.closedBallProj c R '' Γ) := by
  rw [isMaxDistMinimizer_iff_forall_le] at hΓ ⊢
  refine ⟨hΓ.1.image_closedBallProj c hR,
    subset_cthickening_image_closedBallProj hR hER hΓ.2.1, fun Γ' hΓ' hEΓ' ↦ ?_⟩
  exact (hausdorffMeasure_image_closedBallProj_le c hR Γ).trans (hΓ.2.2 Γ' hΓ' hEΓ')

/-- Positive scalar dilation preserves `IsMaxDistMinimizer`. -/
theorem isMaxDistMinimizer_smul_iff {n : ℕ} {c : ℝ} (hc : 0 < c)
    {E Γ : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ} :
    IsMaxDistMinimizer (c • E) (c * r) (c • Γ) ↔ IsMaxDistMinimizer E r Γ := by
  have hc0 : c ≠ 0 := hc.ne'
  constructor
  · rintro ⟨hΓ, hsub, heq⟩
    refine ⟨?_, ?_, ?_⟩
    · have hΓ' : IsRectifiableCurve (c⁻¹ • (c • Γ)) := hΓ.smul c⁻¹
      rwa [inv_smul_smul₀ hc0] at hΓ'
    · have hsub' : c⁻¹ • (c • E) ⊆ c⁻¹ • Metric.cthickening (c * r) (c • Γ) :=
        smul_set_mono hsub
      rwa [inv_smul_smul₀ hc0, ← cthickening_smul (inv_pos.mpr hc),
        inv_mul_cancel_left₀ hc0, inv_smul_smul₀ hc0] at hsub'
    · rw [toReal_hausdorffMeasure_smul hc, mdpInfimum_smul hc] at heq
      exact mul_left_cancel₀ hc0 heq
  · rintro ⟨hΓ, hsub, heq⟩
    refine ⟨hΓ.smul c, ?_, ?_⟩
    · rw [cthickening_smul hc]
      exact smul_set_mono hsub
    · rw [toReal_hausdorffMeasure_smul hc, mdpInfimum_smul hc, heq]

/-- Isometric equivalences preserve `IsMaxDistMinimizer`. -/
theorem isMaxDistMinimizer_image_isometryEquiv_iff {n m : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin m))
    {E Γ : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ} :
    IsMaxDistMinimizer (e '' E) r (e '' Γ) ↔ IsMaxDistMinimizer E r Γ := by
  constructor
  · rintro ⟨hΓ, hsub, heq⟩
    refine ⟨?_, ?_, ?_⟩
    · have hΓ' : IsRectifiableCurve (e.symm '' (e '' Γ)) := hΓ.image_isometryEquiv e.symm
      have heqΓ : e.symm '' (e '' Γ) = Γ := by
        ext x; exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzx⟩ ↦ hzx ▸ (e.symm_apply_apply z).symm ▸ hz,
          fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
      rwa [heqΓ] at hΓ'
    · rw [cthickening_image_isometryEquiv, image_subset_image_iff e.injective] at hsub
      exact hsub
    · rwa [e.hausdorffMeasure_image, mdpInfimum_image_isometryEquiv] at heq
  · rintro ⟨hΓ, hsub, heq⟩
    refine ⟨hΓ.image_isometryEquiv e, ?_, ?_⟩
    · rw [cthickening_image_isometryEquiv]
      exact image_mono hsub
    · rw [e.hausdorffMeasure_image, mdpInfimum_image_isometryEquiv, heq]

/-! ### Analyst's Traveling Salesman Problem infimum -/

/-- The Analyst's Traveling Salesman Problem infimum for `E ⊆ ℝⁿ`, defined as the infimum of
`(μH[1] Γ).toReal` over all rectifiable curves `Γ` containing `E`. -/
noncomputable def atspInfimum {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {(μH[1] Γ).toReal | (Γ : Set (EuclideanSpace ℝ (Fin n))) (_ : IsRectifiableCurve Γ)
    (_ : E ⊆ Γ)}

/-- Definitional unfolding of `atspInfimum`. -/
theorem atspInfimum_def {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) :
    atspInfimum E =
      sInf {(μH[1] Γ).toReal | (Γ : Set (EuclideanSpace ℝ (Fin n))) (_ : IsRectifiableCurve Γ)
        (_ : E ⊆ Γ)} := by
  rfl

private theorem bddBelow_atspSet {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) :
    BddBelow {(μH[1] Γ).toReal | (Γ : Set (EuclideanSpace ℝ (Fin n))) (_ : IsRectifiableCurve Γ)
      (_ : E ⊆ Γ)} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, _, rfl⟩
  exact ENNReal.toReal_nonneg

/-- `atspInfimum E` is nonnegative. -/
theorem atspInfimum_nonneg {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) : 0 ≤ atspInfimum E :=
  Real.sInf_nonneg fun _ ⟨_, _, _, h⟩ ↦ h ▸ ENNReal.toReal_nonneg

/-- Any rectifiable curve `Γ` containing `E` gives an upper bound
`atspInfimum E ≤ (μH[1] Γ).toReal`. -/
theorem atspInfimum_le_of_subset {n : ℕ} {E Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : IsRectifiableCurve Γ) (hE : E ⊆ Γ) :
    atspInfimum E ≤ (μH[1] Γ).toReal :=
  csInf_le (bddBelow_atspSet E) ⟨Γ, hΓ, hE, rfl⟩

/-- Characterization of lower bounds `c ≤ atspInfimum E` when `E` can be covered by a rectifiable
curve. -/
theorem le_atspInfimum_iff {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))} {c : ℝ}
    (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ) :
    c ≤ atspInfimum E ↔ ∀ Γ, IsRectifiableCurve Γ → E ⊆ Γ → c ≤ (μH[1] Γ).toReal := by
  rcases hE with ⟨Γ₀, hΓ₀, hE₀⟩
  rw [atspInfimum_def, le_csInf_iff (bddBelow_atspSet E) ⟨(μH[1] Γ₀).toReal, Γ₀, hΓ₀, hE₀, rfl⟩]
  constructor
  · intro h Γ hΓ hsub
    exact h _ ⟨Γ, hΓ, hsub, rfl⟩
  · rintro h _ ⟨Γ, hΓ, hsub, rfl⟩
    exact h Γ hΓ hsub

@[simp]
theorem mdpInfimum_zero {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) :
    mdpInfimum E 0 = atspInfimum E := by
  rw [mdpInfimum_def, atspInfimum_def]
  congr 1
  ext v
  simp only [mem_image, mem_mdpAdmissible_iff, cthickening_zero]
  constructor
  · rintro ⟨Γ, ⟨hΓ, hsub⟩, rfl⟩
    exact ⟨Γ, hΓ, hΓ.isClosed.closure_eq ▸ hsub, rfl⟩
  · rintro ⟨Γ, hΓ, hsub, rfl⟩
    exact ⟨Γ, ⟨hΓ, hΓ.isClosed.closure_eq.symm ▸ hsub⟩, rfl⟩

/-- Whenever `E` is contained in a rectifiable curve, `mdpInfimum E r ≤ atspInfimum E` for all
`r : ℝ`. -/
theorem mdpInfimum_le_atspInfimum {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ) (r : ℝ) :
    mdpInfimum E r ≤ atspInfimum E := by
  rw [le_atspInfimum_iff hE]
  intro Γ hΓ hsub
  exact mdpInfimum_le_of_mem hΓ (hsub.trans (self_subset_cthickening Γ))

/-- Whenever `E` is contained in a rectifiable curve,
`mdpInfimum (Metric.cthickening r E) r ≤ atspInfimum E` for all `r : ℝ`. -/
theorem mdpInfimum_cthickening_le_atspInfimum {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : ∃ Γ, IsRectifiableCurve Γ ∧ E ⊆ Γ) (r : ℝ) :
    mdpInfimum (Metric.cthickening r E) r ≤ atspInfimum E := by
  rw [le_atspInfimum_iff hE]
  intro Γ hΓ hsub
  exact mdpInfimum_le_of_mem hΓ (cthickening_subset_of_subset r hsub)

/-! ### Parameterized MDP and curve length -/

/-- The length `ℓ(γ)` of a parameterized curve `γ : ℝ → ℝⁿ` on `[0, 1]`, defined as the finite
total variation `(eVariationOn γ (Set.Icc 0 1)).toReal`. -/
noncomputable def curveLength {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (eVariationOn γ (Set.Icc 0 1)).toReal

/-- Definitional unfolding of `curveLength`. -/
theorem curveLength_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    curveLength γ = (eVariationOn γ (Set.Icc 0 1)).toReal := by
  rfl

/-- `curveLength γ` is nonnegative. -/
theorem curveLength_nonneg {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) : 0 ≤ curveLength γ :=
  ENNReal.toReal_nonneg

@[simp]
theorem curveLength_const {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    curveLength (fun _ ↦ c) = 0 := by
  rw [curveLength_def, (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ edist_self c,
    ENNReal.toReal_zero]

/-- A map `γ : ℝ → ℝⁿ` is a Lipschitz curve on `[0, 1]` (`γ ∈ C^{0,1}([0, 1])`) if it is
`K`-Lipschitz on `Set.Icc 0 1` for some `K : ℝ≥0`. -/
def IsLipschitzCurve {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ K : ℝ≥0, LipschitzOnWith K γ (Set.Icc 0 1)

/-- Definitional unfolding of `IsLipschitzCurve`. -/
theorem isLipschitzCurve_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsLipschitzCurve γ = (∃ K : ℝ≥0, LipschitzOnWith K γ (Set.Icc 0 1)) := by
  rfl

@[simp, grind =]
theorem isLipschitzCurve_iff {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsLipschitzCurve γ ↔ ∃ K : ℝ≥0, LipschitzOnWith K γ (Set.Icc 0 1) := by
  rfl

/-- Every constant map is a Lipschitz curve on `[0, 1]`. -/
theorem isLipschitzCurve_const {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    IsLipschitzCurve (fun _ ↦ c) :=
  ⟨0, (LipschitzWith.const c).lipschitzOnWith⟩

/-- If `γ` is `K`-Lipschitz on `[0, 1]`, then `curveLength γ ≤ K`. -/
theorem curveLength_le_of_lipschitzOnWith {n : ℕ} {K : ℝ≥0} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : LipschitzOnWith K γ (Set.Icc 0 1)) :
    curveLength γ ≤ K := by
  have hvar : eVariationOn γ (Set.Icc 0 1) ≤ K := by
    simpa [eVariationOn_id_Icc] using hγ.comp_eVariationOn_le (mapsTo_id (Set.Icc (0 : ℝ) 1))
  exact ENNReal.toReal_le_of_le_ofReal K.coe_nonneg (by simpa using hvar)

namespace IsLipschitzCurve

theorem continuousOn {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsLipschitzCurve γ) :
    ContinuousOn γ (Set.Icc 0 1) := by
  rcases hγ with ⟨K, hK⟩
  exact hK.continuousOn

theorem boundedVariationOn {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsLipschitzCurve γ) :
    BoundedVariationOn γ (Set.Icc 0 1) := by
  rcases hγ with ⟨K, hK⟩
  exact hK.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc 0 1)

theorem isRectifiableCurve_image {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsLipschitzCurve γ) :
    IsRectifiableCurve (γ '' Set.Icc 0 1) := by
  rcases hγ with ⟨K, hK⟩
  exact isRectifiableCurve_image_Icc_of_lipschitzOnWith zero_le_one hK

/-- For any Lipschitz curve `γ` on `[0, 1]`, `(μH[1] (γ '' Set.Icc 0 1)).toReal ≤ curveLength γ`. -/
theorem toReal_hausdorffMeasure_image_le_curveLength {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsLipschitzCurve γ) :
    (μH[1] (γ '' Set.Icc 0 1)).toReal ≤ curveLength γ := by
  have hbv := hγ.boundedVariationOn
  have hcont := hγ.continuousOn
  obtain ⟨g, hg, hfac, -⟩ := hbv.exists_arclength_factorization hcont zero_le_one
  have himg : γ '' Set.Icc 0 1 = g '' Set.Icc 0 (curveLength γ) := by
    rw [← hfac.image_eq, image_comp, hbv.image_variationOnFromTo_Icc hcont zero_le_one,
      curveLength_def]
  have hle : μH[1] (γ '' Set.Icc 0 1) ≤ ENNReal.ofReal (curveLength γ) := by
    rw [himg]
    calc
      μH[1] (g '' Set.Icc 0 (curveLength γ))
        ≤ (1 : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Set.Icc 0 (curveLength γ)) :=
          hg.hausdorffMeasure_image_le zero_le_one
      _ = ENNReal.ofReal (curveLength γ) := by
          simp [hausdorffMeasure_real, Real.volume_Icc]
  exact ENNReal.toReal_le_of_le_ofReal (curveLength_nonneg γ) hle

end IsLipschitzCurve

/-- The parameterized Maximum Distance Problem infimum `Λ̂(E, r)` over Lipschitz curves
`γ : ℝ → ℝⁿ` on `[0, 1]` whose image `γ '' Set.Icc 0 1` covers `E` within radius `r`. -/
noncomputable def paramMdpInfimum {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) : ℝ :=
  sInf {curveLength γ | (γ : ℝ → EuclideanSpace ℝ (Fin n)) (_ : IsLipschitzCurve γ)
    (_ : E ⊆ Metric.cthickening r (γ '' Set.Icc 0 1))}

/-- Definitional unfolding of `paramMdpInfimum`. -/
theorem paramMdpInfimum_def {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    paramMdpInfimum E r =
      sInf {curveLength γ | (γ : ℝ → EuclideanSpace ℝ (Fin n)) (_ : IsLipschitzCurve γ)
        (_ : E ⊆ Metric.cthickening r (γ '' Set.Icc 0 1))} := by
  rfl

private theorem bddBelow_paramMdpSet {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    BddBelow {curveLength γ | (γ : ℝ → EuclideanSpace ℝ (Fin n)) (_ : IsLipschitzCurve γ)
      (_ : E ⊆ Metric.cthickening r (γ '' Set.Icc 0 1))} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, _, rfl⟩
  exact curveLength_nonneg _

/-- `paramMdpInfimum E r` is nonnegative. -/
theorem paramMdpInfimum_nonneg {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    0 ≤ paramMdpInfimum E r :=
  Real.sInf_nonneg fun _ ⟨_, _, _, h⟩ ↦ h ▸ curveLength_nonneg _

/-- Any admissible Lipschitz curve `γ` gives `paramMdpInfimum E r ≤ curveLength γ`. -/
theorem paramMdpInfimum_le_of_mem {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : IsLipschitzCurve γ)
    (hE : E ⊆ Metric.cthickening r (γ '' Set.Icc 0 1)) :
    paramMdpInfimum E r ≤ curveLength γ :=
  csInf_le (bddBelow_paramMdpSet E r) ⟨γ, hγ, hE, rfl⟩

/-- Whenever an admissible Lipschitz parameterization exists for `(E, r)`,
`mdpInfimum E r ≤ paramMdpInfimum E r`. -/
theorem mdpInfimum_le_paramMdpInfimum {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ}
    (hne : ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsLipschitzCurve γ ∧ E ⊆ Metric.cthickening r (γ '' Set.Icc 0 1)) :
    mdpInfimum E r ≤ paramMdpInfimum E r := by
  rcases hne with ⟨γ₀, hγ₀, hE₀⟩
  rw [paramMdpInfimum_def]
  refine le_csInf ⟨curveLength γ₀, γ₀, hγ₀, hE₀, rfl⟩ ?_
  rintro _ ⟨γ, hγ, hE, rfl⟩
  exact (mdpInfimum_le_of_mem hγ.isRectifiableCurve_image hE).trans
    hγ.toReal_hausdorffMeasure_image_le_curveLength

/-! ### Hölder curves, bi-Hölder curves, and dyadic appropriate scale -/

/-- A map `γ : ℝ → ℝⁿ` is an `α`-Hölder curve on `[0, 1]` with constant `Cγ` if `0 < α ≤ 1`,
`1 ≤ Cγ`, and `dist (γ x) (γ y) ≤ Cγ * |x - y| ^ α` for all `x, y ∈ [0, 1]`. -/
def IsHolderCurveWith {n : ℕ} (α Cγ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 1 ≤ Cγ ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, dist (γ x) (γ y) ≤ Cγ * |x - y| ^ α

/-- Definitional unfolding of `IsHolderCurveWith`. -/
theorem isHolderCurveWith_def {n : ℕ} (α Cγ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsHolderCurveWith α Cγ γ =
      (0 < α ∧ α ≤ 1 ∧ 1 ≤ Cγ ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          dist (γ x) (γ y) ≤ Cγ * |x - y| ^ α) := by
  rfl

@[simp, grind =]
theorem isHolderCurveWith_iff {n : ℕ} {α Cγ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsHolderCurveWith α Cγ γ ↔
      0 < α ∧ α ≤ 1 ∧ 1 ≤ Cγ ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          dist (γ x) (γ y) ≤ Cγ * |x - y| ^ α := by
  rfl

namespace IsHolderCurveWith

section
variable {n : ℕ} {α Cγ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}

theorem alpha_pos (h : IsHolderCurveWith α Cγ γ) : 0 < α := h.1
theorem alpha_le_one (h : IsHolderCurveWith α Cγ γ) : α ≤ 1 := h.2.1
theorem one_le_const (h : IsHolderCurveWith α Cγ γ) : 1 ≤ Cγ := h.2.2.1
theorem const_pos (h : IsHolderCurveWith α Cγ γ) : 0 < Cγ := zero_lt_one.trans_le h.one_le_const

theorem dist_le (h : IsHolderCurveWith α Cγ γ) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : dist (γ x) (γ y) ≤ Cγ * |x - y| ^ α :=
  h.2.2.2 x hx y hy

theorem holderOnWith (h : IsHolderCurveWith α Cγ γ) :
    HolderOnWith ⟨Cγ, h.const_pos.le⟩ ⟨α, h.alpha_pos.le⟩ γ (Set.Icc 0 1) := by
  let C' : ℝ≥0 := ⟨Cγ, h.const_pos.le⟩
  let α' : ℝ≥0 := ⟨α, h.alpha_pos.le⟩
  change HolderOnWith C' α' γ (Set.Icc 0 1)
  intro x hx y hy
  have hα : (α' : ℝ) = α := rfl
  have hC : (C' : ℝ) = Cγ := rfl
  rw [edist_dist, edist_dist, Real.dist_eq, hα,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) h.alpha_pos.le,
    ← ENNReal.ofReal_coe_nnreal, hC, ← ENNReal.ofReal_mul h.const_pos.le]
  exact ENNReal.ofReal_le_ofReal (h.dist_le hx hy)

theorem continuousOn (h : IsHolderCurveWith α Cγ γ) : ContinuousOn γ (Set.Icc 0 1) :=
  h.holderOnWith.continuousOn (Subtype.coe_lt_coe.mp h.alpha_pos)

theorem isCompact_image (h : IsHolderCurveWith α Cγ γ) : IsCompact (γ '' Set.Icc 0 1) :=
  isCompact_Icc.image_of_continuousOn h.continuousOn

theorem isConnected_image (h : IsHolderCurveWith α Cγ γ) : IsConnected (γ '' Set.Icc 0 1) :=
  (isConnected_Icc zero_le_one).image γ h.continuousOn

end
end IsHolderCurveWith

/-- A map `γ : ℝ → ℝⁿ` is an `(α, β)`-bi-Hölder curve on `[0, 1]` with constant `Cγ` if
`0 < α ≤ β`, `1 ≤ Cγ`, and `Cγ⁻¹ * |x - y| ^ β ≤ dist (γ x) (γ y) ≤ Cγ * |x - y| ^ α` for all
`x, y ∈ [0, 1]`. -/
def IsBiHolderCurveWith {n : ℕ} (α β Cγ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < α ∧ α ≤ β ∧ 1 ≤ Cγ ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      Cγ⁻¹ * |x - y| ^ β ≤ dist (γ x) (γ y) ∧ dist (γ x) (γ y) ≤ Cγ * |x - y| ^ α

/-- Definitional unfolding of `IsBiHolderCurveWith`. -/
theorem isBiHolderCurveWith_def {n : ℕ} (α β Cγ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsBiHolderCurveWith α β Cγ γ =
      (0 < α ∧ α ≤ β ∧ 1 ≤ Cγ ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          Cγ⁻¹ * |x - y| ^ β ≤ dist (γ x) (γ y) ∧ dist (γ x) (γ y) ≤ Cγ * |x - y| ^ α) := by
  rfl

@[simp, grind =]
theorem isBiHolderCurveWith_iff {n : ℕ} {α β Cγ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsBiHolderCurveWith α β Cγ γ ↔
      0 < α ∧ α ≤ β ∧ 1 ≤ Cγ ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          Cγ⁻¹ * |x - y| ^ β ≤ dist (γ x) (γ y) ∧ dist (γ x) (γ y) ≤ Cγ * |x - y| ^ α := by
  rfl

namespace IsBiHolderCurveWith

section
variable {n : ℕ} {α β Cγ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}

theorem alpha_pos (h : IsBiHolderCurveWith α β Cγ γ) : 0 < α := h.1
theorem alpha_le_beta (h : IsBiHolderCurveWith α β Cγ γ) : α ≤ β := h.2.1
theorem beta_pos (h : IsBiHolderCurveWith α β Cγ γ) : 0 < β := h.alpha_pos.trans_le h.alpha_le_beta
theorem one_le_const (h : IsBiHolderCurveWith α β Cγ γ) : 1 ≤ Cγ := h.2.2.1
theorem const_pos (h : IsBiHolderCurveWith α β Cγ γ) : 0 < Cγ := zero_lt_one.trans_le h.one_le_const

theorem le_dist (h : IsBiHolderCurveWith α β Cγ γ) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : Cγ⁻¹ * |x - y| ^ β ≤ dist (γ x) (γ y) :=
  (h.2.2.2 x hx y hy).1

theorem dist_le (h : IsBiHolderCurveWith α β Cγ γ) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : dist (γ x) (γ y) ≤ Cγ * |x - y| ^ α :=
  (h.2.2.2 x hx y hy).2
end

theorem injOn {n : ℕ} {α β Cγ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsBiHolderCurveWith α β Cγ γ) :
    InjOn γ (Set.Icc 0 1) := by
  intro x hx y hy hxy
  by_contra hne
  have hpos : 0 < Cγ⁻¹ * |x - y| ^ β :=
    mul_pos (inv_pos.mpr h.const_pos) (Real.rpow_pos_of_pos (abs_sub_pos.mpr hne) β)
  have hle := h.le_dist hx hy
  rw [hxy, dist_self] at hle
  exact hpos.not_ge hle

/-- Every `(α, β)`-bi-Hölder curve on `[0, 1]` automatically satisfies `α ≤ 1`. -/
theorem alpha_le_one {n : ℕ} {α β Cγ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsBiHolderCurveWith α β Cγ γ) :
    α ≤ 1 := by
  by_contra! hgt
  have hsub : 0 < α - 1 := sub_pos.mpr hgt
  have hCpos : 0 < Cγ := h.const_pos
  obtain ⟨M, hM⟩ := exists_nat_gt ((Cγ ^ 2) ^ (1 / (α - 1)))
  set N : ℕ := M + 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos M)
  have hMN : (Cγ ^ 2) ^ (1 / (α - 1)) < N := hM.trans (Nat.cast_lt.mpr (Nat.lt_succ_self M))
  have h01 : Cγ⁻¹ ≤ dist (γ 0) (γ 1) := by
    simpa using h.le_dist (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hsum : dist (γ 0) (γ 1) ≤ (N : ℝ) * (Cγ * ((N : ℝ)⁻¹) ^ α) := by
    have htel := dist_le_range_sum_dist (fun k : ℕ ↦ γ ((k : ℝ) / N)) N
    simp only [Nat.cast_zero, zero_div, div_self hNpos.ne'] at htel
    refine htel.trans ?_
    calc
      ∑ i ∈ Finset.range N, dist (γ ((i : ℝ) / N)) (γ (((i + 1 : ℕ) : ℝ) / N))
        ≤ ∑ _ ∈ Finset.range N, Cγ * ((N : ℝ)⁻¹) ^ α := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hi_mem : (i : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (Nat.cast_nonneg i) hNpos.le,
              (div_le_one hNpos).mpr (Nat.cast_le.mpr hi.le)⟩
          have hi1_mem : ((i + 1 : ℕ) : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
              (div_le_one hNpos).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hi))⟩
          have hstep := h.dist_le hi_mem hi1_mem
          have hdiff : |(i : ℝ) / N - ((i + 1 : ℕ) : ℝ) / N| = (N : ℝ)⁻¹ := by
            have h1 : (i : ℝ) / N - ((i + 1 : ℕ) : ℝ) / N = -((N : ℝ)⁻¹) := by
              push_cast
              ring
            rw [h1, abs_neg, abs_of_pos (inv_pos.mpr hNpos)]
          rwa [hdiff] at hstep
      _ = (N : ℝ) * (Cγ * ((N : ℝ)⁻¹) ^ α) := by simp
  have hrpow : (N : ℝ) * ((N : ℝ)⁻¹) ^ α = ((N : ℝ) ^ (α - 1))⁻¹ := by
    rw [Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le,
      ← Real.rpow_one_add' hNpos.le (by linarith), ← Real.rpow_neg hNpos.le]
    congr 1
    ring
  have hle : (N : ℝ) ^ (α - 1) ≤ Cγ ^ 2 := by
    have h1 : Cγ⁻¹ ≤ Cγ * ((N : ℝ) ^ (α - 1))⁻¹ := by
      calc
        Cγ⁻¹ ≤ dist (γ 0) (γ 1) := h01
        _ ≤ (N : ℝ) * (Cγ * ((N : ℝ)⁻¹) ^ α) := hsum
        _ = Cγ * ((N : ℝ) * ((N : ℝ)⁻¹) ^ α) := by ring
        _ = Cγ * ((N : ℝ) ^ (α - 1))⁻¹ := by rw [hrpow]
    have hNpow_pos : 0 < (N : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos hNpos _
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hCpos hNpow_pos).le
    have hleft : Cγ * (N : ℝ) ^ (α - 1) * Cγ⁻¹ = (N : ℝ) ^ (α - 1) := by
      field_simp [hCpos.ne']
    have hright : Cγ * (N : ℝ) ^ (α - 1) * (Cγ * ((N : ℝ) ^ (α - 1))⁻¹) = Cγ ^ 2 := by
      field_simp [hNpow_pos.ne']
    linarith
  have hlt : Cγ ^ 2 < (N : ℝ) ^ (α - 1) := by
    have hbase : 0 ≤ (Cγ ^ 2) ^ (1 / (α - 1)) := by positivity
    calc
      Cγ ^ 2 = ((Cγ ^ 2) ^ (1 / (α - 1))) ^ (α - 1) := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hsub.ne', Real.rpow_one]
      _ < (N : ℝ) ^ (α - 1) := Real.rpow_lt_rpow hbase hMN hsub
  exact hlt.not_ge hle

/-- Every `(α, β)`-bi-Hölder curve with constant `Cγ` is an `α`-Hölder curve with constant `Cγ`. -/
theorem isHolderCurveWith {n : ℕ} {α β Cγ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsBiHolderCurveWith α β Cγ γ) :
    IsHolderCurveWith α Cγ γ :=
  ⟨h.alpha_pos, h.alpha_le_one, h.one_le_const, fun _ hx _ hy ↦ h.dist_le hx hy⟩

end IsBiHolderCurveWith

/-- The `r`-appropriate scale `k_η(r) := -log_{2^η}(r)` for exponent `η` and radius `r`. -/
noncomputable def appropriateScale (η r : ℝ) : ℝ :=
  -Real.logb (2 ^ η) r

/-- Definitional unfolding of `appropriateScale`. -/
theorem appropriateScale_def (η r : ℝ) :
    appropriateScale η r = -Real.logb (2 ^ η) r := by
  rfl

/-- Explicit natural-logarithm formula for `appropriateScale`. -/
theorem appropriateScale_eq_neg_log_div (η r : ℝ) :
    appropriateScale η r = -Real.log r / (η * Real.log 2) := by
  rw [appropriateScale_def, Real.logb, Real.log_rpow zero_lt_two, neg_div]

/-- For `0 < η` and `0 < r < 1`, `0 < appropriateScale η r`. -/
theorem appropriateScale_pos {η r : ℝ} (hη : 0 < η) (hr₀ : 0 < r) (hr₁ : r < 1) :
    0 < appropriateScale η r := by
  rw [appropriateScale_eq_neg_log_div]
  exact div_pos (neg_pos.mpr (Real.log_neg hr₀ hr₁)) (mul_pos hη (Real.log_pos one_lt_two))

/-- For `0 < η` and `0 < r`, `(2 : ℝ) ^ (appropriateScale η r * η) = r⁻¹`. -/
theorem rpow_two_appropriateScale_mul {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    (2 : ℝ) ^ (appropriateScale η r * η) = r⁻¹ := by
  have hb1 : 1 < (2 : ℝ) ^ η := Real.one_lt_rpow one_lt_two hη
  rw [appropriateScale_def, mul_comm, Real.rpow_mul zero_le_two, Real.rpow_neg (by positivity),
    Real.rpow_logb (by positivity) hb1.ne' hr]

/-- For `0 < η` and `0 < r`, `(2 : ℝ) ^ appropriateScale η r = r ^ (-1 / η)`. -/
theorem rpow_two_appropriateScale {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    (2 : ℝ) ^ appropriateScale η r = r ^ (-1 / η) := by
  calc
    (2 : ℝ) ^ appropriateScale η r
      = ((2 : ℝ) ^ (appropriateScale η r * η)) ^ (1 / η) := by
        rw [← Real.rpow_mul zero_le_two, mul_assoc, mul_one_div_cancel hη.ne', mul_one]
    _ = (r⁻¹) ^ (1 / η) := by rw [rpow_two_appropriateScale_mul hη hr]
    _ = (r ^ (-1 : ℝ)) ^ (1 / η) := by rw [Real.rpow_neg_one]
    _ = r ^ (-1 / η) := by
      rw [← Real.rpow_mul hr.le]
      congr 1
      ring

/-- For `0 < η` and `0 < r`, `(2 : ℝ) ^ (appropriateScale η r * (1 - η)) = r ^ ((η - 1) / η)`. -/
theorem rpow_two_appropriateScale_mul_one_sub {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    (2 : ℝ) ^ (appropriateScale η r * (1 - η)) = r ^ ((η - 1) / η) := by
  rw [Real.rpow_mul zero_le_two, rpow_two_appropriateScale hη hr, ← Real.rpow_mul hr.le]
  congr 1
  ring

/-! ### Elementary measure bounds: two-ball minimizer and diameter estimates -/

/-- For any `a, b ∈ ℝⁿ` and `0 < r`, the line segment `segment ℝ a b` is an `r`-maximum distance
minimizer of `Metric.closedBall a r ∪ Metric.closedBall b r`. -/
theorem isMaxDistMinimizer_segment_union_closedBall {n : ℕ}
    (a b : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    IsMaxDistMinimizer (Metric.closedBall a r ∪ Metric.closedBall b r) r (segment ℝ a b) := by
  rw [isMaxDistMinimizer_iff_forall_le]
  have hcov : Metric.closedBall a r ∪ Metric.closedBall b r ⊆
      Metric.cthickening r (segment ℝ a b) :=
    union_subset (closedBall_subset_cthickening (left_mem_segment ℝ a b) r)
      (closedBall_subset_cthickening (right_mem_segment ℝ a b) r)
  refine ⟨isRectifiableCurve_segment a b, hcov, fun Γ' hΓ' hEΓ' ↦ ?_⟩
  rw [hausdorffMeasure_segment]
  rcases eq_or_ne a b with rfl | hab
  · simp
  · have hdpos : 0 < dist a b := dist_pos.mpr hab
    let u : EuclideanSpace ℝ (Fin n) := (dist a b)⁻¹ • (b - a)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdpos.le), ← dist_eq_norm, dist_comm b a,
        inv_mul_cancel₀ hdpos.ne']
    have hu_inner : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    let p₁ : EuclideanSpace ℝ (Fin n) := a - r • u
    let p₂ : EuclideanSpace ℝ (Fin n) := b + r • u
    have hp₁ : p₁ ∈ Metric.cthickening r Γ' := by
      apply hEΓ' (Or.inl _)
      rw [mem_closedBall, dist_eq_norm, show p₁ - a = -(r • u) by simp [p₁], norm_neg, norm_smul,
        Real.norm_of_nonneg hr.le, hu_norm, mul_one]
    have hp₂ : p₂ ∈ Metric.cthickening r Γ' := by
      apply hEΓ' (Or.inr _)
      rw [mem_closedBall, dist_eq_norm, show p₂ - b = r • u by simp [p₂], norm_smul,
        Real.norm_of_nonneg hr.le, hu_norm, mul_one]
    rw [cthickening_eq_setOf_exists_dist_le hΓ'.isCompact hr.le] at hp₁ hp₂
    rcases hp₁ with ⟨x, hxΓ', hpx⟩
    rcases hp₂ with ⟨y, hyΓ', hpy⟩
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪z - a, u⟫
    have hlip : LipschitzOnWith 1 f Γ' := by
      refine (LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_).lipschitzOnWith
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
        show f z₁ - f z₂ = ⟪z₁ - z₂, u⟫ by simp [f, ← inner_sub_left]]
      exact (abs_real_inner_le_norm (z₁ - z₂) u).trans_eq (by rw [hu_norm, mul_one])
    have hfx : f x ≤ 0 := by
      have hx_eq : x - a = (x - p₁) - r • u := by dsimp [p₁]; abel
      have hcs : ⟪x - p₁, u⟫ ≤ r := by
        calc
          ⟪x - p₁, u⟫ ≤ ‖x - p₁‖ * ‖u‖ := real_inner_le_norm _ _
          _ ≤ r * 1 := by
            rw [hu_norm, ← dist_eq_norm, dist_comm]
            exact mul_le_mul_of_nonneg_right hpx zero_le_one
          _ = r := mul_one r
      have hcalc : f x = ⟪x - p₁, u⟫ - r := by
        dsimp [f]
        rw [hx_eq, inner_sub_left, real_inner_smul_left, hu_inner, mul_one]
      linarith
    have hfy : dist a b ≤ f y := by
      have hba : b - a = (dist a b) • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hdpos.ne']
      have hy_eq : y - a = (dist a b + r) • u - (p₂ - y) := by
        calc
          y - a = (b - a) + r • u - (p₂ - y) := by dsimp [p₂]; abel
          _ = (dist a b + r) • u - (p₂ - y) := by rw [hba, add_smul]
      have hcs : ⟪p₂ - y, u⟫ ≤ r := by
        calc
          ⟪p₂ - y, u⟫ ≤ ‖p₂ - y‖ * ‖u‖ := real_inner_le_norm _ _
          _ ≤ r * 1 := by
            rw [hu_norm, ← dist_eq_norm]
            exact mul_le_mul_of_nonneg_right hpy zero_le_one
          _ = r := mul_one r
      have hcalc : f y = (dist a b + r) - ⟪p₂ - y, u⟫ := by
        dsimp [f]
        rw [hy_eq, inner_sub_left, real_inner_smul_left, hu_inner, mul_one]
      linarith
    have hdiff : dist a b ≤ |f y - f x| :=
      (by linarith : dist a b ≤ f y - f x).trans (le_abs_self _)
    calc
      edist a b = ENNReal.ofReal (dist a b) := edist_dist a b
      _ ≤ ENNReal.ofReal |f y - f x| := ENNReal.ofReal_le_ofReal hdiff
      _ ≤ μH[1] Γ' := ofReal_abs_sub_le_hausdorffMeasure_of_lipschitzOnWith hΓ'.isPreconnected
          hxΓ' hyΓ' hlip

/-- For any `a, b ∈ ℝⁿ` and `0 < r`,
`mdpInfimum (Metric.closedBall a r ∪ Metric.closedBall b r) r = dist a b`. -/
theorem mdpInfimum_union_closedBall {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    mdpInfimum (Metric.closedBall a r ∪ Metric.closedBall b r) r = dist a b := by
  have hmin := (isMaxDistMinimizer_segment_union_closedBall a b hr).toReal_hausdorffMeasure_eq
  rw [← hmin, hausdorffMeasure_segment, edist_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- One-dimensional specialization of the two-ball minimizer result on `EuclideanSpace ℝ (Fin 1)`
for real endpoints `a, b ∈ ℝ` embedded via `EuclideanSpace.single 0`. -/
theorem isMaxDistMinimizer_segment_union_closedBall_fin_one (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    IsMaxDistMinimizer
      (Metric.closedBall (EuclideanSpace.single (0 : Fin 1) a) r ∪
        Metric.closedBall (EuclideanSpace.single (0 : Fin 1) b) r)
      r
      (segment ℝ (EuclideanSpace.single (0 : Fin 1) a) (EuclideanSpace.single (0 : Fin 1) b)) :=
  isMaxDistMinimizer_segment_union_closedBall _ _ hr

/-- One-dimensional MDP value `|a - b|` for two closed `r`-balls centered at `a, b ∈ ℝ` in
`EuclideanSpace ℝ (Fin 1)`. -/
theorem mdpInfimum_union_closedBall_fin_one (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    mdpInfimum
      (Metric.closedBall (EuclideanSpace.single (0 : Fin 1) a) r ∪
        Metric.closedBall (EuclideanSpace.single (0 : Fin 1) b) r) r = |a - b| := by
  rw [mdpInfimum_union_closedBall _ _ hr, EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

private theorem exists_mem_dist_eq_diam {X : Type*} [MetricSpace X] {E : Set X}
    (hE : IsCompact E) (hEne : E.Nonempty) :
    ∃ a ∈ E, ∃ b ∈ E, dist a b = Metric.diam E := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmax⟩ :=
    (hE.prod hE).exists_isMaxOn (hEne.prod hEne) continuous_dist.continuousOn
  refine ⟨a, ha, b, hb, le_antisymm (dist_le_diam_of_mem hE.isBounded ha hb) ?_⟩
  exact diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ isMaxOn_iff.mp hmax (x, y) ⟨hx, hy⟩

/-- Diameter lower bound for neighborhood MDP: for any compact set `E ⊆ ℝⁿ` and `0 < r`,
`Metric.diam E ≤ mdpInfimum (Metric.cthickening r E) r`. -/
theorem diam_le_mdpInfimum_cthickening {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsCompact E) {r : ℝ} (hr : 0 < r) :
    Metric.diam E ≤ mdpInfimum (Metric.cthickening r E) r := by
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · simp
  · obtain ⟨a, ha, b, hb, hab⟩ := exists_mem_dist_eq_diam hE hEne
    have hsub : Metric.closedBall a r ∪ Metric.closedBall b r ⊆ Metric.cthickening r E :=
      union_subset (closedBall_subset_cthickening ha r) (closedBall_subset_cthickening hb r)
    calc
      Metric.diam E = dist a b := hab.symm
      _ = mdpInfimum (Metric.closedBall a r ∪ Metric.closedBall b r) r :=
        (mdpInfimum_union_closedBall a b hr).symm
      _ ≤ mdpInfimum (Metric.cthickening r E) r :=
        mdpInfimum_mono_set hsub hE.isBounded.cthickening hr

/-- Un-thickened diameter lower bound: for any compact set `E ⊆ ℝⁿ` and `0 < r`,
`Metric.diam E - 2 * r ≤ mdpInfimum E r`. -/
theorem sub_two_mul_le_mdpInfimum {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsCompact E) {r : ℝ} (hr : 0 < r) :
    Metric.diam E - 2 * r ≤ mdpInfimum E r := by
  rw [le_mdpInfimum_iff_of_isBounded hE.isBounded hr]
  intro Γ hΓ hEΓ
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · have hneg : Metric.diam (∅ : Set (EuclideanSpace ℝ (Fin n))) - 2 * r ≤ 0 := by
      simp only [diam_empty, zero_sub, Left.neg_nonpos_iff]
      linarith
    exact hneg.trans ENNReal.toReal_nonneg
  · obtain ⟨a, ha, b, hb, hab⟩ := exists_mem_dist_eq_diam hE hEne
    have ha' : a ∈ {x | ∃ y ∈ Γ, dist x y ≤ r} :=
      cthickening_eq_setOf_exists_dist_le hΓ.isCompact hr.le ▸ hEΓ ha
    have hb' : b ∈ {x | ∃ y ∈ Γ, dist x y ≤ r} :=
      cthickening_eq_setOf_exists_dist_le hΓ.isCompact hr.le ▸ hEΓ hb
    rcases ha' with ⟨x, hx, hax⟩
    rcases hb' with ⟨y, hy, hby⟩
    have htri : Metric.diam E ≤ dist x y + 2 * r := by
      calc
        Metric.diam E = dist a b := hab.symm
        _ ≤ dist a x + dist x y + dist y b := dist_triangle4 a x y b
        _ = dist x y + (dist a x + dist b y) := by rw [dist_comm y b]; ring
        _ ≤ dist x y + 2 * r := by linarith
    linarith [hΓ.dist_le_toReal_hausdorffMeasure hx hy]

/-- When `E ⊆ ℝⁿ` is compact and `0 < r ≤ Metric.diam E / 4`,
`Metric.diam E / 2 ≤ mdpInfimum E r`. -/
theorem half_diam_le_mdpInfimum {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsCompact E) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ Metric.diam E / 4) :
    Metric.diam E / 2 ≤ mdpInfimum E r := by
  linarith [sub_two_mul_le_mdpInfimum hE hr₀]

end Papers.arxiv_2309_08055
