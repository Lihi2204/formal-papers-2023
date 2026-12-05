module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Santiago
   Díaz-Madrigal, Pavel Gumenyuk, "Centralizers of non-elliptic univalent self-maps and the
   embeddability problem in the unit disc", arXiv:2311.04134, https://arxiv.org/abs/2311.04134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HolomorphicSemigroup.KoenigsClassification
public import Papers.arxiv_2311_04134.Appendix
public import Papers.arxiv_2311_04134.SemigroupModels

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Topology.Circle.Degree

/-!
# Semigroup Lifting Between Unit Disc and Upper Half-Plane (`arXiv:2311.04134`)

Formalization of Section 7 (`\label{PR_semigroup-lifitng}` Parts (A)–(E), `\label{PR_forExample}`
Part (A), lines 1508–1570) and the commuting-semigroup generator proportionality lemma
(`[conTauraso, Theorem 4]`, §8 lines 1668, 1680) from
`main.tex` (`arXiv:2311.04134`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Bornology Complex Filter Function Metric Set Topology
open scoped ContDiff Manifold Real

/-! ### UHP One-Parameter Semigroups and Cayley Conjugation -/

section UHPAndCayley

/-- Continuous one-parameter semigroup of holomorphic self-maps of `upperHalfPlaneSet`. -/
@[expose] def IsHolomorphicSemigroupUHP (Ψ : ℝ → ℂ → ℂ) : Prop :=
  (∀ t ≥ 0, DifferentiableOn ℂ (Ψ t) upperHalfPlaneSet ∧
    Set.MapsTo (Ψ t) upperHalfPlaneSet upperHalfPlaneSet) ∧
  Set.EqOn (Ψ 0) id upperHalfPlaneSet ∧
  (∀ t ≥ 0, ∀ s ≥ 0, Set.EqOn (Ψ (t + s)) (Ψ t ∘ Ψ s) upperHalfPlaneSet) ∧
  TendstoLocallyUniformlyOn Ψ id (𝓝[≥] 0) upperHalfPlaneSet

@[simp, grind =]
lemma isHolomorphicSemigroupUHP_iff {Ψ : ℝ → ℂ → ℂ} : IsHolomorphicSemigroupUHP Ψ ↔
    (∀ t ≥ 0, DifferentiableOn ℂ (Ψ t) upperHalfPlaneSet ∧
      Set.MapsTo (Ψ t) upperHalfPlaneSet upperHalfPlaneSet) ∧
    Set.EqOn (Ψ 0) id upperHalfPlaneSet ∧
    (∀ t ≥ 0, ∀ s ≥ 0, Set.EqOn (Ψ (t + s)) (Ψ t ∘ Ψ s) upperHalfPlaneSet) ∧
    TendstoLocallyUniformlyOn Ψ id (𝓝[≥] 0) upperHalfPlaneSet := Iff.rfl

lemma IsHolomorphicSemigroupUHP.differentiableOn {Ψ : ℝ → ℂ → ℂ}
    (hΨ : IsHolomorphicSemigroupUHP Ψ) {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableOn ℂ (Ψ t) upperHalfPlaneSet := (hΨ.1 t ht).1

lemma IsHolomorphicSemigroupUHP.mapsTo {Ψ : ℝ → ℂ → ℂ} (hΨ : IsHolomorphicSemigroupUHP Ψ)
    {t : ℝ} (ht : 0 ≤ t) : Set.MapsTo (Ψ t) upperHalfPlaneSet upperHalfPlaneSet := (hΨ.1 t ht).2

lemma IsHolomorphicSemigroupUHP.mem_uhp {Ψ : ℝ → ℂ → ℂ} (hΨ : IsHolomorphicSemigroupUHP Ψ)
    {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    Ψ t w ∈ upperHalfPlaneSet := hΨ.mapsTo ht hw

lemma IsHolomorphicSemigroupUHP.zero_apply {Ψ : ℝ → ℂ → ℂ} (hΨ : IsHolomorphicSemigroupUHP Ψ)
    {w : ℂ} (hw : w ∈ upperHalfPlaneSet) : Ψ 0 w = w := hΨ.2.1 hw

lemma IsHolomorphicSemigroupUHP.add_apply {Ψ : ℝ → ℂ → ℂ} (hΨ : IsHolomorphicSemigroupUHP Ψ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    Ψ (t + s) w = Ψ t (Ψ s w) := hΨ.2.2.1 t ht s hs hw

lemma IsHolomorphicSemigroupUHP.tendstoLocallyUniformlyOn {Ψ : ℝ → ℂ → ℂ}
    (hΨ : IsHolomorphicSemigroupUHP Ψ) :
    TendstoLocallyUniformlyOn Ψ id (𝓝[≥] 0) upperHalfPlaneSet := hΨ.2.2.2

lemma IsHolomorphicSemigroupUHP.tendsto_zero {Ψ : ℝ → ℂ → ℂ}
    (hΨ : IsHolomorphicSemigroupUHP Ψ) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    Tendsto (fun t : ℝ ↦ Ψ t w) (𝓝[≥] 0) (𝓝 w) := hΨ.tendstoLocallyUniformlyOn.tendsto_at hw

/-- Conjugate a unit-disc semigroup `φ` to `upperHalfPlaneSet` via `z ↦ I * (1 + z) / (1 - z)`. -/
@[expose] def cayleyDiscToUHPSemigroup (φ : ℝ → ℂ → ℂ) (t : ℝ) (w : ℂ) : ℂ :=
  I * (1 + φ t ((w - I) / (w + I))) / (1 - φ t ((w - I) / (w + I)))

/-- Conjugate a UHP semigroup `Ψ` to `unitDisc` via `w ↦ (w - I) / (w + I)`. -/
@[expose] def uhpSemigroupToDisc (Ψ : ℝ → ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  (Ψ t (I * (1 + z) / (1 - z)) - I) / (Ψ t (I * (1 + z) / (1 - z)) + I)

private lemma cayley_ball_mem_uhp {z : ℂ} (hz : z ∈ unitDisc) :
    I * (1 + z) / (1 - z) ∈ upperHalfPlaneSet :=
  mem_upperHalfPlaneSet_iff.mpr (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hz)

private lemma cayley_uhp_mem_ball {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    (w - I) / (w + I) ∈ unitDisc :=
  TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo (mem_upperHalfPlaneSet_iff.mp hw)

private lemma cayley_comp_inv_ball {z : ℂ} (hz : z ∈ unitDisc) :
    (I * (1 + z) / (1 - z) - I) / (I * (1 + z) / (1 - z) + I) = z := by
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by subst h; simp at hz
  rw [show I * (1 + z) / (1 - z) + I = 2 * I / (1 - z) by field_simp; ring,
    show I * (1 + z) / (1 - z) - I = 2 * I * z / (1 - z) by field_simp; ring]
  field_simp [I_ne_zero]

private lemma inv_comp_cayley_uhp {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    I * (1 + (w - I) / (w + I)) / (1 - (w - I) / (w + I)) = w :=
  TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
    (TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hw).le)

private lemma differentiableOn_cayleyInv_ball :
    DifferentiableOn ℂ (fun z : ℂ ↦ I * (1 + z) / (1 - z)) unitDisc := fun _ hz ↦
  (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub
    (fun h ↦ by subst h; simp at hz)).differentiableAt.differentiableWithinAt

private lemma differentiableOn_cayley_uhp :
    DifferentiableOn ℂ (fun w : ℂ ↦ (w - I) / (w + I)) upperHalfPlaneSet :=
  TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono
    fun _ hw ↦ (mem_upperHalfPlaneSet_iff.mp hw).le

private lemma tendstoLocallyUniformlyOn_conj {U V : Set ℂ} {f g : ℂ → ℂ} {H : ℝ → ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hg_cont : ContinuousOn g U) (hf_cont : ContinuousOn f V)
    (hg_maps : MapsTo g U V) (hfg : ∀ u ∈ U, f (g u) = u)
    (hH : TendstoLocallyUniformlyOn H id (𝓝[≥] 0) V) :
    TendstoLocallyUniformlyOn (fun t u ↦ f (H t (g u))) id (𝓝[≥] 0) U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]; intro K hKU hKc
  have hKc' := hKc.image_of_continuousOn (hg_cont.mono hKU)
  obtain ⟨δ, hδ, hthick⟩ := hKc'.exists_thickening_subset_open hV
    ((image_mono hKU).trans hg_maps.image_subset)
  have hf_uc := hKc'.cthickening.uniformContinuousOn_of_continuous (hf_cont.mono
    ((cthickening_subset_thickening' hδ (half_lt_self hδ) _).trans hthick))
  have hHunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mp hH (g '' K)
    ((image_mono hKU).trans hg_maps.image_subset) hKc'
  rw [Metric.tendstoUniformlyOn_iff] at hHunif ⊢; intro ε hε
  obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp hf_uc ε hε
  filter_upwards [hHunif (min η (δ / 2)) (lt_min hη (half_pos hδ))] with t ht u huK
  have hgu : g u ∈ g '' K := mem_image_of_mem g huK
  have hd : dist (H t (g u)) (g u) < min η (δ / 2) := by simpa [dist_comm] using ht (g u) hgu
  rw [show id u = f (g u) from (hfg u (hKU huK)).symm, dist_comm]
  exact hη_unif _ (mem_cthickening_of_dist_le _ (g u) _ _ hgu (hd.le.trans (min_le_right _ _)))
    _ (self_subset_cthickening _ hgu) (hd.trans_le (min_le_left _ _))

/-- Cayley-conjugation of an `IsHolomorphicSemigroupUHP` is a `Complex.IsHolomorphicSemigroup`. -/
theorem IsHolomorphicSemigroupUHP.toDisc {Ψ : ℝ → ℂ → ℂ} (hΨ : IsHolomorphicSemigroupUHP Ψ) :
    Complex.IsHolomorphicSemigroup (uhpSemigroupToDisc Ψ) :=
  Complex.isHolomorphicSemigroup_iff.mpr ⟨fun t ht ↦ ⟨differentiableOn_cayley_uhp.comp
    ((hΨ.differentiableOn ht).comp differentiableOn_cayleyInv_ball fun _ h ↦ cayley_ball_mem_uhp h)
    fun _ h ↦ hΨ.mapsTo ht (cayley_ball_mem_uhp h),
    fun _ hz ↦ cayley_uhp_mem_ball (hΨ.mapsTo ht (cayley_ball_mem_uhp hz))⟩,
    fun _ hz ↦ by dsimp only [uhpSemigroupToDisc, id]; rw [hΨ.zero_apply (cayley_ball_mem_uhp hz),
      cayley_comp_inv_ball hz],
    fun t ht s hs _ hz ↦ by dsimp only [uhpSemigroupToDisc, Function.comp_apply]; rw [
      inv_comp_cayley_uhp (hΨ.mapsTo hs (cayley_ball_mem_uhp hz)),
      hΨ.add_apply ht hs (cayley_ball_mem_uhp hz)],
    tendstoLocallyUniformlyOn_conj isOpen_ball isOpen_upperHalfPlaneSet
      differentiableOn_cayleyInv_ball.continuousOn differentiableOn_cayley_uhp.continuousOn
      (fun _ h ↦ cayley_ball_mem_uhp h) (fun _ h ↦ cayley_comp_inv_ball h)
      hΨ.tendstoLocallyUniformlyOn⟩

/-- Cayley-conjugation of a `Complex.IsHolomorphicSemigroup` is an `IsHolomorphicSemigroupUHP`. -/
theorem isHolomorphicSemigroupUHP_cayleyDiscToUHP {φ : ℝ → ℂ → ℂ}
    (hφ : Complex.IsHolomorphicSemigroup φ) :
    IsHolomorphicSemigroupUHP (cayleyDiscToUHPSemigroup φ) :=
  isHolomorphicSemigroupUHP_iff.mpr ⟨fun t ht ↦ ⟨differentiableOn_cayleyInv_ball.comp
    ((hφ.differentiableOn ht).comp differentiableOn_cayley_uhp fun _ h ↦ cayley_uhp_mem_ball h)
    fun _ h ↦ hφ.mapsTo ht (cayley_uhp_mem_ball h),
    fun _ hw ↦ cayley_ball_mem_uhp (hφ.mapsTo ht (cayley_uhp_mem_ball hw))⟩,
    fun _ hw ↦ by dsimp only [cayleyDiscToUHPSemigroup, id]; rw [
      hφ.zero_apply (cayley_uhp_mem_ball hw), inv_comp_cayley_uhp hw],
    fun t ht s hs _ hw ↦ by dsimp only [cayleyDiscToUHPSemigroup, Function.comp_apply]; rw [
      cayley_comp_inv_ball (hφ.mapsTo hs (cayley_uhp_mem_ball hw)),
      hφ.add_apply ht hs (cayley_uhp_mem_ball hw)],
    tendstoLocallyUniformlyOn_conj isOpen_upperHalfPlaneSet isOpen_ball
      differentiableOn_cayley_uhp.continuousOn differentiableOn_cayleyInv_ball.continuousOn
      (fun _ h ↦ cayley_uhp_mem_ball h) (fun _ h ↦ inv_comp_cayley_uhp h)
      hφ.tendstoLocallyUniformlyOn⟩

/-- Every map `Ψ t` (`t ≥ 0`) of a UHP semigroup is univalent on `upperHalfPlaneSet`. -/
theorem IsHolomorphicSemigroupUHP.injOn {Ψ : ℝ → ℂ → ℂ} (hΨ : IsHolomorphicSemigroupUHP Ψ)
    {t : ℝ} (ht : 0 ≤ t) : Set.InjOn (Ψ t) upperHalfPlaneSet := fun w₁ hw₁ w₂ hw₂ heq ↦ by
  apply TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.injOn
    (mem_upperHalfPlaneSet_iff.mp hw₁) (mem_upperHalfPlaneSet_iff.mp hw₂)
  refine hΨ.toDisc.injOn ht (cayley_uhp_mem_ball hw₁) (cayley_uhp_mem_ball hw₂) ?_
  dsimp only [uhpSemigroupToDisc]; rw [inv_comp_cayley_uhp hw₁, inv_comp_cayley_uhp hw₂, heq]

/-- Canonical UHP infinitesimal generator `G_Ψ` transported from `uhpSemigroupToDisc Ψ`. -/
@[expose] def uhpSemigroupGenerator (Ψ : ℝ → ℂ → ℂ) (w : ℂ) : ℂ :=
  -(I / 2) * (w + I) ^ 2 * Complex.semigroupVelocity (uhpSemigroupToDisc Ψ) ((w - I) / (w + I))

/-- Infinitesimal generator predicate on `upperHalfPlaneSet`: `∂_t Ψ_t(w) = G(Ψ_t(w))`. -/
@[expose] def IsInfinitesimalGeneratorUHPOf (G : ℂ → ℂ) (Ψ : ℝ → ℂ → ℂ) : Prop :=
  IsHolomorphicSemigroupUHP Ψ ∧ DifferentiableOn ℂ G upperHalfPlaneSet ∧
  (∀ w ∈ upperHalfPlaneSet, Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (Ψ t w - w)) (𝓝[>] 0) (𝓝 (G w))) ∧
  (∀ w ∈ upperHalfPlaneSet, ∀ t ≥ 0,
    HasDerivWithinAt (fun s : ℝ ↦ Ψ s w) (G (Ψ t w)) (Set.Ici 0) t)

lemma isInfinitesimalGeneratorUHPOf_iff {G : ℂ → ℂ} {Ψ : ℝ → ℂ → ℂ} :
    IsInfinitesimalGeneratorUHPOf G Ψ ↔ IsHolomorphicSemigroupUHP Ψ ∧
      DifferentiableOn ℂ G upperHalfPlaneSet ∧
      (∀ w ∈ upperHalfPlaneSet, Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (Ψ t w - w)) (𝓝[>] 0) (𝓝 (G w))) ∧
      (∀ w ∈ upperHalfPlaneSet, ∀ t ≥ 0,
        HasDerivWithinAt (fun s : ℝ ↦ Ψ s w) (G (Ψ t w)) (Set.Ici 0) t) := Iff.rfl

/-- The canonical velocity field `uhpSemigroupGenerator Ψ` is the infinitesimal generator of `Ψ`. -/
theorem IsHolomorphicSemigroupUHP.isInfinitesimalGeneratorUHPOf {Ψ : ℝ → ℂ → ℂ}
    (hΨ : IsHolomorphicSemigroupUHP Ψ) :
    IsInfinitesimalGeneratorUHPOf (uhpSemigroupGenerator Ψ) Ψ := by
  have hf := hΨ.toDisc.isInfinitesimalGeneratorOf_neg_semigroupVelocity
  have hv : DifferentiableOn ℂ (Complex.semigroupVelocity (uhpSemigroupToDisc Ψ)) unitDisc := by
    rw [unitDisc_def]; exact hf.differentiableOn.neg.congr fun z _ ↦ (neg_neg _).symm
  have hG_diff : DifferentiableOn ℂ (uhpSemigroupGenerator Ψ) upperHalfPlaneSet :=
    ((differentiableOn_const (-(I / 2))).mul ((differentiableOn_id.add
      (differentiableOn_const I)).pow 2)).mul
      (hv.comp differentiableOn_cayley_uhp fun _ h ↦ cayley_uhp_mem_ball h)
  have hderiv : ∀ w ∈ upperHalfPlaneSet, ∀ t ≥ 0,
      HasDerivWithinAt (fun s : ℝ ↦ Ψ s w) (uhpSemigroupGenerator Ψ (Ψ t w)) (Ici 0) t := by
    intro w hw t ht; have hΨt := hΨ.mapsTo ht hw
    have hd_φ : HasDerivWithinAt (fun s : ℝ ↦ uhpSemigroupToDisc Ψ s ((w - I) / (w + I)))
        (Complex.semigroupVelocity (uhpSemigroupToDisc Ψ)
          (uhpSemigroupToDisc Ψ t ((w - I) / (w + I)))) (Ici 0) t := by
      simpa using hf.hasDerivWithinAt (cayley_uhp_mem_ball hw) ht
    have heq_φ : uhpSemigroupToDisc Ψ t ((w - I) / (w + I)) = (Ψ t w - I) / (Ψ t w + I) := by
      dsimp only [uhpSemigroupToDisc]; rw [inv_comp_cayley_uhp hw]
    have hwI := TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hΨt).le
    have hd_Cinv : HasDerivAt (fun u : ℂ ↦ I * (1 + u) / (1 - u))
        (-(I / 2) * (Ψ t w + I) ^ 2) ((Ψ t w - I) / (Ψ t w + I)) := by
      refine (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub fun h ↦ lt_irrefl 1
        (by simpa [h] using cayley_uhp_mem_ball hΨt)).congr_deriv ?_
      field_simp [hwI]; ring_nf; simp [I_sq]
    rw [← heq_φ] at hd_Cinv
    refine ((hd_Cinv.scomp_hasDerivWithinAt t hd_φ).congr_deriv
      (by rw [smul_eq_mul, mul_comm, heq_φ]; rfl)).congr
      (fun s hs ↦ by dsimp only [Function.comp_apply, uhpSemigroupToDisc]; rw [
        inv_comp_cayley_uhp hw, inv_comp_cayley_uhp (hΨ.mapsTo hs hw)])
      (by dsimp only [Function.comp_apply, uhpSemigroupToDisc]; rw [
        inv_comp_cayley_uhp hw, inv_comp_cayley_uhp hΨt])
  refine ⟨hΨ, hG_diff, fun w hw ↦ ?_, hderiv⟩
  have hd0 := hderiv w hw 0 le_rfl; rw [hΨ.zero_apply hw] at hd0
  exact ((hasDerivWithinAt_iff_tendsto_slope.mp hd0).mono_left (nhdsWithin_mono 0 (s := Ioi 0)
    (t := Ici 0 \ {0}) fun _ ht ↦ ⟨ht.le, ht.ne'⟩)).congr' (eventually_nhdsWithin_of_forall
    fun s _ ↦ by simp [slope_def_module, hΨ.zero_apply hw, Complex.real_smul])

/-- The velocity field `uhpSemigroupGenerator Ψ` is holomorphic on `upperHalfPlaneSet`. -/
theorem IsHolomorphicSemigroupUHP.differentiable_velocity {Ψ : ℝ → ℂ → ℂ}
    (hΨ : IsHolomorphicSemigroupUHP Ψ) :
    DifferentiableOn ℂ (uhpSemigroupGenerator Ψ) upperHalfPlaneSet :=
  hΨ.isInfinitesimalGeneratorUHPOf.2.1

/-- Uniqueness of the UHP infinitesimal generator on `upperHalfPlaneSet`. -/
theorem IsInfinitesimalGeneratorUHPOf.eqOn {G₁ G₂ : ℂ → ℂ} {Ψ : ℝ → ℂ → ℂ}
    (h₁ : IsInfinitesimalGeneratorUHPOf G₁ Ψ) (h₂ : IsInfinitesimalGeneratorUHPOf G₂ Ψ) :
    Set.EqOn G₁ G₂ upperHalfPlaneSet := fun _ hw ↦
  tendsto_nhds_unique (h₁.2.2.1 _ hw) (h₂.2.2.1 _ hw)

lemma IsInfinitesimalGeneratorUHPOf.hasDerivAt {G : ℂ → ℂ} {Ψ : ℝ → ℂ → ℂ}
    (h : IsInfinitesimalGeneratorUHPOf G Ψ) {w : ℂ} (hw : w ∈ upperHalfPlaneSet)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (fun s : ℝ ↦ Ψ s w) (G (Ψ t w)) t :=
  (h.2.2.2 w hw t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Non-elliptic one-parameter semigroup on `upperHalfPlaneSet`. -/
@[expose] def IsNonEllipticSemigroupUHP (Ψ : ℝ → ℂ → ℂ) : Prop :=
  IsHolomorphicSemigroupUHP Ψ ∧ ∀ w ∈ upperHalfPlaneSet, ∃ t > (0 : ℝ), Ψ t w ≠ w

/-- Parabolic one-parameter semigroup on `upperHalfPlaneSet`. -/
@[expose] def IsParabolicSemigroupUHP (Ψ : ℝ → ℂ → ℂ) : Prop :=
  IsNonEllipticSemigroupUHP Ψ ∧ Complex.IsParabolicSemigroup (uhpSemigroupToDisc Ψ)

/-- Parabolic one-parameter semigroup of zero hyperbolic step on `upperHalfPlaneSet`. -/
@[expose] def IsParabolicZeroStepUHP (Ψ : ℝ → ℂ → ℂ) : Prop :=
  IsNonEllipticSemigroupUHP Ψ ∧ Complex.IsParabolic0HS (uhpSemigroupToDisc Ψ)

lemma IsHolomorphicSemigroupUHP.isNonElliptic_iff_toDisc {Ψ : ℝ → ℂ → ℂ}
    (hΨ : IsHolomorphicSemigroupUHP Ψ) :
    IsNonEllipticSemigroupUHP Ψ ↔ Complex.IsNonEllipticSemigroup (uhpSemigroupToDisc Ψ) := by
  rw [Complex.isNonEllipticSemigroup_iff]; refine ⟨fun ⟨_, h⟩ ↦ ⟨hΨ.toDisc, fun z hz ↦ ?_⟩,
    fun ⟨_, h⟩ ↦ ⟨hΨ, fun w hw ↦ ?_⟩⟩
  · obtain ⟨t, ht, hne⟩ := h _ (cayley_ball_mem_uhp hz); refine ⟨t, ht, fun heq ↦ hne ?_⟩
    have h1 := congrArg (fun u : ℂ ↦ I * (1 + u) / (1 - u)) heq
    dsimp only [uhpSemigroupToDisc] at h1
    rwa [inv_comp_cayley_uhp (hΨ.mapsTo ht.le (cayley_ball_mem_uhp hz))] at h1
  · obtain ⟨t, ht, hne⟩ := h _ (cayley_uhp_mem_ball hw); refine ⟨t, ht, fun heq ↦ hne ?_⟩
    dsimp only [uhpSemigroupToDisc]; rw [inv_comp_cayley_uhp hw, heq]

/-- Koenigs map on `upperHalfPlaneSet` induced by `Complex.koenigsMap (uhpSemigroupToDisc Ψ)`. -/
@[expose] def uhpKoenigsMap (Ψ : ℝ → ℂ → ℂ) (w : ℂ) : ℂ :=
  Complex.koenigsMap (uhpSemigroupToDisc Ψ) ((w - I) / (w + I))

lemma uhpSemigroupGenerator_ne_zero {Ψ : ℝ → ℂ → ℂ} (hΨ : IsNonEllipticSemigroupUHP Ψ)
    {w : ℂ} (hw : w ∈ upperHalfPlaneSet) : uhpSemigroupGenerator Ψ w ≠ 0 := by
  have hdisc := hΨ.1.isNonElliptic_iff_toDisc.mp hΨ
  have hvel := hdisc.generator_ne_zero
    hdisc.isHolomorphicSemigroup.isInfinitesimalGeneratorOf_neg_semigroupVelocity
    (cayley_uhp_mem_ball hw)
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero I_ne_zero two_ne_zero))
    (pow_ne_zero 2 (TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hw).le)))
    fun h0 ↦ hvel (by simp [h0])

lemma hasDerivAt_uhpKoenigsMap {Ψ : ℝ → ℂ → ℂ} (hΨ : IsNonEllipticSemigroupUHP Ψ)
    {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    HasDerivAt (uhpKoenigsMap Ψ) ((uhpSemigroupGenerator Ψ w)⁻¹) w := by
  have hdisc := hΨ.1.isNonElliptic_iff_toDisc.mp hΨ
  have hwI := TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hw).le
  have hC : HasDerivAt (fun u : ℂ ↦ (u - I) / (u + I)) (2 * I / (w + I) ^ 2) w :=
    (((hasDerivAt_id' w).sub_const I).div ((hasDerivAt_id' w).add_const I) hwI).congr_deriv
      (by field_simp [hwI]; ring)
  refine ((hdisc.isKoenigsMap_koenigsMap.2 _ (cayley_uhp_mem_ball hw)).comp w hC).congr_deriv ?_
  dsimp only [uhpSemigroupGenerator]
  have hinv : -(I / 2) * (w + I) ^ 2 * (2 * I / (w + I) ^ 2) = 1 := by
    field_simp [hwI]; rw [I_sq]; ring
  rw [mul_inv, mul_comm (-(I / 2) * (w + I) ^ 2)⁻¹, (inv_eq_of_mul_eq_one_right hinv).symm]

lemma uhpKoenigsMap_apply_semigroup {Ψ : ℝ → ℂ → ℂ} (hΨ : IsNonEllipticSemigroupUHP Ψ)
    {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    uhpKoenigsMap Ψ (Ψ t w) = uhpKoenigsMap Ψ w + (t : ℂ) := by
  have hdisc := hΨ.1.isNonElliptic_iff_toDisc.mp hΨ
  have hflow := (Complex.isKoenigsMap_iff.mp hdisc.isKoenigsMap_koenigsMap.1).2.2 t ht _
    (cayley_uhp_mem_ball hw)
  dsimp only [uhpKoenigsMap]
  rwa [show uhpSemigroupToDisc Ψ t ((w - I) / (w + I)) = (Ψ t w - I) / (Ψ t w + I) from by
    dsimp only [uhpSemigroupToDisc]; rw [inv_comp_cayley_uhp hw]] at hflow

lemma semigroupSelfMap_denjoyWolffPoint_eq {φ : ℝ → ℂ → ℂ} (hφ : Complex.IsNonEllipticSemigroup φ) :
    HolSelfMap.denjoyWolffPoint (semigroupSelfMap hφ.isHolomorphicSemigroup zero_le_one).toHolMap =
      Complex.denjoyWolffPt φ := by
  let f₁ := semigroupSelfMap hφ.isHolomorphicSemigroup zero_le_one
  refine HolSelfMap.denjoyWolffPoint_eq_of_tendsto_iterate
    ((isNonEllipticSemigroup_iff_isNonElliptic_one hφ.isHolomorphicSemigroup).mp
      hφ).not_isEllipticAut (z := ⟨0, zero_mem_unitDisc⟩)
    (((hφ.tendsto_denjoyWolffPt zero_mem_unitDisc).comp tendsto_natCast_atTop_atTop).congr
      fun n ↦ ?_)
  induction n with
  | zero => simpa using hφ.isHolomorphicSemigroup.zero_apply zero_mem_unitDisc
  | succ k ih =>
    dsimp only [Function.comp_apply] at ih ⊢
    rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one, add_comm (k : ℝ) 1,
      hφ.isHolomorphicSemigroup.add_apply zero_le_one (Nat.cast_nonneg k) zero_mem_unitDisc, ih]
    have hk : f₁.toHolMap.toComplexFun^[k] ((⟨0, zero_mem_unitDisc⟩ : unitDisc) : ℂ) ∈
        unitDisc := by rw [HolSelfMap.iterate_toComplexFun_eq]; exact (f₁.toHolMap^[k] _).2
    rw [f₁.toHolMap.toComplexFun_apply_of_mem hk, UnivalentMap.coe_toHolMap, coe_semigroupSelfMap]

lemma isParabolicSemigroup_iff_isParabolic_one {φ : ℝ → ℂ → ℂ}
    (hφ : Complex.IsNonEllipticSemigroup φ) : Complex.IsParabolicSemigroup φ ↔
      HolSelfMap.IsParabolic (semigroupSelfMap hφ.isHolomorphicSemigroup zero_le_one).toHolMap := by
  let f₁ := semigroupSelfMap hφ.isHolomorphicSemigroup zero_le_one
  have hne := (isNonEllipticSemigroup_iff_isNonElliptic_one hφ.isHolomorphicSemigroup).mp hφ
  have hang0 := (hφ.hasAngularDerivAt_denjoyWolffPt zero_le_one).1
  rw [mul_one] at hang0
  obtain ⟨h1, h2, hnt⟩ := Complex.hasAngularDerivAt_iff.mp hang0
  have hang_f := HolSelfMap.hasAngularDerivAt_multiplier_of_isNonElliptic hne
  rw [semigroupSelfMap_denjoyWolffPoint_eq hφ] at hang_f
  have hang_eq : Complex.HasAngularDerivAt f₁.toHolMap.toComplexFun (Complex.denjoyWolffPt φ)
      (Complex.denjoyWolffPt φ) ((Real.exp (-Complex.spectralValue φ) : ℝ) : ℂ) :=
    Complex.hasAngularDerivAt_iff.mpr ⟨h1, h2, Complex.hasNontangentialLimit_iff.mpr fun M hM ↦
      ((Complex.hasNontangentialLimit_iff.mp hnt) M hM).congr' (eventually_nhdsWithin_of_forall
        fun z hz ↦ by dsimp only; rw [f₁.toHolMap.toComplexFun_apply_of_mem
          (Complex.stolzRegion_subset_ball _ _ hz), UnivalentMap.coe_toHolMap,
          coe_semigroupSelfMap])⟩
  rw [Complex.isParabolicSemigroup_iff, HolSelfMap.isParabolic_iff_re_eq_one,
    hang_f.unique_deriv hang_eq]
  refine ⟨fun ⟨_, hμ⟩ ↦ ⟨hne, by simp [hμ]⟩, fun ⟨_, h1⟩ ↦ ⟨hφ, ?_⟩⟩
  have hsp : Real.exp (-Complex.spectralValue φ) = 1 := by simpa [← Complex.ofReal_exp] using h1
  linarith [Real.exp_injective (hsp.trans Real.exp_zero.symm)]

lemma isParabolic0HS_iff_isZeroHyperbolicStep_one {φ : ℝ → ℂ → ℂ}
    (hφ : Complex.IsNonEllipticSemigroup φ) : Complex.IsParabolic0HS φ ↔
      HolSelfMap.IsParabolic
        (semigroupSelfMap hφ.isHolomorphicSemigroup zero_le_one).toHolMap ∧
      HolSelfMap.IsZeroHyperbolicStep
        (semigroupSelfMap hφ.isHolomorphicSemigroup zero_le_one).toHolMap := by
  let f₁ := semigroupSelfMap hφ.isHolomorphicSemigroup zero_le_one
  have hne := (isNonEllipticSemigroup_iff_isNonElliptic_one hφ.isHolomorphicSemigroup).mp hφ
  obtain ⟨c, hc⟩ := koenigsFun_eq_koenigsMap_add_const hφ
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDisc ↦ Complex.koenigsMap φ z.1) := by
    rw [show (fun z : unitDisc ↦ Complex.koenigsMap φ z.1) = fun z ↦ koenigsFun f₁ z - c from
      funext fun z ↦ by rw [hc z]; ring]
    exact (koenigsFun_mdifferentiable f₁).sub mdifferentiable_const
  have hK := Complex.isKoenigsMap_iff.mp hφ.isKoenigsMap_koenigsMap.1
  have hspan : abelSpan (fun z : unitDisc ↦ Complex.koenigsMap φ z.1) 1 =
      horizStrip (Complex.koenigsImRange (Complex.koenigsDomain φ)) := by
    rw [abelSpan_def, ← iUnion_sub_nat_koenigsDomain_eq hφ]; refine iUnion_congr fun n ↦ ?_; ext w
    simp only [mul_one, Complex.koenigsDomain_def, mem_image, mem_range]
    exact ⟨fun ⟨u, ⟨z, hz⟩, hu⟩ ↦ ⟨u, ⟨z.1, z.2, hz⟩, hu⟩,
      fun ⟨u, ⟨z, hz, hzu⟩, hu⟩ ↦ ⟨u, ⟨⟨z, hz⟩, hzu⟩, hu⟩⟩
  rw [abelSpan_eq_univ_iff_isParabolic_zeroStep hne hmd (fun a b h ↦ Subtype.ext (hK.2.1 a.2 b.2 h))
    (fun z ↦ by simpa [coe_semigroupSelfMap] using hK.2.2 1 zero_le_one z.1 z.2), hspan]
  refine ⟨fun h0hs ↦ by rw [h0hs.imRange_eq_univ_and_exists_slit.1]; ext; simp, fun huniv ↦ ?_⟩
  have him : Complex.koenigsImRange (Complex.koenigsDomain φ) = univ := eq_univ_of_forall fun y ↦ by
    simpa [mem_horizStrip_iff] using (huniv.symm ▸ mem_univ ((y : ℂ) * I) :
      ((y : ℂ) * I) ∈ horizStrip (Complex.koenigsImRange (Complex.koenigsDomain φ)))
  have hpar := ((abelSpan_eq_univ_iff_isParabolic_zeroStep hne hmd
    (fun a b h ↦ Subtype.ext (hK.2.1 a.2 b.2 h))
    (fun z ↦ by simpa [coe_semigroupSelfMap] using hK.2.2 1 zero_le_one z.1 z.2)).mpr
    (by rw [hspan, him]; ext; simp)).1
  refine ⟨(isParabolicSemigroup_iff_isParabolic_one hφ).mpr hpar, ?_, ?_⟩ <;> rw [him] <;>
    [rintro ⟨a, ha⟩; rintro ⟨b, hb⟩]
  · linarith [ha (mem_univ (a - 1))]
  · linarith [hb (mem_univ (b + 1))]

lemma isParabolicSemigroupUHP_iff_isParabolic_one {Ψ : ℝ → ℂ → ℂ}
    (hΨ : IsNonEllipticSemigroupUHP Ψ) : IsParabolicSemigroupUHP Ψ ↔
      HolSelfMap.IsParabolic (semigroupSelfMap hΨ.1.toDisc zero_le_one).toHolMap := by
  have hdisc := hΨ.1.isNonElliptic_iff_toDisc.mp hΨ
  exact ⟨fun h ↦ (isParabolicSemigroup_iff_isParabolic_one hdisc).mp h.2,
    fun h ↦ ⟨hΨ, (isParabolicSemigroup_iff_isParabolic_one hdisc).mpr h⟩⟩

lemma isParabolicZeroStepUHP_iff_isZeroHyperbolicStep_one {Ψ : ℝ → ℂ → ℂ}
    (hΨ : IsNonEllipticSemigroupUHP Ψ) : IsParabolicZeroStepUHP Ψ ↔
      HolSelfMap.IsParabolic (semigroupSelfMap hΨ.1.toDisc zero_le_one).toHolMap ∧
      HolSelfMap.IsZeroHyperbolicStep (semigroupSelfMap hΨ.1.toDisc zero_le_one).toHolMap := by
  have hdisc := hΨ.1.isNonElliptic_iff_toDisc.mp hΨ
  exact ⟨fun h ↦ (isParabolic0HS_iff_isZeroHyperbolicStep_one hdisc).mp h.2,
    fun h ↦ ⟨hΨ, (isParabolic0HS_iff_isZeroHyperbolicStep_one hdisc).mpr h⟩⟩

end UHPAndCayley

/-! ### Proposition `\label{PR_semigroup-lifitng}` Parts (A)–(E) -/

section PropositionSemigroupLifting

private lemma intCast_eq_of_norm_sub_lt_one {m k : ℤ} (h : ‖(m : ℂ) - (k : ℂ)‖ < 1) : m = k := by
  by_contra hne
  have hge : (1 : ℝ) ≤ |(m - k : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  have hnorm : ‖(m : ℂ) - (k : ℂ)‖ = |(m - k : ℝ)| := by
    simpa [← Complex.ofReal_intCast] using Complex.norm_real ((m : ℝ) - (k : ℝ))
  linarith

private lemma eq_const_of_isPreconnected_intValued {α : Type*} [TopologicalSpace α]
    {S : Set α} (hS : IsPreconnected S) {D : α → ℂ} (hDc : ContinuousOn D S)
    (hDz : ∀ x ∈ S, ∃ k : ℤ, D x = k) {x₀ : α} (hx₀ : x₀ ∈ S) :
    ∀ x ∈ S, D x = D x₀ := by
  obtain ⟨k, hk⟩ := hDz x₀ hx₀
  have hsub : D '' S ⊆ ball (k : ℂ) (1 / 2) := (hS.image D hDc).subset_left_of_subset_union
    isOpen_ball isClosed_closedBall.isOpen_compl
    (Set.disjoint_compl_right_iff_subset.mpr ball_subset_closedBall)
    (by
      rintro _ ⟨x, hx, rfl⟩; obtain ⟨m, hm⟩ := hDz x hx; rw [hm]
      rcases eq_or_ne m k with rfl | hmk
      · exact Or.inl (mem_ball_self (by norm_num))
      · exact Or.inr fun hmem ↦ hmk (intCast_eq_of_norm_sub_lt_one
          ((dist_eq_norm (m : ℂ) (k : ℂ) ▸ mem_closedBall.mp hmem).trans_lt (by norm_num))))
    ⟨k, ⟨x₀, hx₀, hk⟩, mem_ball_self (by norm_num)⟩
  intro x hx; obtain ⟨m, hm⟩ := hDz x hx
  have hball : ‖(m : ℂ) - (k : ℂ)‖ < 1 / 2 := by
    simpa [mem_ball, dist_eq_norm, hm] using hsub ⟨x, hx, rfl⟩
  rw [hm, hk, intCast_eq_of_norm_sub_lt_one (hball.trans (by norm_num))]

private lemma eqOn_upperHalfPlaneSet_of_eq_I {F₁ F₂ : ℂ → ℂ}
    (h₁ : ContinuousOn F₁ upperHalfPlaneSet) (h₂ : ContinuousOn F₂ upperHalfPlaneSet)
    (hexp : ∀ w ∈ upperHalfPlaneSet, expTwoPiI (F₁ w) = expTwoPiI (F₂ w))
    (hI : F₁ I = F₂ I) : Set.EqOn F₁ F₂ upperHalfPlaneSet := fun w hw ↦ by
  have h := eq_const_of_isPreconnected_intValued isConnected_upperHalfPlaneSet.isPreconnected
    (h₁.sub h₂) (fun u hu ↦ (expTwoPiI_eq_iff.mp (hexp u hu)).elim fun k hk ↦
      ⟨k, sub_eq_iff_eq_add'.mpr hk⟩) I_mem_upperHalfPlaneSet w hw
  change F₁ w - F₂ w = F₁ I - F₂ I at h
  rw [hI, sub_self] at h; exact sub_eq_zero.mp h

private lemma exists_continuousOn_circle_lift {γ : ℝ → Circle} (hγ : ContinuousOn γ (Ici 0))
    (hγ0 : γ 0 = 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Ici 0) ∧ θ 0 = 0 ∧ ∀ t ≥ 0, Circle.exp (θ t) = γ t := by
  let seg : ∀ s : ℝ, Path (γ 0) (γ (max s 0)) := fun s ↦
    ⟨⟨fun u : unitInterval ↦ γ ((u : ℝ) * max s 0),
        hγ.comp_continuous (continuous_subtype_val.mul continuous_const)
          fun u ↦ mul_nonneg u.2.1 (le_max_right s 0)⟩, by simp, by simp⟩
  refine ⟨fun s ↦ Circle.angleChange (seg s), fun t (ht : 0 ≤ t) ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · let T : ℝ := t + 1; have hT : 0 < T := by linarith
    obtain ⟨Θ, hΘ⟩ := Circle.exists_lift (seg T)
    let g : ℝ → ℝ := fun s ↦ Θ (Set.projIcc 0 1 zero_le_one (s / T)) - Θ 0
    have hg : Continuous g :=
      (Θ.continuous.comp (continuous_projIcc.comp (continuous_id.div_const T))).sub continuous_const
    have heq : ∀ s ∈ Icc (0 : ℝ) T, Circle.angleChange (seg s) = g s := fun s hs ↦ by
      let φs : unitInterval → unitInterval := fun u ↦
        Set.projIcc 0 1 zero_le_one ((u : ℝ) * (s / T))
      have hφ_coe : ∀ u : unitInterval, (φs u : ℝ) = (u : ℝ) * (s / T) := fun u ↦
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one
          ⟨mul_nonneg u.2.1 (div_nonneg hs.1 hT.le),
          (mul_le_mul u.2.2 (div_le_one_of_le₀ hs.2 hT.le) (div_nonneg hs.1 hT.le)
            zero_le_one).trans_eq (one_mul _)⟩)
      have hsub : Circle.angleChange (seg s) = Θ (φs 1) - Θ (φs 0) :=
        Circle.angleChange_eq_sub (seg s) (Θ.continuous.comp
          (continuous_projIcc.comp (continuous_subtype_val.mul continuous_const))) fun u ↦ by
            change Circle.exp (Θ (φs u)) = seg s u
            rw [hΘ (φs u)]; dsimp only [seg, Path.coe_mk_mk]; congr 1
            rw [hφ_coe u, max_eq_left hT.le, max_eq_left hs.1]; field_simp [hT.ne']
      simpa [g, φs, hφ_coe] using hsub
    refine hg.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
      (heq t ⟨ht, (lt_add_one t).le⟩)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t))] with
      s (hs0 : 0 ≤ s) (hsT : s < T)
    exact heq s ⟨hs0, hsT.le⟩
  · exact (Circle.angleChange_eq_sub (seg 0) (continuous_const (y := (0 : ℝ)))
      fun _ ↦ by simp [seg, hγ0]).trans (sub_self _)
  · simpa [max_eq_left ht, hγ0] using Circle.exp_angleChange (seg t)

private lemma tendstoUniformlyOn_discSemigroup_of_fixZero {φ : ℝ → ℂ → ℂ}
    (hφ : Complex.IsHolomorphicSemigroup φ) (h0 : ∀ t ≥ 0, φ t 0 = 0)
    {t₀ R : ℝ} (ht₀ : 0 ≤ t₀) (hR : R < 1) :
    TendstoUniformlyOn φ (φ t₀) (𝓝[Ici 0] t₀) (closedBall 0 R) := by
  have hnorm : ∀ t ≥ 0, ∀ z ∈ closedBall (0 : ℂ) R, φ t z ∈ closedBall (0 : ℂ) R := fun t ht z hz ↦
    mem_closedBall_zero_iff.mpr <| (Complex.IsSchwarzMap.norm_le_norm (Complex.isSchwarzMap_iff.mpr
      ⟨hφ.differentiableOn ht, hφ.mapsTo ht, h0 t ht⟩) (closedBall_subset_ball hR hz)).trans
      (mem_closedBall_zero_iff.mp hz)
  have h0unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
    hφ.tendstoLocallyUniformlyOn (closedBall 0 R) (closedBall_subset_ball hR)
    (isCompact_closedBall 0 R)
  rw [Metric.tendstoUniformlyOn_iff] at h0unif ⊢; intro ε hε
  obtain ⟨δ, hδ, hδ_u⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h0unif ε hε))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδ)] with
    t ht hball z hz
  have hdist : |t - t₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hball
  rcases le_or_gt t₀ t with hle | hlt
  · rw [show φ t z = φ (t - t₀) (φ t₀ z) from by
      rw [← hφ.add_apply (sub_nonneg.mpr hle) ht₀ (closedBall_subset_ball hR hz), sub_add_cancel]]
    exact hδ_u (y := t - t₀)
      (by simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] using hdist)
      (sub_nonneg.mpr hle) (φ t₀ z) (hnorm t₀ ht₀ z hz)
  · rw [show φ t₀ z = φ (t₀ - t) (φ t z) from by
      rw [← hφ.add_apply (sub_nonneg.mpr hlt.le) ht (closedBall_subset_ball hR hz), sub_add_cancel],
      dist_comm]
    have hdist' : |t₀ - t| < δ := by rwa [abs_sub_comm]
    exact hδ_u (y := t₀ - t) (by simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)] using hdist')
      (sub_nonneg.mpr hlt.le) (φ t z) (hnorm t ht z hz)

private lemma tendstoLocallyUniformlyOn_uhp_of_lift {φ Ψ : ℝ → ℂ → ℂ}
    (hφ : Complex.IsHolomorphicSemigroup φ) (h0 : ∀ t ≥ 0, φ t 0 = 0)
    (hΨ_diff : ∀ t ≥ 0, DifferentiableOn ℂ (Ψ t) upperHalfPlaneSet)
    (hlift : ∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, expTwoPiI (Ψ t w) = φ t (expTwoPiI w))
    (hI_cont : ContinuousOn (fun t ↦ Ψ t I) (Ici 0)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    TendstoLocallyUniformlyOn Ψ (Ψ t₀) (𝓝[Ici 0] t₀) upperHalfPlaneSet := by
  let U : Set ℂ := {w ∈ upperHalfPlaneSet |
    ∃ δ > 0, TendstoUniformlyOn Ψ (Ψ t₀) (𝓝[Ici 0] t₀) (ball w δ)}
  have hU_open : IsOpen U := Metric.isOpen_iff.mpr fun w ⟨hw, δ, hδ, hunif⟩ ↦ by
    refine ⟨min δ (w.im / 2), lt_min hδ (half_pos hw), fun u hu ↦ ⟨?_,
      δ - dist u w, sub_pos.mpr ((mem_ball.mp hu).trans_le (min_le_left _ _)),
      hunif.mono (ball_subset_ball' (by linarith))⟩⟩
    have him := (abs_im_le_norm (u - w)).trans_lt
      ((dist_eq_norm u w ▸ mem_ball.mp hu).trans_le (min_le_right _ _))
    rw [sub_im] at him; change 0 < u.im
    linarith [(abs_lt.mp him).1, mem_upperHalfPlaneSet_iff.mp hw]
  have hstep : ∀ w₁ ∈ upperHalfPlaneSet, (∀ δ₁ > 0, ∃ w₀ ∈ ball w₁ δ₁ ∩ upperHalfPlaneSet,
      Tendsto (fun t ↦ Ψ t w₀) (𝓝[Ici 0] t₀) (𝓝 (Ψ t₀ w₀))) → w₁ ∈ U := by
    intro w₁ hw₁ hex
    obtain ⟨r, hr, ψ, hψ_diff, hψ_maps, _, _, hψ_inv⟩ := exists_localInverse_expTwoPiI_at
      (V := ball (Ψ t₀ w₁) (1 / 4)) (w₀ := Ψ t₀ w₁) isOpen_ball (mem_ball_self (by norm_num))
    obtain ⟨δ₂, hδ₂, hδ₂_Ψ⟩ := Metric.continuousAt_iff.mp ((hΨ_diff t₀ ht₀).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hw₁)).continuousAt (1 / 4) (by norm_num)
    obtain ⟨δ₃, hδ₃, hδ₃_φ⟩ := Metric.continuousAt_iff.mp
      (((hφ.differentiableOn ht₀).differentiableAt
        (isOpen_unitDisc.mem_nhds (expTwoPiI_mem_unitDisc_iff.mpr hw₁))).continuousAt.comp
        differentiable_expTwoPiI.continuous.continuousAt) (r / 4) (by positivity)
    let δ : ℝ := min (w₁.im / 2) (min δ₂ δ₃)
    have hδ : 0 < δ := lt_min (half_pos hw₁) (lt_min hδ₂ hδ₃)
    obtain ⟨w₀, ⟨hw₀_ball, _⟩, hw₀_lim⟩ := hex δ hδ
    have hball_uhp : ball w₁ δ ⊆ upperHalfPlaneSet := fun u hu ↦ by
      have him := (abs_im_le_norm (u - w₁)).trans_lt
        ((dist_eq_norm u w₁ ▸ mem_ball.mp hu).trans_le (min_le_left _ _))
      rw [sub_im] at him; change 0 < u.im
      linarith [(abs_lt.mp him).1, mem_upperHalfPlaneSet_iff.mp hw₁]
    have hΨw : ∀ w ∈ ball w₁ δ, Ψ t₀ w ∈ ball (Ψ t₀ w₁) (1 / 4) := fun w hw ↦
      hδ₂_Ψ ((mem_ball.mp hw).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hφw : ∀ w ∈ ball w₁ δ, φ t₀ (expTwoPiI w) ∈ ball (expTwoPiI (Ψ t₀ w₁)) (r / 4) :=
      fun w hw ↦ hlift t₀ ht₀ w₁ hw₁ ▸ hδ₃_φ ((mem_ball.mp hw).trans_le
        ((min_le_right _ _).trans (min_le_right _ _)))
    let R₀ : ℝ := Real.exp (-Real.pi * w₁.im)
    have hR₀ : R₀ < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hw₁)
    have hexp_mem : ∀ w ∈ ball w₁ δ, expTwoPiI w ∈ closedBall (0 : ℂ) R₀ := fun w hw ↦ by
      rw [mem_closedBall_zero_iff, norm_expTwoPiI]
      have him := (abs_im_le_norm (w - w₁)).trans_lt
        ((dist_eq_norm w w₁ ▸ mem_ball.mp hw).trans_le (min_le_left _ _))
      rw [sub_im] at him; exact Real.exp_le_exp.mpr (by nlinarith [(abs_lt.mp him).1, Real.pi_pos])
    have hlift_loc : ∀ {t : ℝ}, 0 ≤ t → Ψ t w₀ ∈ ball (Ψ t₀ w₁) (1 / 4) →
        (∀ z ∈ closedBall (0 : ℂ) R₀, dist (φ t z) (φ t₀ z) < r / 4) →
        ∀ w ∈ ball w₁ δ, Ψ t w = ψ (φ t (expTwoPiI w)) := fun {t} ht hw₀t hφt w hw ↦ by
      have hφ_mem : ∀ u ∈ ball w₁ δ, φ t (expTwoPiI u) ∈ ball (expTwoPiI (Ψ t₀ w₁)) r :=
        fun u hu ↦ mem_ball.mpr <| (dist_triangle _ (φ t₀ (expTwoPiI u)) _).trans_lt
          (by linarith [hφt _ (hexp_mem u hu), mem_ball.mp (hφw u hu)])
      have hDc : ContinuousOn (fun u ↦ Ψ t u - ψ (φ t (expTwoPiI u))) (ball w₁ δ) :=
        ((hΨ_diff t ht).continuousOn.mono hball_uhp).sub (hψ_diff.continuousOn.comp
          ((hφ.differentiableOn ht).continuousOn.comp
            differentiable_expTwoPiI.continuous.continuousOn
            fun u hu ↦ closedBall_subset_ball hR₀ (hexp_mem u hu)) fun u hu ↦ hφ_mem u hu)
      have hDz : ∀ u ∈ ball w₁ δ, ∃ k : ℤ, Ψ t u - ψ (φ t (expTwoPiI u)) = k := fun u hu ↦
        (expTwoPiI_eq_iff.mp (by rw [hlift t ht u (hball_uhp hu), hψ_inv _ (hφ_mem u hu)])).elim
          fun k hk ↦ ⟨k, sub_eq_iff_eq_add'.mpr hk⟩
      have hc := eq_const_of_isPreconnected_intValued (convex_ball w₁ δ).isPreconnected hDc hDz
        hw₀_ball w hw
      obtain ⟨k, hk⟩ := hDz w₀ hw₀_ball
      have h0norm : ‖(k : ℂ) - (0 : ℤ)‖ < 1 := by
        rw [Int.cast_zero, sub_zero, ← hk, ← dist_eq_norm]
        exact (dist_triangle _ (Ψ t₀ w₁) _).trans_lt (by
          linarith [mem_ball.mp hw₀t, dist_comm (Ψ t₀ w₁) (ψ (φ t (expTwoPiI w₀))) ▸
            mem_ball.mp (hψ_maps (hφ_mem w₀ hw₀_ball))])
      rw [hk, intCast_eq_of_norm_sub_lt_one h0norm, Int.cast_zero] at hc; exact sub_eq_zero.mp hc
    have ht₀_eq := hlift_loc ht₀ (hΨw w₀ hw₀_ball)
      fun _ _ ↦ by rw [dist_self]; exact div_pos hr (by norm_num)
    have hψ_uc :=
      (isCompact_closedBall (expTwoPiI (Ψ t₀ w₁)) (r / 2)).uniformContinuousOn_of_continuous
        (hψ_diff.continuousOn.mono (closedBall_subset_ball (by linarith)))
    refine ⟨hw₁, δ, hδ, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp hψ_uc ε hε
    filter_upwards [self_mem_nhdsWithin,
      hw₀_lim.eventually (isOpen_ball.mem_nhds (hΨw w₀ hw₀_ball)),
      Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_discSemigroup_of_fixZero hφ h0 ht₀ hR₀)
        (min η (r / 4)) (lt_min hη (by positivity))] with t ht hw₀t hφt w hw
    rw [ht₀_eq w hw, hlift_loc ht hw₀t (fun z hz ↦
      by simpa [dist_comm] using (hφt z hz).trans_le (min_le_right _ _)) w hw, dist_comm]
    exact hη_unif _ (mem_closedBall.mpr <| (dist_triangle _ (φ t₀ (expTwoPiI w)) _).trans (by
      linarith [show dist (φ t (expTwoPiI w)) (φ t₀ (expTwoPiI w)) < r / 4 from
        by simpa [dist_comm] using (hφt _ (hexp_mem w hw)).trans_le (min_le_right _ _),
        mem_ball.mp (hφw w hw)])) _ (mem_closedBall.mpr (by linarith [mem_ball.mp (hφw w hw)]))
      (by simpa [dist_comm] using (hφt _ (hexp_mem w hw)).trans_le (min_le_left _ _))
  have hI_mem : I ∈ U := hstep I I_mem_upperHalfPlaneSet fun δ₁ hδ₁ ↦
    ⟨I, ⟨mem_ball_self hδ₁, I_mem_upperHalfPlaneSet⟩, (hI_cont t₀ ht₀).tendsto⟩
  have hU_eq : upperHalfPlaneSet ⊆ U :=
    isConnected_upperHalfPlaneSet.isPreconnected.subset_left_of_subset_union hU_open
      isClosed_closure.isOpen_compl (Set.disjoint_compl_right_iff_subset.mpr subset_closure)
      (fun w hw ↦ by
        by_cases hcl : w ∈ closure U
        · refine Or.inl (hstep w hw fun δ₁ hδ₁ ↦ ?_)
          obtain ⟨w₀, hw₀_U, hw₀_ball⟩ := Metric.mem_closure_iff.mp hcl δ₁ hδ₁
          obtain ⟨δ', hδ', hunif'⟩ := hw₀_U.2
          exact ⟨w₀, ⟨by simpa [mem_ball, dist_comm] using hw₀_ball, hw₀_U.1⟩,
            hunif'.tendsto_at (mem_ball_self hδ')⟩
        · exact Or.inr hcl) ⟨I, I_mem_upperHalfPlaneSet, hI_mem⟩
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun w hw ↦ ?_
  obtain ⟨δ, hδ, hunif⟩ := (hU_eq hw).2
  exact ⟨ball w δ, nhdsWithin_le_nhds (ball_mem_nhds w hδ), hunif⟩

/-- **Proposition `\label{PR_semigroup-lifitng}` Part (A)**: a disc semigroup `(φ_t)` fixing `0`
lifts uniquely via `expTwoPiI` to a periodic UHP semigroup `(Ψ_t)`. -/
theorem existsUnique_uhpSemigroup_of_discSemigroup_fixZero {φ : ℝ → ℂ → ℂ}
    (hφ : Complex.IsHolomorphicSemigroup φ) (h0 : ∀ t ≥ 0, φ t 0 = 0) :
    ∃ Ψ : ℝ → ℂ → ℂ, IsHolomorphicSemigroupUHP Ψ ∧
      (∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, Ψ t (w + 1) = Ψ t w + 1) ∧
      (∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, expTwoPiI (Ψ t w) = φ t (expTwoPiI w)) ∧
      ∀ Ψ' : ℝ → ℂ → ℂ, IsHolomorphicSemigroupUHP Ψ' →
        (∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, expTwoPiI (Ψ' t w) = φ t (expTwoPiI w)) →
        ∀ t ≥ 0, Set.EqOn (Ψ' t) (Ψ t) upperHalfPlaneSet := by
  let F₀ : ℝ → ℂ → ℂ := fun t ↦ if ht : 0 ≤ t then
    (exists_univalent_upperHalfPlane_periodic_of_unitDisc
      (hφ.differentiableOn ht) (hφ.injOn ht) (h0 t ht)).choose else id
  have hF₀ : ∀ {t : ℝ} (ht : 0 ≤ t), DifferentiableOn ℂ (F₀ t) upperHalfPlaneSet ∧
      (∀ w ∈ upperHalfPlaneSet, F₀ t (w + 1) = F₀ t w + 1) ∧
      (∀ w ∈ upperHalfPlaneSet, φ t (expTwoPiI w) = expTwoPiI (F₀ t w)) := fun {t} ht ↦ by
    have hs := (exists_univalent_upperHalfPlane_periodic_of_unitDisc
      (hφ.differentiableOn ht) (hφ.injOn ht) (h0 t ht)).choose_spec
    simpa [F₀, ht] using ⟨hs.1, hs.2.2.1, hs.2.2.2.1⟩
  let z₀ : ℂ := expTwoPiI I
  have hz₀ : z₀ ∈ unitDisc := expTwoPiI_mem_unitDisc_iff.mpr I_mem_upperHalfPlaneSet
  have hφ_ne : ∀ t ≥ 0, φ t z₀ ≠ 0 := fun t ht h ↦ expTwoPiI_ne_zero I <|
    hφ.injOn ht hz₀ zero_mem_unitDisc (h.trans (h0 t ht).symm)
  let γ_fun : ℝ → ℂ := fun t ↦ if 0 ≤ t then φ t z₀ / ‖φ t z₀‖ else 1
  let γ : ℝ → Circle := fun t ↦ ⟨γ_fun t, by
    dsimp only [γ_fun]; split_ifs with ht
    · exact mem_sphere_zero_iff_norm.mpr (by rw [norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (hφ_ne t ht))])
    · exact one_mem _⟩
  have hγ_coe : ∀ {t : ℝ}, 0 ≤ t → (γ t : ℂ) = φ t z₀ / ‖φ t z₀‖ := fun {t} ht ↦ by
    simp [γ, γ_fun, ht]
  have hct := hφ.isInfinitesimalGeneratorOf_neg_semigroupVelocity.continuousOn_t hz₀
  have hγ_cont : ContinuousOn γ (Ici 0) := continuousOn_iff_continuous_domRestrict.mpr <|
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp <|
      (hct.div (Complex.continuous_ofReal.comp_continuousOn hct.norm)
        fun t ht ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hφ_ne t ht))).congr
        fun t (ht : 0 ≤ t) ↦ hγ_coe ht) _
  have hγ0 : γ 0 = 1 := by
    ext; rw [hγ_coe le_rfl, hφ.zero_apply hz₀, Circle.coe_one]
    have hz0 : z₀ = Real.exp (-2 * Real.pi) := by
      rw [show z₀ = expTwoPiI I from rfl, expTwoPiI_apply, show (2 : ℂ) * Real.pi * I * I =
        ((-2 * Real.pi : ℝ) : ℂ) by push_cast; rw [mul_assoc, mul_assoc, I_mul_I]; ring,
        Complex.ofReal_exp]
    rw [hz0, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      div_self (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))]
  obtain ⟨θ, hθ_cont, hθ0, hθ_exp⟩ := exists_continuousOn_circle_lift hγ_cont hγ0
  let b : ℝ → ℂ := fun t ↦
    ((θ t / (2 * Real.pi) : ℝ) : ℂ) - I * ((Real.log ‖φ t z₀‖ / (2 * Real.pi) : ℝ) : ℂ)
  have hb_cont : ContinuousOn b (Ici 0) :=
    (Complex.continuous_ofReal.comp_continuousOn (hθ_cont.div_const _)).sub
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((hct.norm.log fun t ht ↦ norm_ne_zero_iff.mpr (hφ_ne t ht)).div_const _)))
  have hb0 : b 0 = I := by
    have hn : ‖φ 0 z₀‖ = Real.exp (-2 * Real.pi) := by
      rw [hφ.zero_apply hz₀]; simp [z₀, norm_expTwoPiI]
    simp [b, hθ0, hn, Real.log_exp]
  have hb_exp : ∀ t ≥ 0, expTwoPiI (b t) = φ t z₀ := fun t ht ↦ by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [expTwoPiI_apply, show 2 * (Real.pi : ℂ) * I * b t = (Real.log ‖φ t z₀‖ : ℂ) +
      (θ t : ℂ) * I by
        dsimp only [b]; push_cast; field_simp [hpi]; rw [mul_sub, ← mul_assoc, I_mul_I]; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr (hφ_ne t ht)),
      ← Circle.coe_exp, hθ_exp t ht]
    change (‖φ t z₀‖ : ℂ) * (γ t : ℂ) = φ t z₀
    rw [hγ_coe ht]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hφ_ne t ht)))
  let shift : ℝ → ℤ := fun t ↦ if ht : 0 ≤ t then
    (expTwoPiI_eq_iff.mp ((hb_exp t ht).trans ((hF₀ ht).2.2 I I_mem_upperHalfPlaneSet))).choose
    else 0
  let Ψ : ℝ → ℂ → ℂ := fun t w ↦ F₀ t w + (shift t : ℂ)
  have hΨ_I : ∀ t ≥ 0, Ψ t I = b t := fun t ht ↦ by
    dsimp only [Ψ, shift]; split_ifs with h
    · exact (expTwoPiI_eq_iff.mp ((hb_exp t ht).trans
        ((hF₀ ht).2.2 I I_mem_upperHalfPlaneSet))).choose_spec.symm
    · exact absurd ht h
  have hΨ_diff : ∀ t ≥ 0, DifferentiableOn ℂ (Ψ t) upperHalfPlaneSet :=
    fun t ht ↦ (hF₀ ht).1.add (differentiableOn_const _)
  have hΨ_lift : ∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, expTwoPiI (Ψ t w) = φ t (expTwoPiI w) :=
    fun t ht w hw ↦ by dsimp only [Ψ]; rw [expTwoPiI_add_int, (hF₀ ht).2.2 w hw]
  have hΨ_maps : ∀ t ≥ 0, MapsTo (Ψ t) upperHalfPlaneSet upperHalfPlaneSet := fun t ht w hw ↦ by
    rw [mem_upperHalfPlaneSet_iff, ← expTwoPiI_mem_unitDisc_iff, hΨ_lift t ht w hw]
    exact hφ.mapsTo ht (expTwoPiI_mem_unitDisc_iff.mpr hw)
  have hΨ0 : EqOn (Ψ 0) id upperHalfPlaneSet := eqOn_upperHalfPlaneSet_of_eq_I
    (hΨ_diff 0 le_rfl).continuousOn continuousOn_id
    (fun w hw ↦ (hΨ_lift 0 le_rfl w hw).trans (hφ.zero_apply (expTwoPiI_mem_unitDisc_iff.mpr hw)))
    (by rw [hΨ_I 0 le_rfl, hb0]; rfl)
  have hI_cont : ContinuousOn (fun t ↦ Ψ t I) (Ici 0) := hb_cont.congr hΨ_I
  have h_unif : ∀ {t₀ : ℝ}, 0 ≤ t₀ →
      TendstoLocallyUniformlyOn Ψ (Ψ t₀) (𝓝[Ici 0] t₀) upperHalfPlaneSet := fun ht₀ ↦
    tendstoLocallyUniformlyOn_uhp_of_lift hφ h0 hΨ_diff hΨ_lift hI_cont ht₀
  have hΨ_add : ∀ t ≥ 0, ∀ s ≥ 0, EqOn (Ψ (t + s)) (Ψ t ∘ Ψ s) upperHalfPlaneSet := by
    intro t ht s hs
    have hcomp_lift : ∀ t' ≥ 0, ∀ w ∈ upperHalfPlaneSet,
        expTwoPiI (Ψ (t' + s) w) = expTwoPiI (Ψ t' (Ψ s w)) := fun t' ht' w hw ↦ by
      rw [hΨ_lift (t' + s) (add_nonneg ht' hs) w hw, hφ.add_apply ht' hs
        (expTwoPiI_mem_unitDisc_iff.mpr hw), ← hΨ_lift s hs w hw,
        ← hΨ_lift t' ht' (Ψ s w) (hΨ_maps s hs hw)]
    have hDt := eq_const_of_isPreconnected_intValued isPreconnected_Ici (D := fun t' ↦
        Ψ (t' + s) I - Ψ t' (Ψ s I))
      ((hI_cont.comp (continuousOn_id.add continuousOn_const) fun t' ht' ↦ add_nonneg ht' hs).sub
        fun u hu ↦ (h_unif hu).tendsto_at (hΨ_maps s hs I_mem_upperHalfPlaneSet))
      (fun t' ht' ↦ (expTwoPiI_eq_iff.mp (hcomp_lift t' ht' I I_mem_upperHalfPlaneSet)).elim
        fun k hk ↦ ⟨k, sub_eq_iff_eq_add'.mpr hk⟩) le_rfl t ht
    rw [zero_add, hΨ0 (hΨ_maps s hs I_mem_upperHalfPlaneSet), id, sub_self] at hDt
    exact eqOn_upperHalfPlaneSet_of_eq_I (hΨ_diff (t + s) (add_nonneg ht hs)).continuousOn
      ((hΨ_diff t ht).continuousOn.comp (hΨ_diff s hs).continuousOn (hΨ_maps s hs))
      (hcomp_lift t ht) (sub_eq_zero.mp hDt)
  refine ⟨Ψ, isHolomorphicSemigroupUHP_iff.mpr ⟨fun t ht ↦ ⟨hΨ_diff t ht, hΨ_maps t ht⟩,
    hΨ0, hΨ_add, (h_unif le_rfl).congr_right fun w hw ↦ hΨ0 hw⟩,
    fun t ht w hw ↦ by dsimp only [Ψ]; rw [(hF₀ ht).2.1 w hw]; ring, hΨ_lift,
    fun Ψ' hΨ' hlift' t ht ↦ ?_⟩
  have hcont' : ContinuousOn (fun s ↦ Ψ' s I) (Ici 0) := fun s hs ↦
    (hΨ'.isInfinitesimalGeneratorUHPOf.2.2.2 I I_mem_upperHalfPlaneSet s hs).continuousWithinAt
  have hDt := eq_const_of_isPreconnected_intValued isPreconnected_Ici (D := fun s ↦ Ψ' s I - Ψ s I)
    (hcont'.sub hI_cont) (fun s hs ↦ (expTwoPiI_eq_iff.mp ((hlift' s hs I
      I_mem_upperHalfPlaneSet).trans (hΨ_lift s hs I I_mem_upperHalfPlaneSet).symm)).elim fun k hk ↦
      ⟨k, sub_eq_iff_eq_add'.mpr hk⟩) le_rfl t ht
  rw [hΨ'.zero_apply I_mem_upperHalfPlaneSet, hΨ0 I_mem_upperHalfPlaneSet, id, sub_self] at hDt
  exact eqOn_upperHalfPlaneSet_of_eq_I (hΨ'.differentiableOn ht).continuousOn
    (hΨ_diff t ht).continuousOn (fun w hw ↦ (hlift' t ht w hw).trans (hΨ_lift t ht w hw).symm)
    (sub_eq_zero.mp hDt)

private lemma exists_uhp_expTwoPiI_eq {z : ℂ} (hz : z ∈ unitDisc) (hne : z ≠ 0) :
    ∃ w ∈ upperHalfPlaneSet, expTwoPiI w = z := by
  have hp : z ∈ puncturedDisc := ⟨hz, hne⟩
  rwa [← image_expTwoPiI_upperHalfPlaneSet] at hp

private lemma lipschitzOn_ball_of_mapsTo_ball {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f unitDisc)
    (hf_maps : MapsTo f unitDisc unitDisc) {r : ℝ} (hr1 : r < 1) :
    ∀ ⦃z w : ℂ⦄, z ∈ closedBall (0 : ℂ) r → w ∈ closedBall (0 : ℂ) r →
      ‖f w - f z‖ ≤ (2 / (1 - r ^ 2)) * ‖w - z‖ := fun {z w} hz hw ↦ by
  have hz' := closedBall_subset_ball hr1 hz; have hw' := closedBall_subset_ball hr1 hw
  have hsp := TauCeti.pseudoHyperbolicExpr_map_le hf_diff hf_maps hw' hz'
  rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def, norm_div, norm_div] at hsp
  have h1 := mem_ball_zero_iff.mp (hf_maps hz'); have h2 := mem_ball_zero_iff.mp (hf_maps hw')
  have hd1_le : ‖(1 : ℂ) - starRingEnd ℂ (f z) * f w‖ ≤ 2 := (norm_sub_le _ _).trans <| by
    simp only [norm_one, norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg (f z), norm_nonneg (f w)]
  have hd2_ge : 1 - r ^ 2 ≤ ‖(1 : ℂ) - starRingEnd ℂ z * w‖ := by
    have hzw : ‖starRingEnd ℂ z * w‖ ≤ r ^ 2 := by
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [mem_closedBall_zero_iff.mp hz, mem_closedBall_zero_iff.mp hw, norm_nonneg z,
        norm_nonneg w]
    linarith [norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ z * w), (norm_one : ‖(1 : ℂ)‖ = 1)]
  have hd1_pos : 0 < ‖(1 : ℂ) - starRingEnd ℂ (f z) * f w‖ := norm_pos_iff.mpr <|
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one h2.le h1
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg z, mem_closedBall_zero_iff.mp hz]
  calc ‖f w - f z‖
      = ‖f w - f z‖ / ‖(1 : ℂ) - starRingEnd ℂ (f z) * f w‖ *
          ‖(1 : ℂ) - starRingEnd ℂ (f z) * f w‖ := (div_mul_cancel₀ _ hd1_pos.ne').symm
    _ ≤ (‖w - z‖ / ‖(1 : ℂ) - starRingEnd ℂ z * w‖) * 2 :=
        mul_le_mul hsp hd1_le hd1_pos.le (by positivity)
    _ ≤ (‖w - z‖ / (1 - r ^ 2)) * 2 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (norm_nonneg _) h1r hd2_ge) (by norm_num)
    _ = (2 / (1 - r ^ 2)) * ‖w - z‖ := by ring

/-- **Proposition `\label{PR_semigroup-lifitng}` Part (B)**: a periodic UHP semigroup `(Ψ_t)`
descends uniquely via `expTwoPiI` to a disc semigroup `(φ_t)` fixing `0`. -/
theorem existsUnique_discSemigroup_of_uhpSemigroup_periodic {Ψ : ℝ → ℂ → ℂ}
    (hΨ : IsHolomorphicSemigroupUHP Ψ)
    (hper : ∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, Ψ t (w + 1) = Ψ t w + 1) :
    ∃ φ : ℝ → ℂ → ℂ, Complex.IsHolomorphicSemigroup φ ∧ (∀ t ≥ 0, φ t 0 = 0) ∧
      (∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, expTwoPiI (Ψ t w) = φ t (expTwoPiI w)) ∧
      ∀ φ' : ℝ → ℂ → ℂ, Complex.IsHolomorphicSemigroup φ' →
        (∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, expTwoPiI (Ψ t w) = φ' t (expTwoPiI w)) →
        ∀ t ≥ 0, Set.EqOn (φ' t) (φ t) unitDisc := by
  let hex : ∀ {t : ℝ} (ht : 0 ≤ t),
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f unitDisc ∧ Set.InjOn f unitDisc ∧ f 0 = 0 ∧
        (∀ w ∈ upperHalfPlaneSet, expTwoPiI (Ψ t w) = f (expTwoPiI w)) ∧
        (∀ z ∈ puncturedDisc, f z ≠ 0) ∧ deriv f 0 ≠ 0 ∧
        ∀ f' : ℂ → ℂ, f' 0 = 0 →
          (∀ w ∈ upperHalfPlaneSet, expTwoPiI (Ψ t w) = f' (expTwoPiI w)) →
          Set.EqOn f' f unitDisc :=
    fun {t} ht ↦ exists_univalent_unitDisc_comp_expTwoPiI
      (hΨ.differentiableOn ht) (hΨ.injOn ht) (hper t ht)
  let φ : ℝ → ℂ → ℂ := fun t ↦ if ht : 0 ≤ t then (hex ht).choose else id
  have hφ_spec : ∀ {t : ℝ} (ht : 0 ≤ t), DifferentiableOn ℂ (φ t) unitDisc ∧ φ t 0 = 0 ∧
      (∀ w ∈ upperHalfPlaneSet, expTwoPiI (Ψ t w) = φ t (expTwoPiI w)) := fun {t} ht ↦ by
    have hs := (hex ht).choose_spec
    dsimp only [φ]; rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact ⟨hs.1, hs.2.2.1, hs.2.2.2.1⟩
  have hφ_maps : ∀ t ≥ 0, MapsTo (φ t) unitDisc unitDisc := fun t ht z hz ↦ by
    rcases eq_or_ne z 0 with rfl | hne
    · rw [(hφ_spec ht).2.1]; exact zero_mem_unitDisc
    · obtain ⟨w, hw, rfl⟩ := exists_uhp_expTwoPiI_eq hz hne
      rw [← (hφ_spec ht).2.2 w hw]; exact expTwoPiI_mem_unitDisc_iff.mpr (hΨ.mapsTo ht hw)
  have hφ0 : EqOn (φ 0) id unitDisc := eqOn_unitDisc_of_comp_expTwoPiI_eq (hφ_spec le_rfl).2.1 rfl
    (fun w hw ↦ by rw [← (hφ_spec le_rfl).2.2 w hw, hΨ.zero_apply hw]) (fun _ _ ↦ rfl)
  have hφ_add : ∀ t ≥ 0, ∀ s ≥ 0, EqOn (φ (t + s)) (φ t ∘ φ s) unitDisc := fun t ht s hs ↦
    eqOn_unitDisc_of_comp_expTwoPiI_eq (hφ_spec (add_nonneg ht hs)).2.1
      (by simp only [Function.comp_apply, (hφ_spec hs).2.1, (hφ_spec ht).2.1])
      (fun w hw ↦ by rw [← (hφ_spec (add_nonneg ht hs)).2.2 w hw, hΨ.add_apply ht hs hw])
      (fun w hw ↦ by dsimp only [Function.comp_apply]; rw [← (hφ_spec hs).2.2 w hw,
        ← (hφ_spec ht).2.2 _ (hΨ.mapsTo hs hw)])
  have hφ_pt : ∀ z ∈ unitDisc, Tendsto (fun t ↦ φ t z) (𝓝[≥] 0) (𝓝 z) := fun z hz ↦ by
    rcases eq_or_ne z 0 with rfl | hne
    · exact tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun _ ht ↦ ((hφ_spec ht).2.1).symm)
    · obtain ⟨w, hw, rfl⟩ := exists_uhp_expTwoPiI_eq hz hne
      exact (differentiable_expTwoPiI.continuous.continuousAt.tendsto.comp
        (hΨ.tendsto_zero hw)).congr'
        (eventually_nhdsWithin_of_forall fun _ ht ↦ (hφ_spec ht).2.2 w hw)
  have hφ_unif : TendstoLocallyUniformlyOn φ id (𝓝[≥] 0) unitDisc := by
    rw [isOpen_unitDisc.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro z₀ hz₀; rw [Metric.uniformity_basis_dist.tendsto_right_iff]; intro ε hε
    let r : ℝ := (‖z₀‖ + 1) / 2
    have hz₀1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hzr : ‖z₀‖ ≤ r := by dsimp only [r]; linarith
    let L : ℝ := 2 / (1 - r ^ 2)
    have hL : 0 < L := div_pos two_pos (by nlinarith [norm_nonneg z₀, hzr])
    let δ : ℝ := min ((1 - ‖z₀‖) / 2) (ε / (3 * (L + 1)))
    have hδ : 0 < δ := lt_min (by linarith) (div_pos hε (by positivity))
    have hmem : ∀ᶠ t : ℝ in 𝓝[≥] 0, 0 ≤ t := self_mem_nhdsWithin
    have ht_ev : ∀ᶠ t in 𝓝[≥] 0, 0 ≤ t ∧ dist (φ t z₀) z₀ < ε / 3 :=
      hmem.and (Metric.tendsto_nhds.mp (hφ_pt z₀ hz₀) (ε / 3) (by linarith))
    refine (ht_ev.prod_mk (ball_mem_nhds z₀ hδ)).mono fun ⟨t, z⟩ ⟨⟨ht, hφt⟩, hzb⟩ ↦ ?_
    have hz_dist : dist z z₀ < δ := mem_ball.mp hzb
    have hz_cb : z ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.mpr <|
      (norm_le_norm_add_norm_sub' z z₀).trans (by
        dsimp only [r]; linarith [dist_eq_norm z z₀ ▸ hz_dist.trans_le (min_le_left _ _)])
    have hlip : dist (φ t z) (φ t z₀) ≤ L * δ := by
      rw [dist_eq_norm]
      refine (lipschitzOn_ball_of_mapsTo_ball (hφ_spec ht).1 (hφ_maps t ht) hr1
        (mem_closedBall_zero_iff.mpr hzr) hz_cb).trans
        (mul_le_mul_of_nonneg_left (dist_eq_norm z z₀ ▸ hz_dist.le) hL.le)
    have hLδ : L * δ < ε / 3 := by
      have hlt : L / (3 * (L + 1)) < 1 / 3 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc L * δ ≤ L * (ε / (3 * (L + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
        _ = (L / (3 * (L + 1))) * ε := by ring
        _ < (1 / 3) * ε := mul_lt_mul_of_pos_right hlt hε
        _ = ε / 3 := by ring
    have hδ3 : δ < ε / 3 := (min_le_right _ _).trans_lt <|
      (div_lt_div_iff_of_pos_left hε (by positivity) (by norm_num)).mpr (by linarith)
    exact (dist_triangle z z₀ (φ t z)).trans_lt
      (by linarith [dist_triangle z₀ (φ t z₀) (φ t z), dist_comm z₀ (φ t z₀),
        dist_comm (φ t z₀) (φ t z)])
  refine ⟨φ, Complex.isHolomorphicSemigroup_iff.mpr ⟨fun t ht ↦ ⟨(hφ_spec ht).1, hφ_maps t ht⟩,
    hφ0, hφ_add, hφ_unif⟩, fun t ht ↦ (hφ_spec ht).2.1, fun t ht w hw ↦ (hφ_spec ht).2.2 w hw,
    fun φ' hφ' hlift' t ht z hz ↦ ?_⟩
  have hpunc : ∀ u ∈ puncturedDisc, φ' t u = φ t u := fun u hu ↦ by
    obtain ⟨w, hw, rfl⟩ := exists_uhp_expTwoPiI_eq hu.1 hu.2
    rw [← hlift' t ht w hw, (hφ_spec ht).2.2 w hw]
  rcases eq_or_ne z 0 with rfl | hne
  · let seq : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)
    have hlim : Tendsto seq atTop (𝓝 (0 : ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (2 : ℝ)))))
    have hmem : ∀ n : ℕ, seq n ∈ puncturedDisc := fun n ↦ mem_puncturedDisc_iff.mpr
      ⟨by dsimp only [seq]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact inv_lt_one_of_one_lt₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]),
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))⟩
    exact tendsto_nhds_unique (((hφ'.differentiableOn ht).continuousOn.continuousAt
      (isOpen_unitDisc.mem_nhds zero_mem_unitDisc)).tendsto.comp hlim)
      ((((hφ_spec ht).1.continuousOn.continuousAt (isOpen_unitDisc.mem_nhds
        zero_mem_unitDisc)).tendsto.comp hlim).congr fun n ↦ (hpunc _ (hmem n)).symm)
  · exact hpunc z ⟨hz, hne⟩

/-- **Proposition `\label{PR_semigroup-lifitng}` Part (C)**: Berkson–Porta representation of the
generators of `(φ_t)` and `(Ψ_t)` via a Carathéodory function `p : unitDisc → ℂ`. -/
theorem exists_caratheodory_generator_of_semigroupLift {φ Ψ : ℝ → ℂ → ℂ}
    (hφ : Complex.IsHolomorphicSemigroup φ) (h0 : ∀ t ≥ 0, φ t 0 = 0)
    (hΨ : IsHolomorphicSemigroupUHP Ψ)
    (hlift : ∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, expTwoPiI (Ψ t w) = φ t (expTwoPiI w)) :
    ∃ p : ℂ → ℂ, Complex.IsCaratheodoryOnDisc p ∧
      (∀ z ∈ unitDisc, Complex.semigroupVelocity φ z = -z * p z) ∧
      (∀ w ∈ upperHalfPlaneSet,
        uhpSemigroupGenerator Ψ w = (I / (2 * Real.pi)) * p (expTwoPiI w)) := by
  have hgen := hφ.isInfinitesimalGeneratorOf_neg_semigroupVelocity
  have hvel0 : Complex.semigroupVelocity φ 0 = 0 := neg_eq_zero.mp <| by
    simpa using tendsto_nhds_unique (hgen.tendsto_generator zero_mem_unitDisc)
      ((tendsto_const_nhds (x := (0 : ℂ))).congr'
        (eventually_nhdsWithin_of_forall fun t ht ↦ by simp [h0 t ht.le]))
  have hgen_diff : ∀ {p : ℂ → ℂ}, (∀ z ∈ unitDisc, Complex.semigroupVelocity φ z = -z * p z) →
      ∀ w ∈ upperHalfPlaneSet, uhpSemigroupGenerator Ψ w = (I / (2 * Real.pi)) * p (expTwoPiI w) :=
    fun {p} hp w hw ↦ by
      have hL := (hasDerivAt_expTwoPiI (Ψ 0 w)).scomp_hasDerivWithinAt 0
        (hΨ.isInfinitesimalGeneratorUHPOf.2.2.2 w hw 0 le_rfl)
      rw [hΨ.zero_apply hw] at hL
      have hdφ : HasDerivWithinAt (fun t : ℝ ↦ φ t (expTwoPiI w))
          (Complex.semigroupVelocity φ (expTwoPiI w)) (Ici 0) 0 := by
        simpa [hφ.zero_apply (expTwoPiI_mem_unitDisc_iff.mpr hw)] using
          hgen.hasDerivWithinAt (expTwoPiI_mem_unitDisc_iff.mpr hw) le_rfl
      rw [hp _ (expTwoPiI_mem_unitDisc_iff.mpr hw)] at hdφ
      have heq := UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) hL
        (hdφ.congr (fun t ht ↦ hlift t ht w hw) (hlift 0 le_rfl w hw))
      rw [smul_eq_mul, mul_comm] at heq
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero)
        (expTwoPiI_ne_zero w))
      calc (2 * Real.pi * I * expTwoPiI w) * uhpSemigroupGenerator Ψ w
          = -(expTwoPiI w) * p (expTwoPiI w) := heq
        _ = (2 * Real.pi * I * expTwoPiI w) * ((I / (2 * Real.pi)) * p (expTwoPiI w)) := by
            field_simp [hpi]; rw [I_sq]; ring
  by_cases hne : ∃ z₀ ∈ unitDisc, Complex.semigroupVelocity φ z₀ ≠ 0
  · obtain ⟨τ, p, hBP⟩ := hgen.isInfinitesimalGenerator.exists_hasBerksonPortaRepr
    have hp_nz : p 0 ≠ 0 := by
      rcases hBP.isCaratheodoryOnDisc.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
      · exact fun h0 ↦ lt_irrefl 0 (by simpa [h0] using hpos 0 zero_mem_unitDisc)
      · obtain ⟨z₀, hz₀, hv⟩ := hne
        have hb0 : b ≠ 0 := fun h0 ↦
          hv (neg_eq_zero.mp ((hBP.apply_eq hz₀).trans (by simp [hb z₀ hz₀, h0])))
        rw [hb 0 zero_mem_unitDisc]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hb0) I_ne_zero
    have hτ : τ = 0 := by
      have h0eq := hBP.apply_eq zero_mem_unitDisc
      simp only [Pi.neg_apply, hvel0, neg_zero, zero_sub, zero_mul, sub_zero, mul_one] at h0eq
      exact (mul_eq_zero.mp h0eq.symm).elim (fun h ↦ neg_eq_zero.mp h) (fun h ↦ absurd h hp_nz)
    subst hτ
    have hp_vel : ∀ z ∈ unitDisc, Complex.semigroupVelocity φ z = -z * p z := fun z hz ↦ by
      have h := hBP.apply_eq hz; simp only [Pi.neg_apply, sub_zero, map_zero, mul_zero] at h
      linear_combination -h
    exact ⟨p, hBP.isCaratheodoryOnDisc, hp_vel, hgen_diff hp_vel⟩
  · push Not at hne
    exact ⟨0, Complex.isCaratheodoryOnDisc_iff.mpr ⟨differentiableOn_const 0, fun _ _ ↦ le_rfl⟩,
      fun z hz ↦ by simp [hne z hz], hgen_diff fun z hz ↦ by simp [hne z hz]⟩

private lemma caratheodory_ne_zero_of_nontrivial {φ : ℝ → ℂ → ℂ} {p : ℂ → ℂ}
    (hφ : Complex.IsHolomorphicSemigroup φ) (hnt : ∃ t > 0, ¬ Set.EqOn (φ t) id unitDisc)
    (hp_car : Complex.IsCaratheodoryOnDisc p)
    (hp_vel : ∀ z ∈ unitDisc, Complex.semigroupVelocity φ z = -z * p z) :
    ∀ z ∈ unitDisc, p z ≠ 0 := by
  have hne : ∃ z₀ ∈ unitDisc, Complex.semigroupVelocity φ z₀ ≠ 0 := by
    by_contra h; push Not at h; obtain ⟨t, ht, hnot⟩ := hnt
    exact hnot fun z hz ↦
      hφ.isInfinitesimalGeneratorOf_neg_semigroupVelocity.apply_eq_of_map_eq_zero hz
        (by simp [h z hz]) ht.le
  rcases hp_car.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
  · exact fun z hz h0 ↦ lt_irrefl 0 (by simpa [h0] using hpos z hz)
  · obtain ⟨z₀, hz₀, hv⟩ := hne
    have hb0 : b ≠ 0 := fun h0 ↦ hv (by rw [hp_vel z₀ hz₀, hb z₀ hz₀, h0]; simp)
    exact fun z hz ↦ by rw [hb z hz]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hb0) I_ne_zero

/-- **Proposition `\label{PR_semigroup-lifitng}` Part (D)**: when `φ` is nontrivial, `p 0 ≠ 0`,
`Ψ` is non-elliptic, and its Koenigs map satisfies `H(w + 1) = H(w) + 2π / (i p(0))`. -/
theorem koenigs_periodicity_of_uhpLift {φ Ψ : ℝ → ℂ → ℂ} {p : ℂ → ℂ}
    (hφ : Complex.IsHolomorphicSemigroup φ) (hnt : ∃ t > 0, ¬ Set.EqOn (φ t) id unitDisc)
    (hΨ : IsHolomorphicSemigroupUHP Ψ)
    (_hlift : ∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, expTwoPiI (Ψ t w) = φ t (expTwoPiI w))
    (hp_car : Complex.IsCaratheodoryOnDisc p)
    (hp_vel : ∀ z ∈ unitDisc, Complex.semigroupVelocity φ z = -z * p z)
    (hp_gen : ∀ w ∈ upperHalfPlaneSet,
      uhpSemigroupGenerator Ψ w = (I / (2 * Real.pi)) * p (expTwoPiI w)) :
    p 0 ≠ 0 ∧ IsNonEllipticSemigroupUHP Ψ ∧
      ∀ w ∈ upperHalfPlaneSet, uhpKoenigsMap Ψ (w + 1) =
        uhpKoenigsMap Ψ w + (2 * Real.pi) / (I * p 0) := by
  have hp_ne := caratheodory_ne_zero_of_nontrivial hφ hnt hp_car hp_vel
  have hp0 : p 0 ≠ 0 := hp_ne 0 zero_mem_unitDisc
  have hΨ_ne : IsNonEllipticSemigroupUHP Ψ := ⟨hΨ, fun w hw ↦ by
    by_contra h; push Not at h
    have hd0 := hΨ.isInfinitesimalGeneratorUHPOf.2.2.2 w hw 0 le_rfl; rw [hΨ.zero_apply hw] at hd0
    have hc : HasDerivWithinAt (fun _ : ℝ ↦ w) (uhpSemigroupGenerator Ψ w) (Ici 0) 0 :=
      hd0.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun s hs ↦ by
        rcases eq_or_lt_of_le hs with rfl | hp; exacts [(hΨ.zero_apply hw).symm, (h s hp).symm])
        (hΨ.zero_apply hw).symm
    have h0' := UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) hc
      (hasDerivWithinAt_const 0 (Ici 0) w)
    rw [hp_gen w hw] at h0'
    exact mul_ne_zero (div_ne_zero I_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (hp_ne _ (expTwoPiI_mem_unitDisc_iff.mpr hw)) h0'⟩
  refine ⟨hp0, hΨ_ne, ?_⟩; let H := uhpKoenigsMap Ψ
  have hD_zero : ∀ w ∈ upperHalfPlaneSet, HasDerivAt (fun u ↦ H (u + 1) - H u) 0 w := fun w hw ↦ by
    have hw1 : w + 1 ∈ upperHalfPlaneSet := by simpa [mem_upperHalfPlaneSet_iff] using hw
    refine (((hasDerivAt_uhpKoenigsMap hΨ_ne hw1).comp w ((hasDerivAt_id w).add_const 1)).sub
      (hasDerivAt_uhpKoenigsMap hΨ_ne hw)).congr_deriv ?_
    rw [mul_one, hp_gen _ hw1, hp_gen _ hw, expTwoPiI_add_one, sub_self]
  let w₀ : ℂ := I / (2 * Real.pi)
  have hw₀ : w₀ ∈ upperHalfPlaneSet := by
    change 0 < (I / (2 * (Real.pi : ℂ))).im; simp [div_im, Real.pi_pos]
  have hconst : ∀ w ∈ upperHalfPlaneSet, H (w + 1) - H w = H (w₀ + 1) - H w₀ := fun w hw ↦
    convex_upperHalfPlaneSet.is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hD_zero u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [((hD_zero u hu).hasFDerivAt.hasFDerivWithinAt).fderivWithin
        (isOpen_upperHalfPlaneSet.uniqueDiffWithinAt hu)]; simp) hw hw₀
  let R : ℝ := Real.exp (-1); have hR_pos : 0 < R := Real.exp_pos _
  have hR_lt : R < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let γ : ℝ → ℂ := fun θ ↦ w₀ + (θ : ℂ) / (2 * Real.pi)
  have hγ_uhp : ∀ θ : ℝ, γ θ ∈ upperHalfPlaneSet := fun θ ↦ by
    change 0 < (w₀ + (θ : ℂ) / (2 * (Real.pi : ℂ))).im
    simpa [γ, div_im] using mem_upperHalfPlaneSet_iff.mp hw₀
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hγ_exp : ∀ θ : ℝ, expTwoPiI (γ θ) = circleMap 0 R θ := fun θ ↦ by
    rw [expTwoPiI_apply, circleMap, zero_add, show (R : ℂ) = Complex.exp (-1) by
      simp [R, Complex.ofReal_exp], ← Complex.exp_add]
    congr 1; dsimp only [γ, w₀]; field_simp [hpi]; ring_nf; simp [I_sq]; ring
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt (fun t ↦ H (γ t)) ((I * p (circleMap 0 R θ))⁻¹) θ :=
    fun θ ↦ by
      refine ((hasDerivAt_uhpKoenigsMap hΨ_ne (hγ_uhp θ)).scomp θ (by
        simpa [γ, div_eq_mul_inv] using
          ((hasDerivAt_id θ).ofReal_comp.div_const (2 * (Real.pi : ℂ))).const_add w₀)).congr_deriv
        ?_
      rw [smul_eq_mul, hp_gen _ (hγ_uhp θ), hγ_exp θ]
      field_simp [hpi, I_ne_zero, hp_ne _ (mem_unitDisc_iff.mpr (by
        rw [norm_circleMap_zero R θ, abs_of_pos hR_pos]; exact hR_lt))]
  have hcauchy := (((Complex.isCaratheodoryOnDisc_iff.mp hp_car).1.mono
    (closedBall_subset_ball hR_lt)).inv
    fun z hz ↦ hp_ne z (closedBall_subset_ball hR_lt hz)).circleIntegral_sub_inv_smul
    (mem_ball_self hR_pos)
  have hcont_int : Continuous fun θ : ℝ ↦ (I * p (circleMap 0 R θ))⁻¹ := Continuous.inv₀
    (continuous_const.mul ((Complex.isCaratheodoryOnDisc_iff.mp
      hp_car).1.continuousOn.comp_continuous
      (continuous_circleMap 0 R) fun θ ↦ mem_ball_zero_iff.mpr (by
        rw [norm_circleMap_zero R θ, abs_of_pos hR_pos]; exact hR_lt)))
    fun θ ↦ mul_ne_zero I_ne_zero (hp_ne _ (mem_unitDisc_iff.mpr (by
      rw [norm_circleMap_zero R θ, abs_of_pos hR_pos]; exact hR_lt)))
  have hval : H (w₀ + 1) - H w₀ = (2 * Real.pi) / (I * p 0) := by
    have h0 : γ 0 = w₀ := by simp [γ]
    have h1 : γ (2 * Real.pi) = w₀ + 1 := by
      simp only [γ, Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [div_self (mul_ne_zero two_ne_zero hpi)]
    have hsub : H (w₀ + 1) - H w₀ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (I * p (circleMap 0 R θ))⁻¹ := by
      rw [← h1, ← h0]; exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hγ_deriv θ)
        (hcont_int.intervalIntegrable _ _)).symm
    have hneg : -(∫ θ in (0 : ℝ)..(2 * Real.pi), (I * p (circleMap 0 R θ))⁻¹) =
        ∮ z in C(0, R), (z - 0)⁻¹ • (p z)⁻¹ := by
      rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only; rw [deriv_circleMap, smul_eq_mul, smul_eq_mul, sub_zero]
      have hc_ne : circleMap 0 R θ ≠ 0 := by simp [circleMap, hR_pos.ne', Complex.exp_ne_zero]
      field_simp [hc_ne, I_ne_zero]; rw [I_sq]; ring
    simp only [Pi.inv_apply] at hcauchy
    rw [hsub, show (∫ θ in (0 : ℝ)..(2 * Real.pi), (I * p (circleMap 0 R θ))⁻¹) =
      -∮ z in C(0, R), (z - 0)⁻¹ • (p z)⁻¹ by linear_combination -hneg, hcauchy, smul_eq_mul]
    field_simp [hp0, I_ne_zero]; rw [I_sq]; ring
  dsimp only [H] at hconst hval; intro w hw; linear_combination (hconst w hw).trans hval

private lemma uhpLift_im_ge_one_and_dw {Ψ : ℝ → ℂ → ℂ} {p : ℂ → ℂ}
    (hΨ_ne : IsNonEllipticSemigroupUHP Ψ) (hp_car : Complex.IsCaratheodoryOnDisc p)
    (hp_gen : ∀ w ∈ upperHalfPlaneSet,
      uhpSemigroupGenerator Ψ w = (I / (2 * Real.pi)) * p (expTwoPiI w)) :
    (∀ t ≥ 0, 1 ≤ (Ψ t I).im) ∧ Complex.denjoyWolffPt (uhpSemigroupToDisc Ψ) = 1 := by
  have hΨ := hΨ_ne.1
  have him_mono : ∀ t ≥ 0, 1 ≤ (Ψ t I).im := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [hΨ.zero_apply I_mem_upperHalfPlaneSet]
    have hd : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt (fun u : ℝ ↦ (Ψ u I).im)
        ((2 * Real.pi)⁻¹ * (p (expTwoPiI (Ψ s I))).re) s := fun s hs ↦ by
      refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
        (hΨ.isInfinitesimalGeneratorUHPOf.hasDerivAt I_mem_upperHalfPlaneSet hs.1)).congr_deriv ?_
      change (uhpSemigroupGenerator Ψ (Ψ s I)).im = _
      rw [hp_gen _ (hΨ.mapsTo hs.1.le I_mem_upperHalfPlaneSet)]; simp [mul_im, div_eq_mul_inv]
    simpa [hΨ.zero_apply I_mem_upperHalfPlaneSet] using monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (Complex.continuous_im.comp_continuousOn fun s hs ↦ (hΨ.isInfinitesimalGeneratorUHPOf.2.2.2 I
        I_mem_upperHalfPlaneSet s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hd s (by simpa using hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        change 0 ≤ deriv (fun u ↦ (Ψ u I).im) s; rw [(hd s (by simpa using hs)).deriv]
        exact mul_nonneg (by positivity) ((Complex.isCaratheodoryOnDisc_iff.mp hp_car).2 _
          (expTwoPiI_mem_unitDisc_iff.mpr
            (hΨ.mapsTo (interior_subset hs).1 I_mem_upperHalfPlaneSet))))
      ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  refine ⟨him_mono, ?_⟩
  have hdisc := hΨ.isNonElliptic_iff_toDisc.mp hΨ_ne
  set τ := Complex.denjoyWolffPt (uhpSemigroupToDisc Ψ); by_contra hτne
  have hlim_uhp : Tendsto (fun t : ℝ ↦ Ψ t I) atTop (𝓝 (I * (1 + τ) / (1 - τ))) :=
    (((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr (Ne.symm hτne))).tendsto.comp
      (hdisc.tendsto_denjoyWolffPt zero_mem_unitDisc)).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        have hval : uhpSemigroupToDisc Ψ t 0 = (Ψ t I - I) / (Ψ t I + I) := by
          dsimp only [uhpSemigroupToDisc]; rw [show I * (1 + (0 : ℂ)) / (1 - 0) = I by simp]
        change I * (1 + uhpSemigroupToDisc Ψ t 0) / (1 - uhpSemigroupToDisc Ψ t 0) = Ψ t I
        rw [hval, inv_comp_cayley_uhp (hΨ.mapsTo ht I_mem_upperHalfPlaneSet)])
  have him0 : (I * (1 + τ) / (1 - τ)).im = 0 := by
    have hns : Complex.normSq τ = 1 := by
      rw [Complex.normSq_eq_norm_sq, hdisc.denjoyWolffPt_spec.1, one_pow]
    rw [show I * (1 + τ) / (1 - τ) = I * ((1 + τ) / (1 - τ)) by ring, mul_im, div_re]
    simp only [I_re, zero_mul, I_im, one_mul, zero_add, sub_re, one_re, sub_im, one_im, zero_sub,
      add_re, add_im, ← add_div]
    rw [Complex.normSq_apply] at hns
    rw [show (1 + τ.re) * (1 - τ.re) + τ.im * -τ.im = 1 - (τ.re * τ.re + τ.im * τ.im) by ring,
      hns, sub_self, zero_div]
  linarith [him0 ▸ ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hlim_uhp)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ him_mono t ht)]

/-- **Proposition `\label{PR_semigroup-lifitng}` Part (E)**: when `φ` is nontrivial, `Ψ` is
parabolic with Denjoy–Wolff point at `∞` (`Complex.denjoyWolffPt = 1`), and if `p` is not an
imaginary constant then `0 < (p 0).re` and `Ψ` is parabolic of zero hyperbolic step. -/
theorem isParabolic_uhpLift_and_zeroStep_of_not_imag_const {φ Ψ : ℝ → ℂ → ℂ} {p : ℂ → ℂ}
    (hφ : Complex.IsHolomorphicSemigroup φ) (hnt : ∃ t > 0, ¬ Set.EqOn (φ t) id unitDisc)
    (hΨ : IsHolomorphicSemigroupUHP Ψ)
    (hlift : ∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, expTwoPiI (Ψ t w) = φ t (expTwoPiI w))
    (hp_car : Complex.IsCaratheodoryOnDisc p)
    (hp_vel : ∀ z ∈ unitDisc, Complex.semigroupVelocity φ z = -z * p z)
    (hp_gen : ∀ w ∈ upperHalfPlaneSet,
      uhpSemigroupGenerator Ψ w = (I / (2 * Real.pi)) * p (expTwoPiI w)) :
    IsParabolicSemigroupUHP Ψ ∧
      Complex.denjoyWolffPt (uhpSemigroupToDisc Ψ) = 1 ∧
      HolSelfMap.IsParabolic
        (semigroupSelfMap hΨ.toDisc zero_le_one).toHolMap ∧
      ((¬ ∃ b : ℝ, ∀ z ∈ unitDisc, p z = (b : ℂ) * I) →
        0 < (p 0).re ∧ IsParabolicZeroStepUHP Ψ ∧
        HolSelfMap.IsZeroHyperbolicStep
          (semigroupSelfMap hΨ.toDisc zero_le_one).toHolMap) := by
  obtain ⟨hp0, hΨ_ne, hK_per⟩ := koenigs_periodicity_of_uhpLift hφ hnt hΨ hlift hp_car hp_vel hp_gen
  obtain ⟨_, hdw⟩ := uhpLift_im_ge_one_and_dw hΨ_ne hp_car hp_gen
  have hdisc := hΨ.isNonElliptic_iff_toDisc.mp hΨ_ne
  let f₁ := semigroupSelfMap hΨ.toDisc zero_le_one
  by_cases him_const : ∃ b : ℝ, ∀ z ∈ unitDisc, p z = (b : ℂ) * I
  · obtain ⟨b, hb⟩ := him_const
    have hb0 : b ≠ 0 := fun h0 ↦ hp0 (by rw [hb 0 zero_mem_unitDisc, h0]; simp)
    let α : ℝ := b / (2 * Real.pi); have hα0 : α ≠ 0 := div_ne_zero hb0 (by positivity)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hD_zero : ∀ w ∈ upperHalfPlaneSet,
        HasDerivAt (fun u ↦ uhpKoenigsMap Ψ u + ((α⁻¹ : ℝ) : ℂ) * u) 0 w := fun w hw ↦ by
      refine ((hasDerivAt_uhpKoenigsMap hΨ_ne hw).add
        ((hasDerivAt_id w).const_mul _)).congr_deriv ?_
      rw [hp_gen w hw, hb _ (expTwoPiI_mem_unitDisc_iff.mpr hw)]; dsimp only [α]
      push_cast; field_simp [hpi, Complex.ofReal_ne_zero.mpr hb0]; rw [I_sq]; ring
    have hK_lin : ∀ w ∈ upperHalfPlaneSet,
        uhpKoenigsMap Ψ w - uhpKoenigsMap Ψ I = -((α⁻¹ : ℝ) : ℂ) * (w - I) := fun w hw ↦ by
      have hc := convex_upperHalfPlaneSet.is_const_of_fderivWithin_eq_zero
        (fun u hu ↦ (hD_zero u hu).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by rw [((hD_zero u hu).hasFDerivAt.hasFDerivWithinAt).fderivWithin
          (isOpen_upperHalfPlaneSet.uniqueDiffWithinAt hu)]; simp) hw I_mem_upperHalfPlaneSet
      linear_combination hc
    have hΨ1_eq : ∀ w ∈ upperHalfPlaneSet, Ψ 1 w = w - (α : ℂ) := fun w hw ↦ by
      have h1 := hK_lin _ (hΨ.mapsTo zero_le_one hw); have h2 := hK_lin w hw
      have h3 := uhpKoenigsMap_apply_semigroup hΨ_ne zero_le_one hw; norm_num at h3; rw [h3] at h1
      have heq : -((α⁻¹ : ℝ) : ℂ) * (Ψ 1 w - w) = 1 := by linear_combination h2 - h1
      have := congrArg (fun u ↦ -(α : ℂ) * u) heq; push_cast at this
      rw [show -(α : ℂ) * (-((α⁻¹ : ℂ)) * (Ψ 1 w - w)) = Ψ 1 w - w from by
        field_simp [Complex.ofReal_ne_zero.mpr hα0], mul_one] at this; linear_combination this
    let h : unitDisc → ℂ := fun z ↦ -((α⁻¹ : ℝ) : ℂ) * (I * (1 + z.1) / (1 - z.1))
    have hne := (isNonEllipticSemigroup_iff_isNonElliptic_one hΨ.toDisc).mp hdisc
    have hinj : Function.Injective h := fun z₁ z₂ heq ↦ Subtype.ext <|
      TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.injOn z₁.2 z₂.2
        (mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (inv_ne_zero hα0))) heq)
    have hinter : ∀ z : unitDisc, h (f₁ z) = h z + 1 := fun z ↦ by
      dsimp only [h, f₁, coe_semigroupSelfMap, uhpSemigroupToDisc]
      rw [inv_comp_cayley_uhp (hΨ.mapsTo zero_le_one (cayley_ball_mem_uhp z.2)),
        hΨ1_eq _ (cayley_ball_mem_uhp z.2)]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hα0]; ring
    have hpar_one : HolSelfMap.IsParabolic f₁.toHolMap := by
      refine (isParabolic_iff_exists_halfPlane_subset_abelSpan hne
        (mdifferentiable_unitDisc_of_differentiableOn (differentiableOn_cayleyInv_ball.const_mul _))
        hinj hinter).mpr ⟨-((α : ℝ) : ℂ), 0, neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hα0),
        fun w hw ↦ range_subset_abelSpan h 1 ?_⟩
      have hw' : -((α : ℝ) : ℂ) * w ∈ upperHalfPlaneSet := by
        change 0 < (-((α : ℝ) : ℂ) * w).im; simpa using hw
      refine ⟨⟨(-((α : ℝ) : ℂ) * w - I) / (-((α : ℝ) : ℂ) * w + I), cayley_uhp_mem_ball hw'⟩, ?_⟩
      dsimp only [h]; rw [inv_comp_cayley_uhp hw']; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hα0]
    exact ⟨(isParabolicSemigroupUHP_iff_isParabolic_one hΨ_ne).mpr hpar_one, hdw, hpar_one,
      fun hnot ↦ absurd ⟨b, hb⟩ hnot⟩
  · have hp0_re : 0 < (p 0).re :=
      hp_car.re_pos_or_eq_im_mul_I.resolve_right him_const 0 zero_mem_unitDisc
    let c₀ : ℂ := (2 * Real.pi) / (I * p 0)
    have hc₀_im : c₀.im < 0 := by
      have hdiv : c₀.im = -(2 * Real.pi * (p 0).re) / Complex.normSq (I * p 0) := by
        dsimp only [c₀]; simp [div_im]; ring
      rw [hdiv]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by positivity) hp0_re))
        (Complex.normSq_pos.mpr (mul_ne_zero I_ne_zero hp0))
    have hK_int : ∀ k : ℤ, uhpKoenigsMap Ψ (I + k) = uhpKoenigsMap Ψ I + (k : ℂ) * c₀ := by
      intro k; induction k using Int.induction_on with
      | zero => simp
      | succ i ih => rw [Int.cast_add, Int.cast_one, ← add_assoc,
          hK_per _ (by simp [mem_upperHalfPlaneSet_iff]), ih]; push_cast; ring
      | pred i ih =>
        have hstep := hK_per (I + ((-(i : ℤ) - 1 : ℤ) : ℂ)) (by simp [mem_upperHalfPlaneSet_iff])
        rw [show I + ((-(i : ℤ) - 1 : ℤ) : ℂ) + 1 = I + ((-i : ℤ) : ℂ) by push_cast; ring, ih]
          at hstep
        push_cast at hstep ⊢; linear_combination -hstep
    have him_mem : ∀ k : ℤ, (uhpKoenigsMap Ψ I).im + (k : ℝ) * c₀.im ∈
        Complex.koenigsImRange (Complex.koenigsDomain (uhpSemigroupToDisc Ψ)) := fun k ↦
      ⟨uhpKoenigsMap Ψ (I + k), ⟨(I + k - I) / (I + k + I),
        cayley_uhp_mem_ball (by simp [mem_upperHalfPlaneSet_iff]), rfl⟩, by rw [hK_int k]; simp⟩
    have hnb : ¬ BddBelow
        (Complex.koenigsImRange (Complex.koenigsDomain (uhpSemigroupToDisc Ψ))) := by
      rintro ⟨A, hA⟩; obtain ⟨n, hn⟩ := exists_nat_gt (((uhpKoenigsMap Ψ I).im - A) / (-c₀.im))
      have hlt := (div_lt_iff₀ (neg_pos.mpr hc₀_im)).mp hn
      have hle := hA (him_mem n); push_cast at hle; linarith
    have hna : ¬ BddAbove
        (Complex.koenigsImRange (Complex.koenigsDomain (uhpSemigroupToDisc Ψ))) := by
      rintro ⟨B, hB⟩; obtain ⟨n, hn⟩ := exists_nat_gt ((B - (uhpKoenigsMap Ψ I).im) / (-c₀.im))
      have hlt := (div_lt_iff₀ (neg_pos.mpr hc₀_im)).mp hn
      have hle := hB (him_mem (-n)); push_cast at hle; linarith
    have hpar_disc := hdisc.hyperbolic_or_parabolic.1.resolve_left fun hh ↦
      hnb (hdisc.isHyperbolic_iff_bdd_koenigsImRange.mp hh).1
    have h0hs : IsParabolicZeroStepUHP Ψ := ⟨hΨ_ne, hpar_disc, hnb, hna⟩
    have hpair := (isParabolicZeroStepUHP_iff_isZeroHyperbolicStep_one hΨ_ne).mp h0hs
    exact ⟨⟨hΨ_ne, hpar_disc⟩, hdw, hpair.1, fun _ ↦ ⟨hp0_re, h0hs, hpair.2⟩⟩

end PropositionSemigroupLifting

/-! ### Proposition `\label{PR_forExample}` Part (A) and Commuting Generators -/

section ForExampleAndCommuting

/-- **Proposition `\label{PR_forExample}` Part (A) (explicit Carathéodory limit)**:
`uhpSemigroupGenerator Ψ w → I * p 0 / (2 * π)` as `w.im → +∞`. -/
theorem tendsto_generator_im_atTop_eq {φ Ψ : ℝ → ℂ → ℂ} {p : ℂ → ℂ}
    (hφ : Complex.IsHolomorphicSemigroup φ) (hp_car : Complex.IsCaratheodoryOnDisc p)
    (hp_vel : ∀ z ∈ unitDisc, Complex.semigroupVelocity φ z = -z * p z)
    (hp_gen : ∀ w ∈ upperHalfPlaneSet,
      uhpSemigroupGenerator Ψ w = (I / (2 * Real.pi)) * p (expTwoPiI w)) :
    Tendsto (fun w : ℂ ↦ uhpSemigroupGenerator Ψ w) (comap Complex.im atTop)
      (𝓝 (I * p 0 / (2 * Real.pi))) ∧
      0 ≤ (I * p 0 / (2 * Real.pi)).im ∧
      ((∃ t > 0, ¬ Set.EqOn (φ t) id unitDisc) → I * p 0 / (2 * Real.pi) ≠ 0) := by
  have hexp_lim : Tendsto expTwoPiI (comap Complex.im atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hm : Tendsto (fun y : ℝ ↦ Real.exp (-(2 * Real.pi * y))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi))
    exact (hm.comp tendsto_comap).congr fun w ↦ (norm_expTwoPiI w).symm
  have hp_cont : ContinuousAt p 0 :=
    ((Complex.isCaratheodoryOnDisc_iff.mp hp_car).1.differentiableAt
    (isOpen_unitDisc.mem_nhds zero_mem_unitDisc)).continuousAt
  have hlim : Tendsto (fun w ↦ (I / (2 * Real.pi)) * p (expTwoPiI w))
      (comap Complex.im atTop) (𝓝 (I * p 0 / (2 * Real.pi))) := by
    rw [show I * p 0 / (2 * Real.pi) = (I / (2 * Real.pi)) * p 0 by ring]
    exact tendsto_const_nhds.mul (hp_cont.tendsto.comp hexp_lim)
  refine ⟨hlim.congr' (eventually_comap.mpr <| (eventually_gt_atTop (0 : ℝ)).mono fun _ hy w hwy ↦
      (hp_gen w (show 0 < w.im from hwy ▸ hy)).symm), ?_, fun hnt h0 ↦ ?_⟩
  · rw [show I * p 0 / (2 * Real.pi) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (I * p 0) by push_cast; ring,
      im_ofReal_mul]
    exact mul_nonneg (by positivity)
      (by simpa using (Complex.isCaratheodoryOnDisc_iff.mp hp_car).2 0 zero_mem_unitDisc)
  · have hp0 : p 0 = 0 := mul_left_cancel₀ I_ne_zero <| mul_right_cancel₀
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : 2 * Real.pi ≠ 0)))
      (by simpa [div_eq_mul_inv] using h0)
    exact caratheodory_ne_zero_of_nontrivial hφ hnt hp_car hp_vel 0 zero_mem_unitDisc hp0

/-- **Proposition `\label{PR_forExample}` Part (A)**: for any periodic `IsHolomorphicSemigroupUHP`,
`uhpSemigroupGenerator Ψ w` has finite limit `G(∞)` as `w.im → +∞` with `0 ≤ G(∞).im`, nonzero
whenever `Ψ` is nontrivial. -/
theorem tendsto_generator_im_atTop {Ψ : ℝ → ℂ → ℂ} (hΨ : IsHolomorphicSemigroupUHP Ψ)
    (hper : ∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, Ψ t (w + 1) = Ψ t w + 1) :
    ∃ L : ℂ, 0 ≤ L.im ∧ ((∃ t > 0, ¬ Set.EqOn (Ψ t) id upperHalfPlaneSet) → L ≠ 0) ∧
      Tendsto (uhpSemigroupGenerator Ψ) (comap Complex.im atTop) (𝓝 L) := by
  obtain ⟨φ, hφ, h0, hlift, -⟩ := existsUnique_discSemigroup_of_uhpSemigroup_periodic hΨ hper
  obtain ⟨p, hp_car, hp_vel, hp_gen⟩ :=
    exists_caratheodory_generator_of_semigroupLift hφ h0 hΨ hlift
  obtain ⟨hlim, him, -⟩ := tendsto_generator_im_atTop_eq hφ hp_car hp_vel hp_gen
  refine ⟨I * p 0 / (2 * Real.pi), him, fun ⟨t, ht, hnot⟩ hL ↦ hnot ?_, hlim⟩
  have hp0 : p 0 = 0 := mul_left_cancel₀ I_ne_zero <| mul_right_cancel₀
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : 2 * Real.pi ≠ 0)))
    (by simpa [div_eq_mul_inv] using hL)
  have hp_zero : ∀ z ∈ unitDisc, p z = 0 := by
    rcases hp_car.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
    · exact absurd (by simpa [hp0] using hpos 0 zero_mem_unitDisc) (lt_irrefl 0)
    · have hb0 : b = 0 := by simpa [hb 0 zero_mem_unitDisc, I_ne_zero] using hp0
      exact fun z hz ↦ by simp [hb z hz, hb0]
  have hφ_id : ∀ s ≥ 0, ∀ z ∈ unitDisc, φ s z = z := fun s hs z hz ↦
    hφ.isInfinitesimalGeneratorOf_neg_semigroupVelocity.apply_eq_of_map_eq_zero hz
      (by simp [hp_vel z hz, hp_zero z hz]) hs
  have hcont : ContinuousOn (fun s : ℝ ↦ Ψ s I - I) (Ici 0) :=
    ContinuousOn.sub (fun s hs ↦
      (hΨ.isInfinitesimalGeneratorUHPOf.2.2.2 I I_mem_upperHalfPlaneSet s hs).continuousWithinAt)
      continuousOn_const
  have hDI := eq_const_of_isPreconnected_intValued isPreconnected_Ici hcont (fun s hs ↦
    (expTwoPiI_eq_iff.mp ((hlift s hs I I_mem_upperHalfPlaneSet).trans
      (hφ_id s hs _ (expTwoPiI_mem_unitDisc_iff.mpr I_mem_upperHalfPlaneSet)))).elim
      fun k hk ↦ ⟨k, sub_eq_iff_eq_add'.mpr hk⟩) le_rfl t ht.le
  rw [hΨ.zero_apply I_mem_upperHalfPlaneSet, sub_self] at hDI
  exact eqOn_upperHalfPlaneSet_of_eq_I (hΨ.differentiableOn ht.le).continuousOn continuousOn_id
    (fun w hw ↦ (hlift t ht.le w hw).trans (hφ_id t ht.le _ (expTwoPiI_mem_unitDisc_iff.mpr hw)))
    (sub_eq_zero.mp hDI)

/-- **`[conTauraso, Theorem 4]`**: if a semigroup `φ₂` commutes with a non-elliptic semigroup `φ₁`
on `unitDisc`, then `φ₂`'s infinitesimal generator is a constant multiple of `φ₁`'s generator. -/
theorem semigroupVelocity_eq_const_mul_of_comm {φ₁ φ₂ : ℝ → ℂ → ℂ}
    (h₁ : Complex.IsNonEllipticSemigroup φ₁) (h₂ : Complex.IsHolomorphicSemigroup φ₂)
    (hcomm : ∀ t ≥ 0, ∀ s ≥ 0, ∀ z ∈ unitDisc, φ₁ t (φ₂ s z) = φ₂ s (φ₁ t z)) :
    ∃ c : ℂ, ∀ z ∈ unitDisc,
      Complex.semigroupVelocity φ₂ z = c * Complex.semigroupVelocity φ₁ z := by
  let h := Complex.koenigsMap φ₁
  obtain ⟨hh_diff, -, hh_flow⟩ := Complex.isKoenigsMap_iff.mp h₁.isKoenigsMap_koenigsMap.1
  have hh_deriv := h₁.isKoenigsMap_koenigsMap.2
  have hV₁ := h₁.isHolomorphicSemigroup.isInfinitesimalGeneratorOf_neg_semigroupVelocity
  have hV₂ := h₂.isInfinitesimalGeneratorOf_neg_semigroupVelocity
  have hV₁_ne : ∀ z ∈ unitDisc, Complex.semigroupVelocity φ₁ z ≠ 0 := fun z hz h0 ↦
    h₁.generator_ne_zero hV₁ hz (by simp [h0])
  have hderiv_s : ∀ s ≥ 0, ∀ z ∈ unitDisc, deriv (h ∘ φ₂ s) z = deriv h z := fun s hs z hz ↦ by
    have hc : HasDerivAt (h ∘ φ₂ s) (deriv (h ∘ φ₂ s) z) (φ₁ 0 z) := by
      rw [h₁.isHolomorphicSemigroup.zero_apply hz]
      exact ((hh_diff.differentiableAt (isOpen_unitDisc.mem_nhds (h₂.mapsTo hs hz))).comp z
        ((h₂.differentiableOn hs).differentiableAt (isOpen_unitDisc.mem_nhds hz))).hasDerivAt
    have hV0 : HasDerivWithinAt (fun t ↦ φ₁ t z) (Complex.semigroupVelocity φ₁ z) (Ici 0) 0 := by
      simpa [Pi.neg_apply, neg_neg, h₁.isHolomorphicSemigroup.zero_apply hz] using
        hV₁.hasDerivWithinAt hz le_rfl
    have hL := ((hc.scomp_hasDerivWithinAt 0 hV0).congr_deriv
      (by rw [smul_eq_mul, mul_comm])).congr (fun _ _ ↦ rfl) rfl
    have hR : HasDerivWithinAt (fun t ↦ h (φ₂ s (φ₁ t z))) 1 (Ici 0) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add
        (h (φ₂ s z))).hasDerivWithinAt).congr_deriv (by simp)).congr
        (fun t ht ↦ by
          dsimp only [h]; simp only [id_eq]
          rw [← hcomm t ht s hs z hz, hh_flow t ht _ (h₂.mapsTo hs hz)])
        (by simp [h₁.isHolomorphicSemigroup.zero_apply hz])
    rw [(hh_deriv z hz).deriv]
    exact eq_inv_of_mul_eq_one_left
      (UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) hL hR)
  have hadd_s : ∀ s ≥ 0, ∀ z ∈ unitDisc, h (φ₂ s z) = h z + h (φ₂ s 0) := fun s hs z hz ↦ by
    have hzero : ∀ u ∈ unitDisc, HasDerivAt (fun w ↦ h (φ₂ s w) - h w) 0 u := fun u hu ↦ by
      have hd1 := ((hh_diff.differentiableAt (isOpen_unitDisc.mem_nhds (h₂.mapsTo hs hu))).comp u
        ((h₂.differentiableOn hs).differentiableAt (isOpen_unitDisc.mem_nhds hu))).hasDerivAt
      have hd2 := hh_deriv u hu
      exact (hd1.sub hd2).congr_deriv (by rw [hderiv_s s hs u hu, hd2.deriv, sub_self])
    have hconst := convex_unitDisc.is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hzero u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by rw [((hzero u hu).hasFDerivAt.hasFDerivWithinAt).fderivWithin
        (isOpen_unitDisc.uniqueDiffWithinAt hu)]; simp) hz zero_mem_unitDisc
    linear_combination hconst - Complex.koenigsMap_zero φ₁
  refine ⟨(Complex.semigroupVelocity φ₁ 0)⁻¹ * Complex.semigroupVelocity φ₂ 0, fun z hz ↦ ?_⟩
  have hdiff_s : ∀ u ∈ unitDisc, HasDerivWithinAt (fun s ↦ h (φ₂ s u))
      ((Complex.semigroupVelocity φ₁ u)⁻¹ * Complex.semigroupVelocity φ₂ u) (Ici 0) 0 := by
    intro u hu
    have hku : HasDerivAt h ((Complex.semigroupVelocity φ₁ (φ₂ 0 u))⁻¹) (φ₂ 0 u) := by
      rw [h₂.zero_apply hu]; exact hh_deriv u hu
    have hV0 := hV₂.hasDerivWithinAt hu le_rfl
    simp only [Pi.neg_apply, neg_neg, h₂.zero_apply hu] at hV0
    exact ((hku.scomp_hasDerivWithinAt 0 hV0).congr_deriv
      (by rw [smul_eq_mul, mul_comm, h₂.zero_apply hu])).congr (fun _ _ ↦ rfl) rfl
  have heq := UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) (hdiff_s z hz)
    (((hdiff_s 0 zero_mem_unitDisc).const_add (h z)).congr (fun s hs ↦ hadd_s s hs z hz)
      (by rw [h₂.zero_apply hz, h₂.zero_apply zero_mem_unitDisc]
          dsimp only [h]; rw [Complex.koenigsMap_zero, add_zero]))
  calc Complex.semigroupVelocity φ₂ z
      = Complex.semigroupVelocity φ₁ z *
          ((Complex.semigroupVelocity φ₁ z)⁻¹ * Complex.semigroupVelocity φ₂ z) := by
          rw [← mul_assoc, mul_inv_cancel₀ (hV₁_ne z hz), one_mul]
    _ = _ := by rw [heq]; ring

/-- Contrapositive form of `[conTauraso, Theorem 4]`: if the generator of `φ₂` is not a constant
multiple of the generator of non-elliptic `φ₁`, then `φ₁` and `φ₂` do not commute. -/
theorem exists_ne_of_not_semigroupVelocity_eq_const_mul {φ₁ φ₂ : ℝ → ℂ → ℂ}
    (h₁ : Complex.IsNonEllipticSemigroup φ₁) (h₂ : Complex.IsHolomorphicSemigroup φ₂)
    (hnot : ¬ ∃ c : ℂ, ∀ z ∈ unitDisc,
      Complex.semigroupVelocity φ₂ z = c * Complex.semigroupVelocity φ₁ z) :
    ∃ t > (0 : ℝ), ∃ s > (0 : ℝ), ∃ z ∈ unitDisc, φ₁ t (φ₂ s z) ≠ φ₂ s (φ₁ t z) := by
  by_contra h; push Not at h
  refine hnot (semigroupVelocity_eq_const_mul_of_comm h₁ h₂ fun t ht s hs z hz ↦ ?_)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [h₁.isHolomorphicSemigroup.zero_apply (h₂.mapsTo hs hz),
      h₁.isHolomorphicSemigroup.zero_apply hz]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [h₂.zero_apply hz, h₂.zero_apply (h₁.isHolomorphicSemigroup.mapsTo ht hz)]
  exact h t ht_pos s hs_pos z hz

end ForExampleAndCommuting

end Papers.arxiv_2311_04134

end
