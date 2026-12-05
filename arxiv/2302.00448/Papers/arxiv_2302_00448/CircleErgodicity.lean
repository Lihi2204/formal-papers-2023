module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Nash, "A formalisation of
   Gallagher's ergodic theorem", arXiv:2302.00448 (v1), https://arxiv.org/abs/2302.00448v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.AddCircle

import Mathlib.Dynamics.FixedPoints.Prufer
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Papers.arxiv_2302_00448.DensityAndCassels

/-!
# Ergodic Maps and Affine Circle Transformations

Formalizes Section 5 of Oliver Nash, *"A formalisation of Gallagher's ergodic theorem"*
(`arXiv:2302.00448v1`, `paper.tex`), covering ergodic maps,
almost-invariant sets under forward images in finite measure spaces, Figure 1's doubling-arc
preimage check on `UnitAddCircle`, ergodicity from sequences of finite-order rotations on
`AddCircle T`, and ergodicity of affine maps $y \mapsto n \cdot y + x$.

## Main declarations

- `Papers.arxiv_2302_00448.ergodic_iff_measurePreserving_and_preimage_eq`: equivalence between
  `Ergodic f μ` and the textbook definition via strictly invariant measurable sets.
- `Papers.arxiv_2302_00448.ergodic_ae_empty_or_univ_of_image_ae_le_nullMeasurable`,
  `Papers.arxiv_2302_00448.ergodic_ae_empty_or_univ_of_image_ae_le`: if $\mu(X) < \infty$,
  $f : X \to X$ is ergodic, $s \subseteq X$ is null-measurable (resp. measurable), and
  $f(s) \le_{\mathrm{a.e.}} s$, then $s =_{\mathrm{a.e.}} \emptyset$ or $s =_{\mathrm{a.e.}} X$.
- `Papers.arxiv_2302_00448.addCircle_measurePreserving_nsmul`,
  `Papers.arxiv_2302_00448.unitAddCircle_two_nsmul_preimage_arc`,
  `Papers.arxiv_2302_00448.addCircle_ergodic_nsmul`: the self-map $y \mapsto n \cdot y$ on
  `AddCircle T` preserves Haar measure for $n \ge 1$,
  explicit preimage and measure check for the quarter-circle arc under $y \mapsto 2y$ on
  `UnitAddCircle`, and ergodicity for $n \ge 2$.
- `Papers.arxiv_2302_00448.addCircle_ae_empty_or_univ_of_forall_vadd_ae_eq_self`,
  `Papers.arxiv_2302_00448.addCircle_ae_empty_or_univ_of_forall_vadd_ae_eq_self_of_measurable`:
  any null-measurable (resp. measurable) set $s \subseteq \mathbb{S}$ almost invariant under
  rotations by finite-order points $u_i$ with $o(u_i) \to \infty$ is almost empty or almost full.
- `Papers.arxiv_2302_00448.ergodic_conjugate_iff`,
  `Papers.arxiv_2302_00448.addCircle_measurePreserving_nsmul_add`,
  `Papers.arxiv_2302_00448.addCircle_ergodic_nsmul_add`: conjugacy invariance of ergodicity and
  measure-preservation ($n \ge 1$) and ergodicity ($n \ge 2$) of the affine map
  $y \mapsto n \cdot y + x$ on `AddCircle T`.

## Source correspondence

- Section 5.1 (, ,
  , lines 549–591):
  `ergodic_iff_measurePreserving_and_preimage_eq`,
  `ergodic_ae_empty_or_univ_of_image_ae_le_nullMeasurable`,
  `ergodic_ae_empty_or_univ_of_image_ae_le`.
- Section 5.2 (, ,
  , ,
  , ,
  , lines 592–705):
  `addCircle_measurePreserving_nsmul`, `unitAddCircle_two_nsmul_preimage_arc`,
  `addCircle_ae_empty_or_univ_of_forall_vadd_ae_eq_self`,
  `addCircle_ae_empty_or_univ_of_forall_vadd_ae_eq_self_of_measurable`,
  `addCircle_ergodic_nsmul`, `ergodic_conjugate_iff`, `addCircle_measurePreserving_nsmul_add`,
  `addCircle_ergodic_nsmul_add`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_00448

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

/-- Equivalence between `Ergodic f μ` and the standard definition: $f$ is measure-preserving and
every measurable set $s$ with $f^{-1}(s) = s$ satisfies $s =_{\mathrm{a.e.}} \emptyset$ or
$s =_{\mathrm{a.e.}} \mathrm{univ}$. -/
theorem ergodic_iff_measurePreserving_and_preimage_eq {α : Type*} [MeasurableSpace α]
    {f : α → α} {μ : Measure α} :
    Ergodic f μ ↔
      MeasurePreserving f μ μ ∧
        ∀ ⦃s : Set α⦄, MeasurableSet s → f ⁻¹' s = s → s =ᵐ[μ] ∅ ∨ s =ᵐ[μ] univ := by
  constructor
  · intro hf
    refine ⟨hf.toMeasurePreserving, fun s hs hpre ↦ ?_⟩
    exact hf.ae_empty_or_univ hs.nullMeasurableSet (by rw [hpre])
  · rintro ⟨hmp, hpre⟩
    refine Ergodic.of_preimage_eq hmp fun s hs hfs ↦ ?_
    rw [eventuallyEmptyOrUniv_iff']
    exact hpre hs hfs

/-- Null-measurable version of almost-invariant sets under forward image in a finite measure
space: if $\mu(X) < \infty$, $f$ is ergodic, $s$ is null-measurable, and
$f(s) \le_{\mathrm{a.e.}} s$, then $s =_{\mathrm{a.e.}} \emptyset$ or
$s =_{\mathrm{a.e.}} \mathrm{univ}$. -/
theorem ergodic_ae_empty_or_univ_of_image_ae_le_nullMeasurable {α : Type*} [MeasurableSpace α]
    {f : α → α} {μ : Measure α} [IsFiniteMeasure μ]
    (hf : Ergodic f μ) {s : Set α} (hs : NullMeasurableSet s μ) (hs' : f '' s ≤ᵐ[μ] s) :
    s =ᵐ[μ] (∅ : Set α) ∨ s =ᵐ[μ] univ := by
  have hsub : s ≤ᵐ[μ] f ⁻¹' s :=
    (subset_preimage_image f s).eventuallySubset.trans
      (hf.quasiMeasurePreserving.preimage_mono_ae hs')
  have hfin : μ (f ⁻¹' s) ≠ ∞ := by
    rw [hf.measure_preimage hs]
    exact measure_ne_top μ s
  have heq : f ⁻¹' s =ᵐ[μ] s :=
    (ae_eq_of_ae_subset_of_measure_ge hsub (hf.measure_preimage hs).le hs hfin).symm
  exact hf.ae_empty_or_univ hs heq

/-- Almost-invariant sets under forward image in a finite measure space: if $\mu(X) < \infty$,
$f$ is ergodic, $s$ is measurable, and $f(s) \le_{\mathrm{a.e.}} s$, then
$s =_{\mathrm{a.e.}} \emptyset$ or $s =_{\mathrm{a.e.}} \mathrm{univ}$. -/
theorem ergodic_ae_empty_or_univ_of_image_ae_le {α : Type*} [MeasurableSpace α]
    {f : α → α} {μ : Measure α} [IsFiniteMeasure μ]
    (hf : Ergodic f μ) {s : Set α} (hs : MeasurableSet s) (hs' : f '' s ≤ᵐ[μ] s) :
    s =ᵐ[μ] (∅ : Set α) ∨ s =ᵐ[μ] univ :=
  ergodic_ae_empty_or_univ_of_image_ae_le_nullMeasurable hf hs.nullMeasurableSet hs'

/-- For $n \ge 1$ and $T > 0$, the multiplication map $y \mapsto n \cdot y$ on `AddCircle T`
preserves Haar measure. -/
theorem addCircle_measurePreserving_nsmul {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (fun y : AddCircle T ↦ n • y) volume volume := by
  have hmp := MeasureTheory.Measure.measurePreserving_zsmul
    (G := AddCircle T) volume (by omega : (n : ℤ) ≠ 0)
  simpa only [natCast_zsmul] using hmp

/-- For $f : \mathbb{S} \to \mathbb{S}$, $y \mapsto 2y$ and the quarter-circle arc
$s = (0, 1/4) \subseteq \mathbb{S}$, $f^{-1}(s)$ is the union of the two antipodal eighth-circle
arcs $(0, 1/8) \cup (1/2, 5/8)$, and $\mu(f^{-1}(s)) = \mu(s)$. -/
theorem unitAddCircle_two_nsmul_preimage_arc :
    (fun y : UnitAddCircle ↦ (2 : ℕ) • y) ⁻¹'
        (((↑) : ℝ → UnitAddCircle) '' Ioo (0 : ℝ) (1 / 4)) =
      (((↑) : ℝ → UnitAddCircle) '' Ioo (0 : ℝ) (1 / 8)) ∪
        (((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 2) (5 / 8)) ∧
      volume ((fun y : UnitAddCircle ↦ (2 : ℕ) • y) ⁻¹'
        (((↑) : ℝ → UnitAddCircle) '' Ioo (0 : ℝ) (1 / 4))) =
        volume (((↑) : ℝ → UnitAddCircle) '' Ioo (0 : ℝ) (1 / 4)) := by
  let f : UnitAddCircle → UnitAddCircle := fun y ↦ (2 : ℕ) • y
  let s : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Ioo (0 : ℝ) (1 / 4)
  have hquarter_sub : Ioo (0 : ℝ) (1 / 4) ⊆ Ico (0 : ℝ) (0 + 1) :=
    fun _ hu ↦ ⟨hu.1.le, by linarith [hu.2]⟩
  have hpre : f ⁻¹' s =
      (((↑) : ℝ → UnitAddCircle) '' Ioo (0 : ℝ) (1 / 8)) ∪
        (((↑) : ℝ → UnitAddCircle) '' Ioo (1 / 2) (5 / 8)) := by
    ext y
    constructor
    · intro hy
      obtain ⟨t, ht_mem, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) y
      obtain ⟨u, hu_mem, hu_eq⟩ := hy
      have h2t : ((2 * t : ℝ) : UnitAddCircle) = (u : UnitAddCircle) := by
        dsimp only [f] at hu_eq
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat] at hu_eq
        exact hu_eq.symm
      by_cases ht_half : t < 1 / 2
      · have h2t_mem : 2 * t ∈ Ico (0 : ℝ) (0 + 1) :=
          ⟨by linarith [ht_mem.1], by linarith⟩
        have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico h2t_mem (hquarter_sub hu_mem)).mp h2t
        left
        refine ⟨t, ⟨?_, ?_⟩, rfl⟩ <;> linarith [hu_mem.1, hu_mem.2]
      · have h2t1_mem : 2 * t - 1 ∈ Ico (0 : ℝ) (0 + 1) :=
          ⟨by linarith [not_lt.mp ht_half], by linarith [ht_mem.2]⟩
        have h2t1 : ((2 * t - 1 : ℝ) : UnitAddCircle) = (u : UnitAddCircle) := by
          rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero, h2t]
        have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico h2t1_mem (hquarter_sub hu_mem)).mp h2t1
        right
        refine ⟨t, ⟨?_, ?_⟩, rfl⟩ <;> linarith [hu_mem.1, hu_mem.2]
    · rintro (⟨t, ht_mem, rfl⟩ | ⟨t, ht_mem, rfl⟩)
      · refine ⟨2 * t, ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩, ?_⟩
        simp [f, ← AddCircle.coe_nsmul, nsmul_eq_mul]
      · refine ⟨2 * t - 1, ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩, ?_⟩
        rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
        simp [f, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  have hs_open : IsOpen s := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hmeas : MeasurableSet s := hs_open.measurableSet
  have hvol : volume (f ⁻¹' s) = volume s :=
    (addCircle_measurePreserving_nsmul (T := 1) (n := 2) (by decide)).measure_preimage
      hmeas.nullMeasurableSet
  exact ⟨hpre, hvol⟩

/-- Ergodicity criterion for sequences of finite-order rotations on $\mathbb{R}/T\mathbb{Z}$: if
$s \subseteq \mathbb{R}/T\mathbb{Z}$ is null-measurable and $u_i + s =_{\mathrm{a.e.}} s$ along
a nontrivial filter $l$ with $\mathrm{addOrderOf}(u_i) \to \infty$, then
$s =_{\mathrm{a.e.}} \emptyset$ or $s =_{\mathrm{a.e.}} \mathbb{R}/T\mathbb{Z}$. -/
theorem addCircle_ae_empty_or_univ_of_forall_vadd_ae_eq_self {T : ℝ} [hT : Fact (0 < T)]
    {s : Set (AddCircle T)} (hs : NullMeasurableSet s volume) {ι : Type*} {l : Filter ι}
    [l.NeBot] {u : ι → AddCircle T}
    (hu₁ : ∀ i, (u i +ᵥ s : Set (AddCircle T)) =ᵐ[volume] s)
    (hu₂ : Tendsto (addOrderOf ∘ u) l atTop) :
    s =ᵐ[volume] (∅ : Set (AddCircle T)) ∨ s =ᵐ[volume] univ := by
  set μ := (volume : Measure (AddCircle T))
  set n : ι → ℕ := addOrderOf ∘ u
  have hT₀ : 0 < T := hT.out
  have hT₁ : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT₀).ne'
  rw [ae_eq_empty, ae_eq_univ_iff_measure_eq hs, AddCircle.measure_univ]
  rcases eq_or_ne (μ s) 0 with h | h
  · exact Or.inl h
  right
  obtain ⟨d, -, hd⟩ := exists_density_one_of_measure_ne_zero μ h 1
  let I : ι → Set (AddCircle T) := fun j ↦ closedBall d (T / (2 * (n j : ℝ)))
  have hd_tendsto : Tendsto (fun j ↦ μ (s ∩ I j) / μ (I j)) l (𝓝 1) := by
    let δ : ι → ℝ := fun j ↦ T / (2 * (n j : ℝ))
    have hδ₀ : ∀ᶠ j in l, 0 < δ j :=
      (hu₂.eventually_gt_atTop 0).mono fun j hj ↦ div_pos hT₀ (by positivity)
    have hδ₁ : Tendsto δ l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hδ₀⟩
      have hu₂' : Tendsto (fun j ↦ T⁻¹ * 2 * (n j : ℝ)) l atTop :=
        (tendsto_natCast_atTop_iff.mpr hu₂).const_mul_atTop (by positivity : 0 < T⁻¹ * 2)
      convert hu₂'.inv_tendsto_atTop
      ext j
      simp only [δ, Pi.inv_apply, mul_inv_rev, inv_inv, div_eq_inv_mul, ← mul_assoc]
    have hw : ∀ᶠ j in l, d ∈ closedBall d (1 * δ j) :=
      hδ₀.mono fun j hj ↦ by
        simp only [one_mul, mem_closedBall, dist_self]
        exact hj.le
    exact hd (fun _ ↦ d) δ hδ₁ hw
  suffices hconst : ∀ᶠ j in l, μ (s ∩ I j) / μ (I j) = μ s / ENNReal.ofReal T by
    have hd' := hd_tendsto.congr' hconst
    rwa [tendsto_const_nhds_iff, ENNReal.div_eq_one_iff hT₁ ENNReal.ofReal_ne_top] at hd'
  refine (hu₂.eventually_gt_atTop 0).mono fun j hj ↦ ?_
  have huj_ord : addOrderOf (u j) = n j := rfl
  have huj : IsOfFinAddOrder (u j) := addOrderOf_pos_iff.mp hj
  have huj' : 1 ≤ (n j : ℝ) := by exact_mod_cast hj
  have hI₀ : μ (I j) ≠ 0 := (measure_closedBall_pos μ d (by positivity)).ne'
  have hI₁ : μ (I j) ≠ ⊤ := measure_ne_top μ _
  have hI₂ : μ (I j) * (n j : ℝ≥0∞) = ENNReal.ofReal T := by
    rw [addCircle_volume_closedBall, mul_div, mul_div_mul_left T _ two_ne_zero,
      min_eq_right (div_le_self hT₀.le huj'), mul_comm, ← nsmul_eq_mul, ← ENNReal.ofReal_nsmul,
      nsmul_eq_mul, mul_div_cancel₀]
    exact Nat.cast_ne_zero.mpr hj.ne'
  rw [ENNReal.div_eq_div_iff hT₁ ENNReal.ofReal_ne_top hI₀ hI₁,
    AddCircle.volume_of_add_preimage_eq s (I j) (u j) d huj (hu₁ j)
      AddCircle.closedBall_ae_eq_ball,
    nsmul_eq_mul, ← mul_assoc, huj_ord, hI₂]

/-- Measurable-set rotation ergodicity criterion on $\mathbb{R}/T\mathbb{Z}$ (`T > 0`): if
$s \subseteq \mathbb{R}/T\mathbb{Z}$ is measurable and $u_i + s =_{\mathrm{a.e.}} s$ along a
nontrivial filter $l$ with $\mathrm{addOrderOf}(u_i) \to \infty$, then
$s =_{\mathrm{a.e.}} \emptyset$ or $s =_{\mathrm{a.e.}} \mathbb{R}/T\mathbb{Z}$. -/
theorem addCircle_ae_empty_or_univ_of_forall_vadd_ae_eq_self_of_measurable {T : ℝ} [Fact (0 < T)]
    {s : Set (AddCircle T)} (hs : MeasurableSet s) {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → AddCircle T} (hu₁ : ∀ i, (u i +ᵥ s : Set (AddCircle T)) =ᵐ[volume] s)
    (hu₂ : Tendsto (addOrderOf ∘ u) l atTop) :
    s =ᵐ[volume] (∅ : Set (AddCircle T)) ∨ s =ᵐ[volume] univ :=
  addCircle_ae_empty_or_univ_of_forall_vadd_ae_eq_self hs.nullMeasurableSet hu₁ hu₂

/-- For $n \ge 2$ and $T > 0$, the map $y \mapsto n \cdot y$ on `AddCircle T` is ergodic,
deduced via the finite-order points $u_i = [T / n^i]$ of order $n^i \to \infty$. -/
theorem addCircle_ergodic_nsmul {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 2 ≤ n) :
    Ergodic (fun y : AddCircle T ↦ n • y) := by
  refine Ergodic.of_preimage_eq (addCircle_measurePreserving_nsmul (by omega)) fun s hs hs' ↦ ?_
  let u : ℕ → AddCircle T := fun j ↦ ↑((1 : ℝ) / ((n ^ j : ℕ) : ℝ) * T)
  have hn1 : 1 < n := by omega
  have hu₀ : ∀ j, addOrderOf (u j) = n ^ j := fun j ↦ by
    simpa [u] using AddCircle.addOrderOf_div_of_gcd_eq_one
      (p := T) (m := 1) (pow_pos (Nat.zero_lt_of_lt hn1) j) (Nat.gcd_one_left _)
  have hnu : ∀ j, (n ^ j : ℤ) • u j = 0 := fun j ↦ by
    rw [← Int.natCast_pow, natCast_zsmul, ← addOrderOf_nsmul_eq_zero (u j), hu₀]
  have hs'_z : (fun y : AddCircle T ↦ (n : ℤ) • y) ⁻¹' s = s := by
    simpa only [natCast_zsmul] using hs'
  have hu₁ : ∀ j, (u j +ᵥ s : Set (AddCircle T)) =ᵐ[volume] s := fun j ↦ by
    rw [vadd_eq_self_of_preimage_zsmul_eq_self hs'_z (hnu j)]
  have hu₂ : Tendsto (addOrderOf ∘ u) atTop atTop := by
    change Tendsto (fun j ↦ addOrderOf (u j)) atTop atTop
    simp_rw [hu₀]
    exact tendsto_pow_atTop_atTop_of_one_lt hn1
  rw [eventuallyEmptyOrUniv_iff']
  exact addCircle_ae_empty_or_univ_of_forall_vadd_ae_eq_self_of_measurable hs hu₁ hu₂

private theorem preErgodic_of_semiconj {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {μ' : Measure β} {f : α → α} {f' : β → β} {g : α → β}
    (hg : MeasurePreserving g μ μ') (hf : PreErgodic f μ) (h_comm : Semiconj g f f') :
    PreErgodic f' μ' where
  aeconst_set s hs₀ hs₁ := by
    rw [← hg.aeconst_preimage hs₀]
    refine hf.aeconst_set (hs₀.preimage hg.quasiMeasurePreserving) ?_
    rw [← preimage_comp, h_comm.comp_eq, preimage_comp]
    exact hg.quasiMeasurePreserving.preimage_ae_eq hs₁

/-- Conjugacy invariance of ergodicity under a measure-preserving measurable equivalence. -/
theorem ergodic_conjugate_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {μ' : Measure β} {f : α → α} {e : α ≃ᵐ β}
    (h : MeasurePreserving e μ μ') :
    Ergodic (e ∘ f ∘ e.symm) μ' ↔ Ergodic f μ := by
  have hmp : MeasurePreserving (e ∘ f ∘ e.symm) μ' μ' ↔ MeasurePreserving f μ μ := by
    rw [h.comp_left_iff, (MeasurePreserving.symm e h).comp_right_iff]
  have hsc₁ : Semiconj e.symm (e ∘ f ∘ e.symm) f := fun x ↦ by simp
  have hsc₂ : Semiconj e f (e ∘ f ∘ e.symm) := fun x ↦ by simp
  have hpe : PreErgodic (e ∘ f ∘ e.symm) μ' ↔ PreErgodic f μ :=
    ⟨fun hf ↦ preErgodic_of_semiconj (MeasurePreserving.symm e h) hf hsc₁,
      fun hf ↦ preErgodic_of_semiconj h hf hsc₂⟩
  exact ⟨fun hf ↦ ⟨hmp.mp hf.toMeasurePreserving, hpe.mp hf.toPreErgodic⟩,
    fun hf ↦ ⟨hmp.mpr hf.toMeasurePreserving, hpe.mpr hf.toPreErgodic⟩⟩

/-- For $n \ge 1$, $T > 0$, and $x \in \mathbb{R}/T\mathbb{Z}$, the affine map
$y \mapsto n \cdot y + x$ on `AddCircle T` preserves Haar measure. -/
theorem addCircle_measurePreserving_nsmul_add {T : ℝ} [Fact (0 < T)] (x : AddCircle T)
    {n : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (fun y : AddCircle T ↦ n • y + x) volume volume := by
  have hcomp : (fun y : AddCircle T ↦ n • y + x) =
      (fun y : AddCircle T ↦ x + y) ∘ (fun y : AddCircle T ↦ n • y) := by
    ext y
    simp [add_comm]
  rw [hcomp]
  exact (measurePreserving_add_left volume x).comp (addCircle_measurePreserving_nsmul hn)

/-- For $n \ge 2$, $T > 0$, and $x \in \mathbb{R}/T\mathbb{Z}$, the affine map
$y \mapsto n \cdot y + x$ on `AddCircle T` is ergodic, proved by conjugating
$g(y) = n \cdot y + x$ via $e(y) = \mathrm{div}(x, n - 1) + y$ so that
$e \circ g \circ e^{-1} = f$. -/
theorem addCircle_ergodic_nsmul_add {T : ℝ} [Fact (0 < T)] (x : AddCircle T)
    {n : ℕ} (hn : 2 ≤ n) :
    Ergodic (fun y : AddCircle T ↦ n • y + x) := by
  set g : AddCircle T → AddCircle T := fun y ↦ n • y + x
  set f : AddCircle T → AddCircle T := fun y ↦ n • y
  let c : AddCircle T := DivisibleBy.div x ((n : ℤ) - 1)
  let e : AddCircle T ≃ᵐ AddCircle T := MeasurableEquiv.addLeft c
  have he : MeasurePreserving e volume volume := measurePreserving_add_left volume c
  have hne : ((n : ℤ) - 1) ≠ 0 := by omega
  have hnc : n • c = x + c := by
    have hz : ((n : ℤ) - 1) • c = x := DivisibleBy.div_cancel x hne
    have hnat : ((n : ℤ) - 1) • c = (n • c) - c := by
      rw [sub_smul, natCast_zsmul, one_smul]
    rw [hnat] at hz
    exact sub_eq_iff_eq_add.mp hz
  have hconj : e ∘ g ∘ e.symm = f := by
    ext y
    simp only [e, f, g, Function.comp_apply, MeasurableEquiv.coe_addLeft,
      MeasurableEquiv.symm_addLeft, smul_add, smul_neg, hnc]
    abel
  refine (ergodic_conjugate_iff he).mp ?_
  rw [hconj]
  exact addCircle_ergodic_nsmul hn

end Papers.arxiv_2302_00448
