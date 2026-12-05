module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suddhasattwa Das, "The categorical basis of
   dynamical entropy", arXiv:2301.09205, https://arxiv.org/abs/2301.09205, DOI:
   https://doi.org/10.1007/s10485-024-09763-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09205.LebesgueAndDiameter
public import Papers.arxiv_2301_09205.DynamicsFunctors

/-!
# Cover Complexity Kan Extensions and Metric-Cover Natural Transformations

This module formalizes the cover-diameter left Kan extension functor $\mathcal{P}_1$
(Equation `(14)`) and the natural transformations connecting open-cover complexity $h$ with metric
spanning and separation rates $\mathcal{P}_2, \mathcal{P}_3$ (Equations `(19)` and `(20)`) of
`arXiv:2301.09205` (*The categorical basis of dynamical entropy* by Suddhasattwa Das).

## Main declarations

- `pressureOneUnitFunctor`, `pressureOneLeftExtension`,
  `isPointwiseLeftKanExtensionPressureOne`, `instIsLeftKanExtensionPressureOneUnitFunctor`,
  `pressureOneFunctor`: pointwise left Kan extension of `coverEntropyFunctor` along
  `diamFunctor` and its restriction $\mathcal{P}_1$ to `EpsCat`.
- `closedSpanKanFunctor_lt_pressureTwo_twoPointUnit`: sharpness of the open-vs-closed ball
  spanning sandwich at unit scale on `TwoPointUnit`.
- `coverEntropy_le_pressureTwo_lebesgue`, `etaCoverToTwo`: natural transformation
  $\eta_{H, 2} : h \Rightarrow \mathcal{P}_2 \circ \times_{0.49} \circ \mathrm{Leb}$ on compact
  metric spaces.
- `strictPressureThree_times_diam_le_coverEntropy`, `etaStrictThreeToCover`,
  `pressureThree_oneEps_unitInterval_id_one`, `coverEntropy_trivialOpenCover_unitInterval_id_one`,
  `not_pressureThree_oneEps_le_coverEntropy_trivial_unitInterval`: unconditional global natural
  transformation $\eta_{3, H}$ via strict separation on `UnitScaleCat` and sharpness witness on
  $[0, 1]$.
- `pressureThree_le_coverEntropy_of_coverDiam_lt`, `pressureThree_le_coverEntropy_of_coverDiam`,
  `etaThreeToCoverUDC`, `etaThreeToCoverExhaustive`: non-degenerate cover-diameter and uniform
  disk cover variants of $\eta_{3, H}$ along `exhaustiveUDC`.

## Source correspondence

Corresponds to `2023_09_24_ec.tex`:

- Section 5, Equation `(14)`: `pressureOneUnitFunctor`,
  `pressureOneLeftExtension`, `isPointwiseLeftKanExtensionPressureOne`,
  `instIsLeftKanExtensionPressureOneUnitFunctor`, `pressureOneFunctor`.
- Section 5, Equation `(16)`:
  `closedSpanKanFunctor_lt_pressureTwo_twoPointUnit`.
- Section 6, Equations `(19)`–`(20)`:
  `coverEntropy_le_pressureTwo_lebesgue`, `etaCoverToTwo`,
  `strictPressureThree_times_diam_le_coverEntropy`, `etaStrictThreeToCover`,
  `pressureThree_oneEps_unitInterval_id_one`, `coverEntropy_trivialOpenCover_unitInterval_id_one`,
  `not_pressureThree_oneEps_le_coverEntropy_trivial_unitInterval`,
  `pressureThree_le_coverEntropy_of_coverDiam_lt`, `pressureThree_le_coverEntropy_of_coverDiam`,
  `etaThreeToCoverUDC`, `etaThreeToCoverExhaustive`.
-/

@[expose] public section

namespace Papers.arxiv_2301_09205

open CategoryTheory Set Dynamics ENNReal
open scoped NNReal ENNReal Papers.arxiv_2301_09205

section PressureOne

variable {Ω : Type*} [PseudoMetricSpace Ω] [BoundedSpace Ω]

/-- Pointwise left Kan extension of `coverEntropyFunctor hT` along `diamFunctor Ω hdiam`. -/
noncomputable def pressureOneUnitFunctor (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    {T : Ω → Ω} (hT : Continuous T) : UnitScaleCat ⥤ RatesCat where
  obj e := Monotone.functor
    (f := fun n ↦ ⨆ (α : OpenCover Ω) (_ : (diamFunctor Ω hdiam).obj α ≤ e),
      ((coverEntropyFunctor hT).obj α).obj n)
    fun _ _ hmn ↦ iSup₂_mono fun α _ ↦ ((coverEntropyFunctor hT).obj α).monotone hmn
  map u :=
    { app := fun _ ↦ homOfLE <| iSup₂_mono' fun α hα ↦ ⟨α, hα.trans (leOfHom u), le_rfl⟩
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  map_id _ := by ext n; exact Subsingleton.elim _ _
  map_comp _ _ := by ext n; exact Subsingleton.elim _ _

/-- Definitional evaluation of `pressureOneUnitFunctor` at `(e, n)`. -/
theorem pressureOneUnitFunctor_obj_obj_def (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    {T : Ω → Ω} (hT : Continuous T) (e : UnitScaleCat) (n : ℕ) :
    ((pressureOneUnitFunctor hdiam hT).obj e).obj n =
      ⨆ (α : OpenCover Ω) (_ : (diamFunctor Ω hdiam).obj α ≤ e),
        ((coverEntropyFunctor hT).obj α).obj n := rfl

@[simp, grind =] theorem pressureOneUnitFunctor_obj_obj (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    {T : Ω → Ω} (hT : Continuous T) (e : UnitScaleCat) (n : ℕ) :
    ((pressureOneUnitFunctor hdiam hT).obj e).obj n =
      ⨆ (α : OpenCover Ω) (_ : unitScaleVal e ≤ coverDiam α),
        ((coverEntropyFunctor hT).obj α).obj n := rfl

/-- Left extension of `coverEntropyFunctor hT` along `diamFunctor Ω hdiam`. -/
noncomputable def pressureOneLeftExtension (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    {T : Ω → Ω} (hT : Continuous T) :
    Functor.LeftExtension (diamFunctor Ω hdiam) (coverEntropyFunctor hT) :=
  Functor.LeftExtension.mk (pressureOneUnitFunctor hdiam hT) <|
    ratesNatTransOfPointwiseLE fun α _ ↦
      le_iSup₂_of_le α (le_rfl : (diamFunctor Ω hdiam).obj α ≤ (diamFunctor Ω hdiam).obj α) le_rfl

/-- `pressureOneLeftExtension hdiam hT` is a pointwise left Kan extension. -/
noncomputable def isPointwiseLeftKanExtensionPressureOne
    (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) {T : Ω → Ω} (hT : Continuous T) :
    (pressureOneLeftExtension hdiam hT).IsPointwiseLeftKanExtension := fun _ ↦
  { desc := fun s ↦
      { app := fun n ↦ homOfLE <| iSup₂_le fun _ hα ↦
          leOfHom ((s.ι.app (CostructuredArrow.mk (homOfLE hα))).app n)
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
    fac := fun _ _ ↦ by ext n; exact Subsingleton.elim _ _
    uniq := fun _ _ _ ↦ by ext n; exact Subsingleton.elim _ _ }

/-- `pressureOneUnitFunctor hdiam hT` is the left Kan extension along `diamFunctor Ω hdiam`. -/
instance instIsLeftKanExtensionPressureOneUnitFunctor (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    {T : Ω → Ω} (hT : Continuous T) :
    (pressureOneUnitFunctor hdiam hT).IsLeftKanExtension
      (pressureOneLeftExtension hdiam hT).hom :=
  (isPointwiseLeftKanExtensionPressureOne hdiam hT).isLeftKanExtension

/-- First entropy rate functor $\mathcal{P}_1 : \mathrm{EpsCat} \to \mathrm{RatesCat}$, restricting
`pressureOneUnitFunctor hdiam hT` along `epsToUnitScale`. -/
noncomputable def pressureOneFunctor (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    {T : Ω → Ω} (hT : Continuous T) : EpsCat ⥤ RatesCat :=
  epsToUnitScale ⋙ pressureOneUnitFunctor hdiam hT

/-- Definitional unfolding of `pressureOneFunctor`. -/
theorem pressureOneFunctor_def (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    {T : Ω → Ω} (hT : Continuous T) :
    pressureOneFunctor hdiam hT = epsToUnitScale ⋙ pressureOneUnitFunctor hdiam hT := rfl

@[simp, grind =] theorem pressureOneFunctor_obj_obj (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    {T : Ω → Ω} (hT : Continuous T) (e : EpsCat) (n : ℕ) :
    ((pressureOneFunctor hdiam hT).obj e).obj n =
      ⨆ (α : OpenCover Ω) (_ : epsVal e ≤ coverDiam α),
        ((coverEntropyFunctor hT).obj α).obj n := rfl

end PressureOne

section SpanSharpnessWitness

/-- Sharpness of the open-vs-closed ball spanning sandwich at unit scale on `TwoPointUnit`. -/
theorem closedSpanKanFunctor_lt_pressureTwo_twoPointUnit :
    (closedSpanKanFunctor diam_univ_twoPointUnit.le id 1).obj (epsToUnitScale.obj oneEps) <
      ((pressureTwoFunctor TwoPointUnit id).obj oneEps).obj 1 := by
  have hclosed : (closedSpanKanFunctor diam_univ_twoPointUnit.le id 1).obj
      (epsToUnitScale.obj oneEps) ≤ 1 := by
    rw [closedSpanKanFunctor_obj, unitScaleVal_epsToUnitScale_obj, epsVal_oneEps]
    let A₀ : NonemptyFinset TwoPointUnit := ⟨{zeroTwoPoint}, Finset.singleton_nonempty _⟩
    exact (iInf₂_le A₀ (orbitSpanVal_le_one diam_univ_twoPointUnit.le id 1 A₀)).trans_eq
      (by simp [A₀])
  have hopen : 2 ≤ ((pressureTwoFunctor TwoPointUnit id).obj oneEps).obj 1 := by
    classical
    rw [pressureTwoFunctor_obj_obj, epsVal_oneEps, metricSpanMincard_def, enat_toENNReal_iInf]
    simp_rw [enat_toENNReal_iInf, ENat.toENNReal_coe]
    refine le_iInf₂ fun s hs ↦ ?_
    obtain ⟨x₀, hx₀s, hx₀b⟩ := isMetricSpanning_iff.mp hs zeroTwoPoint (Set.mem_univ _)
    obtain ⟨x₁, hx₁s, hx₁b⟩ := isMetricSpanning_iff.mp hs oneTwoPoint (Set.mem_univ _)
    have hd0 : dist zeroTwoPoint x₀ < 1 := by
      simpa [bowenDist_one] using (mem_bowenBall_iff_bowenDist_lt le_rfl).mp hx₀b
    have hd1 : dist oneTwoPoint x₁ < 1 := by
      simpa [bowenDist_one] using (mem_bowenBall_iff_bowenDist_lt le_rfl).mp hx₁b
    have hx₀_eq : x₀ = zeroTwoPoint := by
      by_contra hne; rcases x₀ with ⟨v, hv⟩; rcases Set.mem_insert_iff.mp hv with rfl | h1
      · exact hne rfl
      · obtain rfl := Set.mem_singleton_iff.mp h1; change |(0 : ℝ) - 1| < 1 at hd0; norm_num at hd0
    have hx₁_eq : x₁ = oneTwoPoint := by
      by_contra hne; rcases x₁ with ⟨v, hv⟩; rcases Set.mem_insert_iff.mp hv with rfl | h1
      · change |(1 : ℝ) - 0| < 1 at hd1; norm_num at hd1
      · obtain rfl := Set.mem_singleton_iff.mp h1; exact hne rfl
    have hsub : ({zeroTwoPoint, oneTwoPoint} : Finset TwoPointUnit) ⊆ s := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact hx₀_eq ▸ hx₀s
      · rw [Finset.mem_singleton.mp hz1]; exact hx₁_eq ▸ hx₁s
    have hne01 : zeroTwoPoint ≠ oneTwoPoint := fun h ↦ by
      have hv : (zeroTwoPoint : ℝ) = (oneTwoPoint : ℝ) := congrArg Subtype.val h
      change (0 : ℝ) = 1 at hv; norm_num at hv
    have hcard : 2 ≤ s.card := by simpa [Finset.card_pair hne01] using Finset.card_le_card hsub
    exact_mod_cast hcard
  exact hclosed.trans_lt (lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) hopen)

end SpanSharpnessWitness

section CoverEntropyBridges

/-- On a compact metric space, covering complexity at `(α, n)` is bounded above by metric spanning
at `0.49 * lebesgueNumber α`. -/
theorem coverEntropy_le_pressureTwo_lebesgue {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    {T : Ω → Ω} (hT : Continuous T) (α : OpenCover Ω) (n : ℕ) :
    ((coverEntropyFunctor hT).obj α).obj n ≤
      ((lebesgueFunctor Ω ⋙ timesEps (49 / 100) (by norm_num) ⋙
        pressureTwoFunctor Ω T).obj α).obj n := by
  classical
  simp only [Functor.comp_obj, coverEntropyFunctor_obj_obj, pressureTwoFunctor_obj_obj,
    epsVal_timesEps_obj, epsVal_lebesgueFunctor_obj]
  refine ENat.toENNReal_mono ?_
  rcases isEmpty_or_nonempty Ω with _ | _
  · have hemp : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
    simp [hemp, metricSpanMincard_eq_coverMincard]
  cases n with
  | zero =>
    rw [subcoverMincard_dynSetCover_zero T Set.univ_nonempty, metricSpanMincard_eq_coverMincard]
    exact (one_le_coverMincard_iff T Set.univ _ 0).mpr Set.univ_nonempty
  | succ m =>
    set r : ℝ := min (49 / 100 * lebesgueNumber α) 1
    have hr_eq : r = 49 / 100 * lebesgueNumber α :=
      min_eq_left (by linarith [lebesgueNumber_le_one α])
    have hr_pos : 0 < r := by rw [hr_eq]; positivity [lebesgueNumber_pos α]
    have hr_lt : r < lebesgueNumber α := by rw [hr_eq]; linarith [lebesgueNumber_pos α]
    choose U hUα hball using mem_lebesgueSet_of_lt hr_pos hr_lt
    rw [metricSpanMincard_def]
    refine le_iInf₂ fun s hs ↦ ?_
    let piece : Ω → Set Ω := fun x ↦ ⋂ k : Fin (m + 1), T^[(k : ℕ)] ⁻¹' U (T^[(k : ℕ)] x)
    let G : Finset (Set Ω) := s.image piece
    have hG_sub : (G : Set (Set Ω)) ⊆ dynSetCover T α.sets (m + 1) := fun E hE ↦ by
      rcases Finset.mem_image.mp hE with ⟨x, _, rfl⟩
      exact mem_dynSetCover_succ_iff.mpr ⟨fun k ↦ U (T^[(k : ℕ)] x), fun _ ↦ hUα _, rfl⟩
    have hG_cov : (Set.univ : Set Ω) ⊆ ⋃ E ∈ G, E := fun y hy ↦ by
      obtain ⟨x, hxs, hyx⟩ := isMetricSpanning_iff.mp hs y hy
      refine Set.mem_iUnion₂.mpr ⟨piece x, Finset.mem_image_of_mem piece hxs, Set.mem_iInter.mpr ?_⟩
      exact fun k ↦ hball (T^[(k : ℕ)] x) (Metric.mem_ball.mpr (mem_bowenBall_iff.mp hyx k.1 k.2))
    exact (subcoverMincard_le_card hG_sub hG_cov).trans
      (WithTop.coe_le_coe.mpr Finset.card_image_le)

/-- Natural transformation $\eta_{H, 2} : h \Rightarrow \mathcal{P}_2 \circ \times_{0.49} \circ
\mathrm{Leb}$ on a compact metric space. -/
noncomputable def etaCoverToTwo {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] {T : Ω → Ω}
    (hT : Continuous T) :
    coverEntropyFunctor hT ⟶
      lebesgueFunctor Ω ⋙ timesEps (49 / 100) (by norm_num) ⋙ pressureTwoFunctor Ω T :=
  ratesNatTransOfPointwiseLE (coverEntropy_le_pressureTwo_lebesgue hT)

private theorem card_le_subcoverMincard_dynSetCover_of_pairwise {Ω : Type*} (T : Ω → Ω)
    {C : Set (Set Ω)} {n : ℕ} {s : Finset Ω}
    (hsep : (s : Set Ω).Pairwise fun x y ↦ ∃ k < n, ∀ S ∈ C, T^[k] x ∈ S → T^[k] y ∉ S) :
    (s.card : ℕ∞) ≤ subcoverMincard Set.univ (dynSetCover T C n) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, _⟩
  · simp
  cases n with
  | zero =>
    refine (WithTop.coe_le_coe.mpr (Finset.card_le_one.mpr fun x hx y hy ↦ ?_)).trans
      (one_le_subcoverMincard_iff.mpr ⟨a, Set.mem_univ a⟩)
    by_contra hne; obtain ⟨k, hk, _⟩ := hsep hx hy hne; exact Nat.not_lt_zero k hk
  | succ m =>
    rcases eq_top_or_lt_top (subcoverMincard Set.univ (dynSetCover T C (m + 1))) with htop | hfin
    · exact htop ▸ le_top
    obtain ⟨G, hGC, hcov, hcard⟩ := (subcoverMincard_finite_iff _ _).mp hfin
    choose f hfG hxf using fun x : Ω ↦ Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    refine (WithTop.coe_le_coe.mpr (Finset.card_le_card_of_injOn f (fun x _ ↦ hfG x)
      fun x hx y hy hxy ↦ ?_)).trans_eq hcard
    by_contra hne; obtain ⟨k, hk, hdisj⟩ := hsep hx hy hne
    obtain ⟨B, hBC, hE_eq⟩ := mem_dynSetCover_succ_iff.mp (hGC (hfG x))
    exact hdisj (B ⟨k, hk⟩) (hBC ⟨k, hk⟩) (Set.mem_iInter.mp (hE_eq ▸ hxf x) ⟨k, hk⟩)
      (Set.mem_iInter.mp (hE_eq ▸ hxy ▸ hxf y) ⟨k, hk⟩)

private theorem metricSepMaxcard_le_subcoverMincard_dynSetCover_of_forall_dist_lt
    {Ω : Type*} [PseudoMetricSpace Ω] (T : Ω → Ω) {C : Set (Set Ω)} {ε : ℝ}
    (hdist : ∀ S ∈ C, ∀ u ∈ S, ∀ v ∈ S, dist u v < ε) (n : ℕ) :
    metricSepMaxcard T Set.univ n ε ≤ subcoverMincard Set.univ (dynSetCover T C n) :=
  metricSepMaxcard_def T Set.univ n ε ▸ iSup₂_le fun _ hs ↦
    card_le_subcoverMincard_dynSetCover_of_pairwise T fun x hx y hy hne ↦
      let ⟨k, hk, hge⟩ := hs.2 hx hy hne
      ⟨k, hk, fun S hS hxS hyS ↦ hge.not_gt (hdist S hS (T^[k] x) hxS (T^[k] y) hyS)⟩

/-- Unconditional global pointwise bound on `OpenCover Ω`: strict separation complexity at
`min (101 / 100 * coverDiam α) 1` is at most open-cover complexity at `α`. -/
theorem strictPressureThree_times_diam_le_coverEntropy {Ω : Type*} [PseudoMetricSpace Ω]
    [BoundedSpace Ω] (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) {T : Ω → Ω} (hT : Continuous T)
    (α : OpenCover Ω) (n : ℕ) :
    ((diamFunctor Ω hdiam ⋙ timesUnitScale (101 / 100) (by norm_num) ⋙
      strictPressureThreeUnitFunctor Ω T).obj α).obj n ≤
      ((coverEntropyFunctor hT).obj α).obj n := by
  simp only [Functor.comp_obj, strictPressureThreeUnitFunctor_obj_obj,
    unitScaleVal_timesUnitScale_obj, unitScaleVal_diamFunctor_obj, coverEntropyFunctor_obj_obj]
  refine iSup₂_le fun A hA ↦ ENat.toENNReal_coe (n := A.card) ▸ ENat.toENNReal_mono
    (card_le_subcoverMincard_dynSetCover_of_pairwise T fun x hx y hy hne ↦ ?_)
  obtain ⟨k, hk, hgt⟩ := hA x hx y hy hne
  rcases le_or_gt 1 (101 / 100 * coverDiam α) with hge | hlt
  · rw [min_eq_right hge] at hgt
    exact absurd hgt (not_lt_of_ge <| (Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ
      (Set.mem_univ _) (Set.mem_univ _)).trans hdiam)
  · rw [min_eq_left hlt.le] at hgt
    have hcd : coverDiam α < dist (T^[k] x) (T^[k] y) := by linarith [coverDiam_nonneg α]
    exact ⟨k, hk, fun S hS hxS hyS ↦ hcd.not_ge <|
      (Metric.dist_le_diam_of_mem (BoundedSpace.bounded_univ.subset (Set.subset_univ S))
        hxS hyS).trans (diam_le_coverDiam_of_mem hS)⟩

/-- Unconditional global natural transformation $\eta_{3, H}$ across all open covers of a bounded
pseudometric space of diameter at most $1$. -/
noncomputable def etaStrictThreeToCover {Ω : Type*} [PseudoMetricSpace Ω] [BoundedSpace Ω]
    (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) {T : Ω → Ω} (hT : Continuous T) :
    diamFunctor Ω hdiam ⋙ timesUnitScale (101 / 100) (by norm_num) ⋙
      strictPressureThreeUnitFunctor Ω T ⟶ coverEntropyFunctor hT :=
  ratesNatTransOfPointwiseLE (strictPressureThree_times_diam_le_coverEntropy hdiam hT)

/-- On `Set.Icc (0 : ℝ) 1` under `id`, `pressureThreeFunctor` at `oneEps` and $1$ equals $2$. -/
theorem pressureThree_oneEps_unitInterval_id_one :
    ((pressureThreeFunctor (Set.Icc (0 : ℝ) 1) id).obj oneEps).obj 1 = 2 := by
  classical
  rw [pressureThreeFunctor_obj_obj, epsVal_oneEps, metricSepMaxcard_def, enat_toENNReal_iSup]
  simp_rw [enat_toENNReal_iSup, ENat.toENNReal_coe]
  refine le_antisymm (iSup₂_le fun s hs ↦ ?_) ?_
  · rcases le_or_gt s.card 1 with h1 | hgt
    · exact_mod_cast h1.trans (by norm_num)
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
      have hsub : s ⊆ {0, 1} := fun x hx ↦ by
        obtain ⟨y, hys, hyx⟩ : ∃ y ∈ s, y ≠ x :=
          if hax : a = x then ⟨b, hb, hax ▸ hab.symm⟩ else ⟨a, ha, hax⟩
        obtain ⟨k, hk, hge⟩ := hs.2 hys hx hyx; obtain rfl := Nat.lt_one_iff.mp hk
        change 1 ≤ |(y : ℝ) - (x : ℝ)| at hge
        by_contra hx01; rw [Finset.mem_insert, Finset.mem_singleton] at hx01; push Not at hx01
        have hx0 : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 fun h ↦ hx01.1 (Subtype.ext h.symm)
        have hx1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 fun h ↦ hx01.2 (Subtype.ext h)
        linarith [(abs_lt.mpr ⟨by linarith [y.2.1], by linarith [y.2.2]⟩ : |(y : ℝ) - (x : ℝ)| < 1)]
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · let s₀ : Finset (Set.Icc (0 : ℝ) 1) := {0, 1}
    have hne01 : (0 : Set.Icc (0 : ℝ) 1) ≠ 1 := by intro h; simpa using congrArg Subtype.val h
    refine (show (2 : ℝ≥0∞) = (s₀.card : ℝ≥0∞) by simp [s₀, Finset.card_pair hne01]) ▸
      le_iSup₂_of_le s₀ ⟨Set.subset_univ _, fun x hx y hy hne ↦ ⟨0, zero_lt_one, ?_⟩⟩ le_rfl
    rcases Finset.mem_insert.mp hx with rfl | hx1 <;> rcases Finset.mem_insert.mp hy with rfl | hy1
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hy1]; change 1 ≤ |(0 : ℝ) - 1|; norm_num
    · rw [Finset.mem_singleton.mp hx1]; change 1 ≤ |(1 : ℝ) - 0|; norm_num
    · exact absurd ((Finset.mem_singleton.mp hx1).trans (Finset.mem_singleton.mp hy1).symm) hne

/-- On `Set.Icc (0 : ℝ) 1` under `id`, `coverEntropyFunctor` at `trivialOpenCover` is $1$. -/
theorem coverEntropy_trivialOpenCover_unitInterval_id_one :
    ((coverEntropyFunctor continuous_id).obj (trivialOpenCover (Set.Icc (0 : ℝ) 1))).obj 1 = 1 := by
  rw [coverEntropyFunctor_obj_obj, sets_trivialOpenCover, dynSetCover_one,
    subcoverMincard_singleton_univ Set.univ_nonempty, ENat.toENNReal_one]

/-- Sharpness witness on `Set.Icc (0 : ℝ) 1`: at `oneEps`, `pressureThreeFunctor` is $2$ whereas
`coverEntropyFunctor` at `trivialOpenCover` is $1$, contrasting with `etaStrictThreeToCover`. -/
theorem not_pressureThree_oneEps_le_coverEntropy_trivial_unitInterval :
    ¬ (((pressureThreeFunctor (Set.Icc (0 : ℝ) 1) id).obj oneEps).obj 1 ≤
      ((coverEntropyFunctor continuous_id).obj (trivialOpenCover (Set.Icc (0 : ℝ) 1))).obj 1) := by
  rw [pressureThree_oneEps_unitInterval_id_one, coverEntropy_trivialOpenCover_unitInterval_id_one]
  norm_num

/-- If `coverDiam α < epsVal e` on a bounded pseudometric space, then metric separation at `e` is
bounded above by open-cover complexity at `α`. -/
theorem pressureThree_le_coverEntropy_of_coverDiam_lt {Ω : Type*} [PseudoMetricSpace Ω]
    [BoundedSpace Ω] {T : Ω → Ω} (hT : Continuous T) {α : OpenCover Ω} {e : EpsCat}
    (hlt : coverDiam α < epsVal e) (n : ℕ) :
    ((pressureThreeFunctor Ω T).obj e).obj n ≤ ((coverEntropyFunctor hT).obj α).obj n := by
  rw [pressureThreeFunctor_obj_obj, coverEntropyFunctor_obj_obj]
  refine ENat.toENNReal_mono <|
    metricSepMaxcard_le_subcoverMincard_dynSetCover_of_forall_dist_lt T (fun S hS u hu v hv ↦ ?_) n
  exact (Metric.dist_le_diam_of_mem (BoundedSpace.bounded_univ.subset (Set.subset_univ S)) hu hv)
    |>.trans (diam_le_coverDiam_of_mem hS) |>.trans_lt hlt

/-- For any open cover $\alpha$ on a bounded pseudometric space with
$0 < \mathrm{coverDiam}(\alpha)$ and $\frac{101}{100}\,\mathrm{coverDiam}(\alpha) \le 1$, metric
separation at $\frac{101}{100}\,\mathrm{coverDiam}(\alpha)$ is at most open-cover complexity at
$\alpha$. -/
theorem pressureThree_le_coverEntropy_of_coverDiam {Ω : Type*} [PseudoMetricSpace Ω]
    [BoundedSpace Ω] {T : Ω → Ω} (hT : Continuous T) {α : OpenCover Ω} (hpos : 0 < coverDiam α)
    (hle : 101 / 100 * coverDiam α ≤ 1) (n : ℕ) :
    ((pressureThreeFunctor Ω T).obj (mkEps (101 / 100 * coverDiam α) (by positivity) hle)).obj n ≤
      ((coverEntropyFunctor hT).obj α).obj n :=
  pressureThree_le_coverEntropy_of_coverDiam_lt hT (by rw [epsVal_mkEps]; linarith) n

/-- For any uniform disk cover `C` with $\frac{202}{100}\,\mathrm{epsVal}(C.\mathrm{grain}) \le 1$,
metric separation at `timesEps (202 / 100)` of `C.grain` is at most open-cover complexity of
`C.toOpenCover`. -/
theorem etaThreeToCoverUDC {Ω : Type*} [PseudoMetricSpace Ω] {T : Ω → Ω} (hT : Continuous T)
    {C : UniformDiskCover Ω} (hgrain : 202 / 100 * epsVal C.grain ≤ 1) (n : ℕ) :
    ((grainFunctor Ω ⋙ timesEps (202 / 100) (by norm_num) ⋙ pressureThreeFunctor Ω T).obj C).obj n ≤
      ((iotaUDC Ω ⋙ coverEntropyFunctor hT).obj C).obj n := by
  simp only [Functor.comp_obj, grainFunctor_obj, epsVal_timesEps_obj, min_eq_left hgrain,
    pressureThreeFunctor_obj_obj, iotaUDC_obj, coverEntropyFunctor_obj_obj]
  refine ENat.toENNReal_mono <|
    metricSepMaxcard_le_subcoverMincard_dynSetCover_of_forall_dist_lt T (fun S hS u hu v hv ↦ ?_) n
  rw [UniformDiskCover.sets_toOpenCover] at hS; obtain ⟨y, _, rfl⟩ := hS
  linarith [dist_triangle_right u v y, Metric.mem_ball.mp hu, Metric.mem_ball.mp hv,
    epsVal_pos C.grain]

/-- Natural transformation $\eta_{3, H}$ along the exhaustive uniform disk cover sequence
`exhaustiveUDC Ω`, bounding `pressureThreeFunctor` at `2.02 * grain` by `coverEntropyFunctor`. -/
noncomputable def etaThreeToCoverExhaustive {Ω : Type*} [PseudoMetricSpace Ω] {T : Ω → Ω}
    (hT : Continuous T) :
    exhaustiveUDC Ω ⋙ grainFunctor Ω ⋙ timesEps (202 / 100) (by norm_num) ⋙
      pressureThreeFunctor Ω T ⟶
      exhaustiveUDC Ω ⋙ iotaUDC Ω ⋙ coverEntropyFunctor hT :=
  ratesNatTransOfPointwiseLE fun k n ↦ etaThreeToCoverUDC hT
    (by
      rw [epsVal_grain_exhaustiveUDC_obj, mul_one_div]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)) n

end CoverEntropyBridges

end Papers.arxiv_2301_09205
