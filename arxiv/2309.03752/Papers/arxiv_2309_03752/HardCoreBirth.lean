module

/- Source paper attribution (adapted work):
M. N. M. van Lieshout, "Optimal decision rules for marked point process models",
arXiv:2309.03752 (v1, 2023-09-07), https://arxiv.org/abs/2309.03752.
Copyright © 2023 M. N. M. van Lieshout.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Sec. 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hard-Core Birth Point Processes, Campbell's Formula, and Matérn Type I Thinning

Formalizes unmarked planar hard-core birth point processes with homogeneous intensity $\beta > 0$
on compact windows $W \subset \mathbb{R}^2$, Campbell's first-moment formulas (`ℝ≥0∞` and real
Bochner forms), and Matérn Type I hard-core thinning of homogeneous planar Poisson processes proving
non-vacuous existence for all $0 < \beta \le (\pi K^2 e)^{-1}$, including both simulation regimes of
`arXiv:2309.03752v1`.

## Main declarations

- `Papers.arxiv_2309_03752.IsHardCoreGroundSet`: `K`-hard-core subsets `s ⊆ W` of
  `EuclideanSpace ℝ (Fin 2)` with pairwise separation `K < dist x y`.
- `Papers.arxiv_2309_03752.maternOneThin`,
  `Papers.arxiv_2309_03752.hardCoreClean`: Matérn Type I thinning and measurable
  hard-core projection (`isHardCoreGroundSet_maternOneThin`, `measurable_maternOneThin`,
  `measurable_hardCoreClean`).
- `Papers.arxiv_2309_03752.IsHardCoreBirthLaw`,
  `Papers.arxiv_2309_03752.lintegral_tsum_isHardCoreBirthLaw`,
  `Papers.arxiv_2309_03752.integral_sum_isHardCoreBirthLaw`: homogeneous planar
  hard-core birth laws and Campbell's first-moment theorems.
- `Papers.arxiv_2309_03752.maternOneBirthLaw`,
  `Papers.arxiv_2309_03752.isHardCoreBirthLaw_maternOneBirthLaw`,
  `Papers.arxiv_2309_03752.exists_isHardCoreBirthLaw_of_le`,
  `Papers.arxiv_2309_03752.exists_isHardCoreBirthLaw_sparse_sim`,
  `Papers.arxiv_2309_03752.exists_isHardCoreBirthLaw_dense_sim`: Matérn Type I birth
  law, Slivnyak–Mecke intensity `lam0 * exp (-lam0 * (π * K^2))`, existence up to `(π K^2 e)⁻¹`,
  and sparse/dense simulation witnesses on `[0, 5]^2`.

## Source correspondence

- `mdp-arxiv.tex` (`arXiv:2309.03752v1`):
  - Section 1 (p. 2, line 136, `\cite{Mate86}`) & Section 3.1 (`\label{S:bounds}`, pp. 9–11,
    lines 528–562, 680–685): `IsHardCoreGroundSet`, `hardCoreClean`, `IsHardCoreBirthLaw`,
    `lintegral_tsum_isHardCoreBirthLaw`, `integral_sum_isHardCoreBirthLaw`, `maternOneThin`,
    `maternOneBirthLaw`, `isHardCoreBirthLaw_maternOneBirthLaw`, `exists_isHardCoreBirthLaw_of_le`.
  - Section 3.2 (`\label{S:simu}`, p. 12, lines 776–788):
    `exists_isHardCoreBirthLaw_sparse_sim`, `exists_isHardCoreBirthLaw_dense_sim`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_03752

open Bornology Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology


private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma tsum_subtype_eq_sum_toFinset {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {s : Set α} (hs : s.Finite) (f : α → β) :
    (∑' x : s, f x.1) = ∑ x ∈ hs.toFinset, f x := by
  let e : hs.toFinset ≃ s :=
    { toFun := fun x ↦ ⟨x.1, hs.mem_toFinset.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, hs.mem_toFinset.mpr x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (e.tsum_eq (fun x : s ↦ f x.1)).symm.trans (Finset.tsum_subtype hs.toFinset f)

/-! ### 1. Hard-core planar ground sets -/

section HardCoreGroundSet

/-- A subset `s` of `ℝ²` is a `K`-hard-core ground set on window `W` if `s ⊆ W` and all distinct
points `x, y ∈ s` satisfy `K < dist x y`. -/
def IsHardCoreGroundSet (W : Set (EuclideanSpace ℝ (Fin 2))) (K : ℝ)
    (s : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  s ⊆ W ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → K < dist x y
theorem isHardCoreGroundSet_def (W : Set (EuclideanSpace ℝ (Fin 2))) (K : ℝ)
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    IsHardCoreGroundSet W K s =
      (s ⊆ W ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → K < dist x y) := rfl

variable {W s s₁ s₂ : Set (EuclideanSpace ℝ (Fin 2))} {K : ℝ}

@[simp, grind =] theorem isHardCoreGroundSet_iff :
    IsHardCoreGroundSet W K s ↔
      s ⊆ W ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → K < dist x y := Iff.rfl

/-- Hereditary closure of `IsHardCoreGroundSet` under taking subsets. -/
theorem IsHardCoreGroundSet.mono_subset (h : IsHardCoreGroundSet W K s₂) (hsub : s₁ ⊆ s₂) :
    IsHardCoreGroundSet W K s₁ :=
  ⟨hsub.trans h.1, fun _ hx _ hy hne ↦ h.2 (hsub hx) (hsub hy) hne⟩

/-- The empty set is a `K`-hard-core ground set on any window `W`. -/
theorem isHardCoreGroundSet_empty (W : Set (EuclideanSpace ℝ (Fin 2))) (K : ℝ) :
    IsHardCoreGroundSet W K ∅ := ⟨empty_subset W, fun _ hx ↦ False.elim hx⟩

/-- A singleton `{x}` is a `K`-hard-core ground set on `W` if and only if `x ∈ W`. -/
theorem isHardCoreGroundSet_singleton_iff {x : EuclideanSpace ℝ (Fin 2)} :
    IsHardCoreGroundSet W K {x} ↔ x ∈ W :=
  ⟨fun h ↦ h.1 (mem_singleton x), fun hx ↦ ⟨singleton_subset_iff.mpr hx, fun _ ha _ hb h ↦
    False.elim (h ((mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm))⟩⟩
theorem isHardCoreGroundSet_singleton {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) (K : ℝ) :
    IsHardCoreGroundSet W K {x} := isHardCoreGroundSet_singleton_iff.mpr hx

/-- Any configuration whose points form a `K`-hard-core ground set on bounded `W` is finite. -/
theorem IsHardCoreGroundSet.finite_pts (hW : IsBounded W)
    {ω : PointConfig (EuclideanSpace ℝ (Fin 2))} (h : IsHardCoreGroundSet W K ω.pts) :
    ω.pts.Finite := (ω.finite_inter hW).subset (subset_inter Subset.rfl h.1)
end HardCoreGroundSet

/-! ### 2. Matérn Type I hard-core thinning and measurable configuration cleaning -/

section MaternOneThinning

/-- Matérn Type I hard-core thinning of `ω` on window `W` with distance `K`, retaining points
`x ∈ ω.pts ∩ W` with `(ω.erasePt x).pts ∩ Metric.closedBall x K = ∅`. -/
def maternOneThin (W : Set (EuclideanSpace ℝ (Fin 2))) (K : ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) : PointConfig (EuclideanSpace ℝ (Fin 2)) where
  pts := {x ∈ ω.pts ∩ W | (ω.erasePt x).pts ∩ Metric.closedBall x K = ∅}
  isLocallyFinite := ω.isLocallyFinite.subset (fun _ hx ↦ hx.1.1)
theorem maternOneThin_def (W : Set (EuclideanSpace ℝ (Fin 2))) (K : ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    maternOneThin W K ω = ⟨{x ∈ ω.pts ∩ W | (ω.erasePt x).pts ∩ Metric.closedBall x K = ∅},
      ω.isLocallyFinite.subset (fun _ hx ↦ hx.1.1)⟩ := rfl
@[simp, grind =] theorem pts_maternOneThin (W : Set (EuclideanSpace ℝ (Fin 2))) (K : ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    (maternOneThin W K ω).pts =
      {x ∈ ω.pts ∩ W | (ω.erasePt x).pts ∩ Metric.closedBall x K = ∅} := rfl
@[simp, grind =] theorem maternOneThin_empty (W : Set (EuclideanSpace ℝ (Fin 2))) (K : ℝ) :
    maternOneThin W K PointConfig.empty = PointConfig.empty := by ext x; simp
@[simp, grind =] theorem maternOneThin_empty_window (K : ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    maternOneThin ∅ K ω = PointConfig.empty := by ext x; simp

/-- Pathwise hard-core property: every realization of `maternOneThin W K ω` is a `K`-hard-core
ground set on `W`. -/
theorem isHardCoreGroundSet_maternOneThin (W : Set (EuclideanSpace ℝ (Fin 2))) (K : ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    IsHardCoreGroundSet W K (maternOneThin W K ω).pts := by
  refine ⟨fun _ hx ↦ hx.1.2, fun x hx y hy hne ↦ ?_⟩
  have hy_er : y ∈ (ω.erasePt x).pts := by rw [PointConfig.pts_erasePt]; exact ⟨hy.1.1, hne.symm⟩
  have hy_not : y ∉ Metric.closedBall x K := fun hball ↦
    eq_empty_iff_forall_notMem.mp hx.2 y ⟨hy_er, hball⟩
  rw [dist_comm]; exact not_le.mp (Metric.mem_closedBall.not.mp hy_not)

theorem mem_pts_maternOneThin_iff {W : Set (EuclideanSpace ℝ (Fin 2))} {K : ℝ}
    {ω : PointConfig (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (maternOneThin W K ω).pts ↔
      x ∈ ω.pts ∧ x ∈ W ∧ (ω.erasePt x).pts ∩ Metric.closedBall x K = ∅ := by
  rw [pts_maternOneThin, mem_sep_iff, mem_inter_iff, and_assoc]

/-- `maternOneThin W K` fixes `ω` if and only if `ω.pts` is a `K`-hard-core ground set on `W`. -/
theorem maternOneThin_eq_self_iff {W : Set (EuclideanSpace ℝ (Fin 2))} {K : ℝ}
    {ω : PointConfig (EuclideanSpace ℝ (Fin 2))} :
    maternOneThin W K ω = ω ↔ IsHardCoreGroundSet W K ω.pts := by
  refine ⟨fun h ↦ h ▸ isHardCoreGroundSet_maternOneThin W K ω, fun ⟨hsub, hdist⟩ ↦ ?_⟩
  ext x; rw [mem_pts_maternOneThin_iff]
  refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hsub hx, eq_empty_iff_forall_notMem.mpr ?_⟩⟩
  rintro y ⟨hy_er, hyb⟩; rw [PointConfig.pts_erasePt] at hy_er
  exact (hdist hx hy_er.1 (Ne.symm hy_er.2)).not_ge (dist_comm x y ▸ Metric.mem_closedBall.mp hyb)
@[simp, grind =] theorem maternOneThin_idem (W : Set (EuclideanSpace ℝ (Fin 2))) (K : ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    maternOneThin W K (maternOneThin W K ω) = maternOneThin W K ω :=
  maternOneThin_eq_self_iff.mpr (isHardCoreGroundSet_maternOneThin W K ω)
variable {W : Set (EuclideanSpace ℝ (Fin 2))}

private lemma measurableSet_pts_inter_closedBall_eq_empty (K : ℝ) :
    MeasurableSet {p : E2 × PointConfig E2 | p.2.pts ∩ Metric.closedBall p.1 K = ∅} := by
  let g : E2 × E2 → ℝ≥0∞ := {q : E2 × E2 | dist q.2 q.1 ≤ K}.indicator 1
  have hg : Measurable g := measurable_one.indicator
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  let Φ (k : ℕ) : E2 × PointConfig E2 → ℝ≥0∞ := fun p ↦
    ∑' y : ↑(p.2.pts ∩ Metric.closedBall (0 : E2) k), g (p.1, y.1)
  have hΦ (k : ℕ) : Measurable (Φ k) :=
    measurable_tsum_window_prod Metric.isBounded_closedBall measurableSet_closedBall hg
  have heq : {p : E2 × PointConfig E2 | p.2.pts ∩ Metric.closedBall p.1 K = ∅} =
      ⋂ k : ℕ, {p : E2 × PointConfig E2 | Φ k p = 0} := by
    ext ⟨x, η⟩
    simp only [Φ, mem_ofPred_eq, mem_iInter, tsum_eq_zero_iff, Subtype.forall, mem_inter_iff,
      eq_empty_iff_forall_notMem]
    refine ⟨fun h k z hz ↦ indicator_of_notMem
      (fun hle ↦ h z ⟨hz.1, Metric.mem_closedBall.mpr hle⟩) 1, fun h z ⟨hzη, hzb⟩ ↦ ?_⟩
    obtain ⟨k, hzk⟩ := exists_nat_ge (dist z 0)
    have h0 := h k z ⟨hzη, Metric.mem_closedBall.mpr hzk⟩
    have hmem : (x, z) ∈ {q : E2 × E2 | dist q.2 q.1 ≤ K} := Metric.mem_closedBall.mp hzb
    simp [g, indicator_of_mem hmem] at h0
  rw [heq]; exact MeasurableSet.iInter fun k ↦ measurableSet_eq_fun (hΦ k) measurable_const

/-- For any measurable window `W ⊆ ℝ²`, `maternOneThin W K` is Borel measurable. -/
@[fun_prop] theorem measurable_maternOneThin (hW : MeasurableSet W) (K : ℝ) :
    Measurable (maternOneThin W K) := by
  rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
  let S_ret : Set (E2 × PointConfig E2) :=
    {p | (p.2.erasePt p.1).pts ∩ Metric.closedBall p.1 K = ∅}
  have hS_ret : MeasurableSet S_ret :=
    (measurable_fst.prodMk measurable_erasePt_pair) (measurableSet_pts_inter_closedBall_eq_empty K)
  let g : PointConfig E2 × E2 → ℝ≥0∞ := fun q ↦ S_ret.indicator 1 (q.2, q.1)
  have hg : Measurable g :=
    (measurable_one.indicator hS_ret).comp (measurable_snd.prodMk measurable_fst)
  have hψ : Measurable fun ω : PointConfig E2 ↦ ∑' y : ↑(ω.pts ∩ (W ∩ Λ)), g (ω, y.1) :=
    (measurable_tsum_window_prod (hΛb.subset inter_subset_right) (hW.inter hΛm) hg).comp
      (measurable_id.prodMk measurable_id)
  have hfloor : Measurable fun r : ℝ≥0∞ ↦ ⌊r.toNNReal⌋₊ := by fun_prop
  convert hfloor.comp hψ using 1; ext ω; classical
  have hfinWΛ : (ω.pts ∩ (W ∩ Λ)).Finite := ω.finite_inter (hΛb.subset inter_subset_right)
  have hfinM : ((maternOneThin W K ω).pts ∩ Λ).Finite := (maternOneThin W K ω).finite_inter hΛb
  have htoFin : hfinM.toFinset = hfinWΛ.toFinset.filter (fun x ↦ (x, ω) ∈ S_ret) := by
    ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_filter, mem_inter_iff,
      mem_pts_maternOneThin_iff, S_ret, mem_ofPred_eq]; tauto
  have hsum : (∑' y : ↑(ω.pts ∩ (W ∩ Λ)), g (ω, y.1)) =
      (((maternOneThin W K ω).pts ∩ Λ).ncard : ℝ≥0∞) := by
    rw [tsum_subtype_eq_sum_toFinset hfinWΛ (fun x ↦ g (ω, x))]
    have hind : ∑ x ∈ hfinWΛ.toFinset, g (ω, x) =
        ∑ _x ∈ hfinWΛ.toFinset.filter (fun x ↦ (x, ω) ∈ S_ret), (1 : ℝ≥0∞) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : (x, ω) ∈ S_ret <;> simp [g, hx]
    rw [hind, Finset.sum_const, nsmul_eq_mul, mul_one, ← htoFin, Set.ncard_eq_toFinset_card _ hfinM]
  simp [Function.comp_apply, hsum]

/-- For measurable `W ⊆ ℝ²`, `{ω | IsHardCoreGroundSet W K ω.pts}` is measurable. -/
theorem measurableSet_isHardCoreGroundSet_pts (hW : MeasurableSet W) (K : ℝ) :
    MeasurableSet {ω : PointConfig (EuclideanSpace ℝ (Fin 2)) | IsHardCoreGroundSet W K ω.pts} := by
  simp_rw [← maternOneThin_eq_self_iff]
  exact measurableSet_eq_fun (measurable_maternOneThin hW K) measurable_id

/-- Canonical hard-core projection fixing `K`-hard-core configurations on `W` and mapping all
non-hard-core configurations to `PointConfig.empty`. -/
def hardCoreClean (W : Set (EuclideanSpace ℝ (Fin 2))) (K : ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) : PointConfig (EuclideanSpace ℝ (Fin 2)) := by
  classical exact if IsHardCoreGroundSet W K ω.pts then ω else PointConfig.empty
theorem hardCoreClean_def (W : Set (EuclideanSpace ℝ (Fin 2))) (K : ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    hardCoreClean W K ω = by
      classical exact if IsHardCoreGroundSet W K ω.pts then ω else PointConfig.empty := rfl

/-- `hardCoreClean W K` fixes every `K`-hard-core configuration on `W`. -/
theorem hardCoreClean_of_isHardCoreGroundSet {K : ℝ} {ω : PointConfig (EuclideanSpace ℝ (Fin 2))}
    (h : IsHardCoreGroundSet W K ω.pts) : hardCoreClean W K ω = ω := by
  classical rw [hardCoreClean_def, ite_eq_left_iff]; exact fun hn ↦ False.elim (hn h)

/-- `hardCoreClean W K` maps every non-hard-core configuration to `PointConfig.empty`. -/
theorem hardCoreClean_of_not_isHardCoreGroundSet {K : ℝ}
    {ω : PointConfig (EuclideanSpace ℝ (Fin 2))} (h : ¬ IsHardCoreGroundSet W K ω.pts) :
    hardCoreClean W K ω = PointConfig.empty := by
  classical rw [hardCoreClean_def, ite_eq_right_iff]; exact fun hp ↦ False.elim (h hp)

/-- Every output of `hardCoreClean W K` is pathwise a `K`-hard-core ground set on `W`. -/
theorem isHardCoreGroundSet_hardCoreClean (W : Set (EuclideanSpace ℝ (Fin 2))) (K : ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    IsHardCoreGroundSet W K (hardCoreClean W K ω).pts := by
  by_cases h : IsHardCoreGroundSet W K ω.pts
  · rwa [hardCoreClean_of_isHardCoreGroundSet h]
  · rw [hardCoreClean_of_not_isHardCoreGroundSet h, PointConfig.pts_empty]
    exact isHardCoreGroundSet_empty W K
@[simp, grind =] theorem hardCoreClean_empty (W : Set (EuclideanSpace ℝ (Fin 2))) (K : ℝ) :
    hardCoreClean W K PointConfig.empty = PointConfig.empty :=
  hardCoreClean_of_isHardCoreGroundSet
    (by rw [PointConfig.pts_empty]; exact isHardCoreGroundSet_empty W K)
@[simp, grind =] theorem hardCoreClean_idem (W : Set (EuclideanSpace ℝ (Fin 2))) (K : ℝ)
    (ω : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    hardCoreClean W K (hardCoreClean W K ω) = hardCoreClean W K ω :=
  hardCoreClean_of_isHardCoreGroundSet (isHardCoreGroundSet_hardCoreClean W K ω)

/-- On any measurable window `W ⊆ ℝ²`, `hardCoreClean W K` is Borel measurable. -/
theorem measurable_hardCoreClean_of_measurableSet (hW : MeasurableSet W) (K : ℝ) :
    Measurable (hardCoreClean W K) := by
  classical
  exact Measurable.ite (measurableSet_isHardCoreGroundSet_pts hW K) measurable_id measurable_const

/-- On any compact planar window `W ⊆ ℝ²`, `hardCoreClean W K` is Borel measurable. -/
theorem measurable_hardCoreClean (hW : IsCompact W) (K : ℝ) : Measurable (hardCoreClean W K) :=
  measurable_hardCoreClean_of_measurableSet hW.isClosed.measurableSet K
end MaternOneThinning

/-! ### 3. Hard-core birth laws and Campbell's first-moment formulas -/

section HardCoreBirthLaw

/-- A probability measure `P` on `PointConfig (EuclideanSpace ℝ (Fin 2))` is a homogeneous
`K`-hard-core birth law of intensity `β` on `W` if `P`-almost every realization is a `K`-hard-core
subset of `W` and the mean count in every measurable `A ⊆ W` is `ENNReal.ofReal β * volume A`. -/
structure IsHardCoreBirthLaw (W : Set (EuclideanSpace ℝ (Fin 2))) (K β : ℝ)
    (P : Measure (PointConfig (EuclideanSpace ℝ (Fin 2)))) : Prop where
  /-- `P` is a probability measure on planar point configurations. -/
  isProb : IsProbabilityMeasure P
  /-- `P`-almost every configuration is a `K`-hard-core ground set on `W`. -/
  ae_hardCore : ∀ᵐ ω ∂P, IsHardCoreGroundSet W K ω.pts
  /-- Homogeneous first-order intensity `β` on measurable subsets `A ⊆ W`. -/
  intensity_eq : ∀ ⦃A : Set (EuclideanSpace ℝ (Fin 2))⦄, MeasurableSet A → A ⊆ W →
    ∫⁻ ω, ((ω.pts ∩ A).encard : ℝ≥0∞) ∂P = ENNReal.ofReal β * volume A

variable {W : Set (EuclideanSpace ℝ (Fin 2))} {K β : ℝ}
  {P : Measure (PointConfig (EuclideanSpace ℝ (Fin 2)))}

@[simp, grind =] theorem isHardCoreBirthLaw_iff :
    IsHardCoreBirthLaw W K β P ↔
      IsProbabilityMeasure P ∧ (∀ᵐ ω ∂P, IsHardCoreGroundSet W K ω.pts) ∧
      (∀ ⦃A : Set (EuclideanSpace ℝ (Fin 2))⦄, MeasurableSet A → A ⊆ W →
        ∫⁻ ω, ((ω.pts ∩ A).encard : ℝ≥0∞) ∂P = ENNReal.ofReal β * volume A) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Under a hard-core birth law on `W`, `ω.pts ⊆ W` holds `P`-almost everywhere. -/
theorem IsHardCoreBirthLaw.ae_pts_subset (hP : IsHardCoreBirthLaw W K β P) :
    ∀ᵐ ω ∂P, ω.pts ⊆ W := hP.ae_hardCore.mono fun _ h ↦ h.1

/-- Under a hard-core birth law on bounded `W`, `ω.pts` is `P`-almost surely finite. -/
theorem IsHardCoreBirthLaw.ae_finite_pts (hW : IsBounded W) (hP : IsHardCoreBirthLaw W K β P) :
    ∀ᵐ ω ∂P, ω.pts.Finite := hP.ae_hardCore.mono fun _ h ↦ h.finite_pts hW

/-- Pushing a hard-core birth law `P` forward along `hardCoreClean W K` leaves `P` unchanged while
landing entirely on pathwise hard-core configurations. -/
theorem IsHardCoreBirthLaw.map_hardCoreClean_eq_self (hP : IsHardCoreBirthLaw W K β P) :
    P.map (hardCoreClean W K) = P :=
  (Measure.map_congr (hP.ae_hardCore.mono fun _ h ↦ hardCoreClean_of_isHardCoreGroundSet h)).trans
    Measure.map_id

/-- Under `IsHardCoreBirthLaw W K β P` on measurable `W`, the expected count in any measurable set
`A ⊆ ℝ²` equals `ENNReal.ofReal β * volume (A ∩ W)`. -/
theorem IsHardCoreBirthLaw.lintegral_encard_inter (hW : MeasurableSet W)
    (hP : IsHardCoreBirthLaw W K β P) {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A) :
    ∫⁻ ω, ((ω.pts ∩ A).encard : ℝ≥0∞) ∂P = ENNReal.ofReal β * volume (A ∩ W) := by
  rw [← hP.intensity_eq (hA.inter hW) inter_subset_right]
  refine lintegral_congr_ae (hP.ae_pts_subset.mono fun ω hsub ↦ ?_)
  have heq : ω.pts ∩ A = ω.pts ∩ (A ∩ W) :=
    Set.ext fun x ↦ ⟨fun ⟨hx, hxA⟩ ↦ ⟨hx, hxA, hsub hx⟩, fun ⟨hx, hxA, _⟩ ↦ ⟨hx, hxA⟩⟩
  dsimp only; rw [heq]

/-- **Campbell's first-moment formula (`ℝ≥0∞` form)** for a hard-core birth law on compact `W`:
for every measurable `f : ℝ² → ℝ≥0∞`, `∫⁻ ω, (∑' x : ω.pts, f x.1) ∂P` equals
`ENNReal.ofReal β * ∫⁻ w in W, f w ∂volume`. -/
theorem lintegral_tsum_isHardCoreBirthLaw (hW : IsCompact W) (hP : IsHardCoreBirthLaw W K β P)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∑' x : ω.pts, f x.1) ∂P = ENNReal.ofReal β * ∫⁻ w in W, f w ∂volume := by
  have hWm : MeasurableSet W := hW.isClosed.measurableSet
  have hm_sum {h : E2 → ℝ≥0∞} (hh : Measurable h) :
      Measurable fun ω : PointConfig E2 ↦ ∑' x : ω.pts, h x.1 := by
    convert (Measure.measurable_lintegral hh).comp PointConfig.measurable_toMeasure using 1
    ext ω; exact (ω.lintegral_toMeasure hh).symm
  refine Measurable.ennreal_induction
    (motive := fun g ↦ ∫⁻ ω, (∑' x : ω.pts, g x.1) ∂P = ENNReal.ofReal β * ∫⁻ w in W, g w ∂volume)
    (fun c A hA ↦ ?_) (fun g₁ g₂ _ hg₁ _ ih₁ ih₂ ↦ ?_) (fun g hg hmono ih ↦ ?_) hf
  · have hlhs : (fun ω : PointConfig E2 ↦ ∑' x : ω.pts, A.indicator (fun _ ↦ c) x.1) =
        fun ω ↦ c * ((ω.pts ∩ A).encard : ℝ≥0∞) := funext fun ω ↦ by
      rw [← ω.lintegral_toMeasure (measurable_const.indicator hA),
        lintegral_indicator_const hA, ω.toMeasure_apply hA]
    have hm_cnt : Measurable fun ω : PointConfig E2 ↦ ((ω.pts ∩ A).encard : ℝ≥0∞) :=
      (Measurable.of_discrete (f := ENat.toENNReal)).comp (measurable_encard_inter_pointConfig hA)
    rw [hlhs, lintegral_const_mul c hm_cnt, hP.lintegral_encard_inter hWm hA,
      lintegral_indicator_const hA, Measure.restrict_apply hA]; ring
  · simp_rw [Pi.add_apply, tsum_add]
    rw [lintegral_add_left (hm_sum hg₁), ih₁, ih₂, lintegral_add_left hg₁, mul_add]
  · have hpt (ω : PointConfig E2) :
        (∑' x : ω.pts, ⨆ n, g n x.1) = ⨆ n, ∑' x : ω.pts, g n x.1 := by
      rw [← ω.lintegral_toMeasure (Measurable.iSup hg), lintegral_iSup hg hmono]
      exact iSup_congr fun n ↦ ω.lintegral_toMeasure (hg n)
    simp_rw [hpt]
    rw [lintegral_iSup (fun n ↦ hm_sum (hg n))
        (fun m n hmn ω ↦ tsum_le_tsum fun x ↦ hmono hmn x.1),
      lintegral_iSup hg hmono, ENNReal.mul_iSup]
    exact iSup_congr ih

private lemma integrable_posPart_window_sum (hW : IsCompact W) (hP : IsHardCoreBirthLaw W K β P)
    {g : E2 → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x)
    {M : ℝ≥0} (hg_bdd : ∀ w ∈ W, g w ≤ M) :
    Integrable (fun ω : PointConfig E2 ↦ ∑ x ∈ (ω.finite_inter hW.isBounded).toFinset, g x) P ∧
      (∫ ω : PointConfig E2, (∑ x ∈ (ω.finite_inter hW.isBounded).toFinset, g x) ∂P) =
        (ENNReal.ofReal β * ∫⁻ w in W, ENNReal.ofReal (g w) ∂volume).toReal ∧
      (∫⁻ w in W, ENNReal.ofReal (g w) ∂volume) ≠ ∞ := by
  have hWm : MeasurableSet W := hW.isClosed.measurableSet
  let G : PointConfig E2 → ℝ≥0∞ := fun ω ↦ ∑' x : ↑(ω.pts ∩ W), ENNReal.ofReal (g x.1)
  have hG_meas : Measurable G :=
    (measurable_tsum_window_prod hW.isBounded hWm (hg_meas.ennreal_ofReal.comp measurable_snd)).comp
      ((measurable_const (a := ())).prodMk measurable_id)
  have hG_lt_top (ω : PointConfig E2) : G ω < ∞ := by
    dsimp only [G]
    rw [tsum_subtype_eq_sum_toFinset (ω.finite_inter hW.isBounded) (fun x ↦ ENNReal.ofReal (g x))]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  have htoReal_eq (ω : PointConfig E2) :
      (G ω).toReal = ∑ x ∈ (ω.finite_inter hW.isBounded).toFinset, g x := by
    dsimp only [G]
    rw [tsum_subtype_eq_sum_toFinset (ω.finite_inter hW.isBounded) (fun x ↦ ENNReal.ofReal (g x)),
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_ofReal (hg_nonneg x)
  have hG_ae : G =ᵐ[P] fun ω : PointConfig E2 ↦ ∑' x : ω.pts, ENNReal.ofReal (g x.1) := by
    filter_upwards [hP.ae_pts_subset] with ω hsub; dsimp only [G]; rw [inter_eq_left.mpr hsub]
  have hint_W_lt : (∫⁻ w in W, ENNReal.ofReal (g w) ∂volume) < ∞ := calc
    ∫⁻ w in W, ENNReal.ofReal (g w) ∂volume
      ≤ ∫⁻ _w in W, (M : ℝ≥0∞) ∂volume := setLIntegral_mono' hWm fun w hw ↦ by
          simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (hg_bdd w hw)
    _ = (M : ℝ≥0∞) * volume W := by simp
    _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top hW.measure_lt_top
  have hG_lint : ∫⁻ ω, G ω ∂P = ENNReal.ofReal β * ∫⁻ w in W, ENNReal.ofReal (g w) ∂volume :=
    (lintegral_congr_ae hG_ae).trans
      (lintegral_tsum_isHardCoreBirthLaw hW hP hg_meas.ennreal_ofReal)
  have hint : Integrable (fun ω ↦ (G ω).toReal) P := integrable_toReal_of_lintegral_ne_top
    hG_meas.aemeasurable (hG_lint ▸ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_W_lt).ne)
  rw [funext htoReal_eq] at hint; refine ⟨hint, ?_, hint_W_lt.ne⟩
  rw [← funext htoReal_eq, integral_toReal hG_meas.aemeasurable
    (Filter.Eventually.of_forall hG_lt_top), hG_lint]

/-- Bochner integrability of finite-window configuration sums under `IsHardCoreBirthLaw W K β P` on
compact `W` for measurable `f : ℝ² → ℝ` bounded on `W`. -/
theorem integrable_sum_isHardCoreBirthLaw (hW : IsCompact W) (hP : IsHardCoreBirthLaw W K β P)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : Measurable f) {C : ℝ}
    (hf_bdd : ∀ w ∈ W, ‖f w‖ ≤ C) :
    Integrable (fun ω : PointConfig (EuclideanSpace ℝ (Fin 2)) ↦
      ∑ x ∈ (ω.finite_inter hW.isBounded).toFinset, f x) P := by
  let M : ℝ≥0 := Real.toNNReal (max C 0)
  have hM (w : E2) (hw : w ∈ W) : ‖f w‖ ≤ M :=
    (hf_bdd w hw).trans ((le_max_left C 0).trans (Real.le_coe_toNNReal _))
  have hpos := (integrable_posPart_window_sum hW hP (hf_meas.max measurable_const)
    (fun _ ↦ le_max_right _ _)
    (fun w hw ↦ max_le ((le_abs_self (f w)).trans (hM w hw)) M.coe_nonneg)).1
  have hneg := (integrable_posPart_window_sum hW hP (hf_meas.neg.max measurable_const)
    (fun _ ↦ le_max_right _ _)
    (fun w hw ↦ max_le ((neg_le_abs (f w)).trans (hM w hw)) M.coe_nonneg)).1
  convert hpos.sub hneg using 1; ext ω
  simp only [Pi.sub_apply, Pi.neg_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rcases le_total 0 (f x) with hx | hx
  · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
  · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]

/-- **Campbell's first-moment formula (real Bochner form)** for a hard-core birth law on compact
`W` with intensity `0 ≤ β` and measurable `f : ℝ² → ℝ` bounded on `W`. -/
theorem integral_sum_isHardCoreBirthLaw (hW : IsCompact W) (hβ : 0 ≤ β)
    (hP : IsHardCoreBirthLaw W K β P) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ w ∈ W, ‖f w‖ ≤ C) :
    ∫ ω, (∑ x ∈ (ω.finite_inter hW.isBounded).toFinset, f x) ∂P =
      β * ∫ w in W, f w ∂volume := by
  have hWm : MeasurableSet W := hW.isClosed.measurableSet
  let M : ℝ≥0 := Real.toNNReal (max C 0)
  have hM (w : E2) (hw : w ∈ W) : ‖f w‖ ≤ M :=
    (hf_bdd w hw).trans ((le_max_left C 0).trans (Real.le_coe_toNNReal _))
  let fp : E2 → ℝ := fun x ↦ max (f x) 0; let fn : E2 → ℝ := fun x ↦ max (-f x) 0
  have hfp_m : Measurable fp := hf_meas.max measurable_const
  have hfn_m : Measurable fn := hf_meas.neg.max measurable_const
  obtain ⟨hip, hep, hfinp⟩ := integrable_posPart_window_sum hW hP hfp_m (fun _ ↦ le_max_right _ _)
    (fun w hw ↦ max_le ((le_abs_self (f w)).trans (hM w hw)) M.coe_nonneg)
  obtain ⟨hin, hen, hfinn⟩ := integrable_posPart_window_sum hW hP hfn_m (fun _ ↦ le_max_right _ _)
    (fun w hw ↦ max_le ((neg_le_abs (f w)).trans (hM w hw)) M.coe_nonneg)
  have hdecomp (x : E2) : f x = fp x - fn x := by
    dsimp only [fp, fn]; rcases le_total 0 (f x) with hx | hx
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
  have hlhs (ω : PointConfig E2) :
      (∑ x ∈ (ω.finite_inter hW.isBounded).toFinset, f x) =
        (∑ x ∈ (ω.finite_inter hW.isBounded).toFinset, fp x) -
          ∑ x ∈ (ω.finite_inter hW.isBounded).toFinset, fn x := by
    simp only [← Finset.sum_sub_distrib, ← hdecomp]
  have hintW_p : IntegrableOn fp W volume := ⟨hfp_m.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun x ↦ le_max_right (f x) 0)).mpr hfinp.lt_top⟩
  have hintW_n : IntegrableOn fn W volume := ⟨hfn_m.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun x ↦ le_max_right (-f x) 0)).mpr hfinn.lt_top⟩
  simp_rw [hlhs]; rw [integral_sub hip hin, hep, hen, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hβ, ← mul_sub,
    ← integral_toReal hfp_m.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_toReal hfn_m.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]; congr 1
  have hrp : (fun x : E2 ↦ (ENNReal.ofReal (fp x)).toReal) = fp :=
    funext fun x ↦ ENNReal.toReal_ofReal (le_max_right (f x) 0)
  have hrn : (fun x : E2 ↦ (ENNReal.ofReal (fn x)).toReal) = fn :=
    funext fun x ↦ ENNReal.toReal_ofReal (le_max_right (-f x) 0)
  rw [hrp, hrn, ← integral_sub hintW_p hintW_n]
  exact setIntegral_congr_fun hWm fun x _ ↦ (hdecomp x).symm

private lemma ae_tsum_eq_window_sum (hW : IsBounded W) (hP : IsHardCoreBirthLaw W K β P)
    (f : E2 → ℝ) : (fun ω : PointConfig E2 ↦ ∑' x : ω.pts, f x.1) =ᵐ[P]
      fun ω ↦ ∑ x ∈ (ω.finite_inter hW).toFinset, f x := by
  filter_upwards [hP.ae_pts_subset] with ω hsub
  have hfin_pts : ω.pts.Finite := (ω.finite_inter hW).subset (subset_inter Subset.rfl hsub)
  have htoFin : hfin_pts.toFinset = (ω.finite_inter hW).toFinset := by
    ext x; simp only [Set.Finite.mem_toFinset, mem_inter_iff]
    exact ⟨fun hx ↦ ⟨hx, hsub hx⟩, fun hx ↦ hx.1⟩
  rw [tsum_subtype_eq_sum_toFinset hfin_pts f, htoFin]

/-- Bochner integrability of `ω ↦ ∑' x : ω.pts, f x.1` under `IsHardCoreBirthLaw W K β P` on
compact `W` for measurable `f : ℝ² → ℝ` bounded on `W`. -/
theorem integrable_tsum_isHardCoreBirthLaw (hW : IsCompact W) (hP : IsHardCoreBirthLaw W K β P)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : Measurable f) {C : ℝ}
    (hf_bdd : ∀ w ∈ W, ‖f w‖ ≤ C) :
    Integrable (fun ω : PointConfig (EuclideanSpace ℝ (Fin 2)) ↦ ∑' x : ω.pts, f x.1) P :=
  (integrable_sum_isHardCoreBirthLaw hW hP hf_meas hf_bdd).congr
    (ae_tsum_eq_window_sum hW.isBounded hP f).symm

/-- **Campbell's first-moment formula (`tsum` Bochner form)** for `IsHardCoreBirthLaw W K β P` on
compact `W` with `0 ≤ β` and measurable `f : ℝ² → ℝ` bounded on `W`. -/
theorem integral_tsum_isHardCoreBirthLaw (hW : IsCompact W) (hβ : 0 ≤ β)
    (hP : IsHardCoreBirthLaw W K β P) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ w ∈ W, ‖f w‖ ≤ C) :
    ∫ ω, (∑' x : ω.pts, f x.1) ∂P = β * ∫ w in W, f w ∂volume :=
  (integral_congr_ae (ae_tsum_eq_window_sum hW.isBounded hP f)).trans
    (integral_sum_isHardCoreBirthLaw hW hβ hP hf_meas hf_bdd)

end HardCoreBirthLaw

/-! ### 4. Matérn Type I birth law, exact intensity, and non-vacuous existence -/

section MaternOneBirthLaw

/-- The Matérn Type I hard-core birth law on `W ⊆ ℝ²` with distance `K` and proposal Poisson rate
`lam0`, pushing `poissonConfigMeasure (Real.toNNReal lam0) volume` forward by
`maternOneThin W K`. -/
def maternOneBirthLaw (W : Set (EuclideanSpace ℝ (Fin 2))) (K lam0 : ℝ) :
    Measure (PointConfig (EuclideanSpace ℝ (Fin 2))) :=
  (poissonConfigMeasure (Real.toNNReal lam0) volume).map (maternOneThin W K)
theorem maternOneBirthLaw_def (W : Set (EuclideanSpace ℝ (Fin 2))) (K lam0 : ℝ) :
    maternOneBirthLaw W K lam0 =
      (poissonConfigMeasure (Real.toNNReal lam0) volume).map (maternOneThin W K) := rfl
variable {W A : Set (EuclideanSpace ℝ (Fin 2))}
/-- On measurable `W ⊆ ℝ²`, `maternOneBirthLaw W K lam0` is a probability measure. -/
theorem isProbabilityMeasure_maternOneBirthLaw (hW : MeasurableSet W) (K lam0 : ℝ) :
    IsProbabilityMeasure (maternOneBirthLaw W K lam0) :=
  maternOneBirthLaw_def W K lam0 ▸ (Measure.isProbabilityMeasure_map_iff
    (measurable_maternOneThin hW K).aemeasurable).mpr inferInstance

/-- The non-hard-core event has measure `0` under `maternOneBirthLaw W K lam0`. -/
theorem maternOneBirthLaw_compl_isHardCoreGroundSet (hW : MeasurableSet W) (K lam0 : ℝ) :
    maternOneBirthLaw W K lam0 {ω | ¬ IsHardCoreGroundSet W K ω.pts} = 0 := by
  have hcompl : MeasurableSet {ω : PointConfig E2 | ¬ IsHardCoreGroundSet W K ω.pts} :=
    (measurableSet_isHardCoreGroundSet_pts hW K).compl
  have hpre : maternOneThin W K ⁻¹' {ω : PointConfig E2 | ¬ IsHardCoreGroundSet W K ω.pts} = ∅ := by
    ext ω; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
    exact isHardCoreGroundSet_maternOneThin W K ω
  rw [maternOneBirthLaw_def, Measure.map_apply (measurable_maternOneThin hW K) hcompl,
    hpre, measure_empty]

/-- Almost every configuration under `maternOneBirthLaw W K lam0` is `K`-hard-core on `W`. -/
theorem ae_isHardCoreGroundSet_maternOneBirthLaw (hW : MeasurableSet W) (K lam0 : ℝ) :
    ∀ᵐ ω ∂maternOneBirthLaw W K lam0, IsHardCoreGroundSet W K ω.pts :=
  ae_iff.mpr (maternOneBirthLaw_compl_isHardCoreGroundSet hW K lam0)

/-- Exact first-order intensity `lam0 * exp (-lam0 * (π * K ^ 2))` of `maternOneBirthLaw W K lam0`
on measurable subsets `A ⊆ W`, proved via reduced Slivnyak–Mecke and planar closed-ball volume. -/
theorem lintegral_encard_maternOneBirthLaw (hW : MeasurableSet W) (hA : MeasurableSet A)
    (hAW : A ⊆ W) {K lam0 : ℝ} (hK : 0 ≤ K) (hlam : 0 ≤ lam0) :
    ∫⁻ ω, ((ω.pts ∩ A).encard : ℝ≥0∞) ∂maternOneBirthLaw W K lam0 =
      ENNReal.ofReal (lam0 * Real.exp (-lam0 * (Real.pi * K ^ 2))) * volume A := by
  let z₀ : ℝ≥0 := Real.toNNReal lam0
  let P₀ : Measure (PointConfig E2) := poissonConfigMeasure z₀ volume
  have hm_cnt : Measurable fun ω : PointConfig E2 ↦ ((ω.pts ∩ A).encard : ℝ≥0∞) :=
    (Measurable.of_discrete (f := ENat.toENNReal)).comp (measurable_encard_inter_pointConfig hA)
  rw [maternOneBirthLaw_def, lintegral_map hm_cnt (measurable_maternOneThin hW K)]
  let S_iso : Set (E2 × PointConfig E2) := {p | p.2.pts ∩ Metric.closedBall p.1 K = ∅}
  let F : E2 × PointConfig E2 → ℝ≥0∞ :=
    fun p ↦ A.indicator (1 : E2 → ℝ≥0∞) p.1 * S_iso.indicator 1 p
  have hF : Measurable F := ((measurable_one.indicator hA).comp measurable_fst).mul
    (measurable_one.indicator (measurableSet_pts_inter_closedBall_eq_empty K))
  have hcnt_eq (ω : PointConfig E2) :
      (((maternOneThin W K ω).pts ∩ A).encard : ℝ≥0∞) =
        ∑' x : ω.pts, F (x.1, ω.erasePt x.1) := by
    let e : ↑((maternOneThin W K ω).pts ∩ A) ≃
        ↑{x : ω.pts | x.1 ∈ (maternOneThin W K ω).pts ∩ A} :=
      { toFun := fun y ↦ ⟨⟨y.1, y.2.1.1.1⟩, y.2⟩, invFun := fun y ↦ ⟨y.1.1, y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hind : (fun x : ω.pts ↦ F (x.1, ω.erasePt x.1)) =
        {x : ω.pts | x.1 ∈ (maternOneThin W K ω).pts ∩ A}.indicator fun _ ↦ (1 : ℝ≥0∞) := by
      ext x; have hmem_iff : x.1 ∈ (maternOneThin W K ω).pts ∩ A ↔
          x.1 ∈ A ∧ (x.1, ω.erasePt x.1) ∈ S_iso := by
        rw [mem_inter_iff, mem_pts_maternOneThin_iff]
        exact ⟨fun ⟨⟨_, _, hiso⟩, hxA⟩ ↦ ⟨hxA, hiso⟩,
          fun ⟨hxA, hiso⟩ ↦ ⟨⟨x.2, hAW hxA, hiso⟩, hxA⟩⟩
      by_cases hmem : x ∈ {x : ω.pts | x.1 ∈ (maternOneThin W K ω).pts ∩ A}
      · obtain ⟨hxA, hiso⟩ := hmem_iff.mp hmem; rw [indicator_of_mem hmem]; dsimp only [F]
        rw [indicator_of_mem hxA, indicator_of_mem hiso, Pi.one_apply, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem hmem]; dsimp only [F]
        rcases not_and_or.mp (hmem_iff.not.mp hmem) with hxA | hiso
        · rw [indicator_of_notMem hxA, zero_mul]
        · rw [indicator_of_notMem hiso, mul_zero]
    rw [hind, ← tsum_subtype {x : ω.pts | x.1 ∈ (maternOneThin W K ω).pts ∩ A}
        (fun _ ↦ (1 : ℝ≥0∞)), ← e.tsum_eq, ENNReal.tsum_set_one]
  simp_rw [hcnt_eq]; rw [lintegral_tsum_erasePt_poissonConfigMeasure z₀ volume hF]
  let vK : ℝ≥0 := Real.toNNReal (Real.pi * K ^ 2)
  have hvK_nonneg : 0 ≤ Real.pi * K ^ 2 := by positivity
  have hvoid (x : E2) : (∫⁻ η, F (x, η) ∂P₀) =
      ENNReal.ofReal (Real.exp (-lam0 * (Real.pi * K ^ 2))) * A.indicator (1 : E2 → ℝ≥0∞) x := by
    have hf_x : (fun η : PointConfig E2 ↦ F (x, η)) = fun η ↦ A.indicator (1 : E2 → ℝ≥0∞) x *
        {η : PointConfig E2 | η.pts ∩ Metric.closedBall x K = ∅}.indicator 1 η := rfl
    have hvol : (volume (Metric.closedBall x K) : ℝ≥0∞) = (vK : ℝ≥0∞) := by
      rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hK,
        ← ENNReal.ofReal_mul (sq_nonneg K), mul_comm (K ^ 2) Real.pi]; rfl
    have hexp : ((ENNReal.expNeg ((z₀ * vK : ℝ≥0) : ℝ≥0∞) : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp (-lam0 * (Real.pi * K ^ 2))) := by
      rw [ENNReal.expNeg_coe, NNReal.coe_mul, Real.coe_toNNReal lam0 hlam,
        Real.coe_toNNReal _ hvK_nonneg, neg_mul]; rfl
    rw [hf_x, lintegral_const_mul _
        (measurable_one.indicator (measurableSet_pts_inter_eq_empty measurableSet_closedBall)),
      lintegral_indicator_one (measurableSet_pts_inter_eq_empty measurableSet_closedBall),
      poissonConfigMeasure_inter_eq_empty z₀ volume measurableSet_closedBall,
      hvol, ← ENNReal.coe_mul z₀ vK, hexp, mul_comm]
  rw [lintegral_congr hvoid, lintegral_const_mul _ (measurable_one.indicator hA),
    lintegral_indicator_one hA, ← mul_assoc]
  have hz₀ : (z₀ : ℝ≥0∞) = ENNReal.ofReal lam0 := rfl
  rw [hz₀, ← ENNReal.ofReal_mul hlam]

/-- For measurable `W ⊆ ℝ²`, `0 ≤ K`, and `0 ≤ lam0`, `maternOneBirthLaw W K lam0` is a
`K`-hard-core birth law on `W` of intensity `lam0 * Real.exp (-lam0 * (Real.pi * K ^ 2))`. -/
theorem isHardCoreBirthLaw_maternOneBirthLaw (hW : MeasurableSet W) {K lam0 : ℝ}
    (hK : 0 ≤ K) (hlam : 0 ≤ lam0) :
    IsHardCoreBirthLaw W K (lam0 * Real.exp (-lam0 * (Real.pi * K ^ 2)))
      (maternOneBirthLaw W K lam0) where
  isProb := isProbabilityMeasure_maternOneBirthLaw hW K lam0
  ae_hardCore := ae_isHardCoreGroundSet_maternOneBirthLaw hW K lam0
  intensity_eq _ hA hAW := lintegral_encard_maternOneBirthLaw hW hA hAW hK hlam

/-- Global rate ceiling of Matérn Type I thinning: for every `0 < K` and `lam0 : ℝ`, the retained
intensity `lam0 * exp (-lam0 * (π * K ^ 2))` is at most `(π * K ^ 2 * e)⁻¹`. -/
theorem maternOne_intensity_le {K : ℝ} (hK : 0 < K) (lam0 : ℝ) :
    lam0 * Real.exp (-lam0 * (Real.pi * K ^ 2)) ≤ (Real.pi * K ^ 2 * Real.exp 1)⁻¹ := by
  let a : ℝ := Real.pi * K ^ 2
  have ha : 0 < a := mul_pos Real.pi_pos (sq_pos_of_pos hK)
  have hu : (lam0 * a) * Real.exp (-(lam0 * a)) ≤ Real.exp (-1) := by
    have h1 : lam0 * a ≤ Real.exp (lam0 * a - 1) := by linarith [Real.add_one_le_exp (lam0 * a - 1)]
    calc (lam0 * a) * Real.exp (-(lam0 * a))
        ≤ Real.exp (lam0 * a - 1) * Real.exp (-(lam0 * a)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-1) := (Real.exp_add _ _).symm.trans (congrArg Real.exp (by ring))
  have hdiv : lam0 * Real.exp (-lam0 * a) ≤ Real.exp (-1) / a := by
    rw [le_div_iff₀ ha]
    have hmul : lam0 * Real.exp (-lam0 * a) * a = (lam0 * a) * Real.exp (-(lam0 * a)) := by
      rw [show -lam0 * a = -(lam0 * a) by ring]; ring
    exact hmul ▸ hu
  refine hdiv.trans_eq ?_; rw [Real.exp_neg, div_eq_mul_inv, mul_comm (Real.exp 1)⁻¹ a⁻¹, ← mul_inv]

/-- **Non-vacuous existence of planar hard-core birth laws** up to the Matérn Type I threshold: for
every measurable `W ⊆ ℝ²`, `0 < K`, and `0 < β ≤ (π * K ^ 2 * e)⁻¹`, there exists `P` satisfying
`IsHardCoreBirthLaw W K β P`. -/
theorem exists_isHardCoreBirthLaw_of_le (hW : MeasurableSet W) {K : ℝ} (hK : 0 < K) {β : ℝ}
    (hβ₀ : 0 < β) (hβ_le : β ≤ (Real.pi * K ^ 2 * Real.exp 1)⁻¹) :
    ∃ P, IsHardCoreBirthLaw W K β P := by
  let a : ℝ := Real.pi * K ^ 2
  have ha : 0 < a := mul_pos Real.pi_pos (sq_pos_of_pos hK)
  let φ : ℝ → ℝ := fun lam0 ↦ lam0 * Real.exp (-lam0 * a)
  have hφ_cont : ContinuousOn φ (Icc 0 a⁻¹) := by fun_prop
  have hφ0 : φ 0 = 0 := zero_mul _
  have hφ_max : φ a⁻¹ = (Real.pi * K ^ 2 * Real.exp 1)⁻¹ := by
    dsimp only [φ]; rw [neg_mul, inv_mul_cancel₀ ha.ne', Real.exp_neg, ← mul_inv]
  have hmem : β ∈ Icc (φ 0) (φ a⁻¹) := by rw [hφ0, hφ_max]; exact ⟨hβ₀.le, hβ_le⟩
  obtain ⟨lam0, hlam_mem, hφ_eq⟩ := intermediate_value_Icc (inv_nonneg.mpr ha.le) hφ_cont hmem
  exact ⟨maternOneBirthLaw W K lam0,
    hφ_eq ▸ isHardCoreBirthLaw_maternOneBirthLaw hW hK.le hlam_mem.1⟩

private lemma measurableSet_simSquare :
    MeasurableSet {x : E2 | ∀ i, x i ∈ Icc (0 : ℝ) 5} := by
  have heq : {x : E2 | ∀ i, x i ∈ Icc (0 : ℝ) 5} =
      ⋂ i : Fin 2, (fun x : E2 ↦ x i) ⁻¹' Icc (0 : ℝ) 5 := by ext x; simp
  rw [heq]; exact MeasurableSet.iInter fun i ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable measurableSet_Icc)
private lemma dense_sim_rate_le :
    (43 / 10 : ℝ) ≤ (Real.pi * (1 / 10 : ℝ) ^ 2 * Real.exp 1)⁻¹ := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hexp_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hden_pos : 0 < Real.pi * (1 / 10 : ℝ) ^ 2 * Real.exp 1 := by positivity
  have hden_lt : Real.pi * (1 / 10 : ℝ) ^ 2 * Real.exp 1 < 12 / 100 := by
    have h1 : Real.pi * (1 / 10 : ℝ) ^ 2 < 4 * (1 / 10 : ℝ) ^ 2 := by nlinarith
    have h2 : (4 * (1 / 10 : ℝ) ^ 2) * Real.exp 1 < (4 * (1 / 10 : ℝ) ^ 2) * 3 := by nlinarith
    have h3 := mul_lt_mul_of_pos_right h1 hexp_pos; linarith
  rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 43 / 10) hden_pos]; linarith

/-- Concrete non-vacuity witness for the sparse simulation regime (`W = [0, 5]^2`, `K = 1 / 10`,
`β = 1`). -/
theorem exists_isHardCoreBirthLaw_sparse_sim :
    ∃ P, IsHardCoreBirthLaw
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Icc (0 : ℝ) 5} (1 / 10) 1 P :=
  exists_isHardCoreBirthLaw_of_le measurableSet_simSquare (by norm_num) zero_lt_one
    ((by norm_num : (1 : ℝ) ≤ 43 / 10).trans dense_sim_rate_le)

/-- Concrete non-vacuity witness for the dense simulation regime (`W = [0, 5]^2`, `K = 1 / 10`,
`β = 43 / 10`). -/
theorem exists_isHardCoreBirthLaw_dense_sim :
    ∃ P, IsHardCoreBirthLaw
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Icc (0 : ℝ) 5} (1 / 10) (43 / 10) P :=
  exists_isHardCoreBirthLaw_of_le measurableSet_simSquare (by norm_num) (by norm_num)
    dense_sim_rate_le
end MaternOneBirthLaw
end Papers.arxiv_2309_03752
