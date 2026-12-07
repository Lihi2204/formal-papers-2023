module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodo Manthey, Jesse van Rhijn,
   "Approximation Ineffectiveness of a Tour-Untangling Heuristic", arXiv:2302.11264 (v3),
   https://arxiv.org/abs/2302.11264. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11264.Defs
public import PaperLib.Geometry.Euclidean.NoncrossingTour.PathExtension
public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Serpentine

import Mathlib.MeasureTheory.Group.Measure
import PaperLib.Probability.StochasticGeometry.EuclideanTour.RectangleNice

/-!
# Preliminary Geometric and Probabilistic Lemmas for Section 3

Formalization of the six preliminary lemmas in Section 3 (`Average Case`, lines 576–752) of
Bodo Manthey and Jesse van Rhijn, *"Approximation Ineffectiveness of a Tour-Untangling Heuristic"*
(`arXiv:2302.11264v3`), under standard Lean axioms:

* `lemma_nonempty`: lower-tail Chernoff bound on the number of i.i.d.
  uniform points in $[0, 1]^2$ landing in a measurable subset $A \subseteq [0, 1]^2$.
* `observation_intersection`: $2$-opt segment uncrossing and
  strict Euclidean length reduction for four planar points with no three collinear.
* `lemma_hamiltonian_path`: existence of a noncrossing
  Hamiltonian path between any two distinct prescribed endpoints for planar point sets in
  general position.
* `lemma_path_extension`: extending a noncrossing Hamiltonian
  path `σ` through points inside an arbitrary (possibly rotated/translated) rectangle `Φ '' B`
  whose endpoints are closest to distinct boundary edges `Φ '' B.edgeSet eA` and
  `Φ '' B.edgeSet eC` into neighboring rectangles `Φ '' A` and `Φ '' C`, preserving `σ` on the
  interior vertices.
* `lemma_nice`: upper bound $6 / n$ on the probability that $n \ge 2$ i.i.d.
  uniform points in an arbitrary (possibly rotated/translated) rectangle `Φ '' A` fail to be nice
  for `Φ '' A`.
* `lemma_uniform_expect`: expected absolute difference
  $(b - a) / 3$ of two independent random variables uniformly distributed on $[a, b]$.

## Main declarations

* `Papers.arxiv_2302_11264.lemma_nonempty`.
* `Papers.arxiv_2302_11264.observation_intersection`.
* `Papers.arxiv_2302_11264.lemma_hamiltonian_path`.
* `Papers.arxiv_2302_11264.lemma_path_extension`.
* `Papers.arxiv_2302_11264.counterexample_path_extension_boundary`.
* `Papers.arxiv_2302_11264.isNiceForRect_comp_symm_iff`.
* `Papers.arxiv_2302_11264.lemma_nice`.
* `Papers.arxiv_2302_11264.lemma_uniform_expect`.

## Source correspondence

* `main.tex`, Section 3 (`Average Case`, lines 576–752,
  `arXiv:2302.11264v3`):
  - Lemma 1 (lines 576–603): `lemma_nonempty`.
  - Observation 3.2 (lines 608–612): `observation_intersection`.
  - Lemma 2 (lines 614–639): `lemma_hamiltonian_path`.
  - Lemma 3 (lines 644–681): `lemma_path_extension`,
    `counterexample_path_extension_boundary`.
  - Lemma 4 (lines 689–727): `lemma_nice`.
  - Lemma 5 (lines 731–752): `lemma_uniform_expect`.

## Formalization Notes

* In `lemma_path_extension`, the exterior endpoints `yA` and `yC` are placed in
  `(Φ '' A) \ (Φ '' B)` and `(Φ '' C) \ (Φ '' B)` (matching the source proof's hypothesis that
  the extending endpoints lie outside `B`), excluding boundary degeneracies where `yA = yC` at a
  shared corner of `A` and `C` (witnessed by `counterexample_path_extension_boundary`).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2302_11264

section PreliminaryLemmas

/-- **Region-hitting lower-tail Chernoff bound**: for a measurable region `A ⊆ [0, 1]^2` and
`n` i.i.d. uniform points in `[0, 1]^2`, the probability that at most `k` points land in `A`
(for `k ≤ n * area(A)`) is at most `exp(k) * exp(-k^2 / (2 * n * area(A))) * exp(-n * area(A) / 2)`.
-/
theorem lemma_nonempty {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin 2))}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (hA_sub : A ⊆ EuclideanSpace.unitCube 2)
    {k : ℕ} (hk : (k : ℝ) ≤ (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real A) :
    (Measure.pi fun _ : Fin n ↦ EuclideanSpace.unitCubeMeasure 2).real
        {x | (Finset.univ.filter fun i ↦ x i ∈ A).card ≤ k} ≤
      Real.exp (k : ℝ) *
        Real.exp (-((k : ℝ) ^ 2 /
          (2 * (n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real A))) *
        Real.exp (-((n : ℝ) *
          (volume : Measure (EuclideanSpace ℝ (Fin 2))).real A / 2)) := by
  have harea : (EuclideanSpace.unitCubeMeasure 2).real A =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real A := by
    rw [measureReal_def, measureReal_def, EuclideanSpace.unitCubeMeasure_def,
      Measure.restrict_apply hA, Set.inter_eq_left.mpr hA_sub]
  rw [← harea] at hk; rw [← harea]
  exact ProbabilityTheory.measureReal_card_filter_mem_le_exp_chernoff_nat hA hk

/-- **2-opt segment uncrossing observation**: if four points in `ℝ²` have no three collinear and
`segment ℝ a b` intersects `segment ℝ c d`, then `segment ℝ a d` and `segment ℝ b c` are disjoint,
noncrossing, and strictly shorter in total Euclidean length. -/
theorem observation_intersection {a b c d : EuclideanSpace ℝ (Fin 2)}
    (habc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))
    (habd : ¬ Collinear ℝ ({a, b, d} : Set (EuclideanSpace ℝ (Fin 2))))
    (hacd : ¬ Collinear ℝ ({a, c, d} : Set (EuclideanSpace ℝ (Fin 2))))
    (hbcd : ¬ Collinear ℝ ({b, c, d} : Set (EuclideanSpace ℝ (Fin 2))))
    (hinter : (segment ℝ a b ∩ segment ℝ c d).Nonempty) :
    segment ℝ a d ∩ segment ℝ b c = ∅ ∧
      EuclideanGeometry.SegmentsNoncrossing a d b c ∧
      dist a d + dist b c < dist a b + dist c d :=
  (EuclideanGeometry.not_segmentsNoncrossing_swap_and_dist_lt habc habd hacd hbcd hinter).1

/-- **Existence of noncrossing Hamiltonian paths**: every finite planar point configuration in
general position (distinct points, no three collinear) admits a noncrossing Hamiltonian path
between any two prescribed distinct endpoints. -/
theorem lemma_hamiltonian_path {n : ℕ}
    {x : Fin (n + 2) → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x)
    (hcol : ∀ i j k : Fin (n + 2), i ≠ j → i ≠ k → j ≠ k →
      ¬ Collinear ℝ ({x i, x j, x k} : Set (EuclideanSpace ℝ (Fin 2))))
    {s t : Fin (n + 2)} (hst : s ≠ t) :
    ∃ σ : Equiv.Perm (Fin (n + 2)),
      σ 0 = s ∧ σ (Fin.last (n + 1)) = t ∧ EuclideanGeometry.IsNoncrossingPath x σ :=
  EuclideanGeometry.exists_isNoncrossingPath hx hcol hst

private noncomputable def coordLin (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj i).toLinearMap

@[simp]
private lemma coordLin_apply (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    coordLin i p = p i := rfl

private lemma mem_diff_sharesFullEdge_coords {A B : EuclideanGeometry.PlanarBox}
    {e : EuclideanGeometry.RectEdge} (hA : A.SharesFullEdge B e)
    {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ (A : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2)))) :
    match e with
    | .left => y 0 < B.xMin ∧ y 1 ∈ Set.Icc B.yMin B.yMax
    | .right => B.xMax < y 0 ∧ y 1 ∈ Set.Icc B.yMin B.yMax
    | .bottom => y 1 < B.yMin ∧ y 0 ∈ Set.Icc B.xMin B.xMax
    | .top => B.yMax < y 1 ∧ y 0 ∈ Set.Icc B.xMin B.xMax := by
  rcases hy with ⟨hyA, hyB⟩
  rw [SetLike.mem_coe, EuclideanGeometry.PlanarBox.mem_iff] at hyA hyB
  rw [EuclideanGeometry.PlanarBox.sharesFullEdge_iff] at hA
  cases e <;> dsimp only at hA ⊢
  · exact ⟨lt_of_not_ge fun hle ↦ hyB ⟨⟨hle, (hyA.1.2.trans_eq hA.1).trans B.hx.le⟩,
      hA.2.1 ▸ hA.2.2 ▸ hyA.2⟩, hA.2.1 ▸ hA.2.2 ▸ hyA.2⟩
  · exact ⟨lt_of_not_ge fun hle ↦ hyB ⟨⟨B.hx.le.trans (hA.1 ▸ hyA.1.1), hle⟩,
      hA.2.1 ▸ hA.2.2 ▸ hyA.2⟩, hA.2.1 ▸ hA.2.2 ▸ hyA.2⟩
  · exact ⟨lt_of_not_ge fun hle ↦ hyB ⟨hA.2.1 ▸ hA.2.2 ▸ hyA.1,
      ⟨hle, (hyA.2.2.trans_eq hA.1).trans B.hy.le⟩⟩, hA.2.1 ▸ hA.2.2 ▸ hyA.1⟩
  · exact ⟨lt_of_not_ge fun hle ↦ hyB ⟨hA.2.1 ▸ hA.2.2 ▸ hyA.1,
      ⟨B.hy.le.trans (hA.1 ▸ hyA.2.1), hle⟩⟩, hA.2.1 ▸ hA.2.2 ▸ hyA.1⟩

private lemma ne_of_mem_diff_sharesFullEdge {B A C : EuclideanGeometry.PlanarBox}
    {eA eC : EuclideanGeometry.RectEdge} (he : eA ≠ eC)
    (hA : A.SharesFullEdge B eA) (hC : C.SharesFullEdge B eC) {yA yC : EuclideanSpace ℝ (Fin 2)}
    (hyA : yA ∈ (A : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    (hyC : yC ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2)))) :
    yA ≠ yC := by
  intro hEq; subst hEq
  have dA := mem_diff_sharesFullEdge_coords hA hyA
  have dC := mem_diff_sharesFullEdge_coords hC hyC
  cases eA <;> cases eC <;> dsimp only at dA dC <;>
    first | exact he rfl | linarith [B.hx, B.hy, dA.1, dA.2.1, dA.2.2, dC.1, dC.2.1, dC.2.2]

private lemma closed_endpoint_not_mem_other_edge {m : ℕ}
    (z : Fin (m + 2) → EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin (m + 2)))
    (hσ : EuclideanGeometry.IsNoncrossingPath z σ) (j : Fin (m + 1)) :
    (z (σ 0) ∉ segment ℝ (z (σ j.castSucc)) (z (σ j.succ)) ∨ j.1 = 0) ∧
    (z (σ (Fin.last (m + 1))) ∉ segment ℝ (z (σ j.castSucc)) (z (σ j.succ)) ∨
      j.1 + 1 = m + 1) := by
  constructor
  · by_cases hj0 : j.1 = 0
    · exact Or.inr hj0
    · refine Or.inl fun hmem ↦ ?_
      have hne : (0 : Fin (m + 1)) ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
      have hnc := hσ.2 0 j hne
      have hinter : z (σ 0) ∈ segment ℝ (z (σ (0 : Fin (m + 1)).castSucc))
          (z (σ (0 : Fin (m + 1)).succ)) ∩
          segment ℝ (z (σ j.castSucc)) (z (σ j.succ)) :=
        ⟨left_mem_segment ℝ _ _, hmem⟩
      rcases hnc hinter with ⟨_, hmem2⟩
      rcases Set.mem_insert_iff.mp hmem2 with heq | heq
      · exact hj0 (congrArg Fin.val (σ.injective (hσ.1 heq)).symm)
      · have h0s : (0 : Fin (m + 2)) = j.succ := σ.injective (hσ.1 (Set.mem_singleton_iff.mp heq))
        exact absurd (congrArg Fin.val h0s) (by simp)
  · by_cases hje : j.1 + 1 = m + 1
    · exact Or.inr hje
    · refine Or.inl fun hmem ↦ ?_
      have hne : Fin.last m ≠ j := fun h ↦ hje (by
        have := congrArg Fin.val h
        simp only [Fin.val_last] at this
        omega)
      have hnc := hσ.2 (Fin.last m) j hne
      have hlast_succ : (Fin.last m).succ = Fin.last (m + 1) := rfl
      have hinter : z (σ (Fin.last (m + 1))) ∈
          segment ℝ (z (σ (Fin.last m).castSucc)) (z (σ (Fin.last m).succ)) ∩
          segment ℝ (z (σ j.castSucc)) (z (σ j.succ)) :=
        ⟨hlast_succ ▸ right_mem_segment ℝ _ _, hmem⟩
      rcases hnc hinter with ⟨_, hmem2⟩
      rcases Set.mem_insert_iff.mp hmem2 with heq | heq
      · have hlast_eq : Fin.last (m + 1) = j.castSucc := σ.injective (hσ.1 heq)
        have hv : m + 1 = j.1 := congrArg Fin.val hlast_eq
        omega
      · have hlast_eq : j.succ = Fin.last (m + 1) :=
          (σ.injective (hσ.1 (Set.mem_singleton_iff.mp heq))).symm
        exact hje (by simpa [Fin.ext_iff] using hlast_eq)

private lemma closed_segmentsNoncrossing_le_endpoint
    {yA xA u v : EuclideanSpace ℝ (Fin 2)} (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (hyA : f yA < f xA) (hu : f xA ≤ f u) (hv : f xA ≤ f v)
    (hnot : xA ∉ segment ℝ u v ∨ xA = u ∨ xA = v) :
    EuclideanGeometry.SegmentsNoncrossing yA xA u v := by
  rcases hnot with hnot | rfl | rfl
  · exact (EuclideanGeometry.segmentsNoncrossing_of_linearFunctional_le_of_not_mem f hyA
      (fun p hp ↦ (le_min hu hv).trans (by
        rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have h1 : min (f u) (f v) ≤ f u := min_le_left _ _
        have h2 : min (f u) (f v) ≤ f v := min_le_right _ _
        calc min (f u) (f v) = (a + b) * min (f u) (f v) := by rw [hab, one_mul]
          _ = a * min (f u) (f v) + b * min (f u) (f v) := add_mul _ _ _
          _ ≤ a * f u + b * f v := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
              (mul_le_mul_of_nonneg_left h2 hb))) hnot).2.swap_left
  · exact (EuclideanGeometry.segmentsNoncrossing_of_linearFunctional_le_shared f hyA hv).2.swap_left
  · exact (EuclideanGeometry.segmentsNoncrossing_of_linearFunctional_le_shared f hyA hu).2.swap_left
      |>.swap_right

private lemma closed_segmentsNoncrossing_lt_le_lt_ne
    {yA xA xC yC : EuclideanSpace ℝ (Fin 2)} (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (hyA : f yA < f xA) (hAC : f xA ≤ f xC) (hyC : f xC < f yC) (hxAC : xA ≠ xC) :
    EuclideanGeometry.SegmentsNoncrossing yA xA yC xC := by
  intro p hp
  rcases hp with ⟨hpA, hpC⟩
  rcases hpA with ⟨a, b, ha, hb, hab, rfl⟩
  rcases hpC with ⟨c, d, hc, hd, hcd, hp_eq⟩
  have hfpA : f (a • yA + b • xA) ≤ f xA := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc a * f yA + b * f xA ≤ a * f xA + b * f xA :=
          add_le_add (mul_le_mul_of_nonneg_left hyA.le ha) le_rfl
      _ = (a + b) * f xA := (add_mul _ _ _).symm
      _ = f xA := by rw [hab, one_mul]
  have hfpC : f xC ≤ f (c • yC + d • xC) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc f xC = (c + d) * f xC := by rw [hcd, one_mul]
      _ = c * f xC + d * f xC := add_mul _ _ _
      _ ≤ c * f yC + d * f xC := add_le_add (mul_le_mul_of_nonneg_left hyC.le hc) le_rfl
  have hf_eq : f (a • yA + b • xA) = f (c • yC + d • xC) := congrArg f hp_eq.symm
  have hfa : f (a • yA + b • xA) = f xA := le_antisymm hfpA (hAC.trans (hf_eq ▸ hfpC))
  have ha0 : a = 0 := by
    by_contra ha_ne
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha_ne)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hfa
    have hlt : a * f yA + b * f xA < a * f xA + b * f xA :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hyA hapos) le_rfl
    have heq1 : a * f xA + b * f xA = f xA := by rw [← add_mul, hab, one_mul]
    linarith
  have hfc : f (c • yC + d • xC) = f xC := le_antisymm ((hf_eq ▸ hfpA).trans hAC) hfpC
  have hc0 : c = 0 := by
    by_contra hc_ne
    have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc_ne)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hfc
    have hlt : c * f xC + d * f xC < c * f yC + d * f xC :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hyC hcpos) le_rfl
    have heq1 : c * f xC + d * f xC = f xC := by rw [← add_mul, hcd, one_mul]
    linarith
  have hb1 : b = 1 := by linarith
  have hd1 : d = 1 := by linarith
  subst ha0 hb1 hc0 hd1
  simp only [zero_smul, one_smul, zero_add] at hp_eq
  exact absurd hp_eq.symm hxAC

private lemma closed_segmentsNoncrossing_bridges_horiz_vert
    {yH yV xH xV : EuclideanSpace ℝ (Fin 2)} {x₀ y₀ sx sy : ℝ}
    (hxH0 : 0 ≤ sx * (x₀ - xH 0)) (hxH1 : 0 ≤ sy * (y₀ - xH 1))
    (hxV0 : 0 ≤ sx * (x₀ - xV 0)) (hxV1 : 0 ≤ sy * (y₀ - xV 1))
    (hyH0 : sx * (yH 0 - x₀) ≤ 0) (hyH1 : 0 < sy * (yH 1 - y₀))
    (hyV0 : 0 < sx * (yV 0 - x₀)) (hyV1 : sy * (yV 1 - y₀) ≤ 0)
    (hd0 : sx * (x₀ - xV 0) ≤ sx * (x₀ - xH 0))
    (hd1 : sy * (y₀ - xH 1) ≤ sy * (y₀ - xV 1))
    (hxHV : xH ≠ xV) :
    EuclideanGeometry.SegmentsNoncrossing yH xH yV xV := by
  by_cases hstrict : 0 < sy * (y₀ - xH 1) ∧ 0 < sx * (x₀ - xV 0)
  · have hxH1' := hstrict.1
    have hxV0' := hstrict.2
    have hxH0' : 0 < sx * (x₀ - xH 0) := lt_of_lt_of_le hxV0' hd0
    have hxV1' : 0 < sy * (y₀ - xV 1) := lt_of_lt_of_le hxH1' hd1
    let α : ℝ := sy * (y₀ - xV 1)
    let β : ℝ := sx * (x₀ - xV 0)
    let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (α * sx) • coordLin 0 - (β * sy) • coordLin 1
    let c : ℝ := α * sx * x₀ - β * sy * y₀
    have hφ : ∀ p : EuclideanSpace ℝ (Fin 2),
        f p - c = α * sx * (p 0 - x₀) - β * sy * (p 1 - y₀) := fun p ↦ by
      simp only [f, c, LinearMap.sub_apply, LinearMap.smul_apply, coordLin_apply, smul_eq_mul]
      ring
    have hφ_xV : f xV - c = 0 := by rw [hφ]; dsimp only [α, β]; ring
    have hφ_yV : 0 < f yV - c := by
      rw [hφ]
      have h1 : 0 < α * sx * (yV 0 - x₀) := by
        rw [show α * sx * (yV 0 - x₀) = α * (sx * (yV 0 - x₀)) by ring]
        exact mul_pos hxV1' hyV0
      have h2 : β * sy * (yV 1 - y₀) ≤ 0 := by
        rw [show β * sy * (yV 1 - y₀) = β * (sy * (yV 1 - y₀)) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos hxV0'.le hyV1
      linarith
    have hφ_yH : f yH - c < 0 := by
      rw [hφ]
      have h1 : α * sx * (yH 0 - x₀) ≤ 0 := by
        rw [show α * sx * (yH 0 - x₀) = α * (sx * (yH 0 - x₀)) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos hxV1'.le hyH0
      have h2 : 0 < β * sy * (yH 1 - y₀) := by
        rw [show β * sy * (yH 1 - y₀) = β * (sy * (yH 1 - y₀)) by ring]
        exact mul_pos hxV0' hyH1
      linarith
    have hφ_xH : f xH - c < 0 := by
      rw [show f xH - c = α * (sx * (xH 0 - xV 0)) + β * (sy * (xV 1 - xH 1)) by
        rw [hφ]; dsimp only [α, β]; ring]
      have hle0 : sx * (xH 0 - xV 0) ≤ 0 := by linarith
      have hle1 : sy * (xV 1 - xH 1) ≤ 0 := by linarith
      have hne : xH 0 ≠ xV 0 ∨ xH 1 ≠ xV 1 := by
        by_contra h; push Not at h
        exact hxHV (PiLp.ext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
      have hsx : sx ≠ 0 := fun h ↦ by rw [h, zero_mul] at hxH0'; exact lt_irrefl 0 hxH0'
      have hsy : sy ≠ 0 := fun h ↦ by rw [h, zero_mul] at hxH1'; exact lt_irrefl 0 hxH1'
      rcases hne with h0 | h1
      · linarith [mul_neg_of_pos_of_neg hxV1'
            (lt_of_le_of_ne hle0 (mul_ne_zero hsx (sub_ne_zero.mpr h0))),
          mul_nonpos_of_nonneg_of_nonpos hxV0'.le hle1]
      · linarith [mul_nonpos_of_nonneg_of_nonpos hxV1'.le hle0,
          mul_neg_of_pos_of_neg hxV0'
            (lt_of_le_of_ne hle1 (mul_ne_zero hsy (sub_ne_zero.mpr h1.symm)))]
    exact (EuclideanGeometry.segmentsNoncrossing_of_linearFunctional_lt f (by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)).2
  · intro p ⟨hpH, hpV⟩
    rcases hpH with ⟨a, b, ha, hb, hab, rfl⟩
    rcases hpV with ⟨c, d, hc, hd, hcd, hp_eq⟩
    have hp1_eq : (a • yH + b • xH) 1 = (c • yV + d • xV) 1 := congrArg (fun q ↦ q 1) hp_eq.symm
    have hp0_eq : (a • yH + b • xH) 0 = (c • yV + d • xV) 0 := congrArg (fun q ↦ q 0) hp_eq.symm
    have hsy_le : sy * ((a • yH + b • xH) 1 - y₀) ≤ 0 := by
      rw [hp1_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      have h1 : c * yV 1 + d * xV 1 - y₀ = c * (yV 1 - y₀) - d * (y₀ - xV 1) := by
        calc c * yV 1 + d * xV 1 - y₀ = c * yV 1 + d * xV 1 - (c + d) * y₀ := by rw [hcd, one_mul]
          _ = c * (yV 1 - y₀) - d * (y₀ - xV 1) := by ring
      rw [h1, show sy * (c * (yV 1 - y₀) - d * (y₀ - xV 1)) =
        c * (sy * (yV 1 - y₀)) - d * (sy * (y₀ - xV 1)) by ring]
      exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos hc hyV1)
        (mul_nonneg hd hxV1))
    have hsx_le : sx * ((c • yV + d • xV) 0 - x₀) ≤ 0 := by
      rw [← hp0_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      have h1 : a * yH 0 + b * xH 0 - x₀ = a * (yH 0 - x₀) - b * (x₀ - xH 0) := by
        calc a * yH 0 + b * xH 0 - x₀ = a * yH 0 + b * xH 0 - (a + b) * x₀ := by rw [hab, one_mul]
          _ = a * (yH 0 - x₀) - b * (x₀ - xH 0) := by ring
      rw [h1, show sx * (a * (yH 0 - x₀) - b * (x₀ - xH 0)) =
        a * (sx * (yH 0 - x₀)) - b * (sx * (x₀ - xH 0)) by ring]
      exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos ha hyH0)
        (mul_nonneg hb hxH0))
    rw [not_and_or] at hstrict
    rcases hstrict with hH0 | hV0
    · have hH_eq : sy * (y₀ - xH 1) = 0 := le_antisymm (not_lt.mp hH0) hxH1
      have hsyH : sy * ((a • yH + b • xH) 1 - y₀) = a * (sy * (yH 1 - y₀)) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc sy * (a * yH 1 + b * xH 1 - y₀)
            = sy * (a * yH 1 + b * xH 1 - (a + b) * y₀) := by rw [hab, one_mul]
          _ = a * (sy * (yH 1 - y₀)) - b * (sy * (y₀ - xH 1)) := by ring
          _ = a * (sy * (yH 1 - y₀)) := by rw [hH_eq, mul_zero, sub_zero]
      rw [hsyH] at hsy_le
      have ha0 : a = 0 := by
        by_contra hne
        have : 0 < a * (sy * (yH 1 - y₀)) := mul_pos (lt_of_le_of_ne ha (Ne.symm hne)) hyH1
        linarith
      have hb1 : b = 1 := by linarith
      have hxH_eq : xH 0 = c * yV 0 + d * xV 0 := by
        have := hp0_eq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha0, hb1, zero_mul, one_mul,
          zero_add] at this
        exact this
      have hc0 : c = 0 := by
        by_contra hne
        have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
        have hcalc : sx * (x₀ - xH 0) =
            -(c * (sx * (yV 0 - x₀))) + d * (sx * (x₀ - xV 0)) := by
          rw [hxH_eq]
          calc sx * (x₀ - (c * yV 0 + d * xV 0))
              = sx * ((c + d) * x₀ - (c * yV 0 + d * xV 0)) := by rw [hcd, one_mul]
            _ = -(c * (sx * (yV 0 - x₀))) + d * (sx * (x₀ - xV 0)) := by ring
        have hlt1 : -(c * (sx * (yV 0 - x₀))) < 0 := neg_lt_zero.mpr (mul_pos hcpos hyV0)
        have hle2 : d * (sx * (x₀ - xV 0)) ≤ sx * (x₀ - xV 0) :=
          mul_le_of_le_one_left hxV0 (by linarith)
        linarith
      have hd1 : d = 1 := by linarith
      rw [ha0, hb1, hc0, hd1] at hp_eq
      simp only [zero_smul, one_smul, zero_add] at hp_eq
      exact absurd hp_eq.symm hxHV
    · have hV_eq : sx * (x₀ - xV 0) = 0 := le_antisymm (not_lt.mp hV0) hxV0
      have hsxV : sx * ((c • yV + d • xV) 0 - x₀) = c * (sx * (yV 0 - x₀)) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc sx * (c * yV 0 + d * xV 0 - x₀)
            = sx * (c * yV 0 + d * xV 0 - (c + d) * x₀) := by rw [hcd, one_mul]
          _ = c * (sx * (yV 0 - x₀)) - d * (sx * (x₀ - xV 0)) := by ring
          _ = c * (sx * (yV 0 - x₀)) := by rw [hV_eq, mul_zero, sub_zero]
      rw [hsxV] at hsx_le
      have hc0 : c = 0 := by
        by_contra hne
        have : 0 < c * (sx * (yV 0 - x₀)) := mul_pos (lt_of_le_of_ne hc (Ne.symm hne)) hyV0
        linarith
      have hd1 : d = 1 := by linarith
      have hxV_eq : xV 1 = a * yH 1 + b * xH 1 := by
        have := hp1_eq.symm
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0, hd1, zero_mul, one_mul,
          zero_add] at this
        exact this
      have ha0 : a = 0 := by
        by_contra hne
        have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
        have hcalc : sy * (y₀ - xV 1) =
            -(a * (sy * (yH 1 - y₀))) + b * (sy * (y₀ - xH 1)) := by
          rw [hxV_eq]
          calc sy * (y₀ - (a * yH 1 + b * xH 1))
              = sy * ((a + b) * y₀ - (a * yH 1 + b * xH 1)) := by rw [hab, one_mul]
            _ = -(a * (sy * (yH 1 - y₀))) + b * (sy * (y₀ - xH 1)) := by ring
        have hlt1 : -(a * (sy * (yH 1 - y₀))) < 0 := neg_lt_zero.mpr (mul_pos hapos hyH1)
        have hle2 : b * (sy * (y₀ - xH 1)) ≤ sy * (y₀ - xH 1) :=
          mul_le_of_le_one_left hxH1 (by linarith)
        linarith
      have hb1 : b = 1 := by linarith
      rw [ha0, hb1, hc0, hd1] at hp_eq
      simp only [zero_smul, one_smul, zero_add] at hp_eq
      exact absurd hp_eq.symm hxHV

private lemma closed_segmentsNoncrossing_bridges
    (B : EuclideanGeometry.PlanarBox) {A C : EuclideanGeometry.PlanarBox}
    {eA eC : EuclideanGeometry.RectEdge} (he : eA ≠ eC)
    (hA : A.SharesFullEdge B eA) (hC : C.SharesFullEdge B eC)
    {yA yC xA xC : EuclideanSpace ℝ (Fin 2)}
    (hyA : yA ∈ (A : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    (hyC : yC ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    (hxA : xA ∈ B) (hxC : xC ∈ B) (hxAC : xA ≠ xC)
    (hdA : Metric.infDist xA (B.edgeSet eA) ≤ Metric.infDist xC (B.edgeSet eA))
    (hdC : Metric.infDist xC (B.edgeSet eC) ≤ Metric.infDist xA (B.edgeSet eC)) :
    EuclideanGeometry.SegmentsNoncrossing yA xA yC xC := by
  rw [B.infDist_edgeSet hxA eA, B.infDist_edgeSet hxC eA] at hdA
  rw [B.infDist_edgeSet hxC eC, B.infDist_edgeSet hxA eC] at hdC
  rw [EuclideanGeometry.PlanarBox.mem_iff] at hxA hxC
  have dyA := mem_diff_sharesFullEdge_coords hA hyA
  have dyC := mem_diff_sharesFullEdge_coords hC hyC
  let hv := @closed_segmentsNoncrossing_bridges_horiz_vert
  cases eA <;> cases eC <;> dsimp only at hdA hdC dyA dyC
  · exact absurd rfl he
  · exact closed_segmentsNoncrossing_lt_le_lt_ne (coordLin 0)
      (dyA.1.trans_le hxA.1.1) (by simp only [coordLin_apply]; linarith)
      (hxC.1.2.trans_lt dyC.1) hxAC
  · exact (hv (x₀ := B.xMin) (y₀ := B.yMin) (sx := -1) (sy := -1)
      (by linarith [hxC.1.1]) (by linarith [hxC.2.1]) (by linarith [hxA.1.1])
      (by linarith [hxA.2.1]) (by linarith [dyC.2.1]) (by linarith [dyC.1])
      (by linarith [dyA.1]) (by linarith [dyA.2.1]) (by linarith) (by linarith) hxAC.symm).symm
  · exact (hv (x₀ := B.xMin) (y₀ := B.yMax) (sx := -1) (sy := 1)
      (by linarith [hxC.1.1]) (by linarith [hxC.2.2]) (by linarith [hxA.1.1])
      (by linarith [hxA.2.2]) (by linarith [dyC.2.1]) (by linarith [dyC.1])
      (by linarith [dyA.1]) (by linarith [dyA.2.2]) (by linarith) (by linarith) hxAC.symm).symm
  · exact (closed_segmentsNoncrossing_lt_le_lt_ne (coordLin 0)
      (dyC.1.trans_le hxC.1.1) (by simp only [coordLin_apply]; linarith)
      (hxA.1.2.trans_lt dyA.1) hxAC.symm).symm
  · exact absurd rfl he
  · exact (hv (x₀ := B.xMax) (y₀ := B.yMin) (sx := 1) (sy := -1)
      (by linarith [hxC.1.2]) (by linarith [hxC.2.1]) (by linarith [hxA.1.2])
      (by linarith [hxA.2.1]) (by linarith [dyC.2.2]) (by linarith [dyC.1])
      (by linarith [dyA.1]) (by linarith [dyA.2.1]) (by linarith) (by linarith) hxAC.symm).symm
  · exact (hv (x₀ := B.xMax) (y₀ := B.yMax) (sx := 1) (sy := 1)
      (by linarith [hxC.1.2]) (by linarith [hxC.2.2]) (by linarith [hxA.1.2])
      (by linarith [hxA.2.2]) (by linarith [dyC.2.2]) (by linarith [dyC.1])
      (by linarith [dyA.1]) (by linarith [dyA.2.2]) (by linarith) (by linarith) hxAC.symm).symm
  · exact hv (x₀ := B.xMin) (y₀ := B.yMin) (sx := -1) (sy := -1)
      (by linarith [hxA.1.1]) (by linarith [hxA.2.1]) (by linarith [hxC.1.1])
      (by linarith [hxC.2.1]) (by linarith [dyA.2.1]) (by linarith [dyA.1])
      (by linarith [dyC.1]) (by linarith [dyC.2.1]) (by linarith) (by linarith) hxAC
  · exact hv (x₀ := B.xMax) (y₀ := B.yMin) (sx := 1) (sy := -1)
      (by linarith [hxA.1.2]) (by linarith [hxA.2.1]) (by linarith [hxC.1.2])
      (by linarith [hxC.2.1]) (by linarith [dyA.2.2]) (by linarith [dyA.1])
      (by linarith [dyC.1]) (by linarith [dyC.2.1]) (by linarith) (by linarith) hxAC
  · exact absurd rfl he
  · exact closed_segmentsNoncrossing_lt_le_lt_ne (coordLin 1)
      (dyA.1.trans_le hxA.2.1) (by simp only [coordLin_apply]; linarith)
      (hxC.2.2.trans_lt dyC.1) hxAC
  · exact hv (x₀ := B.xMin) (y₀ := B.yMax) (sx := -1) (sy := 1)
      (by linarith [hxA.1.1]) (by linarith [hxA.2.2]) (by linarith [hxC.1.1])
      (by linarith [hxC.2.2]) (by linarith [dyA.2.1]) (by linarith [dyA.1])
      (by linarith [dyC.1]) (by linarith [dyC.2.2]) (by linarith) (by linarith) hxAC
  · exact hv (x₀ := B.xMax) (y₀ := B.yMax) (sx := 1) (sy := 1)
      (by linarith [hxA.1.2]) (by linarith [hxA.2.2]) (by linarith [hxC.1.2])
      (by linarith [hxC.2.2]) (by linarith [dyA.2.2]) (by linarith [dyA.1])
      (by linarith [dyC.1]) (by linarith [dyC.2.2]) (by linarith) (by linarith) hxAC
  · exact (closed_segmentsNoncrossing_lt_le_lt_ne (coordLin 1)
      (dyC.1.trans_le hxC.2.1) (by simp only [coordLin_apply]; linarith)
      (hxA.2.2.trans_lt dyA.1) hxAC.symm).symm
  · exact absurd rfl he

private lemma closed_segmentsNoncrossing_bridge_interior_segment
    (B : EuclideanGeometry.PlanarBox) {A : EuclideanGeometry.PlanarBox}
    {eA : EuclideanGeometry.RectEdge} (hA : A.SharesFullEdge B eA)
    {yA xA u v : EuclideanSpace ℝ (Fin 2)}
    (hyA : yA ∈ (A : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    (hxA : xA ∈ B) (hu : u ∈ B) (hv : v ∈ B)
    (hdu : Metric.infDist xA (B.edgeSet eA) ≤ Metric.infDist u (B.edgeSet eA))
    (hdv : Metric.infDist xA (B.edgeSet eA) ≤ Metric.infDist v (B.edgeSet eA))
    (hnot : xA ∉ segment ℝ u v ∨ xA = u ∨ xA = v) :
    EuclideanGeometry.SegmentsNoncrossing yA xA u v := by
  rw [B.infDist_edgeSet hxA eA, B.infDist_edgeSet hu eA] at hdu
  rw [B.infDist_edgeSet hxA eA, B.infDist_edgeSet hv eA] at hdv
  rw [EuclideanGeometry.PlanarBox.mem_iff] at hxA
  have dyA := mem_diff_sharesFullEdge_coords hA hyA
  cases eA <;> dsimp only at hdu hdv dyA
  · exact closed_segmentsNoncrossing_le_endpoint (coordLin 0) (dyA.1.trans_le hxA.1.1)
      (by simp only [coordLin_apply]; linarith) (by simp only [coordLin_apply]; linarith) hnot
  · exact closed_segmentsNoncrossing_le_endpoint (-coordLin 0)
      (neg_lt_neg (hxA.1.2.trans_lt dyA.1))
      (by simp only [LinearMap.neg_apply, coordLin_apply]; linarith)
      (by simp only [LinearMap.neg_apply, coordLin_apply]; linarith) hnot
  · exact closed_segmentsNoncrossing_le_endpoint (coordLin 1) (dyA.1.trans_le hxA.2.1)
      (by simp only [coordLin_apply]; linarith) (by simp only [coordLin_apply]; linarith) hnot
  · exact closed_segmentsNoncrossing_le_endpoint (-coordLin 1)
      (neg_lt_neg (hxA.2.2.trans_lt dyA.1))
      (by simp only [LinearMap.neg_apply, coordLin_apply]; linarith)
      (by simp only [LinearMap.neg_apply, coordLin_apply]; linarith) hnot

private lemma isNoncrossingPath_closed_extend_ordered {m : ℕ}
    (B : EuclideanGeometry.PlanarBox) {A C : EuclideanGeometry.PlanarBox}
    {eA eC : EuclideanGeometry.RectEdge} (he : eA ≠ eC)
    (hA : A.SharesFullEdge B eA) (hC : C.SharesFullEdge B eC)
    {yA yC : EuclideanSpace ℝ (Fin 2)}
    (hyA : yA ∈ (A : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    (hyC : yC ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    (z : Fin (m + 2) → EuclideanSpace ℝ (Fin 2)) (hz : ∀ i, z i ∈ B)
    (σ : Equiv.Perm (Fin (m + 2))) (hσ : EuclideanGeometry.IsNoncrossingPath z σ)
    (hdA : ∀ j, Metric.infDist (z (σ 0)) (B.edgeSet eA) ≤ Metric.infDist (z j) (B.edgeSet eA))
    (hdC : ∀ j, Metric.infDist (z (σ (Fin.last (m + 1)))) (B.edgeSet eC) ≤
      Metric.infDist (z j) (B.edgeSet eC))
    {e₁ e₂ : Fin (m + 3)} (hlt : e₁ < e₂) :
    EuclideanGeometry.SegmentsNoncrossing
      ((Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) yA (Fin.snoc z yC))
        (EuclideanGeometry.PlanarBox.extendPathPerm σ e₁.castSucc))
      ((Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) yA (Fin.snoc z yC))
        (EuclideanGeometry.PlanarBox.extendPathPerm σ e₁.succ))
      ((Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) yA (Fin.snoc z yC))
        (EuclideanGeometry.PlanarBox.extendPathPerm σ e₂.castSucc))
      ((Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) yA (Fin.snoc z yC))
        (EuclideanGeometry.PlanarBox.extendPathPerm σ e₂.succ)) := by
  let w : Fin (m + 4) → EuclideanSpace ℝ (Fin 2) := Fin.cons yA (Fin.snoc z yC)
  let τ := EuclideanGeometry.PlanarBox.extendPathPerm σ
  change EuclideanGeometry.SegmentsNoncrossing (w (τ e₁.castSucc)) (w (τ e₁.succ))
    (w (τ e₂.castSucc)) (w (τ e₂.succ))
  have hw0 : w (τ 0) = yA := by simp [w, τ]
  have hwLast : w (τ (Fin.last (m + 3))) = yC := by
    rw [EuclideanGeometry.PlanarBox.extendPathPerm_last,
      show Fin.last (m + 3) = (Fin.last (m + 2)).succ from rfl]
    simp only [w, Fin.cons_succ, Fin.snoc_last]
  let midIdx : Fin (m + 2) → Fin (m + 4) := fun j ↦ j.castSucc.succ
  have hwMid : ∀ j : Fin (m + 2), w (τ (midIdx j)) = z (σ j) := fun j ↦ by
    dsimp only [midIdx]
    rw [EuclideanGeometry.PlanarBox.extendPathPerm_castSucc_succ]
    simp [w]
  have hend := closed_endpoint_not_mem_other_edge z σ hσ
  have hmc : ∀ j : Fin (m + 1),
      (j.castSucc : Fin (m + 2)).succ.castSucc = midIdx j.castSucc := fun _ ↦ rfl
  have hms : ∀ j : Fin (m + 1),
      (j.castSucc : Fin (m + 2)).succ.succ = midIdx j.succ := fun _ ↦ rfl
  revert hlt
  refine Fin.cases (motive := fun e : Fin (m + 3) ↦ e < e₂ →
      EuclideanGeometry.SegmentsNoncrossing (w (τ e.castSucc)) (w (τ e.succ))
        (w (τ e₂.castSucc)) (w (τ e₂.succ))) ?_ ?_ e₁
  · intro hlt0
    obtain ⟨k₂, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hlt0)
    refine Fin.lastCases (motive := fun k : Fin (m + 2) ↦
        EuclideanGeometry.SegmentsNoncrossing
          (w (τ (0 : Fin (m + 3)).castSucc)) (w (τ (0 : Fin (m + 3)).succ))
          (w (τ k.succ.castSucc)) (w (τ k.succ.succ))) ?_ ?_ k₂
    · rw [show (0 : Fin (m + 3)).castSucc = (0 : Fin (m + 4)) from rfl,
        show (0 : Fin (m + 3)).succ = midIdx 0 from rfl,
        show (Fin.last (m + 1)).succ.castSucc = midIdx (Fin.last (m + 1)) from rfl,
        show (Fin.last (m + 1)).succ.succ = Fin.last (m + 3) from rfl,
        hw0, hwMid, hwMid, hwLast]
      exact (closed_segmentsNoncrossing_bridges B he hA hC hyA hyC (hz _) (hz _)
        (hσ.1.ne (σ.injective.ne (by simp [Fin.ext_iff]))) (hdA _) (hdC _)).swap_right
    · intro j₂
      rw [show (0 : Fin (m + 3)).castSucc = (0 : Fin (m + 4)) from rfl,
        show (0 : Fin (m + 3)).succ = midIdx 0 from rfl, hmc j₂, hms j₂,
        hw0, hwMid, hwMid, hwMid]
      refine closed_segmentsNoncrossing_bridge_interior_segment B hA hyA
        (hz _) (hz _) (hz _) (hdA _) (hdA _) ?_
      rcases (hend j₂).1 with hnot | hj0
      · exact Or.inl hnot
      · rw [show j₂.castSucc = 0 from Fin.ext hj0]; exact Or.inr (Or.inl rfl)
  · intro k₁ hlt1
    obtain ⟨k₂, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_trans (Fin.succ_pos k₁) hlt1))
    have hk12 : k₁ < k₂ := Fin.succ_lt_succ_iff.mp hlt1
    obtain ⟨j₁, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_of_lt_of_le hk12 (Fin.le_last k₂)))
    revert hk12
    refine Fin.lastCases (motive := fun k : Fin (m + 2) ↦ j₁.castSucc < k →
        EuclideanGeometry.SegmentsNoncrossing
          (w (τ (j₁.castSucc : Fin (m + 2)).succ.castSucc))
          (w (τ (j₁.castSucc : Fin (m + 2)).succ.succ))
          (w (τ k.succ.castSucc)) (w (τ k.succ.succ))) ?_ ?_ k₂
    · intro _
      rw [hmc j₁, hms j₁,
        show (Fin.last (m + 1)).succ.castSucc = midIdx (Fin.last (m + 1)) from rfl,
        show (Fin.last (m + 1)).succ.succ = Fin.last (m + 3) from rfl,
        hwMid, hwMid, hwMid, hwLast]
      refine (closed_segmentsNoncrossing_bridge_interior_segment B hC hyC
        (hz _) (hz _) (hz _) (hdC _) (hdC _) ?_).swap_left.symm
      rcases (hend j₁).2 with hnot | hje
      · exact Or.inl hnot
      · rw [show j₁.succ = Fin.last (m + 1) from Fin.ext hje]; exact Or.inr (Or.inr rfl)
    · intro j₂ hltj
      rw [hmc j₁, hms j₁, hmc j₂, hms j₂, hwMid, hwMid, hwMid, hwMid]
      exact hσ.2 j₁ j₂ (ne_of_lt (Fin.castSucc_lt_castSucc_iff.mp hltj))

private lemma isNoncrossingPath_closed_extend {m : ℕ}
    (B : EuclideanGeometry.PlanarBox) {A C : EuclideanGeometry.PlanarBox}
    {eA eC : EuclideanGeometry.RectEdge} (he : eA ≠ eC)
    (hA : A.SharesFullEdge B eA) (hC : C.SharesFullEdge B eC)
    {yA yC : EuclideanSpace ℝ (Fin 2)}
    (hyA : yA ∈ (A : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    (hyC : yC ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    (z : Fin (m + 2) → EuclideanSpace ℝ (Fin 2)) (hz : ∀ i, z i ∈ B)
    (σ : Equiv.Perm (Fin (m + 2))) (hσ : EuclideanGeometry.IsNoncrossingPath z σ)
    (hdA : ∀ j, Metric.infDist (z (σ 0)) (B.edgeSet eA) ≤ Metric.infDist (z j) (B.edgeSet eA))
    (hdC : ∀ j, Metric.infDist (z (σ (Fin.last (m + 1)))) (B.edgeSet eC) ≤
      Metric.infDist (z j) (B.edgeSet eC)) :
    EuclideanGeometry.IsNoncrossingPath (Fin.cons yA (Fin.snoc z yC))
      (EuclideanGeometry.PlanarBox.extendPathPerm σ) := by
  let w : Fin (m + 4) → EuclideanSpace ℝ (Fin 2) := Fin.cons yA (Fin.snoc z yC)
  have hyAC := ne_of_mem_diff_sharesFullEdge he hA hC hyA hyC
  have hcases : ∀ i : Fin (m + 4), (i = 0 ∧ w i = yA) ∨ (i = Fin.last (m + 3) ∧ w i = yC) ∨
      ∃ j : Fin (m + 2), i = j.castSucc.succ ∧ w i = z j := fun i ↦
    Fin.cases (Or.inl ⟨rfl, rfl⟩) (Fin.lastCases
      (Or.inr (Or.inl ⟨rfl, by dsimp only [w]; rw [Fin.cons_succ, Fin.snoc_last]⟩))
      (fun j ↦ Or.inr (Or.inr
        ⟨j, rfl, by dsimp only [w]; rw [Fin.cons_succ, Fin.snoc_castSucc]⟩))) i
  refine ⟨fun i₁ i₂ heq ↦ ?_, fun e₁ e₂ hne ↦ ?_⟩
  · rcases hcases i₁ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨j₁, rfl, h1⟩ <;>
      rcases hcases i₂ with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨j₂, rfl, h2⟩
    · rfl
    · exact absurd (h1.symm.trans (heq.trans h2)) hyAC
    · exact absurd ((h1.symm.trans (heq.trans h2)) ▸ hz j₂) hyA.2
    · exact absurd (h2.symm.trans (heq.symm.trans h1)) hyAC
    · rfl
    · exact absurd ((h1.symm.trans (heq.trans h2)) ▸ hz j₂) hyC.2
    · exact absurd ((h2.symm.trans (heq.symm.trans h1)) ▸ hz j₁) hyA.2
    · exact absurd ((h2.symm.trans (heq.symm.trans h1)) ▸ hz j₁) hyC.2
    · exact congrArg (fun j : Fin (m + 2) ↦ j.castSucc.succ) (hσ.1 (h1.symm.trans (heq.trans h2)))
  · rcases lt_trichotomy e₁ e₂ with hlt | rfl | hgt
    · exact isNoncrossingPath_closed_extend_ordered B he hA hC hyA hyC z hz σ hσ hdA hdC hlt
    · exact absurd rfl hne
    · exact (isNoncrossingPath_closed_extend_ordered B he hA hC hyA hyC z hz σ hσ hdA hdC hgt).symm

private lemma affineIsometryEquiv_segmentsNoncrossing_iff
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)} :
    EuclideanGeometry.SegmentsNoncrossing (Φ u₁) (Φ v₁) (Φ u₂) (Φ v₂) ↔
      EuclideanGeometry.SegmentsNoncrossing u₁ v₁ u₂ v₂ := by
  have himg : ∀ a b : EuclideanSpace ℝ (Fin 2),
      segment ℝ (Φ a) (Φ b) = Φ '' segment ℝ a b := fun a b ↦ by
    simpa using (image_segment ℝ Φ.toAffineMap a b).symm
  simp only [EuclideanGeometry.segmentsNoncrossing_iff, himg]
  constructor
  · intro h p ⟨hp₁, hp₂⟩
    have hp' : Φ p ∈ Φ '' segment ℝ u₁ v₁ ∩ Φ '' segment ℝ u₂ v₂ :=
      ⟨⟨p, hp₁, rfl⟩, ⟨p, hp₂, rfl⟩⟩
    rcases h hp' with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases h1 with heq | heq
      · exact Or.inl (Φ.injective heq)
      · exact Or.inr (Φ.injective heq)
    · rcases h2 with heq | heq
      · exact Or.inl (Φ.injective heq)
      · exact Or.inr (Φ.injective heq)
  · intro h q ⟨⟨p, hp₁, hpq⟩, ⟨p', hp₂, hp'q⟩⟩
    have hpp' : p = p' := Φ.injective (hpq.trans hp'q.symm)
    subst hpp'
    rcases h ⟨hp₁, hp₂⟩ with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases h1 with rfl | rfl <;> simp [← hpq]
    · rcases h2 with rfl | rfl <;> simp [← hpq]

private lemma affineIsometryEquiv_isNoncrossingPath_comp
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {n : ℕ} {x : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : EuclideanGeometry.IsNoncrossingPath x σ) :
    EuclideanGeometry.IsNoncrossingPath (fun i ↦ Φ (x i)) σ := by
  refine ⟨fun i j hij ↦ hσ.1 (Φ.injective hij), fun e₁ e₂ hne ↦ ?_⟩
  exact (affineIsometryEquiv_segmentsNoncrossing_iff Φ).mpr (hσ.2 e₁ e₂ hne)

/-- **Rectangular path extension**: given an arbitrary (possibly rotated or translated) rectangle
`Φ '' B` in `ℝ²` sharing distinct boundary edges `Φ '' B.edgeSet eA` and `Φ '' B.edgeSet eC`
with adjacent rectangles `Φ '' A` and `Φ '' C`, extending a noncrossing Hamiltonian path `σ`
through points `z` in `Φ '' B` whose endpoints `z (σ 0)` and `z (σ (Fin.last (m + 1)))` are
closest to `Φ '' B.edgeSet eA` and `Φ '' B.edgeSet eC` by connecting them to exterior points
`yA ∈ (Φ '' A) \ (Φ '' B)` and `yC ∈ (Φ '' C) \ (Φ '' B)` yields a noncrossing Hamiltonian path
`τ` extending `σ` (`τ 0 = 0`, `τ (Fin.last (m + 3)) = Fin.last (m + 3)`, and
`τ j.castSucc.succ = (σ j).castSucc.succ` for all `j : Fin (m + 2)`). -/
theorem lemma_path_extension
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanGeometry.PlanarBox) {A C : EuclideanGeometry.PlanarBox}
    {eA eC : EuclideanGeometry.RectEdge} (he : eA ≠ eC)
    (hA : A.SharesFullEdge B eA) (hC : C.SharesFullEdge B eC)
    {yA yC : EuclideanSpace ℝ (Fin 2)}
    (hyA : yA ∈ (Φ '' (A : Set (EuclideanSpace ℝ (Fin 2)))) \
      (Φ '' (B : Set (EuclideanSpace ℝ (Fin 2)))))
    (hyC : yC ∈ (Φ '' (C : Set (EuclideanSpace ℝ (Fin 2)))) \
      (Φ '' (B : Set (EuclideanSpace ℝ (Fin 2)))))
    {m : ℕ} (z : Fin (m + 2) → EuclideanSpace ℝ (Fin 2))
    (hz : ∀ i, z i ∈ Φ '' (B : Set (EuclideanSpace ℝ (Fin 2))))
    (σ : Equiv.Perm (Fin (m + 2))) (hσ : EuclideanGeometry.IsNoncrossingPath z σ)
    (hdA : ∀ j, Metric.infDist (z (σ 0)) (Φ '' B.edgeSet eA) ≤
      Metric.infDist (z j) (Φ '' B.edgeSet eA))
    (hdC : ∀ j, Metric.infDist (z (σ (Fin.last (m + 1)))) (Φ '' B.edgeSet eC) ≤
      Metric.infDist (z j) (Φ '' B.edgeSet eC)) :
    ∃ τ : Equiv.Perm (Fin (m + 4)),
      τ 0 = 0 ∧ τ (Fin.last (m + 3)) = Fin.last (m + 3) ∧
      (∀ j : Fin (m + 2), τ j.castSucc.succ = (σ j).castSucc.succ) ∧
      EuclideanGeometry.IsNoncrossingPath (Fin.cons yA (Fin.snoc z yC)) τ := by
  have hyA' : Φ.symm yA ∈ (A : Set (EuclideanSpace ℝ (Fin 2))) \
      (B : Set (EuclideanSpace ℝ (Fin 2))) := by
    rcases hyA with ⟨⟨a, ha, rfl⟩, hnot⟩
    exact ⟨by simpa using ha, fun hb ↦ hnot ⟨Φ.symm (Φ a), by simpa using hb, by simp⟩⟩
  have hyC' : Φ.symm yC ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) \
      (B : Set (EuclideanSpace ℝ (Fin 2))) := by
    rcases hyC with ⟨⟨c, hc, rfl⟩, hnot⟩
    exact ⟨by simpa using hc, fun hb ↦ hnot ⟨Φ.symm (Φ c), by simpa using hb, by simp⟩⟩
  have hz' : ∀ i, Φ.symm (z i) ∈ B := fun i ↦ by
    rcases hz i with ⟨b, hb, hbeq⟩
    simpa [← hbeq] using hb
  have hσ' : EuclideanGeometry.IsNoncrossingPath (fun i ↦ Φ.symm (z i)) σ :=
    affineIsometryEquiv_isNoncrossingPath_comp Φ.symm hσ
  have hdistA : ∀ p, Metric.infDist (Φ.symm p) (B.edgeSet eA) =
      Metric.infDist p (Φ '' B.edgeSet eA) := fun p ↦ by
    rw [← Metric.infDist_image Φ.isometry, Φ.apply_symm_apply]
  have hdistC : ∀ p, Metric.infDist (Φ.symm p) (B.edgeSet eC) =
      Metric.infDist p (Φ '' B.edgeSet eC) := fun p ↦ by
    rw [← Metric.infDist_image Φ.isometry, Φ.apply_symm_apply]
  have hdA' : ∀ j, Metric.infDist (Φ.symm (z (σ 0))) (B.edgeSet eA) ≤
      Metric.infDist (Φ.symm (z j)) (B.edgeSet eA) := fun j ↦ by
    simpa [hdistA] using hdA j
  have hdC' : ∀ j, Metric.infDist (Φ.symm (z (σ (Fin.last (m + 1))))) (B.edgeSet eC) ≤
      Metric.infDist (Φ.symm (z j)) (B.edgeSet eC) := fun j ↦ by
    simpa [hdistC] using hdC j
  have hpath' := isNoncrossingPath_closed_extend B he hA hC hyA' hyC'
    (fun i ↦ Φ.symm (z i)) hz' σ hσ' hdA' hdC'
  have hpath := affineIsometryEquiv_isNoncrossingPath_comp Φ hpath'
  have hcongr : (fun i : Fin (m + 4) ↦ Φ ((Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 2))
      (Φ.symm yA) (Fin.snoc (fun j ↦ Φ.symm (z j)) (Φ.symm yC))) i)) =
      Fin.cons yA (Fin.snoc z yC) := by
    funext i
    refine Fin.cases (by simp) (Fin.lastCases (by simp) (fun j ↦ by simp)) i
  rw [hcongr] at hpath
  exact ⟨EuclideanGeometry.PlanarBox.extendPathPerm σ,
    EuclideanGeometry.PlanarBox.extendPathPerm_zero σ,
    EuclideanGeometry.PlanarBox.extendPathPerm_last σ,
    fun j ↦ EuclideanGeometry.PlanarBox.extendPathPerm_castSucc_succ σ j,
    hpath⟩

/-- **Boundary-endpoint degeneracy for Lemma 3** (`main.tex`, lines 644–654): if `yA ∈ A` and
`yC ∈ C` are not required to lie outside `B`, then adjacent rectangles `A = [-1, 0] × [0, 1]` and
`C = [0, 1] × [1, 2]` sharing distinct edges `.left` and `.top` of `B = [0, 1] × [0, 1]` intersect
at the corner `y = (0, 1)`, and taking `yA = yC = y` together with `z = ![(1/4, 1/2), (1/2, 3/4)]`
satisfies all closed-rectangle and distinct-closest-endpoint hypotheses while admitting no injective
(hence no noncrossing) Hamiltonian path extension on `Fin.cons y (Fin.snoc z y)`. -/
theorem counterexample_path_extension_boundary :
    let B : EuclideanGeometry.PlanarBox := ⟨0, 1, 0, 1, by norm_num, by norm_num⟩
    let A : EuclideanGeometry.PlanarBox := ⟨-1, 0, 0, 1, by norm_num, by norm_num⟩
    let C : EuclideanGeometry.PlanarBox := ⟨0, 1, 1, 2, by norm_num, by norm_num⟩
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 4, 1 / 2], WithLp.toLp 2 ![1 / 2, 3 / 4]]
    let σ : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
    A.SharesFullEdge B .left ∧ C.SharesFullEdge B .top ∧
      ((A : Set (EuclideanSpace ℝ (Fin 2))) ∩ (C : Set (EuclideanSpace ℝ (Fin 2))) = {y}) ∧
      y ∈ A ∧ y ∈ C ∧ (∀ i, z i ∈ B) ∧
      EuclideanGeometry.IsNoncrossingPath z σ ∧
      (∀ j, Metric.infDist (z (σ 0)) (B.edgeSet .left) ≤
        Metric.infDist (z j) (B.edgeSet .left)) ∧
      (∀ j, Metric.infDist (z (σ (Fin.last 1))) (B.edgeSet .top) ≤
        Metric.infDist (z j) (B.edgeSet .top)) ∧
      z (σ 0) ≠ z (σ (Fin.last 1)) ∧
      ¬ ∃ τ : Equiv.Perm (Fin 4),
        EuclideanGeometry.IsNoncrossingPath (Fin.cons y (Fin.snoc z y)) τ := by
  intro B A C y z σ
  have hzB : ∀ i, z i ∈ B := fun i ↦ by
    fin_cases i <;> simp [B, z, EuclideanGeometry.PlanarBox.mem_iff] <;> norm_num
  refine ⟨by simp [A, B], by simp [C, B], ?_, ?_, ?_, hzB, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, EuclideanGeometry.PlanarBox.mem_iff,
      Set.mem_Icc, Set.mem_singleton_iff, PiLp.ext_iff, Fin.forall_fin_two, A, C, y,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · rintro ⟨⟨hpA0, hpA1⟩, ⟨hpC0, hpC1⟩⟩
      refine ⟨by linarith [hpA0.2, hpC0.1], by linarith [hpA1.2, hpC1.1]⟩
    · rintro ⟨hp0, hp1⟩
      norm_num [hp0, hp1]
  · simp [A, y, EuclideanGeometry.PlanarBox.mem_iff]
  · simp [C, y, EuclideanGeometry.PlanarBox.mem_iff]
  · refine ⟨fun i j hij ↦ ?_, fun e₁ e₂ hne ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> first
        | rfl
        | (have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hij
           norm_num [z] at h0)
    · fin_cases e₁; fin_cases e₂; exact absurd rfl hne
  · intro j
    rw [B.infDist_edgeSet (hzB (σ 0)), B.infDist_edgeSet (hzB j)]
    fin_cases j <;> simp [B, z, σ]
    norm_num
  · intro j
    rw [B.infDist_edgeSet (hzB (σ (Fin.last 1))), B.infDist_edgeSet (hzB j)]
    fin_cases j <;> simp [B, z, σ]
    norm_num
  · intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    norm_num [z, σ] at h0
  · rintro ⟨τ, hτ⟩
    have h03 : (0 : Fin 4) = Fin.last 3 := hτ.1 rfl
    exact absurd h03 (by decide)

private lemma measurePreserving_affineIsometryEquiv
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    MeasurePreserving Φ (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hdecomp : (Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      (fun v ↦ v + Φ 0) ∘ Φ.linearIsometryEquiv := by
    funext p
    have hv := Φ.map_vadd 0 p
    simpa [vadd_eq_add] using hv
  rw [hdecomp]
  exact (MeasureTheory.measurePreserving_add_right
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (Φ 0)).comp
    Φ.linearIsometryEquiv.measurePreserving

/-- Isometry invariance of `isNiceForRect`: a point configuration `x` satisfies
`isNiceForRect A (fun i ↦ Φ.symm (x i))` if and only if each boundary edge `Φ '' A.edgeSet e`
has a unique strictly closest point in `x` and these four closest point indices are distinct. -/
theorem isNiceForRect_comp_symm_iff
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {n : ℕ} (A : EuclideanGeometry.PlanarBox) (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    isNiceForRect A (fun i ↦ Φ.symm (x i)) ↔
      ∃ idx : EuclideanGeometry.RectEdge → Fin n,
        Function.Injective idx ∧
        ∀ e : EuclideanGeometry.RectEdge, ∀ j : Fin n, j ≠ idx e →
          Metric.infDist (x (idx e)) (Φ '' A.edgeSet e) <
            Metric.infDist (x j) (Φ '' A.edgeSet e) := by
  rw [isNiceForRect_def, EuclideanGeometry.PlanarBox.isNice_def]
  have hdist : ∀ (e : EuclideanGeometry.RectEdge) (j : Fin n),
      Metric.infDist (Φ.symm (x j)) (A.edgeSet e) =
        Metric.infDist (x j) (Φ '' A.edgeSet e) := fun e j ↦ by
    rw [← Metric.infDist_image Φ.isometry, Φ.apply_symm_apply]
  simp_rw [hdist]

/-- **Niceness probability bound**: for `n ≥ 2` points placed independently and uniformly at
random in an arbitrary (possibly rotated or translated) rectangle `S = Φ '' A` in `ℝ²`, the
probability that the configuration fails to be nice for `S` (lacks pairwise-distinct uniquely
closest points to the four boundary edges `Φ '' A.edgeSet e`) is at most `6 / n`. -/
theorem lemma_nice (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (A : EuclideanGeometry.PlanarBox) {n : ℕ} (hn : 2 ≤ n) :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Φ '' (A : Set (EuclideanSpace ℝ (Fin 2)))
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := (volume S)⁻¹ • volume.restrict S
    (Measure.pi fun _ : Fin n ↦ μ).real
      {x | ¬ isNiceForRect A (fun i ↦ Φ.symm (x i))} ≤ 6 / (n : ℝ) := by
  intro S μ
  have hmp_symm : MeasurePreserving Φ.symm (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    measurePreserving_affineIsometryEquiv Φ.symm
  have hS_pre : S = Φ.symm ⁻¹' (A : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p
    simp only [S, Set.mem_image, Set.mem_preimage, SetLike.mem_coe]
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro h; exact ⟨Φ.symm p, h, by simp⟩
  have hvolS : (volume : Measure (EuclideanSpace ℝ (Fin 2))) S = ENNReal.ofReal A.area := by
    rw [hS_pre, hmp_symm.measure_preimage A.measurableSet.nullMeasurableSet, A.volume_rect]
  have hmap_restrict : Measure.map Φ ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (A : Set (EuclideanSpace ℝ (Fin 2)))) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict S := by
    ext T hT
    rw [Measure.map_apply Φ.continuous.measurable hT,
      Measure.restrict_apply (Φ.continuous.measurable hT),
      Measure.restrict_apply hT]
    have hpre : Φ.symm ⁻¹' (Φ ⁻¹' T ∩ (A : Set (EuclideanSpace ℝ (Fin 2)))) = T ∩ S := by
      ext p
      simp only [Set.mem_preimage, Set.mem_inter_iff, Φ.apply_symm_apply, hS_pre]
    rw [← hpre, hmp_symm.measure_preimage
      ((Φ.continuous.measurable hT).inter A.measurableSet).nullMeasurableSet]
  have hμ_eq : μ = Measure.map Φ A.uniformMeasure := by
    ext T hT
    simp only [μ, smul_apply, smul_eq_mul]
    rw [hvolS, Measure.map_apply Φ.continuous.measurable hT,
      EuclideanGeometry.PlanarBox.uniformMeasure_def,
      smul_apply, smul_eq_mul,
      ← Measure.map_apply Φ.continuous.measurable hT, hmap_restrict]
  have : IsProbabilityMeasure μ :=
    ⟨by rw [hμ_eq, Measure.map_apply Φ.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hmp_A : MeasurePreserving Φ A.uniformMeasure μ :=
    ⟨Φ.continuous.measurable, hμ_eq.symm⟩
  let F : (Fin n → EuclideanSpace ℝ (Fin 2)) → (Fin n → EuclideanSpace ℝ (Fin 2)) :=
    fun x i ↦ Φ (x i)
  have hmp_pi : MeasurePreserving F
      (Measure.pi fun _ : Fin n ↦ A.uniformMeasure)
      (Measure.pi fun _ : Fin n ↦ μ) :=
    MeasureTheory.measurePreserving_pi (fun _ : Fin n ↦ A.uniformMeasure) (fun _ : Fin n ↦ μ)
      (fun _ ↦ hmp_A)
  have hpre_nice : F ⁻¹' {x | ¬ isNiceForRect A (fun i ↦ Φ.symm (x i))} =
      {x | ¬ isNiceForRect A x} := by
    ext x; simp [F]
  have hnice_meas : MeasurableSet {x : Fin n → EuclideanSpace ℝ (Fin 2) |
      ¬ isNiceForRect A (fun i ↦ Φ.symm (x i))} := by
    have hev : {x : Fin n → EuclideanSpace ℝ (Fin 2) |
        ¬ isNiceForRect A (fun i ↦ Φ.symm (x i))} =
        (fun x i ↦ Φ.symm (x i)) ⁻¹' {y | ¬ isNiceForRect A y} := rfl
    rw [hev]
    refine MeasurableSet.preimage ?_ (measurable_pi_iff.mpr fun i ↦
      Φ.symm.continuous.measurable.comp (measurable_pi_apply i))
    have hsub : {y : Fin n → EuclideanSpace ℝ (Fin 2) | ¬ isNiceForRect A y} =
        ({y : Fin n → EuclideanSpace ℝ (Fin 2) | A.IsNice y})ᶜ := rfl
    rw [hsub]
    refine MeasurableSet.compl ?_
    have his : {y : Fin n → EuclideanSpace ℝ (Fin 2) | A.IsNice y} =
        ⋃ idx : {idx : EuclideanGeometry.RectEdge → Fin n // Function.Injective idx},
          ⋂ e : EuclideanGeometry.RectEdge,
          ⋂ j : {j : Fin n // j ≠ idx.1 e},
            {y : Fin n → EuclideanSpace ℝ (Fin 2) |
              Metric.infDist (y (idx.1 e)) (A.edgeSet e) <
                Metric.infDist (y j.1) (A.edgeSet e)} := by
      ext y
      simp only [Set.mem_ofPred_eq, EuclideanGeometry.PlanarBox.isNice_iff, Set.mem_iUnion,
        Set.mem_iInter, Subtype.exists, exists_prop]
      constructor
      · rintro ⟨idx, hinj, hmin⟩
        exact ⟨idx, hinj, fun e j ↦ hmin e j.1 j.2⟩
      · rintro ⟨idx, hinj, hmin⟩
        exact ⟨idx, hinj, fun e j hj ↦ hmin e ⟨j, hj⟩⟩
    rw [his]
    refine MeasurableSet.iUnion fun idx ↦ MeasurableSet.iInter fun e ↦
      MeasurableSet.iInter fun j ↦ measurableSet_lt ?_ ?_
    · exact (Metric.continuous_infDist_pt _).measurable.comp (measurable_pi_apply (idx.1 e))
    · exact (Metric.continuous_infDist_pt _).measurable.comp (measurable_pi_apply j.1)
  rw [measureReal_def, ← hmp_pi.measure_preimage hnice_meas.nullMeasurableSet, hpre_nice,
    ← measureReal_def]
  simpa [isNiceForRect_def] using A.measureReal_not_isNice_le hn

/-- **Uniform spacing expectation**: for independent random variables `X` and `Y` uniformly
distributed on `[a, b]` (`a < b`), `𝔼[|X - Y|] = (b - a) / 3`. -/
theorem lemma_uniform_expect {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ} (hab : a < b) {X Y : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (TauCeti.Probability.uniformMeasure a b) P)
    (hY : ProbabilityTheory.HasLaw Y (TauCeti.Probability.uniformMeasure a b) P)
    (hindep : ProbabilityTheory.IndepFun X Y P) :
    ∫ ω, |X ω - Y ω| ∂P = (b - a) / 3 :=
  ProbabilityTheory.integral_abs_sub_of_indepFun_uniformMeasure hab hX hY hindep

end PreliminaryLemmas

end Papers.arxiv_2302_11264
