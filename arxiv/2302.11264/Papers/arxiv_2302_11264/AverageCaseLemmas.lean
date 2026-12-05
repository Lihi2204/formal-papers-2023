module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodo Manthey, Jesse van Rhijn,
   "Approximation Ineffectiveness of a Tour-Untangling Heuristic", arXiv:2302.11264 (v1),
   https://arxiv.org/abs/2302.11264. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11264.Defs
public import PaperLib.Geometry.Euclidean.NoncrossingTour.PathExtension
public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Serpentine
public import PaperLib.Probability.StochasticGeometry.EuclideanTour.RectangleNice

/-!
# Preliminary Geometric and Probabilistic Lemmas for Section 3

Formalization of the six preliminary lemmas in Section 3 (`Average Case`, lines 576–752) of
Bodo Manthey and Jesse van Rhijn, *"Approximation Ineffectiveness of a Tour-Untangling Heuristic"*
(`arXiv:2302.11264v1`), under standard Lean axioms:

* `lemma_nonempty`: lower-tail Chernoff bound on the number of i.i.d.
  uniform points in $[0, 1]^2$ landing in a measurable subset $A \subseteq [0, 1]^2$.
* `observation_intersection`: $2$-opt segment uncrossing and
  strict Euclidean length reduction for four planar points with no three collinear.
* `lemma_hamiltonian_path`: existence of a noncrossing
  Hamiltonian path between any two distinct prescribed endpoints for planar point sets in
  general position.
* `lemma_path_extension`: extending a noncrossing Hamiltonian
  path inside a rectangle $B$ whose endpoints are closest to distinct boundary edges $e_A \ne e_C$
  into neighboring rectangles $A$ and $C$.
* `lemma_nice`: upper bound $6 / n$ on the probability that $n \ge 2$ i.i.d.
  uniform points in an axis-aligned rectangle $A$ fail to be nice for $A$.
* `lemma_uniform_expect`: expected absolute difference
  $(b - a) / 3$ of two independent random variables uniformly distributed on $[a, b]$.

## Main declarations

* `Papers.arxiv_2302_11264.lemma_nonempty`.
* `Papers.arxiv_2302_11264.observation_intersection`.
* `Papers.arxiv_2302_11264.lemma_hamiltonian_path`.
* `Papers.arxiv_2302_11264.lemma_path_extension`.
* `Papers.arxiv_2302_11264.lemma_nice`.
* `Papers.arxiv_2302_11264.lemma_uniform_expect`.

## Source correspondence

* `main.tex`, Section 3 (`Average Case`, lines 576–752,
  `arXiv:2302.11264v1`):
  - `\label{lemma:nonempty}` (lines 576–603): `lemma_nonempty`.
  - `\label{lemma:intersection}` (lines 608–612): `observation_intersection`.
  - `\label{lemma:hamiltonian_path}` (lines 614–639): `lemma_hamiltonian_path`.
  - `\label{lemma:path_extension}` (lines 644–681): `lemma_path_extension`.
  - `\label{lemma:nice}` (lines 689–727): `lemma_nice`.
  - `\label{lemma:uniform_expect}` (lines 731–752): `lemma_uniform_expect`.

## Formalization Notes

None.
-/

@[expose] public section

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
  have dA := mem_diff_sharesFullEdge_coords hA hyA; have dC := mem_diff_sharesFullEdge_coords hC hyC
  cases eA <;> cases eC <;> dsimp only at dA dC <;>
    first | exact he rfl | linarith [B.hx, B.hy, dA.1, dA.2.1, dA.2.2, dC.1, dC.2.1, dC.2.2]

/-- **Rectangular path extension**: extending a noncrossing Hamiltonian path through points in the
interior of `B` whose endpoints are closest to two distinct boundary edges `eA ≠ eC` by connecting
them to points in adjacent exterior cells `A` and `C` yields a noncrossing Hamiltonian path. -/
theorem lemma_path_extension
    (B : EuclideanGeometry.PlanarBox) {A C : EuclideanGeometry.PlanarBox}
    {eA eC : EuclideanGeometry.RectEdge} (he : eA ≠ eC)
    (hA : A.SharesFullEdge B eA) (hC : C.SharesFullEdge B eC) {yA yC : EuclideanSpace ℝ (Fin 2)}
    (hyA : yA ∈ (A : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    (hyC : yC ∈ (C : Set (EuclideanSpace ℝ (Fin 2))) \ (B : Set (EuclideanSpace ℝ (Fin 2))))
    {m : ℕ} (z : Fin (m + 2) → EuclideanSpace ℝ (Fin 2)) (hz : ∀ i, z i ∈ B.interior)
    (σ : Equiv.Perm (Fin (m + 2))) (hσ : EuclideanGeometry.IsNoncrossingPath z σ)
    (hdA : ∀ j, Metric.infDist (z (σ 0)) (B.edgeSet eA) ≤ Metric.infDist (z j) (B.edgeSet eA))
    (hdC : ∀ j, Metric.infDist (z (σ (Fin.last (m + 1)))) (B.edgeSet eC) ≤
      Metric.infDist (z j) (B.edgeSet eC)) :
    ∃ τ : Equiv.Perm (Fin (m + 4)),
      τ 0 = 0 ∧ τ (Fin.last (m + 3)) = Fin.last (m + 3) ∧
      EuclideanGeometry.IsNoncrossingPath (Fin.cons yA (Fin.snoc z yC)) τ :=
  B.isNoncrossingPath_extend he hA hC hyA hyC
    (ne_of_mem_diff_sharesFullEdge he hA hC hyA hyC) z hz σ hσ hdA hdC

/-- **Niceness probability bound**: for `n ≥ 2` points placed independently and uniformly at
random in an axis-aligned rectangle `A`, the probability that the configuration fails to be nice
for `A` is at most `6 / n`. -/
theorem lemma_nice (A : EuclideanGeometry.PlanarBox) {n : ℕ} (hn : 2 ≤ n) :
    (Measure.pi fun _ : Fin n ↦ A.uniformMeasure).real {x | ¬ isNiceForRect A x} ≤ 6 / (n : ℝ) := by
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
