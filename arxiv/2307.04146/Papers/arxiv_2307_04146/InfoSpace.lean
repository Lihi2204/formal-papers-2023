module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Houska, "Intrinsic Separation
   Principles", arXiv:2307.04146 (v1), https://arxiv.org/abs/2307.04146. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.Jung
public import PaperLib.Topology.Hyperspace.Vietoris
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Information Spaces, Set-Theoretic Learning, Expectation, and Deviation

This module formalizes Section 2 (`\label{sec::InformationSpaces}`, subsections 2.1--2.2) of
Boris Houska, *Intrinsic Separation Principles* (`arXiv:2307.04146v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2307_04146.IsInformationSpace`: extended metric space `(ℐ, d)` equipped with an
  associative binary learning operator `learn : ℐ → ℐ → ℐ` forming a semigroup.
- `Papers.arxiv_2307_04146.StateSpace`: canonical finite-dimensional Euclidean state space
  `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2307_04146.isInformationSpace_closeds`,
  `Papers.arxiv_2307_04146.isInformationSpace_compacts`: set-theoretic information spaces
  `(Closeds α, d_H, ∩)` and `(Compacts α, d_H, ∩)`.
- `Papers.arxiv_2307_04146.compactAdd`, `Papers.arxiv_2307_04146.compactTranslate`,
  `Papers.arxiv_2307_04146.compactAffineMap`: Minkowski addition, vector translation, and
  continuous affine image operators on `Compacts E` together with Hausdorff distance bounds.
- `Papers.arxiv_2307_04146.compactExpectation`: canonical translation-equivariant,
  convex-hull-selecting continuous expectation map `Compacts (StateSpace n) → StateSpace n` via
  the Euclidean circumcenter on nonempty compact sets (and `0` on `⊥`).
- `Papers.arxiv_2307_04146.IsDeviationFun`, `Papers.arxiv_2307_04146.isDeviationFun_diam`:
  axiom system for deviation functions on `Compacts (StateSpace n)` and verification for
  `Metric.diam`.

## Source correspondence

- `paper.tex` lines 139--165:
  `IsInformationSpace`, `StateSpace`, `isInformationSpace_closeds`, `isInformationSpace_compacts`,
  `compactAdd`, `compactTranslate`, `compactAffineMap`.
- `paper.tex` lines 180--203:
  `compactExpectation`, `IsDeviationFun`, `isDeviationFun_diam`.

## Formalization Notes

See `README.md#formalization-notes` (§1) for formalization notes and counterexamples on:
- unnormalized Lebesgue expectation `E(X) = ∫_X x dx` on singletons and under linear scaling,
- failure of general linear equivariance `E(A X + b) = A E(X) + b` in Section 2.2, and
- `⊥`-guards and centered `0 ∈ K` radial-boundedness on `IsDeviationFun` (`diam`).
-/

public section

namespace Papers.arxiv_2307_04146

open Set Filter Topology TopologicalSpace Metric Pointwise ENNReal

/-! ### Section 2.1: Information spaces and set-theoretic learning -/

/-- The canonical `n`-dimensional Euclidean space `ℝ^n` equipped with the `L^2` inner product and
norm (`EuclideanSpace ℝ (Fin n)`). -/
abbrev StateSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- An information space `(ℐ, d, ⊓)` in the sense of Section 2 of `arXiv:2307.04146v1`: an
extended metric space `ℐ` equipped with a binary learning operation `learn : ℐ → ℐ → ℐ` that is
associative, so `(ℐ, learn)` is a semigroup. -/
structure IsInformationSpace (ℐ : Type*) [EMetricSpace ℐ] (learn : ℐ → ℐ → ℐ) : Prop where
  /-- Associativity of the learning operator (`(ℐ, ⊓)` is a semigroup). -/
  learn_assoc : ∀ a b c : ℐ, learn (learn a b) c = learn a (learn b c)

/-- Definitional unfolding of `IsInformationSpace`. -/
theorem isInformationSpace_iff {ℐ : Type*} [EMetricSpace ℐ] {learn : ℐ → ℐ → ℐ} :
    IsInformationSpace ℐ learn ↔ ∀ a b c : ℐ, learn (learn a b) c = learn a (learn b c) :=
  ⟨fun h ↦ h.learn_assoc, fun h ↦ ⟨h⟩⟩

/-- Set-theoretic learning on closed subsets `Closeds α` of an extended metric space `α`:
equipped with the Hausdorff extended metric and set intersection `(· ⊓ ·)`, `(Closeds α, d_H, ∩)`
is an information space. -/
theorem isInformationSpace_closeds (α : Type*) [EMetricSpace α] :
    IsInformationSpace (Closeds α) (· ⊓ ·) :=
  ⟨fun a b c ↦ inf_assoc a b c⟩

/-- Set-theoretic learning on compact subsets `Compacts α` of a Hausdorff extended metric space `α`:
equipped with the Hausdorff extended metric and set intersection `(· ⊓ ·)`, `(Compacts α, d_H, ∩)`
is an information space. -/
theorem isInformationSpace_compacts (α : Type*) [EMetricSpace α] [T2Space α] :
    IsInformationSpace (Compacts α) (· ⊓ ·) :=
  ⟨fun a b c ↦ inf_assoc a b c⟩

/-! ### Compact subset operations: Minkowski sum, translation, and affine maps -/

section CompactTranslateOps

variable {E : Type*} [NormedAddCommGroup E]

/-- Minkowski sum `K + L` of two compact subsets `K, L : Compacts E`. -/
@[expose] def compactAdd (K L : Compacts E) : Compacts E :=
  ⟨(K : Set E) + (L : Set E), K.isCompact.add L.isCompact⟩

/-- Underlying set of `compactAdd K L`. -/
@[simp, grind =]
theorem coe_compactAdd (K L : Compacts E) :
    (compactAdd K L : Set E) = (K : Set E) + (L : Set E) := rfl

/-- Unapplied unfolding of `compactAdd`. -/
theorem compactAdd_def (K L : Compacts E) :
    compactAdd K L = ⟨(K : Set E) + (L : Set E), K.isCompact.add L.isCompact⟩ := rfl

/-- Translation `K + {a}` of a compact subset `K : Compacts E` by an offset vector `a : E`. -/
@[expose] def compactTranslate (K : Compacts E) (a : E) : Compacts E :=
  ⟨(· + a) '' (K : Set E), K.isCompact.image (continuous_id.add continuous_const)⟩

/-- Underlying set of `compactTranslate K a`. -/
@[simp, grind =]
theorem coe_compactTranslate (K : Compacts E) (a : E) :
    (compactTranslate K a : Set E) = (· + a) '' (K : Set E) := rfl

/-- Membership in `compactTranslate K a`. -/
@[simp, grind =]
theorem mem_compactTranslate_iff {K : Compacts E} {a x : E} :
    x ∈ compactTranslate K a ↔ x - a ∈ K := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x - a, hx, sub_add_cancel x a⟩

/-- `compactTranslate K a` agrees with Minkowski addition `compactAdd K {a}`. -/
theorem compactTranslate_eq_compactAdd_singleton (K : Compacts E) (a : E) :
    compactTranslate K a = compactAdd K {a} := by
  ext x
  simp [add_singleton]

/-- Translating by `0` is the identity on `Compacts E`. -/
@[simp, grind =]
theorem compactTranslate_zero (K : Compacts E) : compactTranslate K 0 = K := by
  ext x
  simp

/-- Associativity of successive translations on `Compacts E`. -/
@[simp, grind =]
theorem compactTranslate_compactTranslate (K : Compacts E) (a b : E) :
    compactTranslate (compactTranslate K a) b = compactTranslate K (a + b) := by
  ext x
  simp [add_assoc]

/-- Translating the empty compact set `⊥` gives `⊥`. -/
@[simp, grind =]
theorem compactTranslate_bot (a : E) : compactTranslate (⊥ : Compacts E) a = ⊥ := by
  ext x
  simp

/-- `compactTranslate K a = ⊥` if and only if `K = ⊥`. -/
@[simp, grind =]
theorem compactTranslate_eq_bot_iff {K : Compacts E} {a : E} :
    compactTranslate K a = ⊥ ↔ K = ⊥ := by
  rw [← Compacts.coe_eq_empty, ← Compacts.coe_eq_empty, coe_compactTranslate, image_eq_empty]

/-- Monotonicity of `compactTranslate` in the set argument. -/
theorem compactTranslate_mono {K L : Compacts E} (hKL : K ≤ L) (a : E) :
    compactTranslate K a ≤ compactTranslate L a :=
  image_mono hKL

/-- Translation preserves Hausdorff `edist` on `Compacts E`. -/
@[simp]
theorem edist_compactTranslate (K L : Compacts E) (a : E) :
    edist (compactTranslate K a) (compactTranslate L a) = edist K L := by
  change hausdorffEDist ((· + a) '' (K : Set E)) ((· + a) '' (L : Set E)) =
    hausdorffEDist (K : Set E) (L : Set E)
  exact hausdorffEDist_image (isometry_add_right a)

/-- Hausdorff `edist` between two translates of the same compact set is bounded by `edist a b`. -/
theorem edist_compactTranslate_self_le (K : Compacts E) (a b : E) :
    edist (compactTranslate K a) (compactTranslate K b) ≤ edist a b := by
  change hausdorffEDist ((· + a) '' (K : Set E)) ((· + b) '' (K : Set E)) ≤ edist a b
  refine hausdorffEDist_le_of_mem_edist ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨x + b, ⟨x, hx, rfl⟩, ?_⟩
    simp [eDist_eq_eNorm_sub, add_sub_add_left_eq_sub]
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨x + a, ⟨x, hx, rfl⟩, ?_⟩
    rw [edist_comm]
    simp [eDist_eq_eNorm_sub, add_sub_add_left_eq_sub]

/-- Joint Hausdorff `edist` bound for `compactTranslate`:
`edist (K + a) (L + b) ≤ edist K L + edist a b`. -/
theorem edist_compactTranslate_le (K L : Compacts E) (a b : E) :
    edist (compactTranslate K a) (compactTranslate L b) ≤ edist K L + edist a b := by
  calc
    edist (compactTranslate K a) (compactTranslate L b) ≤
        edist (compactTranslate K a) (compactTranslate L a) +
          edist (compactTranslate L a) (compactTranslate L b) := edist_triangle _ _ _
    _ = edist K L + edist (compactTranslate L a) (compactTranslate L b) := by
        rw [edist_compactTranslate]
    _ ≤ edist K L + edist a b :=
        add_le_add_right (edist_compactTranslate_self_le L a b) (edist K L)

/-- Joint continuity of `compactTranslate : Compacts E → E → Compacts E` in the Hausdorff
extended metric topology. -/
theorem continuous_compactTranslate :
    @Continuous (Compacts E × E) (Compacts E)
      (@instTopologicalSpaceProd (Compacts E) E
        PseudoEMetricSpace.toUniformSpace.toTopologicalSpace inferInstance)
      PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (fun p ↦ compactTranslate p.1 p.2) := by
  let _ : TopologicalSpace (Compacts E) := PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
  rw [EMetric.continuous_iff]
  intro ⟨K, a⟩ ε hε
  obtain ⟨δ, hδ_pos, hδ_sum⟩ := ENNReal.exists_pos_sum_of_countable' (ne_of_gt hε) Bool
  let δ₀ := min (δ false) (δ true)
  have hδ₀_pos : 0 < δ₀ := lt_min (hδ_pos false) (hδ_pos true)
  refine ⟨δ₀, hδ₀_pos, fun ⟨L, b⟩ hLB ↦ ?_⟩
  rw [Prod.edist_eq, max_lt_iff] at hLB
  rw [tsum_bool] at hδ_sum
  calc
    edist (compactTranslate L b) (compactTranslate K a) ≤ edist L K + edist b a :=
      edist_compactTranslate_le L K b a
    _ < δ₀ + δ₀ := ENNReal.add_lt_add hLB.1 hLB.2
    _ ≤ δ false + δ true := add_le_add (min_le_left _ _) (min_le_right _ _)
    _ < ε := hδ_sum

end CompactTranslateOps

section CompactAffineOps

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Affine image `A '' K + b` of a compact set `K : Compacts E` under a continuous linear map
`A : E →L[ℝ] F` and offset `b : F`. -/
@[expose] def compactAffineMap (A : E →L[ℝ] F) (b : F) (K : Compacts E) : Compacts F :=
  compactTranslate (K.map A A.continuous) b

/-- Underlying set of `compactAffineMap A b K`. -/
@[simp, grind =]
theorem coe_compactAffineMap (A : E →L[ℝ] F) (b : F) (K : Compacts E) :
    (compactAffineMap A b K : Set F) = (fun x ↦ A x + b) '' (K : Set E) := by
  ext y
  simp [compactAffineMap, compactTranslate, image_image]

/-- Continuity of `compactAffineMap A b : Compacts E → Compacts F` in the Hausdorff
extended metric topology. -/
theorem continuous_compactAffineMap (A : E →L[ℝ] F) (b : F) :
    Continuous (compactAffineMap A b) := by
  have hmap : Continuous (Compacts.map A A.continuous) :=
    A.uniformContinuous.compacts_map.continuous
  change Continuous fun K : Compacts E ↦ compactTranslate (K.map A A.continuous) b
  exact continuous_compactTranslate.comp (hmap.prodMk continuous_const)

end CompactAffineOps

section ContinuousImages

/-- Continuous image `f(X)` of a compact set `K : Compacts α` (`paper.tex` lines 152--156,
valid on `Compacts` rather than general `Closeds`). -/
@[expose] def compactImage {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (hf : Continuous f) (K : Compacts α) : Compacts β :=
  K.map f hf

/-- Underlying set of `compactImage f hf K`. -/
@[simp, grind =]
theorem coe_compactImage {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (hf : Continuous f) (K : Compacts α) :
    (compactImage f hf K : Set β) = f '' (K : Set α) := rfl

/-- Continuity of `compactImage f hf : Compacts α → Compacts β` in the Vietoris topology. -/
theorem continuous_compactImage {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (hf : Continuous f) : Continuous (compactImage f hf) :=
  hf.compacts_map

/-- Counterexample for Section 2.1 (`paper.tex` line 156): a continuous map need not map closed
sets (`Closeds`) to closed sets; `f(x) = exp(x)` maps `⊤ : Closeds (StateSpace 1)` to an
open positive ray whose closure contains `0`. -/
theorem closedsImage_exp_not_closed :
    let f : StateSpace 1 → StateSpace 1 := fun x ↦ WithLp.toLp 2 ![Real.exp (x 0)]
    Continuous f ∧
      ¬ IsClosed (f '' ((⊤ : Closeds (StateSpace 1)) : Set (StateSpace 1))) := by
  intro f
  have hf_cont : Continuous f := by
    refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)) ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    exact Real.continuous_exp.comp ((EuclideanSpace.proj (0 : Fin 1)).continuous)
  refine ⟨hf_cont, fun hclosed ↦ ?_⟩
  have hmem0 : (0 : StateSpace 1) ∈ closure (f '' ((⊤ : Closeds (StateSpace 1)) : Set _)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    let x : StateSpace 1 := WithLp.toLp 2 ![-(n : ℝ) - 1]
    refine ⟨f x, ⟨x, trivial, rfl⟩, ?_⟩
    have hnorm : ‖(0 : StateSpace 1) - f x‖ = Real.exp (-(n : ℝ) - 1) := by
      rw [zero_sub, norm_neg, EuclideanSpace.norm_eq]
      simp [f, x, Real.sqrt_sq (Real.exp_pos _).le]
    rw [dist_eq_norm, hnorm]
    have hlt : Real.exp (-(n : ℝ) - 1) < (1 : ℝ) / (n + 1 : ℝ) := by
      have hexp := Real.add_one_le_exp ((n : ℝ) + 1)
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc Real.exp (-(n : ℝ) - 1) = (Real.exp ((n : ℝ) + 1))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
        _ < ((n : ℝ) + 1)⁻¹ := by
          rw [inv_lt_inv₀ (Real.exp_pos _) hpos]
          linarith
        _ = 1 / ((n : ℝ) + 1) := (one_div _).symm
    exact hlt.trans (by simpa using hn)
  rw [hclosed.closure_eq] at hmem0
  rcases hmem0 with ⟨x, _, hx0⟩
  have h0 : (f x) 0 = (0 : StateSpace 1) 0 := congrArg (fun v : StateSpace 1 ↦ v 0) hx0
  simp [f] at h0

end ContinuousImages

/-! ### Section 2.2: Canonical expectation and deviation functions -/

section ExpectationAndDeviation

/-- Canonical expectation map `E : Compacts (StateSpace n) → StateSpace n` (Section 2.2),
defined on nonempty compact sets as the Euclidean circumcenter
`Metric.circumcenter` (which is continuous, translation-equivariant, and lies in `convexHull ℝ K`)
and extended by `0` on `⊥`. -/
noncomputable def compactExpectation {n : ℕ} (K : Compacts (StateSpace n)) : StateSpace n := by
  classical
  exact if h : (K : Set (StateSpace n)).Nonempty then
    Metric.circumcenter h K.isCompact.isBounded
  else
    0

/-- Expectation of a nonempty compact set equals its Euclidean circumcenter. -/
theorem compactExpectation_of_nonempty {n : ℕ} {K : Compacts (StateSpace n)}
    (hK : (K : Set (StateSpace n)).Nonempty) :
    compactExpectation K = Metric.circumcenter hK K.isCompact.isBounded := by
  classical
  unfold compactExpectation
  split_ifs
  rfl

/-- Expectation of the empty compact set `⊥` is `0`. -/
@[simp, grind =]
theorem compactExpectation_bot (n : ℕ) :
    compactExpectation (⊥ : Compacts (StateSpace n)) = 0 := by
  classical
  unfold compactExpectation
  split_ifs with h
  · exact False.elim (by simp at h)
  · rfl

/-- Expectation of a singleton `{x}` is `x`. -/
@[simp, grind =]
theorem compactExpectation_singleton {n : ℕ} (x : StateSpace n) :
    compactExpectation ({x} : Compacts (StateSpace n)) = x := by
  have hne : (({x} : Compacts (StateSpace n)) : Set (StateSpace n)).Nonempty := singleton_nonempty x
  rw [compactExpectation_of_nonempty hne]
  symm
  refine Metric.eq_circumcenter_of_isCircumcenter hne
    ({x} : Compacts (StateSpace n)).isCompact.isBounded ?_
  rw [Metric.isCircumcenter_iff]
  intro y
  have h0 : Metric.circumradius (({x} : Compacts (StateSpace n)) : Set (StateSpace n)) x = 0 := by
    change Metric.circumradius ({x} : Set (StateSpace n)) x = 0
    simp
  rw [h0]
  exact Metric.circumradius_nonneg _ y

/-- For every nonempty compact set `K`, `compactExpectation K` belongs to `convexHull ℝ K`. -/
theorem compactExpectation_mem_convexHull {n : ℕ} {K : Compacts (StateSpace n)}
    (hK : (K : Set (StateSpace n)).Nonempty) :
    compactExpectation K ∈ convexHull ℝ (K : Set (StateSpace n)) := by
  rw [compactExpectation_of_nonempty hK]
  have hmem := Metric.circumcenter_mem_closure_convexHull hK K.isCompact.isBounded
  rwa [(K.isCompact.convexHull).isClosed.closure_eq] at hmem

/-- Translation equivariance of `compactExpectation`: `E(K + a) = E(K) + a` for nonempty `K`. -/
theorem compactExpectation_compactTranslate {n : ℕ} {K : Compacts (StateSpace n)}
    (hK : (K : Set (StateSpace n)).Nonempty) (a : StateSpace n) :
    compactExpectation (compactTranslate K a) = compactExpectation K + a := by
  have hKa : (compactTranslate K a : Set (StateSpace n)).Nonempty := hK.image _
  rw [compactExpectation_of_nonempty hKa, compactExpectation_of_nonempty hK]
  symm
  refine Metric.eq_circumcenter_of_isCircumcenter hKa (compactTranslate K a).isCompact.isBounded ?_
  rw [Metric.isCircumcenter_iff]
  intro y
  have hrad : ∀ z : StateSpace n,
      Metric.circumradius (compactTranslate K a : Set (StateSpace n)) (z + a) =
        Metric.circumradius (K : Set (StateSpace n)) z := by
    intro z
    simp only [Metric.circumradius_def, coe_compactTranslate]
    congr 1
    ext r
    simp only [mem_image, exists_exists_and_eq_and, dist_add_right]
  have hy : y = (y - a) + a := (sub_add_cancel y a).symm
  rw [hrad (Metric.circumcenter hK K.isCompact.isBounded), hy, hrad (y - a)]
  exact Metric.isCircumcenter_iff.mp
    (Metric.isCircumcenter_circumcenter hK K.isCompact.isBounded) (y - a)

/-- Continuity of `compactExpectation` on `Compacts (StateSpace n)`. -/
theorem continuous_compactExpectation (n : ℕ) :
    Continuous (compactExpectation (n := n)) := by
  classical
  rw [EMetric.continuous_iff]
  intro K ε hε
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal ε₀ < ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
    · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' hne), ?_⟩
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_toReal hne,
        ENNReal.ofReal_ofNat]
      exact ENNReal.half_lt_self hε.ne' hne
  by_cases hK : (K : Set (StateSpace n)).Nonempty
  · have hKbdd : Bornology.IsBounded (K : Set (StateSpace n)) := K.isCompact.isBounded
    let rK := Metric.circumradius (K : Set (StateSpace n)) (Metric.circumcenter hK hKbdd)
    let δ := min 1 (ε₀ ^ 2 / (4 * rK + 5))
    have hrK_nonneg : 0 ≤ rK := Metric.circumradius_nonneg _ _
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (sq_pos_of_pos hε₀_pos) (by linarith))
    refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ_pos, fun L hLK ↦ ?_⟩
    have hL : (L : Set (StateSpace n)).Nonempty := by
      by_contra hL_empty
      rw [not_nonempty_iff_eq_empty] at hL_empty
      rw [Compacts.edist_eq, hausdorffEDist_comm, hL_empty, hausdorffEDist_empty hK] at hLK
      exact not_lt_of_ge le_top (hLK.trans ENNReal.ofReal_lt_top)
    have hLbdd : Bornology.IsBounded (L : Set (StateSpace n)) := L.isCompact.isBounded
    let A : NonemptyCompacts (StateSpace n) := ⟨K, hK⟩
    let B : NonemptyCompacts (StateSpace n) := ⟨L, hL⟩
    have hdist_lt : dist B A < δ := by
      have hB_edist : edist B A < ENNReal.ofReal δ := hLK
      rw [edist_dist] at hB_edist
      exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp hB_edist
    let cA := Metric.circumcenter hK hKbdd
    let cB := Metric.circumcenter hL hLbdd
    have hB_in_A : ∀ b ∈ (L : Set (StateSpace n)), dist b cA ≤ rK + dist B A := by
      intro b hb
      obtain ⟨a, ha, hab⟩ := K.isCompact.exists_infDist_eq_dist hK b
      have h1 : dist b a ≤ dist B A := by
        rw [← hab]
        exact Metric.infDist_le_hausdorffDist_of_mem hb (edist_ne_top B A)
      have h2 : dist a cA ≤ rK := by
        rw [dist_comm]
        exact Metric.dist_le_circumradius hKbdd ha cA
      linarith [dist_triangle b a cA]
    have hA_in_B : ∀ a ∈ (K : Set (StateSpace n)), dist a cB ≤
        Metric.circumradius (L : Set (StateSpace n)) cB + dist B A := by
      intro a ha
      obtain ⟨b, hb, hab⟩ := L.isCompact.exists_infDist_eq_dist hL a
      have h1 : dist a b ≤ dist B A := by
        rw [← hab, dist_comm B A]
        exact Metric.infDist_le_hausdorffDist_of_mem ha (edist_ne_top A B)
      have h2 : dist b cB ≤ Metric.circumradius (L : Set (StateSpace n)) cB := by
        rw [dist_comm]
        exact Metric.dist_le_circumradius hLbdd hb cB
      linarith [dist_triangle a b cB]
    have hrB_le : Metric.circumradius (L : Set (StateSpace n)) cB ≤ rK + dist B A := by
      calc
        Metric.circumradius (L : Set (StateSpace n)) cB ≤
            Metric.circumradius (L : Set (StateSpace n)) cA :=
          Metric.isCircumcenter_iff.mp (Metric.isCircumcenter_circumcenter hL hLbdd) cA
        _ ≤ rK + dist B A :=
          Metric.circumradius_le hL fun b hb ↦ by rw [dist_comm]; exact hB_in_A b hb
    have hrA_cB : Metric.circumradius (K : Set (StateSpace n)) cB ≤ rK + 2 * dist B A := by
      have h := Metric.circumradius_le hK fun a ha ↦ by rw [dist_comm]; exact hA_in_B a ha
      linarith
    have hsq := Metric.circumradius_circumcenter_sq_add_dist_sq_le hK hKbdd cB
    have hdist_le1 : dist B A ≤ 1 := (le_of_lt hdist_lt).trans (min_le_left _ _)
    have hdiff_sq : dist cB cA ^ 2 ≤ (4 * rK + 4) * dist B A := by
      dsimp only [rK, cA] at hsq hrA_cB hrK_nonneg ⊢
      have hr_cb : 0 ≤ Metric.circumradius (K : Set (StateSpace n)) cB :=
        Metric.circumradius_nonneg _ _
      have hd : 0 ≤ dist B A := dist_nonneg
      nlinarith
    have hdiff_lt : dist cB cA ^ 2 < ε₀ ^ 2 := by
      have hmul : (4 * rK + 4) * dist B A ≤ (4 * rK + 4) * δ :=
        mul_le_mul_of_nonneg_left (le_of_lt hdist_lt) (by linarith)
      have hδ2 : δ ≤ ε₀ ^ 2 / (4 * rK + 5) := min_le_right _ _
      have hden : (0 : ℝ) < 4 * rK + 5 := by linarith
      have hbound : (4 * rK + 4) * δ < ε₀ ^ 2 := by
        calc
          (4 * rK + 4) * δ ≤ (4 * rK + 4) * (ε₀ ^ 2 / (4 * rK + 5)) :=
            mul_le_mul_of_nonneg_left hδ2 (by linarith)
          _ < (4 * rK + 5) * (ε₀ ^ 2 / (4 * rK + 5)) := by
            gcongr
            linarith
          _ = ε₀ ^ 2 := mul_div_cancel₀ _ (ne_of_gt hden)
      linarith
    have hres : dist cB cA < ε₀ := by nlinarith [dist_nonneg (x := cB) (y := cA)]
    have hvalL : compactExpectation L = cB := compactExpectation_of_nonempty hL
    have hvalK : compactExpectation K = cA := compactExpectation_of_nonempty hK
    rw [hvalL, hvalK, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hε₀_pos).mpr hres |>.trans hε₀_le
  · rw [not_nonempty_iff_eq_empty] at hK
    have hKbot : K = ⊥ := Compacts.ext hK
    refine ⟨1, zero_lt_one, fun L hLK ↦ ?_⟩
    have hLbot : L = ⊥ := by
      by_contra hLne
      have hL : (L : Set (StateSpace n)).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro hemp
        exact hLne (Compacts.ext hemp)
      rw [hKbot, Compacts.edist_eq] at hLK
      change hausdorffEDist (L : Set (StateSpace n)) ∅ < 1 at hLK
      rw [hausdorffEDist_empty hL] at hLK
      exact not_lt_of_ge le_top (hLK.trans ENNReal.one_lt_top)
    rw [hKbot, hLbot, edist_self]
    exact hε

/-- Axiom system for a deviation function `D : Compacts (StateSpace n) → ℝ`
(Section 2.2). -/
structure IsDeviationFun {n : ℕ} (D : Compacts (StateSpace n) → ℝ) : Prop where
  /-- `D` is continuous with respect to the Vietoris/Hausdorff topology on
  `Compacts (StateSpace n)`. -/
  continuous : Continuous D
  /-- Non-negativity: `D(X) ≥ 0`. -/
  nonneg : ∀ K : Compacts (StateSpace n), 0 ≤ D K
  /-- Positive definiteness on nonempty sets: `D(X) = 0 ↔ X = {E(X)}`. -/
  eq_zero_iff : ∀ K : Compacts (StateSpace n), (K : Set (StateSpace n)).Nonempty →
    (D K = 0 ↔ K = {compactExpectation K})
  /-- Centering / translation invariance: `D(X - E(X)) = D(X)`. -/
  translation_invariant : ∀ K : Compacts (StateSpace n), (K : Set (StateSpace n)).Nonempty →
    D (compactTranslate K (-compactExpectation K)) = D K
  /-- Monotonicity under learning intersections: `D(X ∩ Y) ≤ D(X)`. -/
  antitone_inf : ∀ K L : Compacts (StateSpace n), D (K ⊓ L) ≤ D K
  /-- Radial unboundedness on centered sets. -/
  radially_unbounded : ∀ R : ℝ,
    Bornology.IsBounded {K : NonemptyCompacts (StateSpace n) | 0 ∈ K ∧ D K.toCompacts ≤ R}

/-- The Euclidean diameter `K ↦ Metric.diam (K : Set (StateSpace n))` is a deviation function
on `Compacts (StateSpace n)`. -/
theorem isDeviationFun_diam (n : ℕ) :
    IsDeviationFun (fun K : Compacts (StateSpace n) ↦ Metric.diam (K : Set (StateSpace n))) where
  continuous := by
    rw [EMetric.continuous_iff]
    intro K ε hε
    obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal ε₀ < ε := by
      rcases eq_or_ne ε ⊤ with rfl | hne
      · exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
      · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' hne), ?_⟩
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_toReal hne,
          ENNReal.ofReal_ofNat]
        exact ENNReal.half_lt_self hε.ne' hne
    by_cases hK : (K : Set (StateSpace n)).Nonempty
    · refine ⟨ENNReal.ofReal (ε₀ / 3), ENNReal.ofReal_pos.mpr (by linarith), fun L hLK ↦ ?_⟩
      have hL : (L : Set (StateSpace n)).Nonempty := by
        by_contra hL_empty
        rw [not_nonempty_iff_eq_empty] at hL_empty
        rw [Compacts.edist_eq, hausdorffEDist_comm, hL_empty, hausdorffEDist_empty hK] at hLK
        exact not_lt_of_ge le_top (hLK.trans ENNReal.ofReal_lt_top)
      let A : NonemptyCompacts (StateSpace n) := ⟨K, hK⟩
      let B : NonemptyCompacts (StateSpace n) := ⟨L, hL⟩
      have hdist_lt : dist B A < ε₀ / 3 := by
        have hB_edist : edist B A < ENNReal.ofReal (ε₀ / 3) := hLK
        rw [edist_dist] at hB_edist
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hB_edist
      have hAB_le : Metric.diam (K : Set (StateSpace n)) ≤
          Metric.diam (L : Set (StateSpace n)) + 2 * dist B A := by
        refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
        obtain ⟨x', hx', hxx'⟩ := L.isCompact.exists_infDist_eq_dist hL x
        obtain ⟨y', hy', hyy'⟩ := L.isCompact.exists_infDist_eq_dist hL y
        have h1 : dist x x' ≤ dist B A := by
          rw [← hxx', dist_comm B A]
          exact Metric.infDist_le_hausdorffDist_of_mem hx (edist_ne_top A B)
        have h2 : dist y y' ≤ dist B A := by
          rw [← hyy', dist_comm B A]
          exact Metric.infDist_le_hausdorffDist_of_mem hy (edist_ne_top A B)
        have h3 : dist x' y' ≤ Metric.diam (L : Set (StateSpace n)) :=
          Metric.dist_le_diam_of_mem L.isCompact.isBounded hx' hy'
        linarith [dist_triangle4 x x' y' y, dist_comm y' y]
      have hBA_le : Metric.diam (L : Set (StateSpace n)) ≤
          Metric.diam (K : Set (StateSpace n)) + 2 * dist B A := by
        refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
        obtain ⟨x', hx', hxx'⟩ := K.isCompact.exists_infDist_eq_dist hK x
        obtain ⟨y', hy', hyy'⟩ := K.isCompact.exists_infDist_eq_dist hK y
        have h1 : dist x x' ≤ dist B A := by
          rw [← hxx']
          exact Metric.infDist_le_hausdorffDist_of_mem hx (edist_ne_top B A)
        have h2 : dist y y' ≤ dist B A := by
          rw [← hyy']
          exact Metric.infDist_le_hausdorffDist_of_mem hy (edist_ne_top B A)
        have h3 : dist x' y' ≤ Metric.diam (K : Set (StateSpace n)) :=
          Metric.dist_le_diam_of_mem K.isCompact.isBounded hx' hy'
        linarith [dist_triangle4 x x' y' y, dist_comm y' y]
      rw [edist_dist, Real.dist_eq]
      have h_abs : |Metric.diam (L : Set (StateSpace n)) -
          Metric.diam (K : Set (StateSpace n))| < ε₀ := by
        rw [abs_lt]
        constructor <;> linarith
      exact (ENNReal.ofReal_lt_ofReal_iff hε₀_pos).mpr h_abs |>.trans hε₀_le
    · rw [not_nonempty_iff_eq_empty] at hK
      have hKbot : K = ⊥ := Compacts.ext hK
      refine ⟨1, zero_lt_one, fun L hLK ↦ ?_⟩
      have hLbot : L = ⊥ := by
        by_contra hLne
        have hL : (L : Set (StateSpace n)).Nonempty := by
          rw [nonempty_iff_ne_empty]
          intro hemp
          exact hLne (Compacts.ext hemp)
        rw [hKbot, Compacts.edist_eq] at hLK
        change hausdorffEDist (L : Set (StateSpace n)) ∅ < 1 at hLK
        rw [hausdorffEDist_empty hL] at hLK
        exact not_lt_of_ge le_top (hLK.trans ENNReal.one_lt_top)
      rw [hKbot, hLbot, edist_self]
      exact hε
  nonneg _ := Metric.diam_nonneg
  eq_zero_iff K hK := by
    constructor
    · intro hdiam
      have hsub : (K : Set (StateSpace n)).Subsingleton := by
        intro x hx y hy
        have hle : dist x y ≤ 0 :=
          hdiam ▸ Metric.dist_le_diam_of_mem K.isCompact.isBounded hx hy
        exact dist_le_zero.mp hle
      let x := hK.choose
      have hx : (K : Set (StateSpace n)) = {x} := hsub.eq_singleton_of_mem hK.choose_spec
      have hKx : K = {x} := Compacts.ext hx
      rw [hKx, compactExpectation_singleton]
    · intro hK_eq
      rw [hK_eq]
      change Metric.diam ({compactExpectation K} : Set (StateSpace n)) = 0
      simp
  translation_invariant K _ := by
    change Metric.diam ((· + -compactExpectation K) '' (K : Set (StateSpace n))) =
      Metric.diam (K : Set (StateSpace n))
    exact (isometry_add_right (-compactExpectation K)).diam_image (K : Set (StateSpace n))
  antitone_inf K L := Metric.diam_mono Set.inter_subset_left K.isCompact.isBounded
  radially_unbounded R := by
    rw [Metric.isBounded_iff]
    refine ⟨max (2 * R) 0, fun K hK L hL ↦ ?_⟩
    have hKR : Metric.diam (K : Set (StateSpace n)) ≤ R := hK.2
    have hLR : Metric.diam (L : Set (StateSpace n)) ≤ R := hL.2
    have h0K : (0 : StateSpace n) ∈ (K : Set (StateSpace n)) := hK.1
    have h0L : (0 : StateSpace n) ∈ (L : Set (StateSpace n)) := hL.1
    change Metric.hausdorffDist (K : Set (StateSpace n)) (L : Set (StateSpace n)) ≤ max (2 * R) 0
    have hKL_edist : Metric.hausdorffEDist (K : Set (StateSpace n)) (L : Set (StateSpace n)) ≤
        ENNReal.ofReal (max (2 * R) 0) := by
      refine hausdorffEDist_le_of_mem_edist ?_ ?_
      · intro x hx
        refine ⟨0, h0L, ?_⟩
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        have hxR : dist x 0 ≤ R :=
          (Metric.dist_le_diam_of_mem K.isCompact.isBounded hx h0K).trans hKR
        have hR0 : 0 ≤ R := Metric.diam_nonneg.trans hKR
        linarith [le_max_left (2 * R) 0]
      · intro y hy
        refine ⟨0, h0K, ?_⟩
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        have hyR : dist y 0 ≤ R :=
          (Metric.dist_le_diam_of_mem L.isCompact.isBounded hy h0L).trans hLR
        have hR0 : 0 ≤ R := Metric.diam_nonneg.trans hLR
        linarith [le_max_left (2 * R) 0]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hKL_edist).trans
      (ENNReal.toReal_ofReal (le_max_right _ _)).le

/-- Counterexample for Section 2.2: the unnormalized Lebesgue
integral `E(X) = ∫ x in X, x` vanishes on singletons `{1}` (so `diam {1} = 0` while
`{1} ≠ {E {1}}`) and fails translation equivariance `E(X + 1) = E(X) + 1` on `{1}`. -/
theorem lebesgueExpectation_singleton_counterexample :
    let E : Set ℝ → ℝ := fun X ↦ ∫ x in X, x ∂MeasureTheory.volume
    E ({1} : Set ℝ) = 0 ∧ Metric.diam ({1} : Set ℝ) = 0 ∧ ({1} : Set ℝ) ≠ {E ({1} : Set ℝ)} ∧
      E ((· + 1) '' ({1} : Set ℝ)) ≠ E ({1} : Set ℝ) + 1 := by
  intro E
  have hE1 : E ({1} : Set ℝ) = 0 := by
    simp [E]
  have hE2 : E ((· + 1) '' ({1} : Set ℝ)) = 0 := by
    have himg : (· + (1 : ℝ)) '' ({1} : Set ℝ) = {2} := by ext x; simp; norm_num
    rw [himg]
    simp [E]
  refine ⟨hE1, Metric.diam_singleton, ?_, ?_⟩
  · rw [hE1]
    intro h
    have h1 : (1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := h ▸ mem_singleton 1
    norm_num at h1
  · rw [hE1, hE2]
    norm_num

/-- Positive similarity and orthogonal equivariance of `compactExpectation`: for `0 ≤ c`,
linear isometry `U`, and translation `b`, `E(c • U K + b) = c • U (E K) + b`. -/
theorem compactExpectation_similarity {n : ℕ} {K : Compacts (StateSpace n)}
    (hK : (K : Set (StateSpace n)).Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (U : StateSpace n →ₗᵢ[ℝ] StateSpace n) (b : StateSpace n) :
    compactExpectation
        (compactAffineMap ((c • (U : StateSpace n →ₗ[ℝ] StateSpace n)).toContinuousLinearMap)
          b K) =
      c • U (compactExpectation K) + b := by
  let A : StateSpace n →L[ℝ] StateSpace n :=
    (c • (U : StateSpace n →ₗ[ℝ] StateSpace n)).toContinuousLinearMap
  have hAK : (compactAffineMap A b K : Set (StateSpace n)).Nonempty := by
    rw [coe_compactAffineMap]
    exact hK.image _
  rw [compactExpectation_of_nonempty hAK, compactExpectation_of_nonempty hK]
  rcases hc.eq_or_lt with rfl | hcpos
  · have hbot_eq : (compactAffineMap A b K : Set (StateSpace n)) = {b} := by
      ext y
      simp only [coe_compactAffineMap, mem_image, mem_singleton_iff]
      refine ⟨fun ⟨_, _, hy⟩ ↦ ?_, fun hy ↦ ⟨hK.choose, hK.choose_spec, ?_⟩⟩
      · simpa [A] using hy.symm
      · subst hy
        simp [A]
    have hKeq : compactAffineMap A b K = {b} := Compacts.ext hbot_eq
    have hc_eq : Metric.circumcenter hAK (compactAffineMap A b K).isCompact.isBounded =
        compactExpectation ({b} : Compacts (StateSpace n)) := by
      rw [← hKeq, compactExpectation_of_nonempty hAK]
    rw [hc_eq, compactExpectation_singleton, zero_smul, zero_add]
  · symm
    refine Metric.eq_circumcenter_of_isCircumcenter hAK (compactAffineMap A b K).isCompact.isBounded
      ?_
    rw [Metric.isCircumcenter_iff]
    intro y
    let Uiso : StateSpace n ≃ₗᵢ[ℝ] StateSpace n := U.toLinearIsometryEquiv rfl
    have hUiso_apply : ∀ z : StateSpace n, Uiso z = U z := fun _ ↦ rfl
    have hrad : ∀ z : StateSpace n,
        Metric.circumradius (compactAffineMap A b K : Set (StateSpace n)) (c • U z + b) =
          c * Metric.circumradius (K : Set (StateSpace n)) z := by
      intro z
      rw [Metric.circumradius_def, Metric.circumradius_def, coe_compactAffineMap]
      have himg : dist (c • U z + b) '' ((fun x ↦ A x + b) '' (K : Set (StateSpace n))) =
          (c * ·) '' (dist z '' (K : Set (StateSpace n))) := by
        ext r
        simp only [mem_image, exists_exists_and_eq_and]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨x, hx, ?_⟩
          rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm]
          have hAx : A x = c • U x := rfl
          have hsub : (c • U x + b) - (c • U z + b) = c • U (x - z) := by
            rw [add_sub_add_right_eq_sub, ← smul_sub, map_sub]
          rw [hAx, hsub, norm_smul, Real.norm_of_nonneg hcpos.le, U.norm_map]
        · rintro ⟨x, hx, rfl⟩
          refine ⟨x, hx, ?_⟩
          rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm]
          have hAx : A x = c • U x := rfl
          have hsub : (c • U x + b) - (c • U z + b) = c • U (x - z) := by
            rw [add_sub_add_right_eq_sub, ← smul_sub, map_sub]
          rw [hAx, hsub, norm_smul, Real.norm_of_nonneg hcpos.le, U.norm_map]
      rw [himg]
      exact Real.sSup_smul_of_nonneg hcpos.le _
    let z₀ : StateSpace n := Uiso.symm (c⁻¹ • (y - b))
    have hy_eq : y = c • U z₀ + b := by
      dsimp only [z₀]
      rw [← hUiso_apply, LinearIsometryEquiv.apply_symm_apply, smul_smul,
        mul_inv_cancel₀ hcpos.ne', one_smul, sub_add_cancel]
    rw [hrad _, hy_eq, hrad z₀]
    exact mul_le_mul_of_nonneg_left
      (Metric.isCircumcenter_iff.mp
        (Metric.isCircumcenter_circumcenter hK K.isCompact.isBounded) z₀) hcpos.le

/-- Counterexample showing why `IsDeviationFun.radially_unbounded` requires centering (`0 ∈ K`):
without centering, the zero-diameter sublevel set `{K | diam K ≤ 0}` is unbounded in
`NonemptyCompacts (StateSpace 1)`. -/
theorem diam_sublevel_not_bounded :
    ¬ Bornology.IsBounded
      {K : NonemptyCompacts (StateSpace 1) |
        Metric.diam (K.toCompacts : Set (StateSpace 1)) ≤ 0} := by
  intro hbdd
  rw [Metric.isBounded_iff] at hbdd
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨k, hk⟩ := exists_nat_gt R
  let K₀ : NonemptyCompacts (StateSpace 1) :=
    ⟨{(0 : StateSpace 1)}, singleton_nonempty _⟩
  let Kk : NonemptyCompacts (StateSpace 1) :=
    ⟨{WithLp.toLp 2 ![(k : ℝ)]}, singleton_nonempty _⟩
  have h0_mem : K₀ ∈ {K : NonemptyCompacts (StateSpace 1) |
      Metric.diam (K.toCompacts : Set (StateSpace 1)) ≤ 0} := by
    change Metric.diam ({(0 : StateSpace 1)} : Set (StateSpace 1)) ≤ 0
    simp
  have hk_mem : Kk ∈ {K : NonemptyCompacts (StateSpace 1) |
      Metric.diam (K.toCompacts : Set (StateSpace 1)) ≤ 0} := by
    change Metric.diam ({WithLp.toLp 2 ![(k : ℝ)]} : Set (StateSpace 1)) ≤ 0
    simp
  have hdist_le : dist K₀ Kk ≤ R := hR h0_mem hk_mem
  have hdist_eq : dist K₀ Kk = (k : ℝ) := by
    change Metric.hausdorffDist ({(0 : StateSpace 1)} : Set (StateSpace 1))
      ({WithLp.toLp 2 ![(k : ℝ)]} : Set (StateSpace 1)) = k
    rw [Metric.hausdorffDist_singleton, dist_zero_left, EuclideanSpace.norm_eq]
    simp
  linarith

/-- Counterexample for Section 2.2 (`paper.tex` line 188): the unnormalized Lebesgue integral
`E(X) = ∫_X x dx` fails linear scaling equivariance `E(A X) = A E(X)` on `X = [0, 1]` and
`A = 4` (since `4 * ∫_[0,1] x ≤ 4` whereas `∫_[0,4] y ≥ 5`). -/
theorem lebesgueExpectation_linear_counterexample :
    let E : Set ℝ → ℝ := fun X ↦ ∫ x in X, x ∂MeasureTheory.volume
    E ((4 * ·) '' Set.Icc (0 : ℝ) 1) ≠ 4 * E (Set.Icc (0 : ℝ) 1) := by
  intro E
  have himg : (4 * ·) '' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 4 := by
    ext y
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy0, hy4⟩
      exact ⟨y / 4, ⟨by linarith, by linarith⟩, by ring⟩
  have h_id_int : ∀ a b : ℝ,
      MeasureTheory.IntegrableOn (fun x : ℝ ↦ x) (Set.Icc a b) MeasureTheory.volume :=
    fun a b ↦ continuous_id.continuousOn.integrableOn_Icc
  have h_le : E (Set.Icc (0 : ℝ) 1) ≤ 1 := by
    dsimp only [E]
    have h1 : (∫ x in Set.Icc (0 : ℝ) 1, x ∂MeasureTheory.volume) ≤
        ∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂MeasureTheory.volume :=
      MeasureTheory.setIntegral_mono_on (h_id_int 0 1)
        (continuous_const.continuousOn.integrableOn_Icc) measurableSet_Icc
        fun x hx ↦ hx.2
    have hconst : (∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂MeasureTheory.volume) = 1 := by
      simp
    linarith
  have h_ge : 5 ≤ E (Set.Icc (0 : ℝ) 4) := by
    dsimp only [E]
    have h_union : Set.Icc (1 : ℝ) 2 ∪ Set.Ioc (2 : ℝ) 4 ⊆ Set.Icc (0 : ℝ) 4 := by
      intro x hx
      rcases hx with ⟨h1, h2⟩ | ⟨h2, h4⟩ <;> exact ⟨by linarith, by linarith⟩
    have h_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 4, 0 ≤ x := fun _ hx ↦ hx.1
    have h1 : (∫ x in Set.Icc (1 : ℝ) 2 ∪ Set.Ioc (2 : ℝ) 4, x ∂MeasureTheory.volume) ≤
        ∫ x in Set.Icc (0 : ℝ) 4, x ∂MeasureTheory.volume :=
      MeasureTheory.setIntegral_mono_set (h_id_int 0 4)
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc h_nonneg)
        (MeasureTheory.ae_of_all _ fun _ hx ↦ h_union hx)
    have h_split :
        (∫ x in Set.Icc (1 : ℝ) 2 ∪ Set.Ioc (2 : ℝ) 4, x ∂MeasureTheory.volume) =
          (∫ x in Set.Icc (1 : ℝ) 2, x ∂MeasureTheory.volume) +
            (∫ x in Set.Ioc (2 : ℝ) 4, x ∂MeasureTheory.volume) :=
      MeasureTheory.setIntegral_union
        (Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1)
        measurableSet_Ioc (h_id_int 1 2) ((h_id_int 2 4).mono_set Set.Ioc_subset_Icc_self)
    have h12 : (1 : ℝ) ≤ ∫ x in Set.Icc (1 : ℝ) 2, x ∂MeasureTheory.volume := by
      have hle := MeasureTheory.setIntegral_mono_on
        (continuous_const.continuousOn.integrableOn_Icc) (h_id_int 1 2) measurableSet_Icc
        fun x hx ↦ hx.1
      have hc : (∫ _ in Set.Icc (1 : ℝ) 2, (1 : ℝ) ∂MeasureTheory.volume) = 1 := by
        simp; norm_num
      linarith
    have h24 : (4 : ℝ) ≤ ∫ x in Set.Ioc (2 : ℝ) 4, x ∂MeasureTheory.volume := by
      have hle := MeasureTheory.setIntegral_mono_on
        (continuous_const.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        ((h_id_int 2 4).mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
        fun x hx ↦ hx.1.le
      have hc : (∫ _ in Set.Ioc (2 : ℝ) 4, (2 : ℝ) ∂MeasureTheory.volume) = 4 := by
        simp; norm_num
      linarith
    linarith
  rw [himg]
  linarith

/-- Counterexample for Section 2.2 (`paper.tex` line 188): `compactExpectation` fails general
linear equivariance `E(A K) = A E(K)` in dimension `n = 2`, taking `K = {(0,0), (2,0), (1,1)}`
and `A = diag(1, 2)` (`E(K) = (1, 0)` whereas `E(A K) ≠ (1, 0)`). -/
theorem compactExpectation_linear_counterexample :
    let p₀ : StateSpace 2 := WithLp.toLp 2 ![0, 0]
    let p₁ : StateSpace 2 := WithLp.toLp 2 ![2, 0]
    let p₂ : StateSpace 2 := WithLp.toLp 2 ![1, 1]
    let K : Compacts (StateSpace 2) := ⟨{p₀, p₁, p₂}, (isCompact_singleton.insert _).insert _⟩
    let A : StateSpace 2 →L[ℝ] StateSpace 2 :=
      (Matrix.of ![![(1 : ℝ), 0], ![0, 2]]).toEuclideanLin.toContinuousLinearMap
    compactExpectation (compactAffineMap A 0 K) ≠ A (compactExpectation K) := by
  intro p₀ p₁ p₂ K A
  have hKne : (K : Set (StateSpace 2)).Nonempty := ⟨p₀, by simp [K]⟩
  have hAKne : (compactAffineMap A 0 K : Set (StateSpace 2)).Nonempty := by
    rw [coe_compactAffineMap]
    exact hKne.image _
  let c₀ : StateSpace 2 := WithLp.toLp 2 ![1, 0]
  have hc₀_eq : compactExpectation K = c₀ := by
    rw [compactExpectation_of_nonempty hKne]
    symm
    refine Metric.eq_circumcenter_of_isCircumcenter hKne K.isCompact.isBounded ?_
    rw [Metric.isCircumcenter_iff]
    intro y
    have hrad_c₀ : Metric.circumradius (K : Set (StateSpace 2)) c₀ ≤ 1 := by
      rw [Metric.circumradius_le_iff hKne K.isCompact.isBounded]
      intro p hp
      have hp' : p = p₀ ∨ p = p₁ ∨ p = p₂ := by simpa [K] using hp
      rcases hp' with rfl | rfl | rfl
      · rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]
        simp [p₀, c₀, Fin.sum_univ_two]
      · rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]
        simp [p₁, c₀, Fin.sum_univ_two]; norm_num
      · rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]
        simp [p₂, c₀, Fin.sum_univ_two]
    have hrad_y : 1 ≤ Metric.circumradius (K : Set (StateSpace 2)) y := by
      have hp₀y : dist y p₀ ≤ Metric.circumradius (K : Set (StateSpace 2)) y :=
        Metric.dist_le_circumradius K.isCompact.isBounded (by simp [K]) y
      have hp₁y : dist y p₁ ≤ Metric.circumradius (K : Set (StateSpace 2)) y :=
        Metric.dist_le_circumradius K.isCompact.isBounded (by simp [K]) y
      have hp₀p₁ : dist p₀ p₁ = 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        simp [p₀, p₁, Fin.sum_univ_two]
      linarith [dist_triangle p₀ y p₁, dist_comm y p₀]
    exact hrad_c₀.trans hrad_y
  have hAc₀ : A (compactExpectation K) = c₀ := by
    rw [hc₀_eq]
    ext i
    fin_cases i <;> simp [A, c₀, Matrix.toEuclideanLin]
  rw [hAc₀, compactExpectation_of_nonempty hAKne]
  intro heq
  let q : StateSpace 2 := WithLp.toLp 2 ![1, 3 / 4]
  have hrad_q : Metric.circumradius (compactAffineMap A 0 K : Set (StateSpace 2)) q ≤ 5 / 4 := by
    rw [Metric.circumradius_le_iff hAKne (compactAffineMap A 0 K).isCompact.isBounded]
    intro y hy
    rw [coe_compactAffineMap] at hy
    rcases hy with ⟨p, hp, rfl⟩
    have hp' : p = p₀ ∨ p = p₁ ∨ p = p₂ := by simpa [K] using hp
    rcases hp' with rfl | rfl | rfl
    · have hd : dist q (A p₀ + 0) = √(1 + (3 / 4 : ℝ) ^ 2) := by
        rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]
        simp only [add_zero, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
          Fin.isValue]
        simp [A, p₀, q, Matrix.toEuclideanLin]
      rw [hd, Real.sqrt_le_iff]; constructor <;> norm_num
    · have hd : dist q (A p₁ + 0) = √((2 - 1 : ℝ) ^ 2 + (3 / 4 : ℝ) ^ 2) := by
        rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]
        simp only [add_zero, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
          Fin.isValue]
        simp [A, p₁, q, Matrix.toEuclideanLin]
      rw [hd, Real.sqrt_le_iff]; constructor <;> norm_num
    · have hd : dist q (A p₂ + 0) = √((2 - 3 / 4 : ℝ) ^ 2) := by
        rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]
        simp only [add_zero, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
          Fin.isValue]
        simp [A, p₂, q, Matrix.toEuclideanLin]
      rw [hd, Real.sqrt_le_iff]; constructor <;> norm_num
  have hrad_c : Metric.circumradius (compactAffineMap A 0 K : Set (StateSpace 2)) c₀ ≤ 5 / 4 := by
    rw [← heq]
    exact (Metric.isCircumcenter_iff.mp
      (Metric.isCircumcenter_circumcenter hAKne
        (compactAffineMap A 0 K).isCompact.isBounded) q).trans hrad_q
  have hap₂ : A p₂ + 0 ∈ (compactAffineMap A 0 K : Set (StateSpace 2)) := by
    rw [coe_compactAffineMap]
    exact ⟨p₂, by simp [K], rfl⟩
  have hdist_le : dist c₀ (A p₂ + 0) ≤ 5 / 4 :=
    (Metric.dist_le_circumradius (compactAffineMap A 0 K).isCompact.isBounded hap₂ c₀).trans
      hrad_c
  have hdist_eq : dist c₀ (A p₂ + 0) = 2 := by
    rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]
    simp [A, p₂, c₀, Matrix.toEuclideanLin, Fin.sum_univ_two]
  linarith

end ExpectationAndDeviation

end Papers.arxiv_2307_04146
