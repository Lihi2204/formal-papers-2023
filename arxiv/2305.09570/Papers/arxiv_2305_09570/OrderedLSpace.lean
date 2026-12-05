module

/- Source paper attribution (adapted work):
   Adapted from: Talat Nazir and Sergei Silvestrov, "Common end points of multivalued mappings
   in ordered metric spaces", arXiv:2305.09570 (v1), https://arxiv.org/abs/2305.09570v1.
   Copyright (c) 2023 Talat Nazir and Sergei Silvestrov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Topology.Order.FrechetLSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Fréchet $L$-Spaces, Ordered $L$-Spaces, and Ordered Metric Spaces

Section 1 order-theoretic and sequential convergence preliminaries for
`main.tex` (`arXiv:2305.09570v1`, lines 166–295), reusing
`PaperLib.Topology.Order.FrechetLSpace` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Comparable pairs** (`IsComparablePair`, `comparablePairs`): the relation
   $x \preceq y \text{ or } y \preceq x$ and the set
   $X_\preceq = \{(x, y) \in X \times X : x \preceq y \text{ or } y \preceq x\}$, together with
   symmetry, reflexivity, order-dual invariance, and comparability along monotone and antitone
   sequences.
2. **Fréchet $L$-spaces and ordered $L$-spaces** (`FrechetLSpace`, `SeqTendsto`,
   `frechetLSpaceOfMetric`, `IsOrderedLSpace`, `IsOrderedLDownSpace`, `IsOrderedLUpSpace`,
   `IsOrderedLDownMetricSpace`, `IsOrderedLUpMetricSpace`): 1-to-1 recalls of
   `PaperLib.Topology.Order.FrechetLSpace` declarations (`\label{DefinNazSe:2.}`–
   `\label{DefinNazSe:4.}`).
3. **Separating examples**:
   - `\label{ExamNazSe:1.}`: `EuclideanSpace ℝ (Fin 2)` with coordinatewise order
     (`isOrderedLSpace_euclideanFinTwo`, `isOrderedLDownSpace_euclideanFinTwo`,
     `isOrderedLUpSpace_euclideanFinTwo`, `instIsOrderedLDownMetricSpaceEuclideanFinTwo`,
     `instIsOrderedLUpMetricSpaceEuclideanFinTwo`).
   - `\label{ExampNazSe:2.}`: $X = \{1, 2, \dots\}$ (`posNatFrechetLSpace`), an ordered
     $L_\downarrow$-space that is neither an ordered $L$-space nor an ordered $L_\uparrow$-space.
   - `\label{ExampNazSe:3.}`: $X = \{-1, -2, \dots\}$ (`negIntFrechetLSpace`), an ordered
     $L_\uparrow$-space that is neither an ordered $L$-space nor an ordered $L_\downarrow$-space.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_09570

/-! ### Comparable Pairs -/

section ComparablePairs

section LE
variable {X : Type*} [LE X]

/-- Two elements $x, y \in X$ form a comparable pair if $x \le y$ or $y \le x$. -/
def IsComparablePair (x y : X) : Prop := x ≤ y ∨ y ≤ x

/-- Definitional equality for `IsComparablePair`. -/
lemma isComparablePair_def (x y : X) : IsComparablePair x y = (x ≤ y ∨ y ≤ x) := by rfl

/-- Characterization of `IsComparablePair`. -/
@[grind =]
lemma isComparablePair_iff {x y : X} : IsComparablePair x y ↔ x ≤ y ∨ y ≤ x := by
  rw [isComparablePair_def]

/-- The set $X_\preceq = \{(x, y) \in X \times X : x \le y \text{ or } y \le x\}$ of comparable
pairs in $X$. -/
def comparablePairs (X : Type*) [LE X] : Set (X × X) := {p | IsComparablePair p.1 p.2}

/-- Definitional equality for `comparablePairs`. -/
lemma comparablePairs_def (X : Type*) [LE X] :
    comparablePairs X = {p | IsComparablePair p.1 p.2} := by rfl

/-- Membership characterization for `comparablePairs`. -/
@[simp, grind =]
lemma mem_comparablePairs_iff {p : X × X} :
    p ∈ comparablePairs X ↔ IsComparablePair p.1 p.2 := by
  rw [comparablePairs_def, Set.mem_ofPred_eq]

/-- Comparability of a pair is symmetric. -/
theorem IsComparablePair.symm {x y : X} (h : IsComparablePair x y) : IsComparablePair y x :=
  isComparablePair_iff.mpr (Or.symm (isComparablePair_iff.mp h))

/-- Symmetry equivalence for `IsComparablePair`. -/
theorem isComparablePair_comm {x y : X} : IsComparablePair x y ↔ IsComparablePair y x :=
  ⟨IsComparablePair.symm, IsComparablePair.symm⟩

/-- If $x \le y$, then $(x, y)$ is a comparable pair. -/
theorem isComparablePair_of_le {x y : X} (h : x ≤ y) : IsComparablePair x y :=
  isComparablePair_iff.mpr (Or.inl h)

/-- If $y \le x$, then $(x, y)$ is a comparable pair. -/
theorem isComparablePair_of_ge {x y : X} (h : y ≤ x) : IsComparablePair x y :=
  isComparablePair_iff.mpr (Or.inr h)

/-- `OrderDual.toDual` preserves comparable pairs. -/
@[simp, grind =]
lemma isComparablePair_toDual_iff {x y : X} :
    IsComparablePair (OrderDual.toDual x) (OrderDual.toDual y) ↔ IsComparablePair x y := by
  simp only [isComparablePair_iff, OrderDual.toDual_le_toDual, or_comm]

/-- `OrderDual.ofDual` preserves comparable pairs. -/
@[simp, grind =]
lemma isComparablePair_ofDual_iff {x y : Xᵒᵈ} :
    IsComparablePair (OrderDual.ofDual x) (OrderDual.ofDual y) ↔ IsComparablePair x y := by
  simp only [isComparablePair_iff, OrderDual.ofDual_le_ofDual, or_comm]

end LE

section Preorder
variable {X : Type*} [Preorder X]

/-- Every element in a preorder is comparable with itself. -/
@[simp]
lemma isComparablePair_self (x : X) : IsComparablePair x x :=
  isComparablePair_of_le le_rfl

end Preorder

section MonotoneComparability
variable {α X : Type*} [LinearOrder α] [Preorder X]

/-- Any two terms in the image of an antitone map out of a linear order are comparable. -/
theorem isComparablePair_of_antitone {u : α → X} (hu : Antitone u) (m n : α) :
    IsComparablePair (u m) (u n) :=
  (le_total m n).elim (fun h ↦ isComparablePair_of_ge (hu h))
    (fun h ↦ isComparablePair_of_le (hu h))

/-- Any two terms in the image of a monotone map out of a linear order are comparable. -/
theorem isComparablePair_of_monotone {u : α → X} (hu : Monotone u) (m n : α) :
    IsComparablePair (u m) (u n) :=
  (le_total m n).elim (fun h ↦ isComparablePair_of_le (hu h))
    (fun h ↦ isComparablePair_of_ge (hu h))

end MonotoneComparability

end ComparablePairs

/-! ### Fréchet $L$-Spaces and Ordered $L$-Spaces -/

section FrechetLSpaceRecall

/-- Fréchet $L$-space structure $(X, c(X), \mathrm{Lim})$, recalling `_root_.FrechetLSpace`. -/
abbrev FrechetLSpace (X : Type*) := _root_.FrechetLSpace X

/-- Sequential convergence $u_n \to x$ in a Fréchet $L$-space. -/
abbrev SeqTendsto {X : Type*} (L : FrechetLSpace X) (u : ℕ → X) (x : X) : Prop :=
  _root_.FrechetLSpace.SeqTendsto L u x

/-- Canonical Fréchet $L$-space structure induced by a metric space $X$. -/
noncomputable abbrev frechetLSpaceOfMetric (X : Type*) [MetricSpace X] : FrechetLSpace X :=
  _root_.FrechetLSpace.ofMetricSpace X

/-- Ordered $L$-space predicate on a partially ordered Fréchet $L$-space. -/
abbrev IsOrderedLSpace {X : Type*} [PartialOrder X] (L : FrechetLSpace X) : Prop :=
  _root_.FrechetLSpace.IsOrderedLSpace L

/-- Ordered $L_\downarrow$-space predicate on a partially ordered Fréchet $L$-space. -/
abbrev IsOrderedLDownSpace {X : Type*} [PartialOrder X] (L : FrechetLSpace X) : Prop :=
  _root_.FrechetLSpace.IsOrderedLDownSpace L

/-- Ordered $L_\uparrow$-space predicate on a partially ordered Fréchet $L$-space. -/
abbrev IsOrderedLUpSpace {X : Type*} [PartialOrder X] (L : FrechetLSpace X) : Prop :=
  _root_.FrechetLSpace.IsOrderedLUpSpace L

/-- Ordered $L_\downarrow$ metric space typeclass (`Metric.IsOrderedLDownMetricSpace`). -/
abbrev IsOrderedLDownMetricSpace (X : Type*) [MetricSpace X] [PartialOrder X] : Prop :=
  Metric.IsOrderedLDownMetricSpace X

/-- Ordered $L_\uparrow$ metric space typeclass (`Metric.IsOrderedLUpMetricSpace`). -/
abbrev IsOrderedLUpMetricSpace (X : Type*) [MetricSpace X] [PartialOrder X] : Prop :=
  Metric.IsOrderedLUpMetricSpace X

/-- Limits in a Fréchet $L$-space are unique. -/
theorem seqTendsto_unique {X : Type*} {L : FrechetLSpace X} {u : ℕ → X} {x y : X}
    (hx : SeqTendsto L u x) (hy : SeqTendsto L u y) : x = y :=
  _root_.FrechetLSpace.SeqTendsto.unique hx hy

/-- Every constant sequence converges to its constant value in a Fréchet $L$-space. -/
theorem seqTendsto_const {X : Type*} (L : FrechetLSpace X) (x : X) :
    SeqTendsto L (fun _ : ℕ ↦ x) x :=
  _root_.FrechetLSpace.seqTendsto_const L x

/-- Every subsequence of a convergent sequence converges to the same limit. -/
theorem seqTendsto_comp_strictMono {X : Type*} {L : FrechetLSpace X} {u : ℕ → X} {x : X}
    (hu : SeqTendsto L u x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    SeqTendsto L (u ∘ φ) x :=
  _root_.FrechetLSpace.SeqTendsto.comp_strictMono hu hφ

/-- Shifting a convergent sequence by a constant index offset preserves its limit. -/
theorem seqTendsto_add_const {X : Type*} {L : FrechetLSpace X} {u : ℕ → X} {x : X}
    (hu : SeqTendsto L u x) (k : ℕ) :
    SeqTendsto L (fun n ↦ u (n + k)) x :=
  _root_.FrechetLSpace.SeqTendsto.add_const hu k

/-- Sequential convergence in `frechetLSpaceOfMetric X` coincides with metric convergence. -/
theorem seqTendsto_frechetLSpaceOfMetric_iff {X : Type*} [MetricSpace X]
    {u : ℕ → X} {x : X} :
    SeqTendsto (frechetLSpaceOfMetric X) u x ↔ Filter.Tendsto u Filter.atTop (nhds x) :=
  _root_.FrechetLSpace.seqTendsto_ofMetricSpace_iff u x

/-- Every ordered $L$-space is an ordered $L_\downarrow$-space. -/
theorem isOrderedLSpace_isOrderedLDownSpace {X : Type*} [PartialOrder X]
    {L : FrechetLSpace X} (hL : IsOrderedLSpace L) : IsOrderedLDownSpace L :=
  _root_.FrechetLSpace.IsOrderedLSpace.isOrderedLDownSpace hL

/-- Every ordered $L$-space is an ordered $L_\uparrow$-space. -/
theorem isOrderedLSpace_isOrderedLUpSpace {X : Type*} [PartialOrder X]
    {L : FrechetLSpace X} (hL : IsOrderedLSpace L) : IsOrderedLUpSpace L :=
  _root_.FrechetLSpace.IsOrderedLSpace.isOrderedLUpSpace hL

/-- Any nonempty metric space with order-closed topology induces an ordered $L$-space. -/
theorem isOrderedLSpace_frechetLSpaceOfMetric (X : Type*) [MetricSpace X] [PartialOrder X]
    [OrderClosedTopology X] [Nonempty X] :
    IsOrderedLSpace (frechetLSpaceOfMetric X) :=
  _root_.FrechetLSpace.isOrderedLSpace_ofMetricSpace X

/-- Equivalence between `IsOrderedLDownMetricSpace X` and `IsOrderedLDownSpace`. -/
theorem isOrderedLDownMetricSpace_iff_ofMetricSpace (X : Type*) [MetricSpace X]
    [PartialOrder X] :
    IsOrderedLDownMetricSpace X ↔ IsOrderedLDownSpace (frechetLSpaceOfMetric X) :=
  Metric.isOrderedLDownMetricSpace_iff_ofMetricSpace X

/-- Equivalence between `IsOrderedLUpMetricSpace X` and `IsOrderedLUpSpace`. -/
theorem isOrderedLUpMetricSpace_iff_ofMetricSpace (X : Type*) [MetricSpace X]
    [PartialOrder X] :
    IsOrderedLUpMetricSpace X ↔ IsOrderedLUpSpace (frechetLSpaceOfMetric X) :=
  Metric.isOrderedLUpMetricSpace_iff_ofMetricSpace X

/-- Every nonempty metric partial order with `OrderClosedTopology` is $L_\downarrow$-ordered. -/
theorem isOrderedLDownMetricSpace_of_orderClosedTopology (X : Type*) [MetricSpace X]
    [PartialOrder X] [OrderClosedTopology X] [Nonempty X] :
    IsOrderedLDownMetricSpace X :=
  Metric.IsOrderedLDownMetricSpace.of_orderClosedTopology X

/-- Every nonempty metric partial order with `OrderClosedTopology` is $L_\uparrow$-ordered. -/
theorem isOrderedLUpMetricSpace_of_orderClosedTopology (X : Type*) [MetricSpace X]
    [PartialOrder X] [OrderClosedTopology X] [Nonempty X] :
    IsOrderedLUpMetricSpace X :=
  Metric.IsOrderedLUpMetricSpace.of_orderClosedTopology X

/-- Equivalence between `IsOrderedLUpMetricSpace X` and `IsRegularOrderedSpace X`. -/
theorem isOrderedLUpMetricSpace_iff_isRegularOrderedSpace (X : Type*) [MetricSpace X]
    [PartialOrder X] [Nonempty X] :
    IsOrderedLUpMetricSpace X ↔ IsRegularOrderedSpace X :=
  Metric.isOrderedLUpMetricSpace_iff_isRegularOrderedSpace X

/-- Equivalence between `IsOrderedLDownMetricSpace X` and `IsRegularOrderedSpace Xᵒᵈ`. -/
theorem isOrderedLDownMetricSpace_iff_isRegularOrderedSpace_orderDual (X : Type*)
    [MetricSpace X] [PartialOrder X] [Nonempty X] :
    IsOrderedLDownMetricSpace X ↔ IsRegularOrderedSpace Xᵒᵈ :=
  Metric.isOrderedLDownMetricSpace_iff_isRegularOrderedSpace_orderDual X

end FrechetLSpaceRecall

/-! ### Separating Examples (`\label{ExamNazSe:1.}`–`\label{ExampNazSe:3.}`) -/

section EuclideanFinTwo

/-- The Euclidean plane $\mathbb{R}^2$ with coordinatewise order is an ordered $L$-space. -/
theorem isOrderedLSpace_euclideanFinTwo :
    IsOrderedLSpace (frechetLSpaceOfMetric (EuclideanSpace ℝ (Fin 2))) := by
  refine (_root_.FrechetLSpace.isOrderedLSpace_iff _).mpr
    ⟨⟨0⟩, fun {u v x y} hu hv huv i ↦ ?_⟩
  have hproj : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z i :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i
  have hux : Filter.Tendsto (fun n ↦ u n i) Filter.atTop (nhds (x i)) :=
    hproj.continuousAt.tendsto.comp (seqTendsto_frechetLSpaceOfMetric_iff.mp hu)
  have hvy : Filter.Tendsto (fun n ↦ v n i) Filter.atTop (nhds (y i)) :=
    hproj.continuousAt.tendsto.comp (seqTendsto_frechetLSpaceOfMetric_iff.mp hv)
  exact le_of_tendsto_of_tendsto hux hvy (Filter.Eventually.of_forall fun n ↦ huv n i)

/-- The Euclidean plane $\mathbb{R}^2$ with coordinatewise order is an $L_\downarrow$-space. -/
theorem isOrderedLDownSpace_euclideanFinTwo :
    IsOrderedLDownSpace (frechetLSpaceOfMetric (EuclideanSpace ℝ (Fin 2))) :=
  isOrderedLSpace_isOrderedLDownSpace isOrderedLSpace_euclideanFinTwo

/-- The Euclidean plane $\mathbb{R}^2$ with coordinatewise order is an $L_\uparrow$-space. -/
theorem isOrderedLUpSpace_euclideanFinTwo :
    IsOrderedLUpSpace (frechetLSpaceOfMetric (EuclideanSpace ℝ (Fin 2))) :=
  isOrderedLSpace_isOrderedLUpSpace isOrderedLSpace_euclideanFinTwo

/-- Ordered $L_\downarrow$ metric space instance on $\mathbb{R}^2$. -/
scoped instance instIsOrderedLDownMetricSpaceEuclideanFinTwo :
    IsOrderedLDownMetricSpace (EuclideanSpace ℝ (Fin 2)) :=
  (isOrderedLDownMetricSpace_iff_ofMetricSpace (EuclideanSpace ℝ (Fin 2))).mpr
    isOrderedLDownSpace_euclideanFinTwo

/-- Ordered $L_\uparrow$ metric space instance on $\mathbb{R}^2$. -/
scoped instance instIsOrderedLUpMetricSpaceEuclideanFinTwo :
    IsOrderedLUpMetricSpace (EuclideanSpace ℝ (Fin 2)) :=
  (isOrderedLUpMetricSpace_iff_ofMetricSpace (EuclideanSpace ℝ (Fin 2))).mpr
    isOrderedLUpSpace_euclideanFinTwo

end EuclideanFinTwo

section PosNatExample

/-- The canonical enumeration $n \mapsto n + 1$ of $X = \{1, 2, \dots\} = \{n \in \mathbb{N} :
1 \le n\}$. -/
def posNatSeq : ℕ → {n : ℕ // 1 ≤ n} := fun n ↦ ⟨n + 1, Nat.le_add_left 1 n⟩

/-- Definitional equality for `posNatSeq`. -/
lemma posNatSeq_def : posNatSeq = fun n ↦ ⟨n + 1, Nat.le_add_left 1 n⟩ := by rfl

/-- Value of `posNatSeq n` coerced to `ℕ`. -/
@[simp, grind =]
lemma posNatSeq_coe (n : ℕ) : (posNatSeq n : ℕ) = n + 1 := by
  rw [posNatSeq_def]

/-- The set $A$ of all subsequences of $\{n\}_{n \ge 1}$ in $X = \{1, 2, \dots\}$. -/
def posNatSubseqSet : Set (ℕ → {n : ℕ // 1 ≤ n}) :=
  {u | ∃ φ : ℕ → ℕ, StrictMono φ ∧ u = posNatSeq ∘ φ}

/-- Definitional equality for `posNatSubseqSet`. -/
lemma posNatSubseqSet_def :
    posNatSubseqSet = {u | ∃ φ : ℕ → ℕ, StrictMono φ ∧ u = posNatSeq ∘ φ} := by rfl

/-- Membership characterization for `posNatSubseqSet`. -/
@[simp, grind =]
lemma mem_posNatSubseqSet_iff {u : ℕ → {n : ℕ // 1 ≤ n}} :
    u ∈ posNatSubseqSet ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ u = posNatSeq ∘ φ := by
  rw [posNatSubseqSet_def, Set.mem_ofPred_eq]

/-- No constant sequence in $X = \{1, 2, \dots\}$ is a subsequence of $\{n\}_{n \ge 1}$. -/
theorem const_notMem_posNatSubseqSet (x : {n : ℕ // 1 ≤ n}) :
    (fun _ : ℕ ↦ x) ∉ posNatSubseqSet := by
  rw [mem_posNatSubseqSet_iff]
  rintro ⟨φ, hφ, h⟩
  have h0 : (x : ℕ) = φ 0 + 1 := congr_arg Subtype.val (congr_fun h 0)
  have h1 : (x : ℕ) = φ 1 + 1 := congr_arg Subtype.val (congr_fun h 1)
  have hlt : φ 0 < φ 1 := hφ Nat.zero_lt_one
  omega

/-- Subsequences of elements of `posNatSubseqSet` remain in `posNatSubseqSet`. -/
theorem subseq_mem_posNatSubseqSet {u : ℕ → {n : ℕ // 1 ≤ n}} (hu : u ∈ posNatSubseqSet)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) : (u ∘ ψ) ∈ posNatSubseqSet := by
  rw [mem_posNatSubseqSet_iff] at hu ⊢
  obtain ⟨φ, hφ, rfl⟩ := hu
  exact ⟨φ ∘ ψ, hφ.comp hψ, rfl⟩

/-- The Fréchet $L$-space on $X = \{1, 2, \dots\}$ whose convergent sequences are constant
sequences (converging to their value) together with subsequences of $\{n\}_{n \ge 1}$ (all
converging to $1$). -/
noncomputable def posNatFrechetLSpace : FrechetLSpace {n : ℕ // 1 ≤ n} where
  convSeq := {u | (∃ x, u = fun _ ↦ x) ∨ u ∈ posNatSubseqSet}
  lim u := @ite _ (u.1 ∈ posNatSubseqSet) (Classical.propDecidable _) ⟨1, le_rfl⟩ (u.1 0)
  const_mem x := Or.inl ⟨x, rfl⟩
  lim_const x := by
    classical
    exact ite_eq_right_iff.mpr fun hm ↦ (const_notMem_posNatSubseqSet x hm).elim
  subseq_mem := by
    rintro ⟨u, ⟨x, rfl⟩ | hu⟩ ψ hψ
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr (subseq_mem_posNatSubseqSet hu hψ)
  lim_subseq := by
    rintro ⟨u, hu⟩ ψ hψ
    classical
    change (if (u ∘ ψ) ∈ posNatSubseqSet then ⟨1, le_rfl⟩ else (u ∘ ψ) 0) =
      if u ∈ posNatSubseqSet then ⟨1, le_rfl⟩ else u 0
    by_cases hm : u ∈ posNatSubseqSet
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (subseq_mem_posNatSubseqSet hm hψ)).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
    · obtain ⟨x, rfl⟩ | hm' := hu
      · rfl
      · exact (hm hm').elim

private lemma posNatFrechetLSpace_lim_of_mem {u : ℕ → {n : ℕ // 1 ≤ n}}
    (hu : u ∈ posNatFrechetLSpace.convSeq) (hm : u ∈ posNatSubseqSet) :
    posNatFrechetLSpace.lim ⟨u, hu⟩ = ⟨1, le_rfl⟩ := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ (h hm).elim

private lemma posNatFrechetLSpace_lim_of_notMem {u : ℕ → {n : ℕ // 1 ≤ n}}
    (hu : u ∈ posNatFrechetLSpace.convSeq) (hm : u ∉ posNatSubseqSet) :
    posNatFrechetLSpace.lim ⟨u, hu⟩ = u 0 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ (hm h).elim

/-- Every sequence in `posNatSubseqSet` converges to $1$ in `posNatFrechetLSpace`. -/
theorem seqTendsto_posNatFrechetLSpace_of_mem {u : ℕ → {n : ℕ // 1 ≤ n}}
    (hu : u ∈ posNatSubseqSet) : SeqTendsto posNatFrechetLSpace u ⟨1, le_rfl⟩ :=
  (_root_.FrechetLSpace.seqTendsto_iff _ _ _).mpr
    ⟨Or.inr hu, posNatFrechetLSpace_lim_of_mem (Or.inr hu) hu⟩

/-- The Fréchet $L$-space `posNatFrechetLSpace` on $X = \{1, 2, \dots\}$ is an ordered
$L_\downarrow$-space. -/
theorem isOrderedLDownSpace_posNatFrechetLSpace :
    IsOrderedLDownSpace posNatFrechetLSpace := by
  refine (_root_.FrechetLSpace.isOrderedLDownSpace_iff _).mpr
    ⟨⟨⟨1, le_rfl⟩⟩, fun {u _} _ hu n ↦ ?_⟩
  obtain ⟨hmem, rfl⟩ := (_root_.FrechetLSpace.seqTendsto_iff _ _ _).mp hu
  by_cases hm : u ∈ posNatSubseqSet
  · rw [posNatFrechetLSpace_lim_of_mem hmem hm]
    exact (u n).2
  · have hmem' : (∃ c, u = fun _ ↦ c) ∨ u ∈ posNatSubseqSet := hmem
    obtain ⟨c, rfl⟩ | hm' := hmem'
    · rw [posNatFrechetLSpace_lim_of_notMem hmem hm]
    · exact (hm hm').elim

/-- The Fréchet $L$-space `posNatFrechetLSpace` on $X = \{1, 2, \dots\}$ is not an ordered
$L$-space, as witnessed by $x_n = 2$ and $y_n = n + 2$. -/
theorem not_isOrderedLSpace_posNatFrechetLSpace :
    ¬ IsOrderedLSpace posNatFrechetLSpace := by
  intro hL
  have hL := (_root_.FrechetLSpace.isOrderedLSpace_iff _).mp hL
  let u : ℕ → {n : ℕ // 1 ≤ n} := fun _ ↦ ⟨2, by omega⟩
  let v : ℕ → {n : ℕ // 1 ≤ n} := fun n ↦ ⟨n + 2, by omega⟩
  have hu : SeqTendsto posNatFrechetLSpace u ⟨2, by omega⟩ :=
    seqTendsto_const posNatFrechetLSpace _
  have hv_mem : v ∈ posNatSubseqSet :=
    mem_posNatSubseqSet_iff.mpr ⟨fun n ↦ n + 1, fun _ _ h ↦ Nat.add_lt_add_right h 1, rfl⟩
  have hv : SeqTendsto posNatFrechetLSpace v ⟨1, le_rfl⟩ :=
    seqTendsto_posNatFrechetLSpace_of_mem hv_mem
  have hle : (⟨2, by omega⟩ : {n : ℕ // 1 ≤ n}) ≤ ⟨1, le_rfl⟩ :=
    hL.2 hu hv fun n ↦ Subtype.mk_le_mk.mpr (by omega)
  have hval : (2 : ℕ) ≤ 1 := hle
  omega

/-- The Fréchet $L$-space `posNatFrechetLSpace` on $X = \{1, 2, \dots\}$ is not an ordered
$L_\uparrow$-space, as witnessed by $y_n = n + 2$. -/
theorem not_isOrderedLUpSpace_posNatFrechetLSpace :
    ¬ IsOrderedLUpSpace posNatFrechetLSpace := by
  intro hUp
  have hUp := (_root_.FrechetLSpace.isOrderedLUpSpace_iff _).mp hUp
  let v : ℕ → {n : ℕ // 1 ≤ n} := fun n ↦ ⟨n + 2, by omega⟩
  have hv_mem : v ∈ posNatSubseqSet :=
    mem_posNatSubseqSet_iff.mpr ⟨fun n ↦ n + 1, fun _ _ h ↦ Nat.add_lt_add_right h 1, rfl⟩
  have hv : SeqTendsto posNatFrechetLSpace v ⟨1, le_rfl⟩ :=
    seqTendsto_posNatFrechetLSpace_of_mem hv_mem
  have hle : v 0 ≤ ⟨1, le_rfl⟩ :=
    hUp.2 (fun _ _ h ↦ Subtype.mk_le_mk.mpr (by omega)) hv 0
  have hval : (2 : ℕ) ≤ 1 := hle
  omega

end PosNatExample

section NegIntExample

/-- The canonical enumeration $n \mapsto -(n + 1)$ of $X = \{-1, -2, \dots\} =
\{z \in \mathbb{Z} : z \le -1\}$. -/
def negIntSeq : ℕ → {z : ℤ // z ≤ -1} := fun n ↦ ⟨-((n : ℤ) + 1), by omega⟩

/-- Definitional equality for `negIntSeq`. -/
lemma negIntSeq_def : negIntSeq = fun n ↦ ⟨-((n : ℤ) + 1), by omega⟩ := by rfl

/-- Value of `negIntSeq n` coerced to `ℤ`. -/
@[simp, grind =]
lemma negIntSeq_coe (n : ℕ) : (negIntSeq n : ℤ) = -((n : ℤ) + 1) := by
  rw [negIntSeq_def]

/-- The set $A$ of all subsequences of $\{-n\}_{n \ge 1}$ in $X = \{-1, -2, \dots\}$. -/
def negIntSubseqSet : Set (ℕ → {z : ℤ // z ≤ -1}) :=
  {u | ∃ φ : ℕ → ℕ, StrictMono φ ∧ u = negIntSeq ∘ φ}

/-- Definitional equality for `negIntSubseqSet`. -/
lemma negIntSubseqSet_def :
    negIntSubseqSet = {u | ∃ φ : ℕ → ℕ, StrictMono φ ∧ u = negIntSeq ∘ φ} := by rfl

/-- Membership characterization for `negIntSubseqSet`. -/
@[simp, grind =]
lemma mem_negIntSubseqSet_iff {u : ℕ → {z : ℤ // z ≤ -1}} :
    u ∈ negIntSubseqSet ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ u = negIntSeq ∘ φ := by
  rw [negIntSubseqSet_def, Set.mem_ofPred_eq]

/-- No constant sequence in $X = \{-1, -2, \dots\}$ is a subsequence of $\{-n\}_{n \ge 1}$. -/
theorem const_notMem_negIntSubseqSet (x : {z : ℤ // z ≤ -1}) :
    (fun _ : ℕ ↦ x) ∉ negIntSubseqSet := by
  rw [mem_negIntSubseqSet_iff]
  rintro ⟨φ, hφ, h⟩
  have h0 : (x : ℤ) = -((φ 0 : ℤ) + 1) := congr_arg Subtype.val (congr_fun h 0)
  have h1 : (x : ℤ) = -((φ 1 : ℤ) + 1) := congr_arg Subtype.val (congr_fun h 1)
  have hlt : φ 0 < φ 1 := hφ Nat.zero_lt_one
  omega

/-- Subsequences of elements of `negIntSubseqSet` remain in `negIntSubseqSet`. -/
theorem subseq_mem_negIntSubseqSet {u : ℕ → {z : ℤ // z ≤ -1}} (hu : u ∈ negIntSubseqSet)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) : (u ∘ ψ) ∈ negIntSubseqSet := by
  rw [mem_negIntSubseqSet_iff] at hu ⊢
  obtain ⟨φ, hφ, rfl⟩ := hu
  exact ⟨φ ∘ ψ, hφ.comp hψ, rfl⟩

/-- The Fréchet $L$-space on $X = \{-1, -2, \dots\}$ whose convergent sequences are constant
sequences (converging to their value) together with subsequences of $\{-n\}_{n \ge 1}$ (all
converging to $-1$). -/
noncomputable def negIntFrechetLSpace : FrechetLSpace {z : ℤ // z ≤ -1} where
  convSeq := {u | (∃ x, u = fun _ ↦ x) ∨ u ∈ negIntSubseqSet}
  lim u := @ite _ (u.1 ∈ negIntSubseqSet) (Classical.propDecidable _) ⟨-1, le_rfl⟩ (u.1 0)
  const_mem x := Or.inl ⟨x, rfl⟩
  lim_const x := by
    classical
    exact ite_eq_right_iff.mpr fun hm ↦ (const_notMem_negIntSubseqSet x hm).elim
  subseq_mem := by
    rintro ⟨u, ⟨x, rfl⟩ | hu⟩ ψ hψ
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr (subseq_mem_negIntSubseqSet hu hψ)
  lim_subseq := by
    rintro ⟨u, hu⟩ ψ hψ
    classical
    change (if (u ∘ ψ) ∈ negIntSubseqSet then ⟨-1, le_rfl⟩ else (u ∘ ψ) 0) =
      if u ∈ negIntSubseqSet then ⟨-1, le_rfl⟩ else u 0
    by_cases hm : u ∈ negIntSubseqSet
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (subseq_mem_negIntSubseqSet hm hψ)).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
    · obtain ⟨x, rfl⟩ | hm' := hu
      · rfl
      · exact (hm hm').elim

private lemma negIntFrechetLSpace_lim_of_mem {u : ℕ → {z : ℤ // z ≤ -1}}
    (hu : u ∈ negIntFrechetLSpace.convSeq) (hm : u ∈ negIntSubseqSet) :
    negIntFrechetLSpace.lim ⟨u, hu⟩ = ⟨-1, le_rfl⟩ := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ (h hm).elim

private lemma negIntFrechetLSpace_lim_of_notMem {u : ℕ → {z : ℤ // z ≤ -1}}
    (hu : u ∈ negIntFrechetLSpace.convSeq) (hm : u ∉ negIntSubseqSet) :
    negIntFrechetLSpace.lim ⟨u, hu⟩ = u 0 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ (hm h).elim

/-- Every sequence in `negIntSubseqSet` converges to $-1$ in `negIntFrechetLSpace`. -/
theorem seqTendsto_negIntFrechetLSpace_of_mem {u : ℕ → {z : ℤ // z ≤ -1}}
    (hu : u ∈ negIntSubseqSet) : SeqTendsto negIntFrechetLSpace u ⟨-1, le_rfl⟩ :=
  (_root_.FrechetLSpace.seqTendsto_iff _ _ _).mpr
    ⟨Or.inr hu, negIntFrechetLSpace_lim_of_mem (Or.inr hu) hu⟩

/-- The Fréchet $L$-space `negIntFrechetLSpace` on $X = \{-1, -2, \dots\}$ is an ordered
$L_\uparrow$-space. -/
theorem isOrderedLUpSpace_negIntFrechetLSpace :
    IsOrderedLUpSpace negIntFrechetLSpace := by
  refine (_root_.FrechetLSpace.isOrderedLUpSpace_iff _).mpr
    ⟨⟨⟨-1, le_rfl⟩⟩, fun {u _} _ hu n ↦ ?_⟩
  obtain ⟨hmem, rfl⟩ := (_root_.FrechetLSpace.seqTendsto_iff _ _ _).mp hu
  by_cases hm : u ∈ negIntSubseqSet
  · rw [negIntFrechetLSpace_lim_of_mem hmem hm]
    exact (u n).2
  · have hmem' : (∃ c, u = fun _ ↦ c) ∨ u ∈ negIntSubseqSet := hmem
    obtain ⟨c, rfl⟩ | hm' := hmem'
    · rw [negIntFrechetLSpace_lim_of_notMem hmem hm]
    · exact (hm hm').elim

/-- The Fréchet $L$-space `negIntFrechetLSpace` on $X = \{-1, -2, \dots\}$ is not an ordered
$L$-space, as witnessed by $x_n = -(n + 2)$ and $y_n = -2$. -/
theorem not_isOrderedLSpace_negIntFrechetLSpace :
    ¬ IsOrderedLSpace negIntFrechetLSpace := by
  intro hL
  have hL := (_root_.FrechetLSpace.isOrderedLSpace_iff _).mp hL
  let u : ℕ → {z : ℤ // z ≤ -1} := fun n ↦ ⟨-((n : ℤ) + 2), by omega⟩
  let v : ℕ → {z : ℤ // z ≤ -1} := fun _ ↦ ⟨-2, by omega⟩
  have hu_mem : u ∈ negIntSubseqSet :=
    mem_negIntSubseqSet_iff.mpr ⟨fun n ↦ n + 1, fun _ _ h ↦ Nat.add_lt_add_right h 1,
      by ext n; simp only [u, Function.comp_apply, negIntSeq_coe, Nat.cast_add, Nat.cast_one]; ring⟩
  have hu : SeqTendsto negIntFrechetLSpace u ⟨-1, le_rfl⟩ :=
    seqTendsto_negIntFrechetLSpace_of_mem hu_mem
  have hv : SeqTendsto negIntFrechetLSpace v ⟨-2, by omega⟩ :=
    seqTendsto_const negIntFrechetLSpace _
  have hle : (⟨-1, le_rfl⟩ : {z : ℤ // z ≤ -1}) ≤ ⟨-2, by omega⟩ :=
    hL.2 hu hv fun n ↦ Subtype.mk_le_mk.mpr (by omega)
  have hval : (-1 : ℤ) ≤ -2 := hle
  omega

/-- The Fréchet $L$-space `negIntFrechetLSpace` on $X = \{-1, -2, \dots\}$ is not an ordered
$L_\downarrow$-space, as witnessed by $x_n = -(n + 2)$. -/
theorem not_isOrderedLDownSpace_negIntFrechetLSpace :
    ¬ IsOrderedLDownSpace negIntFrechetLSpace := by
  intro hDown
  have hDown := (_root_.FrechetLSpace.isOrderedLDownSpace_iff _).mp hDown
  let u : ℕ → {z : ℤ // z ≤ -1} := fun n ↦ ⟨-((n : ℤ) + 2), by omega⟩
  have hu_mem : u ∈ negIntSubseqSet :=
    mem_negIntSubseqSet_iff.mpr ⟨fun n ↦ n + 1, fun _ _ h ↦ Nat.add_lt_add_right h 1,
      by ext n; simp only [u, Function.comp_apply, negIntSeq_coe, Nat.cast_add, Nat.cast_one]; ring⟩
  have hu : SeqTendsto negIntFrechetLSpace u ⟨-1, le_rfl⟩ :=
    seqTendsto_negIntFrechetLSpace_of_mem hu_mem
  have hle : (⟨-1, le_rfl⟩ : {z : ℤ // z ≤ -1}) ≤ u 0 :=
    hDown.2 (fun _ _ h ↦ Subtype.mk_le_mk.mpr (by omega)) hu 0
  have hval : (-1 : ℤ) ≤ -2 := hle
  omega

end NegIntExample

end Papers.arxiv_2305_09570
