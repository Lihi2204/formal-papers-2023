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

public import Papers.arxiv_2305_09570.OrderedLSpace
public import Papers.arxiv_2305_09570.SetDistance

/-!
# Generalized $(\psi, \varphi)$-Weak Contractions and Control Functions

Section 2 contractive gauge, generalized $(\psi, \varphi)$-weak contractive condition, control
function class $\Upsilon$, and algebraic end-point consequences for
`main.tex` (`arXiv:2305.09570v1`, lines 356–372 and algebraic steps
of `\label{TheoremNazSe:1}`), reusing `Metric.subsetSupDist`, `Metric.subsetInfDist`,
`Metric.IsBoundedNonempty`, `Metric.IsBoundedNonemptyValued`, `IsMultivaluedEndPt`,
`IsCommonEndPt`, and `IsComparablePair` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Generalized $(\psi, \varphi)$-weak contractive gauge and condition**
   (`genContractionMax`, `coe_genContractionMax`, `genContractionMax_le_iff`,
   `genContractionMax_swap`, `genContractionMax_self_of_left_endPt`,
   `genContractionMax_self_of_right_endPt`, `genContractionMax_of_commonEndPt`,
   `genContractionMax_orderDual`, `IsGenWeakContraction`, `IsGenWeakContraction.apply_le`,
   `IsGenWeakContraction.apply_real_le`, `IsGenWeakContraction.add_le`,
   `IsGenWeakContraction.symm`, `IsGenWeakContraction.orderDual`): the four-term maximum
   $$M(x, y) = \max\left\{d(x, y), \delta(\{x\}, Sx), \delta(\{y\}, Ty),
     \tfrac{1}{2}(D(\{x\}, Ty) + D(\{y\}, Sx))\right\}$$
   valued in $\mathbb{R}_{\ge 0}$ and the comparability-restricted inequality
   $\psi(\delta(Sx, Ty)) \le \psi(M(x, y)) - \varphi(M(x, y))$.
2. **Control-function class $\Upsilon$ and zero-detecting sequences** (`Upsilon`,
   `monotone_of_mem_upsilon`, `continuous_of_mem_upsilon`, `tendsto_sub_coe_of_mem_upsilon`,
   `mem_upsilon_iff_monotone_and_continuous`, `eq_zero_of_apply_eq_zero`): the family of monotone
   maps $\psi : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ preserving common sequential limits,
   its equivalence with `Monotone ψ ∧ Continuous ψ`, and pointwise zero detection from sequential
   zero detection.
3. **Algebraic consequences** (`subsetSupDist_le_genContractionMax`,
   `isMultivaluedEndPt_left_iff_right`, `eq_of_isCommonEndPt_of_isComparablePair`): pointwise
   dominance $\delta(Sx, Ty) \le M(x, y)$, equivalence of end points of $S$ and $T$, and uniqueness
   among comparable common end points.

## Formalization Notes

None.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2305_09570

/-! ### Generalized $(\psi, \varphi)$-Weak Contractive Gauge and Condition -/

section GenContractionMax

variable {X : Type*} [PseudoMetricSpace X]

/-- The four-term contractive gauge
$$M(x, y) = \max\left\{d(x, y), \delta(\{x\}, Sx), \delta(\{y\}, Ty),
  \tfrac{1}{2}(D(\{x\}, Ty) + D(\{y\}, Sx))\right\}$$
associated with multivalued mappings $S, T : X \to \mathcal{P}(X)$, valued in
$\mathbb{R}_{\ge 0}$. -/
noncomputable def genContractionMax (S T : X → Set X) (x y : X) : ℝ≥0 :=
  max (max (nndist x y) (NNReal.mk (Metric.subsetSupDist {x} (S x)) Metric.subsetSupDist_nonneg))
    (max (NNReal.mk (Metric.subsetSupDist {y} (T y)) Metric.subsetSupDist_nonneg)
      ((2⁻¹ : ℝ≥0) *
        (NNReal.mk (Metric.subsetInfDist {x} (T y)) Metric.subsetInfDist_nonneg +
          NNReal.mk (Metric.subsetInfDist {y} (S x)) Metric.subsetInfDist_nonneg)))

/-- Definitional unfolding of `genContractionMax`. -/
lemma genContractionMax_def (S T : X → Set X) (x y : X) :
    genContractionMax S T x y =
      max (max (nndist x y)
          (NNReal.mk (Metric.subsetSupDist {x} (S x)) Metric.subsetSupDist_nonneg))
        (max (NNReal.mk (Metric.subsetSupDist {y} (T y)) Metric.subsetSupDist_nonneg)
          ((2⁻¹ : ℝ≥0) *
            (NNReal.mk (Metric.subsetInfDist {x} (T y)) Metric.subsetInfDist_nonneg +
              NNReal.mk (Metric.subsetInfDist {y} (S x)) Metric.subsetInfDist_nonneg))) := by
  rfl

/-- Real coercion formula for `genContractionMax`. -/
theorem coe_genContractionMax (S T : X → Set X) (x y : X) :
    (genContractionMax S T x y : ℝ) =
      max (max (dist x y) (Metric.subsetSupDist {x} (S x)))
        (max (Metric.subsetSupDist {y} (T y))
          ((1 / 2 : ℝ) * (Metric.subsetInfDist {x} (T y) + Metric.subsetInfDist {y} (S x)))) := by
  rw [genContractionMax_def]
  simp only [NNReal.coe_max, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_add,
    NNReal.coe_mk, coe_nndist, one_div]

/-- First-component bound $d(x, y) \le M(x, y)$. -/
theorem nndist_le_genContractionMax (S T : X → Set X) (x y : X) :
    nndist x y ≤ genContractionMax S T x y :=
  le_max_of_le_left (le_max_left _ _)

/-- Second-component bound $\delta(\{x\}, Sx) \le M(x, y)$ in $\mathbb{R}_{\ge 0}$. -/
theorem subsetSupDist_left_le_genContractionMax (S T : X → Set X) (x y : X) :
    NNReal.mk (Metric.subsetSupDist {x} (S x)) Metric.subsetSupDist_nonneg ≤
      genContractionMax S T x y :=
  le_max_of_le_left (le_max_right _ _)

/-- Third-component bound $\delta(\{y\}, Ty) \le M(x, y)$ in $\mathbb{R}_{\ge 0}$. -/
theorem subsetSupDist_right_le_genContractionMax (S T : X → Set X) (x y : X) :
    NNReal.mk (Metric.subsetSupDist {y} (T y)) Metric.subsetSupDist_nonneg ≤
      genContractionMax S T x y :=
  le_max_of_le_right (le_max_left _ _)

/-- Fourth-component bound $\tfrac{1}{2}(D(\{x\}, Ty) + D(\{y\}, Sx)) \le M(x, y)$ in
$\mathbb{R}_{\ge 0}$. -/
theorem avg_subsetInfDist_le_genContractionMax (S T : X → Set X) (x y : X) :
    (2⁻¹ : ℝ≥0) *
      (NNReal.mk (Metric.subsetInfDist {x} (T y)) Metric.subsetInfDist_nonneg +
        NNReal.mk (Metric.subsetInfDist {y} (S x)) Metric.subsetInfDist_nonneg) ≤
      genContractionMax S T x y :=
  le_max_of_le_right (le_max_right _ _)

/-- Upper-bound characterization of `genContractionMax`. -/
theorem genContractionMax_le_iff {S T : X → Set X} {x y : X} {r : ℝ≥0} :
    genContractionMax S T x y ≤ r ↔
      nndist x y ≤ r ∧
        NNReal.mk (Metric.subsetSupDist {x} (S x)) Metric.subsetSupDist_nonneg ≤ r ∧
        NNReal.mk (Metric.subsetSupDist {y} (T y)) Metric.subsetSupDist_nonneg ≤ r ∧
        (2⁻¹ : ℝ≥0) *
          (NNReal.mk (Metric.subsetInfDist {x} (T y)) Metric.subsetInfDist_nonneg +
            NNReal.mk (Metric.subsetInfDist {y} (S x)) Metric.subsetInfDist_nonneg) ≤ r := by
  rw [genContractionMax_def, max_le_iff, max_le_iff, max_le_iff, and_assoc]

/-- Swapping $(S, T)$ and $(x, y)$ leaves `genContractionMax` invariant. -/
theorem genContractionMax_swap (S T : X → Set X) (x y : X) :
    genContractionMax T S y x = genContractionMax S T x y := by
  refine le_antisymm ?_ ?_
  · rw [genContractionMax_le_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [nndist_comm]
      exact nndist_le_genContractionMax S T x y
    · exact subsetSupDist_right_le_genContractionMax S T x y
    · exact subsetSupDist_left_le_genContractionMax S T x y
    · rw [add_comm]
      exact avg_subsetInfDist_le_genContractionMax S T x y
  · rw [genContractionMax_le_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [nndist_comm]
      exact nndist_le_genContractionMax T S y x
    · exact subsetSupDist_right_le_genContractionMax T S y x
    · exact subsetSupDist_left_le_genContractionMax T S y x
    · rw [add_comm]
      exact avg_subsetInfDist_le_genContractionMax T S y x

/-- If $u$ is an end point of $S$ and $T(u) \in B(X)$, then $M(u, u) = \delta(\{u\}, Tu)$. -/
theorem genContractionMax_self_of_left_endPt {S T : X → Set X} {u : X}
    (hu : IsMultivaluedEndPt S u) (hTu : Metric.IsBoundedNonempty (T u)) :
    genContractionMax S T u u =
      NNReal.mk (Metric.subsetSupDist {u} (T u)) Metric.subsetSupDist_nonneg := by
  have hSu : S u = {u} := isMultivaluedEndPt_iff.mp hu
  refine le_antisymm ?_ (subsetSupDist_right_le_genContractionMax S T u u)
  rw [genContractionMax_le_iff]
  refine ⟨?_, ?_, le_rfl, ?_⟩
  · simp
  · rw [← NNReal.coe_le_coe]
    simp [hSu, Metric.subsetSupDist_nonneg]
  · rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_add, NNReal.coe_mk,
      hSu, Metric.subsetInfDist_singleton_singleton, dist_self, add_zero]
    have hle : Metric.subsetInfDist {u} (T u) ≤ Metric.subsetSupDist {u} (T u) :=
      Metric.subsetInfDist_le_subsetSupDist (Metric.isBoundedNonempty_singleton u) hTu
    linarith [Metric.subsetInfDist_nonneg (s := {u}) (t := T u)]

/-- If $u$ is an end point of $T$ and $S(u) \in B(X)$, then $M(u, u) = \delta(\{u\}, Su)$. -/
theorem genContractionMax_self_of_right_endPt {S T : X → Set X} {u : X}
    (hu : IsMultivaluedEndPt T u) (hSu : Metric.IsBoundedNonempty (S u)) :
    genContractionMax S T u u =
      NNReal.mk (Metric.subsetSupDist {u} (S u)) Metric.subsetSupDist_nonneg := by
  rw [← genContractionMax_swap]
  exact genContractionMax_self_of_left_endPt hu hSu

/-- Between common end points $u$ and $v$ of $(S, T)$, $M(u, v) = d(u, v)$. -/
theorem genContractionMax_of_commonEndPt {S T : X → Set X} {u v : X}
    (hu : IsCommonEndPt S T u) (hv : IsCommonEndPt S T v) :
    genContractionMax S T u v = nndist u v := by
  obtain ⟨huS, _⟩ := isCommonEndPt_iff_isMultivaluedEndPt.mp hu
  obtain ⟨_, hvT⟩ := isCommonEndPt_iff_isMultivaluedEndPt.mp hv
  have hSu : S u = {u} := isMultivaluedEndPt_iff.mp huS
  have hTv : T v = {v} := isMultivaluedEndPt_iff.mp hvT
  refine le_antisymm ?_ (nndist_le_genContractionMax S T u v)
  rw [genContractionMax_le_iff]
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    simp [hSu]
  · rw [← NNReal.coe_le_coe]
    simp [hTv]
  · rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_add, NNReal.coe_mk,
      coe_nndist, hTv, hSu, Metric.subsetInfDist_singleton_singleton, dist_comm v u]
    linarith

private lemma preimage_ofDual_singleton {α : Type*} (x : α) :
    OrderDual.ofDual ⁻¹' ({x} : Set α) = {OrderDual.toDual x} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact OrderDual.ofDual.injective.eq_iff.symm

/-- `OrderDual` invariance of `genContractionMax`. -/
@[simp]
theorem genContractionMax_orderDual (S T : X → Set X) (x y : X) :
    genContractionMax (fun a : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' S (OrderDual.ofDual a))
      (fun b : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' T (OrderDual.ofDual b))
      (OrderDual.toDual x) (OrderDual.toDual y) = genContractionMax S T x y := by
  rw [← NNReal.coe_inj, coe_genContractionMax, coe_genContractionMax]
  simp only [OrderDual.ofDual_toDual, ← preimage_ofDual_singleton, subsetSupDist_orderDual,
    subsetInfDist_orderDual]
  rfl

end GenContractionMax

section IsGenWeakContraction

variable {X : Type*} [PseudoMetricSpace X] [LE X]

/-- Mappings $S, T : X \to B(X)$ satisfy the *generalized $(\psi, \varphi)$-weak contractive
condition* if both take nonempty bounded values and
$\psi(\delta(Sx, Ty)) \le \psi(M(x, y)) - \varphi(M(x, y))$ holds in $\mathbb{R}$ for every
comparable pair $(x, y) \in X_\preceq$. -/
def IsGenWeakContraction (S T : X → Set X) (ψ φ : ℝ≥0 → ℝ≥0) : Prop :=
  Metric.IsBoundedNonemptyValued S ∧ Metric.IsBoundedNonemptyValued T ∧
    ∀ ⦃x y : X⦄, IsComparablePair x y →
      (ψ (NNReal.mk (Metric.subsetSupDist (S x) (T y)) Metric.subsetSupDist_nonneg) : ℝ) ≤
        (ψ (genContractionMax S T x y) : ℝ) - (φ (genContractionMax S T x y) : ℝ)

/-- Definitional unfolding of `IsGenWeakContraction`. -/
lemma isGenWeakContraction_def (S T : X → Set X) (ψ φ : ℝ≥0 → ℝ≥0) :
    IsGenWeakContraction S T ψ φ =
      (Metric.IsBoundedNonemptyValued S ∧ Metric.IsBoundedNonemptyValued T ∧
        ∀ ⦃x y : X⦄, IsComparablePair x y →
          (ψ (NNReal.mk (Metric.subsetSupDist (S x) (T y)) Metric.subsetSupDist_nonneg) : ℝ) ≤
            (ψ (genContractionMax S T x y) : ℝ) -
              (φ (genContractionMax S T x y) : ℝ)) := by
  rfl

/-- Unfolding characterization of `IsGenWeakContraction`. -/
@[grind =]
lemma isGenWeakContraction_iff {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0} :
    IsGenWeakContraction S T ψ φ ↔
      Metric.IsBoundedNonemptyValued S ∧ Metric.IsBoundedNonemptyValued T ∧
        ∀ ⦃x y : X⦄, IsComparablePair x y →
          (ψ (NNReal.mk (Metric.subsetSupDist (S x) (T y)) Metric.subsetSupDist_nonneg) : ℝ) ≤
            (ψ (genContractionMax S T x y) : ℝ) -
              (φ (genContractionMax S T x y) : ℝ) := by
  rw [isGenWeakContraction_def]

/-- Left `Metric.IsBoundedNonemptyValued` projection of `IsGenWeakContraction`. -/
theorem IsGenWeakContraction.isBoundedNonemptyValued_left {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (h : IsGenWeakContraction S T ψ φ) : Metric.IsBoundedNonemptyValued S :=
  (isGenWeakContraction_iff.mp h).1

/-- Right `Metric.IsBoundedNonemptyValued` projection of `IsGenWeakContraction`. -/
theorem IsGenWeakContraction.isBoundedNonemptyValued_right {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (h : IsGenWeakContraction S T ψ φ) : Metric.IsBoundedNonemptyValued T :=
  (isGenWeakContraction_iff.mp h).2.1

/-- Contractive inequality of `IsGenWeakContraction` at a comparable pair $(x, y)$. -/
theorem IsGenWeakContraction.apply_le {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (h : IsGenWeakContraction S T ψ φ) {x y : X} (hxy : IsComparablePair x y) :
    (ψ (NNReal.mk (Metric.subsetSupDist (S x) (T y)) Metric.subsetSupDist_nonneg) : ℝ) ≤
      (ψ (genContractionMax S T x y) : ℝ) - (φ (genContractionMax S T x y) : ℝ) :=
  (isGenWeakContraction_iff.mp h).2.2 hxy

/-- Contractive inequality of `IsGenWeakContraction` for an arbitrary nonnegative real witness
$r : \mathbb{R}_{\ge 0}$ with $(r : \mathbb{R}) = \delta(Sx, Ty)$. -/
theorem IsGenWeakContraction.apply_real_le {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (h : IsGenWeakContraction S T ψ φ) {x y : X} (hxy : IsComparablePair x y)
    {r : ℝ≥0} (hr : (r : ℝ) = Metric.subsetSupDist (S x) (T y)) :
    (ψ r : ℝ) ≤
      (ψ (genContractionMax S T x y) : ℝ) - (φ (genContractionMax S T x y) : ℝ) := by
  have hr' : NNReal.mk (Metric.subsetSupDist (S x) (T y)) Metric.subsetSupDist_nonneg = r :=
    NNReal.coe_injective hr.symm
  exact hr' ▸ h.apply_le hxy

/-- Additive $\mathbb{R}_{\ge 0}$ form of the contractive inequality at a comparable pair. -/
theorem IsGenWeakContraction.add_le {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (h : IsGenWeakContraction S T ψ φ) {x y : X} (hxy : IsComparablePair x y) :
    ψ (NNReal.mk (Metric.subsetSupDist (S x) (T y)) Metric.subsetSupDist_nonneg) +
        φ (genContractionMax S T x y) ≤
      ψ (genContractionMax S T x y) := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add]
  linarith [h.apply_le hxy]

/-- Symmetry of `IsGenWeakContraction` under swapping $S$ and $T$. -/
theorem IsGenWeakContraction.symm {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (h : IsGenWeakContraction S T ψ φ) : IsGenWeakContraction T S ψ φ := by
  refine isGenWeakContraction_iff.mpr
    ⟨h.isBoundedNonemptyValued_right, h.isBoundedNonemptyValued_left, fun x y hxy ↦ ?_⟩
  rw [genContractionMax_swap S T y x]
  exact h.apply_real_le hxy.symm (Metric.subsetSupDist_comm (T x) (S y))

/-- Forward `OrderDual` transfer for `IsGenWeakContraction`. -/
theorem IsGenWeakContraction.orderDual {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (h : IsGenWeakContraction S T ψ φ) :
    IsGenWeakContraction (fun x : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' S (OrderDual.ofDual x))
      (fun y : Xᵒᵈ ↦ OrderDual.ofDual ⁻¹' T (OrderDual.ofDual y)) ψ φ := by
  refine isGenWeakContraction_iff.mpr
    ⟨isBoundedNonemptyValued_orderDual_iff.mpr h.isBoundedNonemptyValued_left,
      isBoundedNonemptyValued_orderDual_iff.mpr h.isBoundedNonemptyValued_right,
      fun x y hxy ↦ ?_⟩
  have hM := genContractionMax_orderDual S T (OrderDual.ofDual x) (OrderDual.ofDual y)
  simp only [OrderDual.toDual_ofDual] at hM
  rw [hM]
  exact h.apply_real_le (isComparablePair_ofDual_iff.mpr hxy) (subsetSupDist_orderDual _ _)

end IsGenWeakContraction

/-! ### Control-Function Class $\Upsilon$ and Zero-Detecting Sequences -/

section ControlFunctions

/-- The class $\Upsilon$ of monotone functions $\psi : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$
such that whenever two sequences in $\mathbb{R}_{\ge 0}$ converge to a common limit, their
$\psi$-images also converge to a common limit. -/
def Upsilon : Set (ℝ≥0 → ℝ≥0) :=
  {ψ | Monotone ψ ∧ ∀ ⦃a b : ℕ → ℝ≥0⦄ ⦃L : ℝ≥0⦄,
    Filter.Tendsto a Filter.atTop (nhds L) →
    Filter.Tendsto b Filter.atTop (nhds L) →
    ∃ M : ℝ≥0, Filter.Tendsto (ψ ∘ a) Filter.atTop (nhds M) ∧
      Filter.Tendsto (ψ ∘ b) Filter.atTop (nhds M)}

/-- Definitional unfolding of `Upsilon`. -/
lemma upsilon_def :
    Upsilon = {ψ | Monotone ψ ∧ ∀ ⦃a b : ℕ → ℝ≥0⦄ ⦃L : ℝ≥0⦄,
      Filter.Tendsto a Filter.atTop (nhds L) →
      Filter.Tendsto b Filter.atTop (nhds L) →
      ∃ M : ℝ≥0, Filter.Tendsto (ψ ∘ a) Filter.atTop (nhds M) ∧
        Filter.Tendsto (ψ ∘ b) Filter.atTop (nhds M)} := by
  rfl

/-- Membership characterization for `Upsilon`. -/
@[grind =]
lemma mem_upsilon_iff {ψ : ℝ≥0 → ℝ≥0} :
    ψ ∈ Upsilon ↔ Monotone ψ ∧ ∀ ⦃a b : ℕ → ℝ≥0⦄ ⦃L : ℝ≥0⦄,
      Filter.Tendsto a Filter.atTop (nhds L) →
      Filter.Tendsto b Filter.atTop (nhds L) →
      ∃ M : ℝ≥0, Filter.Tendsto (ψ ∘ a) Filter.atTop (nhds M) ∧
        Filter.Tendsto (ψ ∘ b) Filter.atTop (nhds M) := by
  rw [upsilon_def, Set.mem_ofPred_eq]

/-- Every function in `Upsilon` is monotone. -/
theorem monotone_of_mem_upsilon {ψ : ℝ≥0 → ℝ≥0} (hψ : ψ ∈ Upsilon) : Monotone ψ :=
  (mem_upsilon_iff.mp hψ).1

/-- If $\psi \in \Upsilon$ and two sequences $a, b : \mathbb{N} \to \mathbb{R}_{\ge 0}$ converge
to a common limit $L$, then $(\psi(a_n) : \mathbb{R}) - (\psi(b_n) : \mathbb{R}) \to 0$. -/
theorem tendsto_sub_coe_of_mem_upsilon {ψ : ℝ≥0 → ℝ≥0} (hψ : ψ ∈ Upsilon)
    {a b : ℕ → ℝ≥0} {L : ℝ≥0}
    (ha : Filter.Tendsto a Filter.atTop (nhds L))
    (hb : Filter.Tendsto b Filter.atTop (nhds L)) :
    Filter.Tendsto (fun n ↦ (ψ (a n) : ℝ) - (ψ (b n) : ℝ)) Filter.atTop (nhds 0) := by
  obtain ⟨M, haM, hbM⟩ := (mem_upsilon_iff.mp hψ).2 ha hb
  have haR : Filter.Tendsto (fun n ↦ (ψ (a n) : ℝ)) Filter.atTop (nhds (M : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp haM
  have hbR : Filter.Tendsto (fun n ↦ (ψ (b n) : ℝ)) Filter.atTop (nhds (M : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hbM
  simpa only [sub_self] using haR.sub hbR

/-- Topological characterization of $\Upsilon$: a map $\psi : \mathbb{R}_{\ge 0} \to
\mathbb{R}_{\ge 0}$ belongs to $\Upsilon$ if and only if $\psi$ is monotone and continuous. -/
theorem mem_upsilon_iff_monotone_and_continuous {ψ : ℝ≥0 → ℝ≥0} :
    ψ ∈ Upsilon ↔ Monotone ψ ∧ Continuous ψ := by
  rw [mem_upsilon_iff]
  refine ⟨fun ⟨hmono, hlim⟩ ↦ ⟨hmono, ?_⟩, fun ⟨hmono, hcont⟩ ↦ ⟨hmono, fun a b L ha hb ↦ ?_⟩⟩
  · have hseq : SeqContinuous ψ := by
      intro a L ha
      obtain ⟨M, haM, hbM⟩ := hlim ha (tendsto_const_nhds (x := L))
      have hM : M = ψ L := tendsto_nhds_unique hbM tendsto_const_nhds
      exact hM ▸ haM
    exact hseq.continuous
  · exact ⟨ψ L, (hcont.tendsto L).comp ha, (hcont.tendsto L).comp hb⟩

/-- Every function in `Upsilon` is continuous. -/
theorem continuous_of_mem_upsilon {ψ : ℝ≥0 → ℝ≥0} (hψ : ψ ∈ Upsilon) : Continuous ψ :=
  (mem_upsilon_iff_monotone_and_continuous.mp hψ).2

/-- If $\varphi : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ detects convergence to $0$ along
sequences, then $\varphi(r) = 0$ implies $r = 0$. -/
theorem eq_zero_of_apply_eq_zero {φ : ℝ≥0 → ℝ≥0}
    (hφ : ∀ t : ℕ → ℝ≥0,
      Filter.Tendsto (φ ∘ t) Filter.atTop (nhds 0) →
        Filter.Tendsto t Filter.atTop (nhds 0))
    {r : ℝ≥0} (hr : φ r = 0) : r = 0 := by
  have ht0 : Filter.Tendsto (φ ∘ fun _ : ℕ ↦ r) Filter.atTop (nhds 0) := by
    change Filter.Tendsto (fun _ : ℕ ↦ φ r) Filter.atTop (nhds 0)
    rw [hr]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds (hφ (fun _ ↦ r) ht0)

end ControlFunctions

/-! ### Algebraic Consequences of Generalized Weak Contractions -/

section AlgebraicConsequences

/-- For any comparable pair $(x, y)$ in a metric space, a generalized $(\psi, \varphi)$-weak
contraction with monotone $\psi$ and zero-detecting $\varphi$ satisfies
$\delta(Sx, Ty) \le M(x, y)$ in $\mathbb{R}_{\ge 0}$. -/
theorem subsetSupDist_le_genContractionMax {X : Type*} [MetricSpace X] [LE X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (hST : IsGenWeakContraction S T ψ φ)
    (hψ_mono : Monotone ψ)
    (hφ0 : ∀ r : ℝ≥0, φ r = 0 → r = 0)
    {x y : X} (hxy : IsComparablePair x y) :
    NNReal.mk (Metric.subsetSupDist (S x) (T y)) Metric.subsetSupDist_nonneg ≤
      genContractionMax S T x y := by
  let d : ℝ≥0 := NNReal.mk (Metric.subsetSupDist (S x) (T y)) Metric.subsetSupDist_nonneg
  change d ≤ genContractionMax S T x y
  by_contra! hlt
  have hψ_le : ψ (genContractionMax S T x y) ≤ ψ d := hψ_mono hlt.le
  have hadd : ψ d + φ (genContractionMax S T x y) ≤ ψ d :=
    (hST.add_le hxy).trans hψ_le
  have hφ_eq : φ (genContractionMax S T x y) = 0 := by
    rw [← NNReal.coe_eq_zero]
    have hcoe := NNReal.coe_le_coe.mpr hadd
    rw [NNReal.coe_add] at hcoe
    linarith [NNReal.coe_nonneg (φ (genContractionMax S T x y))]
  have hM0 : genContractionMax S T x y = 0 := hφ0 _ hφ_eq
  have hxy_eq : x = y := by
    have hd0 : nndist x y ≤ 0 := hM0 ▸ nndist_le_genContractionMax S T x y
    exact nndist_eq_zero.mp (nonpos_iff_eq_zero.mp hd0)
  have hSx : S x = {x} := by
    have hs0 : NNReal.mk (Metric.subsetSupDist {x} (S x)) Metric.subsetSupDist_nonneg ≤ 0 :=
      hM0 ▸ subsetSupDist_left_le_genContractionMax S T x y
    have hs0R : Metric.subsetSupDist {x} (S x) = 0 :=
      le_antisymm (NNReal.coe_le_coe.mpr hs0) Metric.subsetSupDist_nonneg
    exact (subsetSupDist_singleton_left_eq_zero_iff
      (hST.isBoundedNonemptyValued_left.isBoundedNonempty x)).mp hs0R
  have hTy : T y = {y} := by
    have ht0 : NNReal.mk (Metric.subsetSupDist {y} (T y)) Metric.subsetSupDist_nonneg ≤ 0 :=
      hM0 ▸ subsetSupDist_right_le_genContractionMax S T x y
    have ht0R : Metric.subsetSupDist {y} (T y) = 0 :=
      le_antisymm (NNReal.coe_le_coe.mpr ht0) Metric.subsetSupDist_nonneg
    exact (subsetSupDist_singleton_left_eq_zero_iff
      (hST.isBoundedNonemptyValued_right.isBoundedNonempty y)).mp ht0R
  have hd0 : d = 0 := by
    ext
    rw [NNReal.coe_mk, NNReal.coe_zero, hSx, hTy, ← hxy_eq,
      Metric.subsetSupDist_singleton_singleton, dist_self]
  rw [hM0, hd0] at hlt
  exact lt_irrefl 0 hlt

/-- Under a generalized $(\psi, \varphi)$-weak contraction with zero-detecting $\varphi$ on a
preordered metric space, $u$ is an end point of $S$ if and only if $u$ is an end point of $T$. -/
theorem isMultivaluedEndPt_left_iff_right {X : Type*} [MetricSpace X] [Preorder X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (hST : IsGenWeakContraction S T ψ φ)
    (hφ0 : ∀ r : ℝ≥0, φ r = 0 → r = 0) {u : X} :
    IsMultivaluedEndPt S u ↔ IsMultivaluedEndPt T u := by
  have aux : ∀ {F G : X → Set X}, IsGenWeakContraction F G ψ φ →
      IsMultivaluedEndPt F u → IsMultivaluedEndPt G u := by
    intro F G hFG hu
    have hFu : F u = {u} := isMultivaluedEndPt_iff.mp hu
    have hGu_bnd : Metric.IsBoundedNonempty (G u) :=
      hFG.isBoundedNonemptyValued_right.isBoundedNonempty u
    let r : ℝ≥0 := NNReal.mk (Metric.subsetSupDist {u} (G u)) Metric.subsetSupDist_nonneg
    have hineq := hFG.apply_real_le (isComparablePair_self u) (r := r) (by
      rw [NNReal.coe_mk, hFu])
    rw [genContractionMax_self_of_left_endPt hu hGu_bnd] at hineq
    have hφ_eq : φ r = 0 := by
      rw [← NNReal.coe_eq_zero]
      linarith [NNReal.coe_nonneg (φ r)]
    have hdist0 : Metric.subsetSupDist {u} (G u) = 0 := congrArg NNReal.toReal (hφ0 r hφ_eq)
    exact isMultivaluedEndPt_iff.mpr
      ((subsetSupDist_singleton_left_eq_zero_iff hGu_bnd).mp hdist0)
  exact ⟨aux hST, aux hST.symm⟩

/-- Any two comparable common end points of a generalized $(\psi, \varphi)$-weak contraction with
zero-detecting $\varphi$ on a metric space are equal. -/
theorem eq_of_isCommonEndPt_of_isComparablePair {X : Type*} [MetricSpace X] [LE X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (hST : IsGenWeakContraction S T ψ φ)
    (hφ0 : ∀ r : ℝ≥0, φ r = 0 → r = 0)
    {u v : X} (hu : IsCommonEndPt S T u) (hv : IsCommonEndPt S T v)
    (huv : IsComparablePair u v) : u = v := by
  obtain ⟨huS, _⟩ := isCommonEndPt_iff_isMultivaluedEndPt.mp hu
  obtain ⟨_, hvT⟩ := isCommonEndPt_iff_isMultivaluedEndPt.mp hv
  have hSu : S u = {u} := isMultivaluedEndPt_iff.mp huS
  have hTv : T v = {v} := isMultivaluedEndPt_iff.mp hvT
  have hineq := hST.apply_real_le huv (r := nndist u v) (by
    rw [hSu, hTv, Metric.subsetSupDist_singleton_singleton, coe_nndist])
  rw [genContractionMax_of_commonEndPt hu hv] at hineq
  have hφ_eq : φ (nndist u v) = 0 := by
    rw [← NNReal.coe_eq_zero]
    linarith [NNReal.coe_nonneg (φ (nndist u v))]
  exact nndist_eq_zero.mp (hφ0 _ hφ_eq)

end AlgebraicConsequences

end Papers.arxiv_2305_09570
