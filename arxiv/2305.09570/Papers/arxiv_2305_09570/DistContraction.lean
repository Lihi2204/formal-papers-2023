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

public import Papers.arxiv_2305_09570.CommonEndPoint
public import PaperLib.Topology.FixedPoint.AlteringDistance

/-!
# Iterated, Linear, and Distance-Weak Contraction Corollaries

This module formalizes Corollaries 1–3 (`\label{CorollaryNazSe:1}`–`\label{CorollaryNazSe:3}`) of
Section 2 of Talat Nazir and Sergei Silvestrov, *"Common end points of multivalued mappings in
ordered metric spaces"* (`arXiv:2305.09570v1`, `main.tex`,
lines 700–762) on complete ordered $L_\downarrow$ metric spaces under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **$k$-th iterate generalized $(\psi, \varphi)$-weak contractions**:
   `exists_commonEndPt_of_multivaluedIter` and `existsUnique_commonEndPt_of_multivaluedIter`.
2. **Linear contractions in the four-term gauge $M(x, y)$**:
   `exists_commonEndPt_of_linear_genContractionMax` and
   `existsUnique_commonEndPt_of_linear_genContractionMax`.
3. **Distance $(\psi, \varphi)$-weak contractions with altering distance $\psi$ and lower
   semicontinuous $\varphi$**:
   `exists_commonEndPt_of_dist_weakContraction` and
   `existsUnique_commonEndPt_of_dist_weakContraction`, bridging with `IsAlteringDistance`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_09570

open scoped NNReal

/-! ### Iterated Generalized $(\psi, \varphi)$-Weak Contractions -/

section MultivaluedIter

/-- Existence of a common end point $Su = Tu = \{u\}$ on a complete ordered $L_\downarrow$ metric
space when $S$ and $T$ are partially dominated and their $k$-fold multivalued iterates $S^k, T^k$
($k \ge 1$) satisfy a generalized $(\psi, \varphi)$-weak contractive condition. -/
theorem exists_commonEndPt_of_multivaluedIter
    {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X] [IsOrderedLDownMetricSpace X]
    {S T : X → Set X} {k : ℕ} {ψ φ : ℝ≥0 → ℝ≥0}
    (hk : 1 ≤ k) (hS_dom : IsPartiallyDominated S) (hT_dom : IsPartiallyDominated T)
    (hSkT : IsGenWeakContraction (multivaluedIter S k) (multivaluedIter T k) ψ φ)
    (hψ : ψ ∈ Upsilon)
    (hφ : ∀ t : ℕ → ℝ≥0,
      Filter.Tendsto (φ ∘ t) Filter.atTop (nhds 0) →
        Filter.Tendsto t Filter.atTop (nhds 0)) :
    ∃ u : X, IsCommonEndPt S T u := by
  obtain ⟨u, hu⟩ := exists_commonEndPt_of_isPartiallyDominated
    (hS_dom.multivaluedIter k) (hT_dom.multivaluedIter k) hSkT hψ hφ
  exact ⟨u, isCommonEndPt_iff_isMultivaluedEndPt.mpr
    ⟨hS_dom.isMultivaluedEndPt_of_multivaluedIter hk hu.left,
     hT_dom.isMultivaluedEndPt_of_multivaluedIter hk hu.right⟩⟩

/-- Existence and uniqueness of a common end point $Su = Tu = \{u\}$ on a complete ordered
$L_\downarrow$ metric space when $S$ and $T$ are partially dominated, their $k$-fold multivalued
iterates $S^k, T^k$ ($k \ge 1$) satisfy a generalized $(\psi, \varphi)$-weak contractive condition,
and common end points of $S^k$ and $T^k$ are pairwise comparable. -/
theorem existsUnique_commonEndPt_of_multivaluedIter
    {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X] [IsOrderedLDownMetricSpace X]
    {S T : X → Set X} {k : ℕ} {ψ φ : ℝ≥0 → ℝ≥0}
    (hk : 1 ≤ k) (hS_dom : IsPartiallyDominated S) (hT_dom : IsPartiallyDominated T)
    (hSkT : IsGenWeakContraction (multivaluedIter S k) (multivaluedIter T k) ψ φ)
    (hψ : ψ ∈ Upsilon)
    (hφ : ∀ t : ℕ → ℝ≥0,
      Filter.Tendsto (φ ∘ t) Filter.atTop (nhds 0) →
        Filter.Tendsto t Filter.atTop (nhds 0))
    (hcomp : ∀ ⦃u v : X⦄,
      IsCommonEndPt (multivaluedIter S k) (multivaluedIter T k) u →
      IsCommonEndPt (multivaluedIter S k) (multivaluedIter T k) v →
        IsComparablePair u v) :
    ∃! u : X, IsCommonEndPt S T u := by
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_commonEndPt_of_isPartiallyDominated
    (hS_dom.multivaluedIter k) (hT_dom.multivaluedIter k) hSkT hψ hφ hcomp
  refine ⟨u, isCommonEndPt_iff_isMultivaluedEndPt.mpr
    ⟨hS_dom.isMultivaluedEndPt_of_multivaluedIter hk hu.left,
     hT_dom.isMultivaluedEndPt_of_multivaluedIter hk hu.right⟩, fun v hv ↦ hu_uniq v ?_⟩
  exact isCommonEndPt_iff_isMultivaluedEndPt.mpr
    ⟨hv.left.multivaluedIter k, hv.right.multivaluedIter k⟩

end MultivaluedIter

/-! ### Linear Contractions in $M(x, y)$ -/

section LinearGenContractionMax

private lemma isGenWeakContraction_of_linear_genContractionMax
    {X : Type*} [PseudoMetricSpace X] [LE X] {S T : X → Set X} {r : ℝ}
    (hS : Metric.IsBoundedNonemptyValued S) (hT : Metric.IsBoundedNonemptyValued T)
    (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      Metric.subsetSupDist (S x) (T y) ≤ r * (genContractionMax S T x y : ℝ)) :
    IsGenWeakContraction S T id (fun t ↦ Real.toNNReal (1 - r) * t) := by
  refine isGenWeakContraction_iff.mpr ⟨hS, hT, fun x y hxy ↦ ?_⟩
  change Metric.subsetSupDist (S x) (T y) ≤
    (genContractionMax S T x y : ℝ) -
      ((Real.toNNReal (1 - r) * genContractionMax S T x y : ℝ≥0) : ℝ)
  rw [NNReal.coe_mul, Real.coe_toNNReal (1 - r) (sub_nonneg.mpr (Set.mem_Ico.mp hr).2.le)]
  linarith [hcontr hxy]

private lemma tendsto_zero_of_const_mul_tendsto_zero
    {c : ℝ≥0} (hc : 0 < c) (t : ℕ → ℝ≥0)
    (ht : Filter.Tendsto ((fun s ↦ c * s) ∘ t) Filter.atTop (nhds 0)) :
    Filter.Tendsto t Filter.atTop (nhds 0) := by
  have heq : t = fun n ↦ c⁻¹ * (c * t n) :=
    funext fun n ↦ (inv_mul_cancel_left₀ hc.ne' (t n)).symm
  rw [heq]
  simpa only [Function.comp_def, mul_zero] using ht.const_mul c⁻¹

/-- Existence of a common end point $Su = Tu = \{u\}$ on a complete ordered $L_\downarrow$ metric
space for partially dominated mappings $S, T : X \to B(X)$ satisfying the linear contractive bound
$\delta(Sx, Ty) \le r M(x, y)$ on comparable pairs with $r \in [0, 1)$. -/
theorem exists_commonEndPt_of_linear_genContractionMax
    {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X] [IsOrderedLDownMetricSpace X]
    {S T : X → Set X} {r : ℝ}
    (hS : Metric.IsBoundedNonemptyValued S) (hT : Metric.IsBoundedNonemptyValued T)
    (hS_dom : IsPartiallyDominated S) (hT_dom : IsPartiallyDominated T)
    (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      Metric.subsetSupDist (S x) (T y) ≤ r * (genContractionMax S T x y : ℝ)) :
    ∃ u : X, IsCommonEndPt S T u :=
  exists_commonEndPt_of_isPartiallyDominated hS_dom hT_dom
    (isGenWeakContraction_of_linear_genContractionMax hS hT hr hcontr)
    (mem_upsilon_iff_monotone_and_continuous.mpr ⟨monotone_id, continuous_id⟩)
    (tendsto_zero_of_const_mul_tendsto_zero
      (Real.toNNReal_pos.mpr (sub_pos.mpr (Set.mem_Ico.mp hr).2)))

/-- Existence and uniqueness of a common end point $Su = Tu = \{u\}$ on a complete ordered
$L_\downarrow$ metric space for partially dominated mappings $S, T : X \to B(X)$ satisfying
$\delta(Sx, Ty) \le r M(x, y)$ on comparable pairs with $r \in [0, 1)$ when common end points are
pairwise comparable. -/
theorem existsUnique_commonEndPt_of_linear_genContractionMax
    {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X] [IsOrderedLDownMetricSpace X]
    {S T : X → Set X} {r : ℝ}
    (hS : Metric.IsBoundedNonemptyValued S) (hT : Metric.IsBoundedNonemptyValued T)
    (hS_dom : IsPartiallyDominated S) (hT_dom : IsPartiallyDominated T)
    (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      Metric.subsetSupDist (S x) (T y) ≤ r * (genContractionMax S T x y : ℝ))
    (hcomp : ∀ ⦃u v : X⦄, IsCommonEndPt S T u → IsCommonEndPt S T v → IsComparablePair u v) :
    ∃! u : X, IsCommonEndPt S T u :=
  existsUnique_commonEndPt_of_isPartiallyDominated hS_dom hT_dom
    (isGenWeakContraction_of_linear_genContractionMax hS hT hr hcontr)
    (mem_upsilon_iff_monotone_and_continuous.mpr ⟨monotone_id, continuous_id⟩)
    (tendsto_zero_of_const_mul_tendsto_zero
      (Real.toNNReal_pos.mpr (sub_pos.mpr (Set.mem_Ico.mp hr).2)))
    hcomp

end LinearGenContractionMax

/-! ### Distance $(\psi, \varphi)$-Weak Contractions -/

section DistWeakContraction

private lemma mk_subsetSupDist_singleton_singleton {X : Type*} [PseudoMetricSpace X] (a b : X) :
    NNReal.mk (Metric.subsetSupDist {a} {b}) Metric.subsetSupDist_nonneg = nndist a b :=
  NNReal.coe_injective (by rw [NNReal.coe_mk, Metric.subsetSupDist_singleton_singleton, coe_nndist])

private lemma le_of_psi_phi_sub_le {ψ φ : ℝ≥0 → ℝ≥0}
    (hψ_mono : Monotone ψ) (hψ_zero : ∀ t : ℝ≥0, ψ t = 0 ↔ t = 0)
    (hφ_zero : ∀ t : ℝ≥0, φ t = 0 ↔ t = 0) {a b : ℝ≥0}
    (hle : (ψ a : ℝ) ≤ (ψ b : ℝ) - (φ b : ℝ)) : a ≤ b := by
  by_contra! hlt
  have hψ_le : (ψ b : ℝ) ≤ (ψ a : ℝ) := NNReal.coe_le_coe.mpr (hψ_mono hlt.le)
  have hφ0 : φ b = 0 := by rw [← NNReal.coe_eq_zero]; linarith [NNReal.coe_nonneg (φ b)]
  have hb0 : b = 0 := (hφ_zero b).mp hφ0
  rw [hb0, (hψ_zero 0).mpr rfl, (hφ_zero 0).mpr rfl, NNReal.coe_zero, sub_self] at hle
  have hψa0 : ψ a = 0 := by
    rw [← NNReal.coe_eq_zero]
    exact le_antisymm hle (NNReal.coe_nonneg (ψ a))
  have ha0 : a = 0 := (hψ_zero a).mp hψa0
  rw [hb0, ha0] at hlt
  exact lt_irrefl 0 hlt

private lemma eq_zero_of_tendsto_psi_lsc_contraction {ψ φ : ℝ≥0 → ℝ≥0}
    (hψ_cont : Continuous ψ) (hφ_lsc : LowerSemicontinuous φ)
    (hφ_zero : ∀ t : ℝ≥0, φ t = 0 ↔ t = 0) {s m : ℕ → ℝ≥0} {L : ℝ≥0}
    (hs : Filter.Tendsto s Filter.atTop (nhds L))
    (hm : Filter.Tendsto m Filter.atTop (nhds L))
    (hle : ∀ k, (ψ (s k) : ℝ) ≤ (ψ (m k) : ℝ) - (φ (m k) : ℝ)) : L = 0 := by
  have hsR : Filter.Tendsto (fun k ↦ (ψ (s k) : ℝ)) Filter.atTop (nhds (ψ L : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp ((hψ_cont.tendsto L).comp hs)
  have hmR : Filter.Tendsto (fun k ↦ (ψ (m k) : ℝ)) Filter.atTop (nhds (ψ L : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp ((hψ_cont.tendsto L).comp hm)
  have hsub : Filter.Tendsto (fun k ↦ (ψ (m k) : ℝ) - (ψ (s k) : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [sub_self] using hmR.sub hsR
  have hφR : Filter.Tendsto (fun k ↦ (φ (m k) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub
      (fun _ ↦ NNReal.coe_nonneg _) (fun k ↦ by linarith [hle k])
  have hφm : Filter.Tendsto (φ ∘ m) Filter.atTop (nhds 0) := by
    rw [← NNReal.tendsto_coe, NNReal.coe_zero]; exact hφR
  by_contra hL
  have hφL_pos : 0 < φ L := pos_iff_ne_zero.mpr (mt (hφ_zero L).mp hL)
  have hev_gt : ∀ᶠ k in Filter.atTop, φ L / 2 < φ (m k) :=
    hm.eventually (hφ_lsc L (φ L / 2) (NNReal.half_lt_self hφL_pos.ne'))
  have hev_lt : ∀ᶠ k in Filter.atTop, φ (m k) < φ L / 2 :=
    hφm.eventually (gt_mem_nhds (half_pos hφL_pos))
  obtain ⟨_, hgt, hlt⟩ := (hev_gt.and hev_lt).exists
  exact lt_asymm hgt hlt

private lemma eq_singleton_of_dist_weakContraction {X : Type*} [MetricSpace X] [Preorder X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (hS : Metric.IsBoundedNonemptyValued S) (hT : Metric.IsBoundedNonemptyValued T)
    (hψ_zero : ∀ t : ℝ≥0, ψ t = 0 ↔ t = 0) (hφ_zero : ∀ t : ℝ≥0, φ t = 0 ↔ t = 0)
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      (ψ (NNReal.mk (Metric.subsetSupDist (S x) (T y)) Metric.subsetSupDist_nonneg) : ℝ) ≤
        (ψ (nndist x y) : ℝ) - (φ (nndist x y) : ℝ)) (z : X) :
    ∃ w : X, S z = {w} ∧ T z = {w} := by
  have hineq := hcontr (isComparablePair_self z)
  rw [nndist_self, (hψ_zero 0).mpr rfl, (hφ_zero 0).mpr rfl, NNReal.coe_zero, sub_self] at hineq
  have hψ0 : ψ (NNReal.mk (Metric.subsetSupDist (S z) (T z)) Metric.subsetSupDist_nonneg) = 0 := by
    rw [← NNReal.coe_eq_zero]
    exact le_antisymm hineq (NNReal.coe_nonneg _)
  have hdist0 : Metric.subsetSupDist (S z) (T z) = 0 :=
    congrArg NNReal.toReal ((hψ_zero _).mp hψ0)
  exact (subsetSupDist_eq_zero_iff (hS.isBoundedNonempty z) (hT.isBoundedNonempty z)).mp hdist0

private noncomputable def distOrbit {X : Type*} [LE X] {S T : X → Set X}
    (hS_dom : IsPartiallyDominated S) (hT_dom : IsPartiallyDominated T) (x₀ : X) : ℕ → X
  | 0 => x₀
  | n + 1 =>
    if n % 2 = 0 then
      (isPartiallyDominated_iff.mp hS_dom (distOrbit hS_dom hT_dom x₀ n)).choose
    else
      (isPartiallyDominated_iff.mp hT_dom (distOrbit hS_dom hT_dom x₀ n)).choose

private lemma distOrbit_succ_le {X : Type*} [LE X] {S T : X → Set X}
    (hS_dom : IsPartiallyDominated S) (hT_dom : IsPartiallyDominated T) (x₀ : X) (n : ℕ) :
    distOrbit hS_dom hT_dom x₀ (n + 1) ≤ distOrbit hS_dom hT_dom x₀ n := by
  dsimp only [distOrbit]
  split_ifs
  · exact (isPartiallyDominated_iff.mp hS_dom _).choose_spec.2
  · exact (isPartiallyDominated_iff.mp hT_dom _).choose_spec.2

private lemma distOrbit_apply_eq_singleton {X : Type*} [MetricSpace X] [Preorder X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (hS : Metric.IsBoundedNonemptyValued S) (hT : Metric.IsBoundedNonemptyValued T)
    (hS_dom : IsPartiallyDominated S) (hT_dom : IsPartiallyDominated T)
    (hψ_zero : ∀ t : ℝ≥0, ψ t = 0 ↔ t = 0) (hφ_zero : ∀ t : ℝ≥0, φ t = 0 ↔ t = 0)
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      (ψ (NNReal.mk (Metric.subsetSupDist (S x) (T y)) Metric.subsetSupDist_nonneg) : ℝ) ≤
        (ψ (nndist x y) : ℝ) - (φ (nndist x y) : ℝ))
    (x₀ : X) (n : ℕ) :
    S (distOrbit hS_dom hT_dom x₀ n) = {distOrbit hS_dom hT_dom x₀ (n + 1)} ∧
      T (distOrbit hS_dom hT_dom x₀ n) = {distOrbit hS_dom hT_dom x₀ (n + 1)} := by
  obtain ⟨w, hSw, hTw⟩ := eq_singleton_of_dist_weakContraction hS hT hψ_zero hφ_zero hcontr
    (distOrbit hS_dom hT_dom x₀ n)
  have hmem : distOrbit hS_dom hT_dom x₀ (n + 1) ∈ ({w} : Set X) := by
    dsimp only [distOrbit]
    split_ifs
    · rw [← hSw]; exact (isPartiallyDominated_iff.mp hS_dom _).choose_spec.1
    · rw [← hTw]; exact (isPartiallyDominated_iff.mp hT_dom _).choose_spec.1
  have hw : distOrbit hS_dom hT_dom x₀ (n + 1) = w := Set.mem_singleton_iff.mp hmem
  rw [← hw] at hSw hTw
  exact ⟨hSw, hTw⟩

private lemma distOrbit_nndist_contr {X : Type*} [MetricSpace X] [Preorder X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (hS : Metric.IsBoundedNonemptyValued S) (hT : Metric.IsBoundedNonemptyValued T)
    (hS_dom : IsPartiallyDominated S) (hT_dom : IsPartiallyDominated T)
    (hψ_zero : ∀ t : ℝ≥0, ψ t = 0 ↔ t = 0) (hφ_zero : ∀ t : ℝ≥0, φ t = 0 ↔ t = 0)
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      (ψ (NNReal.mk (Metric.subsetSupDist (S x) (T y)) Metric.subsetSupDist_nonneg) : ℝ) ≤
        (ψ (nndist x y) : ℝ) - (φ (nndist x y) : ℝ))
    (x₀ : X) (r s : ℕ) :
    (ψ (nndist (distOrbit hS_dom hT_dom x₀ (r + 1)) (distOrbit hS_dom hT_dom x₀ (s + 1))) : ℝ) ≤
      (ψ (nndist (distOrbit hS_dom hT_dom x₀ r) (distOrbit hS_dom hT_dom x₀ s)) : ℝ) -
        (φ (nndist (distOrbit hS_dom hT_dom x₀ r) (distOrbit hS_dom hT_dom x₀ s)) : ℝ) := by
  have hanti : Antitone (distOrbit hS_dom hT_dom x₀) :=
    antitone_nat_of_succ_le (distOrbit_succ_le hS_dom hT_dom x₀)
  have hr := (distOrbit_apply_eq_singleton hS hT hS_dom hT_dom hψ_zero hφ_zero hcontr x₀ r).1
  have hs := (distOrbit_apply_eq_singleton hS hT hS_dom hT_dom hψ_zero hφ_zero hcontr x₀ s).2
  have hineq := hcontr (isComparablePair_of_antitone hanti r s)
  rwa [hr, hs, mk_subsetSupDist_singleton_singleton] at hineq

private lemma tendsto_distOrbit_succ_nndist {X : Type*} [MetricSpace X] [Preorder X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (hS : Metric.IsBoundedNonemptyValued S) (hT : Metric.IsBoundedNonemptyValued T)
    (hS_dom : IsPartiallyDominated S) (hT_dom : IsPartiallyDominated T)
    (hψ_cont : Continuous ψ) (hψ_mono : Monotone ψ) (hφ_lsc : LowerSemicontinuous φ)
    (hψ_zero : ∀ t : ℝ≥0, ψ t = 0 ↔ t = 0) (hφ_zero : ∀ t : ℝ≥0, φ t = 0 ↔ t = 0)
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      (ψ (NNReal.mk (Metric.subsetSupDist (S x) (T y)) Metric.subsetSupDist_nonneg) : ℝ) ≤
        (ψ (nndist x y) : ℝ) - (φ (nndist x y) : ℝ))
    (x₀ : X) :
    Filter.Tendsto
      (fun n ↦ nndist (distOrbit hS_dom hT_dom x₀ n) (distOrbit hS_dom hT_dom x₀ (n + 1)))
      Filter.atTop (nhds 0) := by
  let x := distOrbit hS_dom hT_dom x₀
  let c : ℕ → ℝ≥0 := fun n ↦ nndist (x n) (x (n + 1))
  have hc_step : ∀ n, (ψ (c (n + 1)) : ℝ) ≤ (ψ (c n) : ℝ) - (φ (c n) : ℝ) := fun n ↦
    distOrbit_nndist_contr hS hT hS_dom hT_dom hψ_zero hφ_zero hcontr x₀ n (n + 1)
  have hc_anti : Antitone c := antitone_nat_of_succ_le fun n ↦
    le_of_psi_phi_sub_le hψ_mono hψ_zero hφ_zero (hc_step n)
  have hc_lim : Filter.Tendsto c Filter.atTop (nhds (⨅ n, c n)) :=
    tendsto_atTop_ciInf hc_anti (OrderBot.bddBelow _)
  have hc_succ_lim : Filter.Tendsto (fun n ↦ c (n + 1)) Filter.atTop (nhds (⨅ n, c n)) :=
    hc_lim.comp (StrictMono.tendsto_atTop fun _ _ h ↦ Nat.add_lt_add_right h 1)
  have hL0 : (⨅ n, c n) = 0 :=
    eq_zero_of_tendsto_psi_lsc_contraction hψ_cont hφ_lsc hφ_zero hc_succ_lim hc_lim hc_step
  exact hL0 ▸ hc_lim

private lemma cauchySeq_distOrbit {X : Type*} [MetricSpace X] [Preorder X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (hS : Metric.IsBoundedNonemptyValued S) (hT : Metric.IsBoundedNonemptyValued T)
    (hS_dom : IsPartiallyDominated S) (hT_dom : IsPartiallyDominated T)
    (hψ_cont : Continuous ψ) (hψ_mono : Monotone ψ) (hφ_lsc : LowerSemicontinuous φ)
    (hψ_zero : ∀ t : ℝ≥0, ψ t = 0 ↔ t = 0) (hφ_zero : ∀ t : ℝ≥0, φ t = 0 ↔ t = 0)
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      (ψ (NNReal.mk (Metric.subsetSupDist (S x) (T y)) Metric.subsetSupDist_nonneg) : ℝ) ≤
        (ψ (nndist x y) : ℝ) - (φ (nndist x y) : ℝ))
    (x₀ : X) :
    CauchySeq (distOrbit hS_dom hT_dom x₀) := by
  classical
  let x := distOrbit hS_dom hT_dom x₀
  let c : ℕ → ℝ≥0 := fun n ↦ nndist (x n) (x (n + 1))
  have hc_lim : Filter.Tendsto c Filter.atTop (nhds 0) :=
    tendsto_distOrbit_succ_nndist hS hT hS_dom hT_dom hψ_cont hψ_mono hφ_lsc hψ_zero hφ_zero
      hcontr x₀
  rw [Metric.cauchySeq_iff]
  by_contra! hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  let ε₀ : ℝ≥0 := ⟨ε, hε.le⟩
  have hε₀ : 0 < ε₀ := Subtype.mk_lt_mk.mpr hε
  have hex : ∀ k : ℕ, ∃ p : ℕ, k ≤ p ∧ ∃ q : ℕ, p < q ∧ ε₀ ≤ nndist (x p) (x q) := by
    intro k
    obtain ⟨m, hm, n, hn, hmn⟩ := hbad k
    have hmn_nn : ε₀ ≤ nndist (x m) (x n) := Subtype.mk_le_mk.mpr hmn
    have hne : m ≠ n := by
      rintro rfl; rw [nndist_self] at hmn_nn; exact hε₀.not_ge hmn_nn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨m, hm, n, hlt, hmn_nn⟩
    · exact ⟨n, hn, m, hgt, nndist_comm (x m) (x n) ▸ hmn_nn⟩
  let p : ℕ → ℕ := fun k ↦ (hex k).choose
  have hp_ge : ∀ k, k ≤ p k := fun k ↦ (hex k).choose_spec.1
  have hq_ex : ∀ k, ∃ q : ℕ, p k < q ∧ ε₀ ≤ nndist (x (p k)) (x q) :=
    fun k ↦ (hex k).choose_spec.2
  let q : ℕ → ℕ := fun k ↦ Nat.find (hq_ex k)
  have hq_spec : ∀ k, p k < q k ∧ ε₀ ≤ nndist (x (p k)) (x (q k)) :=
    fun k ↦ Nat.find_spec (hq_ex k)
  have hprev_lt : ∀ k, nndist (x (p k)) (x (q k - 1)) < ε₀ := by
    intro k
    have hle : p k ≤ q k - 1 := by have := (hq_spec k).1; omega
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, nndist_self]; exact hε₀
    · have hlt_find : q k - 1 < Nat.find (hq_ex k) := by
        change q k - 1 < q k; have := (hq_spec k).1; omega
      have hmin := Nat.find_min (hq_ex k) hlt_find
      push Not at hmin
      exact hmin hlt
  have hq_pred_lim : Filter.Tendsto (fun k ↦ c (q k - 1)) Filter.atTop (nhds 0) :=
    hc_lim.comp (Filter.tendsto_atTop.mpr fun N ↦
      Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by
        have := hp_ge k; have := (hq_spec k).1; omega⟩)
  have hd_lim : Filter.Tendsto (fun k ↦ nndist (x (p k)) (x (q k))) Filter.atTop (nhds ε₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hq_pred_lim)
      (fun k ↦ (hq_spec k).2) (fun k ↦ ?_)
    have hq_eq : q k - 1 + 1 = q k := by have := (hq_spec k).1; omega
    calc nndist (x (p k)) (x (q k))
        ≤ nndist (x (p k)) (x (q k - 1)) + nndist (x (q k - 1)) (x (q k)) :=
          nndist_triangle _ _ _
      _ ≤ ε₀ + c (q k - 1) := by
          refine add_le_add (hprev_lt k).le ?_
          dsimp only [c]; rw [hq_eq]
  have hp_lim : Filter.Tendsto (fun k ↦ (c (p k) : ℝ)) Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (c ∘ p) Filter.atTop (nhds 0) :=
      hc_lim.comp (Filter.tendsto_atTop.mpr fun N ↦
        Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ (hp_ge k).trans' hk⟩)
    simpa only [Function.comp_def, NNReal.coe_zero] using NNReal.tendsto_coe.mpr h
  have hq_lim : Filter.Tendsto (fun k ↦ (c (q k) : ℝ)) Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (c ∘ q) Filter.atTop (nhds 0) :=
      hc_lim.comp (Filter.tendsto_atTop.mpr fun N ↦
        Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by
          have := hp_ge k; have := (hq_spec k).1; omega⟩)
    simpa only [Function.comp_def, NNReal.coe_zero] using NNReal.tendsto_coe.mpr h
  have hd_succ_lim :
      Filter.Tendsto (fun k ↦ nndist (x (p k + 1)) (x (q k + 1))) Filter.atTop (nhds ε₀) := by
    rw [← NNReal.tendsto_coe]
    have hdR := NNReal.tendsto_coe.mpr hd_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (hdR.sub hp_lim).sub hq_lim)
      (by simpa using (hdR.add hp_lim).add hq_lim)
      (fun k ↦ ?_) (fun k ↦ ?_)
    · have htri := dist_triangle4 (x (p k)) (x (p k + 1)) (x (q k + 1)) (x (q k))
      rw [dist_comm (x (q k + 1)) (x (q k))] at htri
      change dist (x (p k)) (x (q k)) - dist (x (p k)) (x (p k + 1)) -
        dist (x (q k)) (x (q k + 1)) ≤ dist (x (p k + 1)) (x (q k + 1))
      linarith
    · have htri := dist_triangle4 (x (p k + 1)) (x (p k)) (x (q k)) (x (q k + 1))
      rw [dist_comm (x (p k + 1)) (x (p k))] at htri
      change dist (x (p k + 1)) (x (q k + 1)) ≤
        dist (x (p k)) (x (q k)) + dist (x (p k)) (x (p k + 1)) + dist (x (q k)) (x (q k + 1))
      linarith
  have hε0 : ε₀ = 0 := eq_zero_of_tendsto_psi_lsc_contraction hψ_cont hφ_lsc hφ_zero
    hd_succ_lim hd_lim fun k ↦
      distOrbit_nndist_contr hS hT hS_dom hT_dom hψ_zero hφ_zero hcontr x₀ (p k) (q k)
  exact hε₀.ne' hε0

/-- Existence of a common end point $Su = Tu = \{u\}$ on a complete ordered $L_\downarrow$ metric
space for partially dominated mappings $S, T : X \to B(X)$ satisfying
$\psi(\delta(Sx, Ty)) \le \psi(d(x, y)) - \varphi(d(x, y))$ on comparable pairs, where $\psi$ is
an altering distance function, $\varphi$ is lower semicontinuous, and $\varphi(t) = 0 \iff t = 0$.
-/
theorem exists_commonEndPt_of_dist_weakContraction
    {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X] [IsOrderedLDownMetricSpace X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (hS : Metric.IsBoundedNonemptyValued S) (hT : Metric.IsBoundedNonemptyValued T)
    (hS_dom : IsPartiallyDominated S) (hT_dom : IsPartiallyDominated T)
    (hψ : IsAlteringDistance ψ) (hφ_lsc : LowerSemicontinuous φ)
    (hφ_zero : ∀ t : ℝ≥0, φ t = 0 ↔ t = 0)
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      (ψ (NNReal.mk (Metric.subsetSupDist (S x) (T y)) Metric.subsetSupDist_nonneg) : ℝ) ≤
        (ψ (nndist x y) : ℝ) - (φ (nndist x y) : ℝ)) :
    ∃ u : X, IsCommonEndPt S T u := by
  obtain ⟨x₀⟩ := Metric.IsOrderedLDownMetricSpace.nonempty' X
  let x := distOrbit hS_dom hT_dom x₀
  have hψ_zero : ∀ t : ℝ≥0, ψ t = 0 ↔ t = 0 := fun _ ↦ hψ.map_eq_zero_iff
  obtain ⟨u, hu_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_distOrbit hS hT hS_dom hT_dom hψ.continuous hψ.monotone hφ_lsc hψ_zero
      hφ_zero hcontr x₀)
  have hu_le : ∀ n, u ≤ x n :=
    Metric.IsOrderedLDownMetricSpace.le_of_tendsto_antitone
      (antitone_nat_of_succ_le (distOrbit_succ_le hS_dom hT_dom x₀)) hu_lim
  obtain ⟨w, hSu, hTu⟩ := eq_singleton_of_dist_weakContraction hS hT hψ_zero hφ_zero hcontr u
  have hw_le : ∀ n, nndist w (x (n + 1)) ≤ nndist u (x n) := by
    intro n
    have hTxn :=
      (distOrbit_apply_eq_singleton hS hT hS_dom hT_dom hψ_zero hφ_zero hcontr x₀ n).2
    have hineq := hcontr (isComparablePair_of_le (hu_le n))
    rw [hSu, hTxn, mk_subsetSupDist_singleton_singleton] at hineq
    exact le_of_psi_phi_sub_le hψ.monotone hψ_zero hφ_zero hineq
  have hx_succ_lim : Filter.Tendsto (fun n ↦ x (n + 1)) Filter.atTop (nhds u) :=
    hu_lim.comp (StrictMono.tendsto_atTop fun _ _ h ↦ Nat.add_lt_add_right h 1)
  have hwu_lim : Filter.Tendsto (fun n ↦ nndist w (x (n + 1))) Filter.atTop (nhds (nndist w u)) :=
    tendsto_const_nhds.nndist hx_succ_lim
  have huu_lim : Filter.Tendsto (fun n ↦ nndist u (x n)) Filter.atTop (nhds 0) := by
    rw [← nndist_self u]
    exact tendsto_const_nhds.nndist hu_lim
  have hwu0 : nndist w u = 0 :=
    nonpos_iff_eq_zero.mp
      (le_of_tendsto_of_tendsto hwu_lim huu_lim (Filter.Eventually.of_forall hw_le))
  have hw_eq : w = u := nndist_eq_zero.mp hwu0
  exact ⟨u, isCommonEndPt_iff.mpr ⟨hw_eq ▸ hSu, hw_eq ▸ hTu⟩⟩

/-- Existence and uniqueness of a common end point $Su = Tu = \{u\}$ on a complete ordered
$L_\downarrow$ metric space for partially dominated mappings $S, T : X \to B(X)$ satisfying
$\psi(\delta(Sx, Ty)) \le \psi(d(x, y)) - \varphi(d(x, y))$ on comparable pairs, with altering
distance function $\psi$, lower semicontinuous $\varphi$, $\varphi(t) = 0 \iff t = 0$, and
pairwise comparable common end points. -/
theorem existsUnique_commonEndPt_of_dist_weakContraction
    {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X] [IsOrderedLDownMetricSpace X]
    {S T : X → Set X} {ψ φ : ℝ≥0 → ℝ≥0}
    (hS : Metric.IsBoundedNonemptyValued S) (hT : Metric.IsBoundedNonemptyValued T)
    (hS_dom : IsPartiallyDominated S) (hT_dom : IsPartiallyDominated T)
    (hψ : IsAlteringDistance ψ) (hφ_lsc : LowerSemicontinuous φ)
    (hφ_zero : ∀ t : ℝ≥0, φ t = 0 ↔ t = 0)
    (hcontr : ∀ ⦃x y : X⦄, IsComparablePair x y →
      (ψ (NNReal.mk (Metric.subsetSupDist (S x) (T y)) Metric.subsetSupDist_nonneg) : ℝ) ≤
        (ψ (nndist x y) : ℝ) - (φ (nndist x y) : ℝ))
    (hcomp : ∀ ⦃u v : X⦄, IsCommonEndPt S T u → IsCommonEndPt S T v → IsComparablePair u v) :
    ∃! u : X, IsCommonEndPt S T u := by
  obtain ⟨u, hu⟩ := exists_commonEndPt_of_dist_weakContraction hS hT hS_dom hT_dom
    hψ hφ_lsc hφ_zero hcontr
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  obtain ⟨hSv, _⟩ := isCommonEndPt_iff.mp hv
  obtain ⟨_, hTu⟩ := isCommonEndPt_iff.mp hu
  have hineq := hcontr (hcomp hv hu)
  rw [hSv, hTu, mk_subsetSupDist_singleton_singleton] at hineq
  have hφ0 : φ (nndist v u) = 0 := by
    rw [← NNReal.coe_eq_zero]
    linarith [NNReal.coe_nonneg (φ (nndist v u))]
  exact nndist_eq_zero.mp ((hφ_zero _).mp hφ0)

end DistWeakContraction

end Papers.arxiv_2305_09570
