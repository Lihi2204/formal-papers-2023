module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miquel Ortega, Juanjo Rué, Oriol Serra,
   "Product-free sets in the free group", arXiv:2302.03748, https://arxiv.org/abs/2302.03748,
   DOI: https://doi.org/10.1112/mtk.12255. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProductFree
public import Papers.arxiv_2302_03748.LayerMeasure

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Strongly $k$-Product-Free Sets in Endpoint Subsemigroups of the Free Group

This module formalizes the semigroup layer-measure estimates, $\varepsilon$-regularity
pseudorandomness machinery, and density-increment argument on endpoint subsemigroups
$\mathcal{F}^{xy} \subseteq \mathrm{FreeGroup}\ \alpha$ ($x, y \in \mathcal{A} \cup
\mathcal{A}^{-1}$, $x \ne y^{-1}$) for `kproductfree.tex`:

- Two-sided layer-measure product estimates for finite subsets $W$ of $\mathcal{F}^{xy}$ and
  iterated lower bounds for $(W \cdot)^j A$.
- The unique-products relative upper density bound for strongly $k$-product-free subsets of a
  dense subsemigroup $\mathcal{H} \subseteq \mathcal{F}^{xy}$, proved in both the sharp
  $M \cdot \mu(W)$ form and the literal printed $\mu(W) / M$ form.
- $\varepsilon$-regularity in right cones $w\mathcal{F}^{xy}$ and the deduction of unique
  products in $w\mathcal{F}^{xy}$ from length-gap separation and divisor-freeness in
  $w\mathcal{F}^{xy} \setminus \{1\}$.
- The geometric-series bound for $\varepsilon$-regular strongly $k$-product-free subsets of a
  right cone $w\mathcal{F}^{xy}$ and the density-increment proof of the sharp $1 / k$ upper
  bound on $\bar{d}_{\mathcal{F}^{xy}}(S)$.

## Main declarations

- `FG.layerMeasure_real_singleton_mul_eq`, `FG.layerMeasure_real_singleton_mul_le`,
  `FG.layerMeasure_real_mul_inter_ballSet_le`, `FG.layerMeasure_real_mul_inter_ballSet_ge`,
  `FG.tendsto_layerMeasure_real_mul_div_ballSet_sub`,
  `FG.exists_layerMeasure_real_iterate_mul_inter_ballSet_ge`: exact singleton weight
  multiplicativity, two-sided product-set layer-measure bounds, repaired asymptotic product
  limit, and iterated lower bounds.
- `FG.relUpperLayerDensity_le_of_hasUniqueMulProductsIn`,
  `FG.relUpperLayerDensity_le_div_layerRatioConst_of_hasUniqueMulProductsIn`,
  `FG.layerRatioConst_mul_layerMeasure_real_le_one_of_hasUniqueMulProductsIn`,
  `FG.layerMeasure_real_lt_layerRatioConst_of_hasUniqueMulProductsIn`,
  `FG.erratum_product_WA_div_layerRatioConst_fin2`: sharp and literal printed unique-products
  relative upper density bounds, sharp $M \cdot \mu(W) \le 1$ and $\mu(W) < M$ upper bounds,
  and counterexample refuting the printed `1 / M` asymptotic factor in .
- `FG.IsEpsRegular`, `FG.isEpsRegular_def`, `FG.isEpsRegular_iff`,
  `FG.IsEpsRegular.nonneg`, `FG.IsEpsRegular.mono_eps`: $\varepsilon$-regularity
  in right cones $w\mathcal{F}^{xy}$.
- `FG.hasUniqueMulProductsIn_coneSet_of_isMulDivisorFreeIn`: unique products in
  $w\mathcal{F}^{xy}$ from length-gap separation and divisor-freeness in
  $w\mathcal{F}^{xy} \setminus \{1\}$.
- `FG.relUpperLayerDensity_coneSet_mul_geom_le`: geometric-series density bound for
  $\varepsilon$-regular strongly $k$-product-free subsets of $w\mathcal{F}^{xy}$.
- `FG.relUpperLayerDensity_endpointSubsemigroup_le`,
  `FG.relUpperLayerDensity_endpointSubsemigroup_diff_one_le`: sharp $1 / k$ relative upper
  density bounds for strongly $k$-product-free subsets of $\mathcal{F}^{xy}$ and
  $\mathcal{F}^{xy} \setminus \{1\}$.
- `FG.nonvacuity_relUpperLayerDensity_endpointSubsemigroup_le`,
  `FG.nonvacuity_relUpperLayerDensity_le_of_hasUniqueMulProductsIn`,
  `FG.nonvacuity_relUpperLayerDensity_coneSet_mul_geom_le`: unconditional non-degenerate
  joint-hypothesis witnesses on `FreeGroup (Fin 2)`.

## Source correspondence

Corresponds to `kproductfree.tex`:
-  (Section 3, lines 460–476):
  `FG.layerMeasure_real_mul_inter_ballSet_le`, `FG.layerMeasure_real_mul_inter_ballSet_ge`,
  `FG.tendsto_layerMeasure_real_mul_div_ballSet_sub`,
  `FG.exists_layerMeasure_real_iterate_mul_inter_ballSet_ge`,
  `FG.erratum_product_WA_div_layerRatioConst_fin2`.
-  (Section 3):
  `FG.relUpperLayerDensity_le_of_hasUniqueMulProductsIn`,
  `FG.relUpperLayerDensity_le_div_layerRatioConst_of_hasUniqueMulProductsIn`,
  `FG.layerRatioConst_mul_layerMeasure_real_le_one_of_hasUniqueMulProductsIn`,
  `FG.layerMeasure_real_lt_layerRatioConst_of_hasUniqueMulProductsIn`,
  `FG.nonvacuity_relUpperLayerDensity_le_of_hasUniqueMulProductsIn`.
-  (Section 3): `FG.IsEpsRegular`, `FG.isEpsRegular_def`,
  `FG.isEpsRegular_iff`, `FG.IsEpsRegular.nonneg`, `FG.IsEpsRegular.mono_eps`.
-  (Section 3):
  `FG.hasUniqueMulProductsIn_coneSet_of_isMulDivisorFreeIn`,
  `FG.relUpperLayerDensity_coneSet_mul_geom_le`,
  `FG.nonvacuity_relUpperLayerDensity_coneSet_mul_geom_le`.
-  (Sections 2 and 3):
  `FG.relUpperLayerDensity_endpointSubsemigroup_le`,
  `FG.relUpperLayerDensity_endpointSubsemigroup_diff_one_le`,
  `FG.nonvacuity_relUpperLayerDensity_endpointSubsemigroup_le`.

## Formalization notes

- **Case-1 arithmetic inversion of $M = \frac{2|\mathcal{A}|}{2|\mathcal{A}| - 1} > 1$ to
  $1/M$ in `kproductfree.tex` (, lines
  460–476; also lines 385–388, 587, and 733)**:
  - At lines 385–388, the sphere-product identity is printed as
    $|\mathcal{F}(i)||\mathcal{F}(j)| = |\mathcal{F}(i+j)| / M$, inverting $M$ to $1/M$; the
    exact identity is $|\mathcal{F}(i)||\mathcal{F}(j)| = M |\mathcal{F}(i+j)|$
    (`FG.natCard_sphereSet_mul_eq`).
  - Consequently,  (lines 460–476) prints $\Pr(\alpha \in W \cdot A) =
    (\mu(W)/M) \Pr(\alpha \in A) + o(1)$, which fails whenever $\mu(W) > 0$ and $\mathcal{A}$
    is finite nonempty (`FG.erratum_product_WA_div_layerRatioConst_fin2` on `FreeGroup (Fin 2)`
    with $x = \mathrm{of}(0)$, $\mathcal{H} = \mathcal{F}^{xx}$, $W = \{x\}$). The repaired
    asymptotic identity has coefficient $M \cdot \mu(W)$
    (`FG.tendsto_layerMeasure_real_mul_div_ballSet_sub`).
  - Likewise, the proof-internal claims at line 587 ($\lim \mu(W_i) \ge M$) and line 733
    (root $x = Md / (d + 2\varepsilon)$) invert $M$ to $1/M$; in fact
    `FG.layerRatioConst_mul_layerMeasure_real_le_one_of_hasUniqueMulProductsIn` proves
    $M \cdot \mu(W) \le 1$ (so $\mu(W) \le 1/M < M$). Since $M > 1$ implies
    $\mu(W)/M < M \cdot \mu(W)$, Lemma  holds in both the
    sharp $M \cdot \mu(W)$ form and the literal printed $\mu(W)/M$ form, and all downstream
    results ( and ) hold unconditionally
    with the corrected factor $M$.
-/

@[expose] public section

open scoped ENNReal Pointwise

namespace Papers.arxiv_2302_03748

open scoped FG

namespace FG

open _root_.FreeGroup

/-! ### 1. Product-Set Layer Measure Estimates -/

private lemma wordLen_pos_of_ne_one {α : Type*} {u : FreeGroup α} (hu : u ≠ 1) : 1 ≤ (wordLen u) :=
  Nat.succ_le_of_lt (Nat.pos_of_ne_zero (wordLen_eq_zero_iff.not.mpr hu))

private lemma sum_range_pow_pos {k : ℕ} {r : ℝ} (hk : 1 ≤ k) (hr : 0 ≤ r) :
    0 < ∑ i ∈ Finset.range k, r ^ i := by
  have h0 : (1 : ℝ) ≤ ∑ i ∈ Finset.range k, r ^ i := by
    simpa using Finset.single_le_sum (f := fun i ↦ r ^ i)
      (fun i _ ↦ pow_nonneg hr i) (Finset.mem_range.mpr (by omega : 0 < k))
  linarith

section ProductMeasure

variable {α : Type*} [Finite α]

private lemma layerMeasure_real_biUnion_le {ι : Type*} (s : Finset ι) {f : ι → Set (FreeGroup α)}
    (hf : ∀ i ∈ s, (f i).Finite) :
    (layerMeasure α).real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, (layerMeasure α).real (f i) := by
  have hle := MeasureTheory.measure_biUnion_finset_le (μ := layerMeasure α) s f
  have htop : (∑ i ∈ s, layerMeasure α (f i)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun i hi ↦ layerMeasure_lt_top_of_finite (hf i hi)).ne
  have hto := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_sum fun i hi ↦ layerMeasure_ne_top_of_finite (hf i hi)] at hto
  exact hto

variable [Nonempty α]

/-- Exact singleton weight multiplicativity on `endpointSubsemigroup x y`: for non-identity
`u, v ∈ endpointSubsemigroup x y` with `x ≠ y⁻¹`,
`μ({u * v}) = layerRatioConst α * μ({u}) * μ({v})`. -/
theorem layerMeasure_real_singleton_mul_eq {x y u v : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    (hu : u ∈ endpointSubsemigroup x y) (hv : v ∈ endpointSubsemigroup x y)
    (hu1 : u ≠ 1) (hv1 : v ≠ 1) :
    (layerMeasure α).real {u * v} =
      layerRatioConst α * (layerMeasure α).real {u} * (layerMeasure α).real {v} := by
  rw [layerMeasure_real_singleton, layerMeasure_real_singleton, layerMeasure_real_singleton,
    wordLen_mul_of_mem_endpointSubsemigroup hx hy hxy hu hv]
  have hmul := natCard_sphereSet_mul_eq α (wordLen_pos_of_ne_one hu1) (wordLen_pos_of_ne_one hv1)
  have hu_pos : (0 : ℝ) < Nat.card (sphereSet α (wordLen u)) :=
    Nat.cast_pos.mpr (natCard_sphereSet_pos α (wordLen u))
  have hv_pos : (0 : ℝ) < Nat.card (sphereSet α (wordLen v)) :=
    Nat.cast_pos.mpr (natCard_sphereSet_pos α (wordLen v))
  have huv_pos : (0 : ℝ) < Nat.card (sphereSet α ((wordLen u) + (wordLen v))) :=
    Nat.cast_pos.mpr (natCard_sphereSet_pos α ((wordLen u) + (wordLen v)))
  field_simp [hu_pos.ne', hv_pos.ne', huv_pos.ne']; linarith

/-- Singleton weight upper bound on `endpointSubsemigroup x y` (including `u = 1` or `v = 1`):
`μ({u * v}) ≤ layerRatioConst α * μ({u}) * μ({v})`. -/
theorem layerMeasure_real_singleton_mul_le {x y u v : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    (hu : u ∈ endpointSubsemigroup x y) (hv : v ∈ endpointSubsemigroup x y) :
    (layerMeasure α).real {u * v} ≤
      layerRatioConst α * (layerMeasure α).real {u} * (layerMeasure α).real {v} := by
  have hM : 1 ≤ layerRatioConst α := (one_lt_layerRatioConst α).le
  have h1 : (layerMeasure α).real ({1} : Set (FreeGroup α)) = 1 := by
    rw [← sphereSet_zero, layerMeasure_real_sphereSet]
  by_cases hu1 : u = 1
  · subst hu1; rw [one_mul, h1, mul_one]
    exact le_mul_of_one_le_left MeasureTheory.measureReal_nonneg hM
  · by_cases hv1 : v = 1
    · subst hv1; rw [mul_one, h1, mul_one]
      exact le_mul_of_one_le_left MeasureTheory.measureReal_nonneg hM
    · exact (layerMeasure_real_singleton_mul_eq hx hy hxy hu hv hu1 hv1).le

/-- Upper bound for the layer measure of `(W * A) ∩ ballSet α n` inside `endpointSubsemigroup x y`
when `W` is finite. -/
theorem layerMeasure_real_mul_inter_ballSet_le {x y : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    {W A : Set (FreeGroup α)} (hWG : W ⊆ endpointSubsemigroup x y) (hWfin : W.Finite)
    (hAG : A ⊆ endpointSubsemigroup x y) (n : ℕ) :
    (layerMeasure α).real ((W * A) ∩ ballSet α n) ≤
      layerRatioConst α * (layerMeasure α).real W * (layerMeasure α).real (A ∩ ballSet α n) := by
  have hABfin : (A ∩ ballSet α n).Finite := (finite_ballSet α n).subset Set.inter_subset_right
  have hsub : (W * A) ∩ ballSet α n ⊆
      ⋃ w ∈ hWfin.toFinset, ⋃ a ∈ hABfin.toFinset, ({w * a} : Set (FreeGroup α)) := by
    rintro z ⟨⟨w, hw, a, ha, rfl⟩, hzn⟩
    have haw : (wordLen a) ≤ n := by
      have hlen := wordLen_mul_of_mem_endpointSubsemigroup hx hy hxy (hWG hw) (hAG ha)
      have : (wordLen (w * a)) ≤ n := mem_ballSet_iff.mp hzn
      omega
    exact Set.mem_iUnion₂.mpr ⟨w, hWfin.mem_toFinset.mpr hw,
      Set.mem_iUnion₂.mpr ⟨a, hABfin.mem_toFinset.mpr ⟨ha, mem_ballSet_iff.mpr haw⟩, rfl⟩⟩
  have hUfin : (⋃ w ∈ hWfin.toFinset,
      ⋃ a ∈ hABfin.toFinset, ({w * a} : Set (FreeGroup α))).Finite :=
    hWfin.toFinset.finite_toSet.biUnion fun _ _ ↦
      hABfin.toFinset.finite_toSet.biUnion fun _ _ ↦ Set.finite_singleton _
  calc (layerMeasure α).real ((W * A) ∩ ballSet α n)
      ≤ (layerMeasure α).real
          (⋃ w ∈ hWfin.toFinset, ⋃ a ∈ hABfin.toFinset, ({w * a} : Set (FreeGroup α))) :=
        layerMeasure_real_mono hsub hUfin
    _ ≤ ∑ w ∈ hWfin.toFinset, (layerMeasure α).real
          (⋃ a ∈ hABfin.toFinset, ({w * a} : Set (FreeGroup α))) :=
        layerMeasure_real_biUnion_le hWfin.toFinset fun _ _ ↦
          hABfin.toFinset.finite_toSet.biUnion fun _ _ ↦ Set.finite_singleton _
    _ ≤ ∑ w ∈ hWfin.toFinset, ∑ a ∈ hABfin.toFinset, (layerMeasure α).real {w * a} :=
        Finset.sum_le_sum fun _ _ ↦
          layerMeasure_real_biUnion_le hABfin.toFinset fun _ _ ↦ Set.finite_singleton _
    _ ≤ ∑ w ∈ hWfin.toFinset, ∑ a ∈ hABfin.toFinset,
          layerRatioConst α * (layerMeasure α).real {w} * (layerMeasure α).real {a} :=
        Finset.sum_le_sum fun w hw ↦ Finset.sum_le_sum fun a ha ↦
          layerMeasure_real_singleton_mul_le hx hy hxy
            (hWG (hWfin.mem_toFinset.mp hw)) (hAG (hABfin.mem_toFinset.mp ha).1)
    _ = layerRatioConst α * (layerMeasure α).real W * (layerMeasure α).real (A ∩ ballSet α n) := by
        rw [layerMeasure_real_eq_sum_toFinset hWfin, layerMeasure_real_eq_sum_toFinset hABfin,
          Finset.mul_sum (s := hWfin.toFinset), Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm

private lemma layerMeasure_real_inter_ballSet_sub_le (A : Set (FreeGroup α)) {L k n : ℕ}
    (hkL : k ≤ L) (hkn : k ≤ n) :
    (layerMeasure α).real (A ∩ ballSet α n) - ((L : ℝ) + 1) ≤
      (layerMeasure α).real ((A \ {1}) ∩ ballSet α (n - k)) := by
  let B' : Set (FreeGroup α) := (A \ {1}) ∩ ballSet α (n - k)
  let tail : Set (FreeGroup α) := ⋃ i ∈ Finset.Icc (n - k + 1) n, sphereSet α i
  have hB'fin : B'.Finite := (finite_ballSet α (n - k)).subset Set.inter_subset_right
  have htailfin : tail.Finite :=
    (Finset.Icc (n - k + 1) n).finite_toSet.biUnion fun i _ ↦ finite_sphereSet α i
  have hsub : A ∩ ballSet α n ⊆ B' ∪ (sphereSet α 0 ∪ tail) := by
    rintro a ⟨haA, han⟩
    have halen : (wordLen a) ≤ n := mem_ballSet_iff.mp han
    by_cases ha1 : a = 1
    · exact Or.inr (Or.inl (by simp [ha1]))
    · by_cases hle : (wordLen a) ≤ n - k
      · exact Or.inl ⟨⟨haA, ha1⟩, mem_ballSet_iff.mpr hle⟩
      · exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr
          ⟨(wordLen a), Finset.mem_Icc.mpr ⟨by omega, halen⟩, mem_sphereSet_iff.mpr rfl⟩))
  have htail_le : (layerMeasure α).real tail ≤ (k : ℝ) := by
    have h1 := layerMeasure_real_biUnion_le (Finset.Icc (n - k + 1) n)
      (fun i _ ↦ finite_sphereSet α i)
    simp only [layerMeasure_real_sphereSet, Finset.sum_const, Nat.card_Icc, nsmul_one] at h1
    simpa only [show n + 1 - (n - k + 1) = k by omega] using h1
  have hmono : (layerMeasure α).real (A ∩ ballSet α n) ≤
      (layerMeasure α).real B' + ((layerMeasure α).real (sphereSet α 0) +
        (layerMeasure α).real tail) :=
    (layerMeasure_real_mono hsub (hB'fin.union ((finite_sphereSet α 0).union htailfin))).trans
      ((MeasureTheory.measureReal_union_le _ _).trans
        (add_le_add le_rfl (MeasureTheory.measureReal_union_le _ _)))
  rw [layerMeasure_real_sphereSet] at hmono
  have hkL' : (k : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hkL
  linarith

/-- Lower bound for the layer measure of `(W * A) ∩ ballSet α n` when `W ⊆ H ⊆ endpointSubsemigroup
x y` is finite, avoids `1`, and has unique products in `H`, and `A ⊆ H`. -/
theorem layerMeasure_real_mul_inter_ballSet_ge {x y : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    {H W A : Set (FreeGroup α)} (hHG : H ⊆ endpointSubsemigroup x y)
    (hWH : W ⊆ H) (hWfin : W.Finite) (hW1 : (1 : FreeGroup α) ∉ W)
    (hWuniq : Set.HasUniqueMulProductsIn W H) (hAH : A ⊆ H) (n : ℕ) :
    layerRatioConst α * (layerMeasure α).real W * (layerMeasure α).real (A ∩ ballSet α n) -
        layerRatioConst α * (layerMeasure α).real W *
          ((hWfin.toFinset.sup wordLen : ℕ) + 1 : ℝ) ≤
      (layerMeasure α).real ((W * A) ∩ ballSet α n) := by
  let L : ℕ := hWfin.toFinset.sup wordLen
  let A' : Set (FreeGroup α) := A \ {1}
  let piece : FreeGroup α → Set (FreeGroup α) := fun w ↦ ({w} * A') ∩ ballSet α n
  have hM_nn : 0 ≤ layerRatioConst α := (zero_lt_one.trans (one_lt_layerRatioConst α)).le
  have hsub : (⋃ w ∈ hWfin.toFinset, piece w) ⊆ (W * A) ∩ ballSet α n := by
    rintro z hz
    obtain ⟨w, hw, ⟨⟨_, rfl, a, ha, rfl⟩, hzn⟩⟩ := Set.mem_iUnion₂.mp hz
    exact ⟨Set.mul_mem_mul (hWfin.mem_toFinset.mp hw) ha.1, hzn⟩
  have hdisj : (hWfin.toFinset : Set (FreeGroup α)).PairwiseDisjoint piece := by
    intro w₁ hw₁ w₂ hw₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨⟨_, rfl, a₁, ha₁, rfl⟩, -⟩ ⟨⟨_, rfl, a₂, ha₂, heq⟩, -⟩
    exact hne ((Set.hasUniqueMulProductsIn_iff.mp hWuniq
      (hWfin.mem_toFinset.mp hw₁) (hAH ha₁.1)
      (hWfin.mem_toFinset.mp hw₂) (hAH ha₂.1) heq.symm).1)
  have hpiece_lb : ∀ w ∈ hWfin.toFinset,
      layerRatioConst α * (layerMeasure α).real {w} *
          ((layerMeasure α).real (A ∩ ballSet α n) - ((L : ℝ) + 1)) ≤
        (layerMeasure α).real (piece w) := by
    intro w hw
    have hwW : w ∈ W := hWfin.mem_toFinset.mp hw
    have hw1 : w ≠ 1 := fun h ↦ hW1 (h ▸ hwW)
    have hwL : (wordLen w) ≤ L := Finset.le_sup (f := wordLen) hw
    by_cases hwn : (wordLen w) ≤ n
    · let B' : Set (FreeGroup α) := A' ∩ ballSet α (n - (wordLen w))
      have hB'fin : B'.Finite := (finite_ballSet α (n - (wordLen w))).subset Set.inter_subset_right
      have hpiece_eq : piece w = ⋃ a ∈ hB'fin.toFinset, ({w * a} : Set (FreeGroup α)) := by
        ext z
        simp only [piece, Set.mem_inter_iff, Set.mem_mul, Set.mem_singleton_iff,
          Set.mem_iUnion, hB'fin.mem_toFinset, B', mem_ballSet_iff]
        constructor
        · rintro ⟨⟨_, rfl, a, ha, rfl⟩, hzn⟩
          have hlen := wordLen_mul_of_mem_endpointSubsemigroup hx hy hxy
            (hHG (hWH hwW)) (hHG (hAH ha.1))
          exact ⟨a, ⟨ha, by omega⟩, rfl⟩
        · rintro ⟨a, ⟨ha, halen⟩, rfl⟩
          have hlen := wordLen_mul_of_mem_endpointSubsemigroup hx hy hxy
            (hHG (hWH hwW)) (hHG (hAH ha.1))
          exact ⟨⟨w, rfl, a, ha, rfl⟩, by omega⟩
      have hpiece_disj :
          (hB'fin.toFinset : Set (FreeGroup α)).PairwiseDisjoint (fun a ↦ ({w * a} : Set _)) :=
        fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr fun h ↦ hab (mul_left_cancel h)
      have hpiece_val : (layerMeasure α).real (piece w) =
          layerRatioConst α * (layerMeasure α).real {w} * (layerMeasure α).real B' := by
        rw [hpiece_eq, layerMeasure_real_biUnion hB'fin.toFinset hpiece_disj
            (fun _ _ ↦ Set.finite_singleton _), layerMeasure_real_eq_sum_toFinset hB'fin,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have haB' := hB'fin.mem_toFinset.mp ha
        exact layerMeasure_real_singleton_mul_eq hx hy hxy
          (hHG (hWH hwW)) (hHG (hAH haB'.1.1)) hw1 haB'.1.2
      rw [hpiece_val]
      exact mul_le_mul_of_nonneg_left
        (layerMeasure_real_inter_ballSet_sub_le A hwL hwn)
        (mul_nonneg hM_nn MeasureTheory.measureReal_nonneg)
    · have hball : (layerMeasure α).real (A ∩ ballSet α n) ≤ (L : ℝ) + 1 := by
        have h1 : (layerMeasure α).real (A ∩ ballSet α n) ≤ (n : ℝ) + 1 := by
          rw [← layerMeasure_real_ballSet (α := α) n]
          exact layerMeasure_real_mono Set.inter_subset_right (finite_ballSet α n)
        have h2 : (n : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (by omega)
        linarith
      have hnonpos : layerRatioConst α * (layerMeasure α).real {w} *
          ((layerMeasure α).real (A ∩ ballSet α n) - ((L : ℝ) + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hM_nn MeasureTheory.measureReal_nonneg) (by linarith)
      exact hnonpos.trans MeasureTheory.measureReal_nonneg
  have hsum := Finset.sum_le_sum hpiece_lb
  rw [← Finset.sum_mul, ← Finset.mul_sum,
    ← layerMeasure_real_eq_sum_toFinset hWfin, mul_sub] at hsum
  refine hsum.trans ?_
  rw [← layerMeasure_real_biUnion hWfin.toFinset hdisj
      (fun _ _ ↦ (finite_ballSet α n).subset Set.inter_subset_right)]
  exact layerMeasure_real_mono hsub ((finite_ballSet α n).subset Set.inter_subset_right)

/-- Iterated layer-measure lower bound for `(W * ·)^[j] A` inside a subsemigroup
`H ⊆ endpointSubsemigroup x y`. -/
theorem exists_layerMeasure_real_iterate_mul_inter_ballSet_ge {x y : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    {H W A : Set (FreeGroup α)} (hHG : H ⊆ endpointSubsemigroup x y)
    (hHmul : H * H ⊆ H) (hWH : W ⊆ H) (hWfin : W.Finite) (hW1 : (1 : FreeGroup α) ∉ W)
    (hWuniq : Set.HasUniqueMulProductsIn W H) (hAH : A ⊆ H) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (layerRatioConst α * (layerMeasure α).real W) ^ j *
          (layerMeasure α).real (A ∩ ballSet α n) - C ≤
        (layerMeasure α).real (((W * ·)^[j] A) ∩ ballSet α n) := by
  let r : ℝ := layerRatioConst α * (layerMeasure α).real W
  have hr : 0 ≤ r := mul_nonneg (zero_lt_one.trans (one_lt_layerRatioConst α)).le
    MeasureTheory.measureReal_nonneg
  induction j with
  | zero => exact ⟨0, le_rfl, fun n ↦ by simp⟩
  | succ j ih =>
    obtain ⟨C, hC_nn, hC⟩ := ih
    let L : ℕ := hWfin.toFinset.sup wordLen
    refine ⟨r * C + r * ((L : ℝ) + 1), by positivity, fun n ↦ ?_⟩
    have hstep := layerMeasure_real_mul_inter_ballSet_ge hx hy hxy hHG hWH hWfin hW1 hWuniq
      (Set.iterate_mul_subset hHmul hWH hAH j) n
    rw [Function.iterate_succ_apply']
    have hmul := mul_le_mul_of_nonneg_left (hC n) hr
    have hpow : r ^ (j + 1) * (layerMeasure α).real (A ∩ ballSet α n) -
        (r * C + r * ((L : ℝ) + 1)) =
        r * (r ^ j * (layerMeasure α).real (A ∩ ballSet α n) - C) - r * ((L : ℝ) + 1) := by
      rw [pow_succ']; ring
    linarith

/-- Repaired asymptotic product-set layer-measure identity: when
`W ⊆ H ⊆ endpointSubsemigroup x y` is finite, avoids `1`, and has unique products in `H`, and
`A ⊆ H`, the normalized ball-density difference
`μ((W * A) ∩ B_n) / μ(B_n) - layerRatioConst α * μ(W) * (μ(A ∩ B_n) / μ(B_n))` converges to `0`.
-/
theorem tendsto_layerMeasure_real_mul_div_ballSet_sub {x y : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    {H W A : Set (FreeGroup α)} (hHG : H ⊆ endpointSubsemigroup x y)
    (hWH : W ⊆ H) (hWfin : W.Finite) (hW1 : (1 : FreeGroup α) ∉ W)
    (hWuniq : Set.HasUniqueMulProductsIn W H) (hAH : A ⊆ H) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (layerMeasure α).real ((W * A) ∩ ballSet α n) / (layerMeasure α).real (ballSet α n) -
          layerRatioConst α * (layerMeasure α).real W *
            ((layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (ballSet α n)))
      Filter.atTop (nhds 0) := by
  let L : ℕ := hWfin.toFinset.sup wordLen
  let C : ℝ := layerRatioConst α * (layerMeasure α).real W * ((L : ℝ) + 1)
  have hlb : ∀ n : ℕ, -C / ((n : ℝ) + 1) ≤
      (layerMeasure α).real ((W * A) ∩ ballSet α n) / (layerMeasure α).real (ballSet α n) -
        layerRatioConst α * (layerMeasure α).real W *
          ((layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (ballSet α n)) := by
    intro n
    have hge := layerMeasure_real_mul_inter_ballSet_ge hx hy hxy hHG hWH hWfin hW1 hWuniq hAH n
    have hball : (layerMeasure α).real (ballSet α n) = (n : ℝ) + 1 := layerMeasure_real_ballSet n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [hball]
    have hdiv := div_le_div_of_nonneg_right hge hpos.le
    rw [sub_div, mul_div_assoc] at hdiv
    dsimp only [C, L]
    rw [neg_div]
    linarith
  have hub : ∀ n : ℕ,
      (layerMeasure α).real ((W * A) ∩ ballSet α n) / (layerMeasure α).real (ballSet α n) -
        layerRatioConst α * (layerMeasure α).real W *
          ((layerMeasure α).real (A ∩ ballSet α n) / (layerMeasure α).real (ballSet α n)) ≤
      0 := by
    intro n
    have hle := layerMeasure_real_mul_inter_ballSet_le hx hy hxy
      (hWH.trans hHG) hWfin (hAH.trans hHG) n
    have hpos : 0 < (layerMeasure α).real (ballSet α n) := by
      rw [layerMeasure_real_ballSet]; positivity
    have hdiv := div_le_div_of_nonneg_right hle hpos.le
    rw [mul_div_assoc] at hdiv
    linarith
  have htend_lb : Filter.Tendsto (fun n : ℕ ↦ -C / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le htend_lb tendsto_const_nhds hlb hub

end ProductMeasure

/-! ### 2. Unique-Products Density Bound -/

section UniqueProductsBound

variable {α : Type*} [Finite α] [Nonempty α]

/-- Sharp unique-products relative upper density bound: if `H ⊆ endpointSubsemigroup x y` is a
dense subsemigroup, `S ⊆ H` is strongly `k`-product-free (`k ≥ 2`), and `W ⊆ S` is finite with
unique products in `H`, then
`relUpperLayerDensity H S ≤ 1 / ∑ i ∈ range k, (layerRatioConst α * μ(W)) ^ i`. -/
theorem relUpperLayerDensity_le_of_hasUniqueMulProductsIn {x y : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    {H S W : Set (FreeGroup α)} (hHG : H ⊆ endpointSubsemigroup x y)
    (hHmul : H * H ⊆ H) (hHdense : IsDenseSubset H)
    {k : ℕ} (hk : 2 ≤ k) (hSH : S ⊆ H) (hS : S.IsStronglyMulFree k)
    (hWS : W ⊆ S) (hWfin : W.Finite) (hWuniq : Set.HasUniqueMulProductsIn W H) :
    relUpperLayerDensity H S ≤
      1 / ∑ i ∈ Finset.range k, (layerRatioConst α * (layerMeasure α).real W) ^ i := by
  have hWH : W ⊆ H := hWS.trans hSH
  have hW1 : (1 : FreeGroup α) ∉ W := fun h1 ↦ hS.one_notMem hk (hWS h1)
  let r : ℝ := layerRatioConst α * (layerMeasure α).real W
  have hr : 0 ≤ r := mul_nonneg (zero_lt_one.trans (one_lt_layerRatioConst α)).le
    MeasureTheory.measureReal_nonneg
  let P : ℝ := ∑ i ∈ Finset.range k, r ^ i
  have hP_pos : 0 < P := sum_range_pow_pos (by omega) hr
  choose C _ hC using fun i : ℕ ↦
    exists_layerMeasure_real_iterate_mul_inter_ballSet_ge hx hy hxy hHG hHmul hWH hWfin hW1
      hWuniq hSH i
  let Ctot : ℝ := ∑ i ∈ Finset.range k, C i
  have hdisj := Set.pairwiseDisjoint_iterate_mul_of_isStronglyMulFree hHmul hSH hWS hS hWuniq
  have hmain : ∀ n : ℕ, P * (layerMeasure α).real (S ∩ ballSet α n) - Ctot ≤
      (layerMeasure α).real (H ∩ ballSet α n) := fun n ↦ by
    have hsum_lb : P * (layerMeasure α).real (S ∩ ballSet α n) - Ctot ≤
        ∑ i ∈ Finset.range k, (layerMeasure α).real (((W * ·)^[i] S) ∩ ballSet α n) := by
      simpa only [Finset.sum_sub_distrib, ← Finset.sum_mul, P, Ctot] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.range k) ↦ hC i n
    have hdisj_n : (Finset.range k : Set ℕ).PairwiseDisjoint
        (fun i ↦ ((W * ·)^[i] S) ∩ ballSet α n) :=
      fun _ hi _ hj hij ↦ (hdisj hi hj hij).mono Set.inter_subset_left Set.inter_subset_left
    have hsub : (⋃ i ∈ Finset.range k, ((W * ·)^[i] S) ∩ ballSet α n) ⊆ H ∩ ballSet α n := by
      rintro z hz; obtain ⟨i, -, hzi, hzn⟩ := Set.mem_iUnion₂.mp hz
      exact ⟨Set.iterate_mul_subset hHmul hWH hSH i hzi, hzn⟩
    refine hsum_lb.trans ?_
    rw [← layerMeasure_real_biUnion (Finset.range k) hdisj_n
      (fun _ _ ↦ (finite_ballSet α n).subset Set.inter_subset_right)]
    exact layerMeasure_real_mono hsub ((finite_ballSet α n).subset Set.inter_subset_right)
  refine le_of_forall_pos_le_add fun ε hε ↦ relUpperLayerDensity_le_of_eventually_le ?_
  have htend : Filter.Tendsto (fun n ↦ Ctot / (layerMeasure α).real (H ∩ ballSet α n))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_layerMeasure_real_inter_ballSet_atTop hHdense)
  have hev_err := (htend.eventually (gt_mem_nhds (mul_pos hε hP_pos))).mono fun _ h ↦ h.le
  filter_upwards [eventually_layerMeasure_real_inter_ballSet_pos hHdense, hev_err] with n hHpos herr
  have hdiv := div_le_div_of_nonneg_right (hmain n) hHpos.le
  rw [sub_div, mul_div_assoc, div_self hHpos.ne'] at hdiv
  have hle' := (le_div_iff₀' hP_pos).mpr (show P * ((layerMeasure α).real (S ∩ ballSet α n) /
    (layerMeasure α).real (H ∩ ballSet α n)) ≤ 1 + ε * P by linarith)
  rwa [add_div, mul_div_cancel_right₀ ε hP_pos.ne'] at hle'

/-- Unique-products relative upper density bound with ratio `μ(W) / layerRatioConst α`: corollary
of `relUpperLayerDensity_le_of_hasUniqueMulProductsIn` since `1 < layerRatioConst α`. -/
theorem relUpperLayerDensity_le_div_layerRatioConst_of_hasUniqueMulProductsIn {x y : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    {H S W : Set (FreeGroup α)} (hHG : H ⊆ endpointSubsemigroup x y)
    (hHmul : H * H ⊆ H) (hHdense : IsDenseSubset H)
    {k : ℕ} (hk : 2 ≤ k) (hSH : S ⊆ H) (hS : S.IsStronglyMulFree k)
    (hWS : W ⊆ S) (hWfin : W.Finite) (hWuniq : Set.HasUniqueMulProductsIn W H) :
    relUpperLayerDensity H S ≤
      1 / ∑ i ∈ Finset.range k, ((layerMeasure α).real W / layerRatioConst α) ^ i := by
  have hM : 1 < layerRatioConst α := one_lt_layerRatioConst α
  have hWnn : 0 ≤ (layerMeasure α).real W := MeasureTheory.measureReal_nonneg
  have hdiv_nn : 0 ≤ (layerMeasure α).real W / layerRatioConst α :=
    div_nonneg hWnn (zero_lt_one.trans hM).le
  have hratio : (layerMeasure α).real W / layerRatioConst α ≤
      layerRatioConst α * (layerMeasure α).real W :=
    (div_le_self hWnn hM.le).trans (le_mul_of_one_le_left hWnn hM.le)
  have hsum_le : ∑ i ∈ Finset.range k, ((layerMeasure α).real W / layerRatioConst α) ^ i ≤
      ∑ i ∈ Finset.range k, (layerRatioConst α * (layerMeasure α).real W) ^ i :=
    Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hdiv_nn hratio i
  exact (relUpperLayerDensity_le_of_hasUniqueMulProductsIn hx hy hxy hHG hHmul hHdense hk hSH hS
    hWS hWfin hWuniq).trans
    (one_div_le_one_div_of_le (sum_range_pow_pos (by omega) hdiv_nn) hsum_le)

/-- Sharp upper bound `layerRatioConst α * μ(W) ≤ 1` for any finite `1`-avoiding subset `W` of a
dense subsemigroup `H ⊆ endpointSubsemigroup x y` with unique products in `H`. In particular,
`μ(W) ≤ 1 / layerRatioConst α < layerRatioConst α`, refuting `\lim \mu(W_i) \ge M` at
`kproductfree.tex:587`. -/
theorem layerRatioConst_mul_layerMeasure_real_le_one_of_hasUniqueMulProductsIn {x y : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    {H W : Set (FreeGroup α)} (hHG : H ⊆ endpointSubsemigroup x y)
    (hHmul : H * H ⊆ H) (hHdense : IsDenseSubset H)
    (hWH : W ⊆ H) (hWfin : W.Finite) (hW1 : (1 : FreeGroup α) ∉ W)
    (hWuniq : Set.HasUniqueMulProductsIn W H) :
    layerRatioConst α * (layerMeasure α).real W ≤ 1 := by
  let r : ℝ := layerRatioConst α * (layerMeasure α).real W
  let L : ℕ := hWfin.toFinset.sup wordLen
  have hWH_sub : W * H ⊆ H := (Set.mul_subset_mul_right hWH).trans hHmul
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      r - r * ((L : ℝ) + 1) / (layerMeasure α).real (H ∩ ballSet α n) ≤ 1 := by
    filter_upwards [eventually_layerMeasure_real_inter_ballSet_pos hHdense] with n hHpos
    have hmono : (layerMeasure α).real ((W * H) ∩ ballSet α n) ≤
        (layerMeasure α).real (H ∩ ballSet α n) :=
      layerMeasure_real_mono (Set.inter_subset_inter_left _ hWH_sub)
        ((finite_ballSet α n).subset Set.inter_subset_right)
    have hge := (layerMeasure_real_mul_inter_ballSet_ge hx hy hxy hHG hWH hWfin hW1 hWuniq
      subset_rfl n).trans hmono
    have hdiv := div_le_div_of_nonneg_right hge hHpos.le
    rw [sub_div, mul_div_assoc, div_self hHpos.ne', mul_one] at hdiv
    dsimp only [r, L]
    exact hdiv
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ r - r * ((L : ℝ) + 1) / (layerMeasure α).real (H ∩ ballSet α n))
      Filter.atTop (nhds r) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_layerMeasure_real_inter_ballSet_atTop hHdense))
  exact le_of_tendsto htend hev

/-- Strict upper bound `(layerMeasure α).real W < layerRatioConst α` for any finite `1`-avoiding
subset `W` of a dense subsemigroup `H ⊆ endpointSubsemigroup x y` with unique products in `H`,
refuting `\lim \mu(W_i) \ge M` at `kproductfree.tex:587`. -/
theorem layerMeasure_real_lt_layerRatioConst_of_hasUniqueMulProductsIn {x y : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    {H W : Set (FreeGroup α)} (hHG : H ⊆ endpointSubsemigroup x y)
    (hHmul : H * H ⊆ H) (hHdense : IsDenseSubset H)
    (hWH : W ⊆ H) (hWfin : W.Finite) (hW1 : (1 : FreeGroup α) ∉ W)
    (hWuniq : Set.HasUniqueMulProductsIn W H) :
    (layerMeasure α).real W < layerRatioConst α := by
  have h1 := layerRatioConst_mul_layerMeasure_real_le_one_of_hasUniqueMulProductsIn
    hx hy hxy hHG hHmul hHdense hWH hWfin hW1 hWuniq
  have hM : 1 < layerRatioConst α := one_lt_layerRatioConst α
  have hWnn : 0 ≤ (layerMeasure α).real W := MeasureTheory.measureReal_nonneg
  nlinarith

end UniqueProductsBound

/-- Explicit Case-1 counterexample on `FreeGroup (Fin 2)` refuting the printed `1 / M` asymptotic
factor in  (`kproductfree.tex:460–476`): for `x = of (0 : Fin 2)`,
`H = endpointSubsemigroup x x`, and `W = {x}`, all standing and local hypotheses hold, yet the
normalized product difference with factor `μ(W) / layerRatioConst (Fin 2)` does not converge to
`0`. -/
theorem erratum_product_WA_div_layerRatioConst_fin2 :
    let x : FreeGroup (Fin 2) := of (0 : Fin 2)
    let H : Set (FreeGroup (Fin 2)) := endpointSubsemigroup x x
    let W : Set (FreeGroup (Fin 2)) := {x}
    2 ≤ Nat.card (Fin 2) ∧
      x ∈ signedAlphabet (Fin 2) ∧
      x ≠ x⁻¹ ∧
      H * H ⊆ H ∧
      IsDenseSubset H ∧
      W ⊆ H ∧
      W.Finite ∧
      (1 : FreeGroup (Fin 2)) ∉ W ∧
      Set.HasUniqueMulProductsIn W H ∧
      ¬ Filter.Tendsto
          (fun n : ℕ ↦
            (layerMeasure (Fin 2)).real ((W * H) ∩ ballSet (Fin 2) n) /
                (layerMeasure (Fin 2)).real (ballSet (Fin 2) n) -
              ((layerMeasure (Fin 2)).real W / layerRatioConst (Fin 2)) *
                ((layerMeasure (Fin 2)).real (H ∩ ballSet (Fin 2) n) /
                  (layerMeasure (Fin 2)).real (ballSet (Fin 2) n)))
          Filter.atTop (nhds 0) := by
  intro x H W
  have hcard : 2 ≤ Nat.card (Fin 2) := by simp
  have hx : x ∈ signedAlphabet (Fin 2) :=
    Set.mem_union_left _ (Set.mem_range_self (0 : Fin 2))
  have hxy : x ≠ x⁻¹ := by
    intro h
    have hrw := congrArg reducedWord h
    rw [reducedWord_of, reducedWord_inv, reducedWord_of] at hrw
    simp [FreeGroup.invRev] at hrw
  have hHmul : H * H ⊆ H := endpointSubsemigroup_mul_subset hx hx hxy
  have hHdense : IsDenseSubset H := isDenseSubset_endpointSubsemigroup hx hx hxy
  have hWH : W ⊆ H :=
    Set.singleton_subset_iff.mpr ((self_mem_endpointSubsemigroup_iff hx hx).mpr rfl)
  have hWfin : W.Finite := Set.finite_singleton x
  have hW1 : (1 : FreeGroup (Fin 2)) ∉ W :=
    Set.notMem_singleton_iff.mpr (ne_one_of_mem_signedAlphabet hx).symm
  have hWuniq : Set.HasUniqueMulProductsIn W H := Set.hasUniqueMulProductsIn_singleton_left x H
  refine ⟨hcard, hx, hxy, hHmul, hHdense, hWH, hWfin, hW1, hWuniq, fun hlim ↦ ?_⟩
  have htrue := tendsto_layerMeasure_real_mul_div_ballSet_sub hx hx hxy
    subset_rfl hWH hWfin hW1 hWuniq subset_rfl
  have hdiff : Filter.Tendsto
      (fun n : ℕ ↦
        (layerRatioConst (Fin 2) * (layerMeasure (Fin 2)).real W -
            (layerMeasure (Fin 2)).real W / layerRatioConst (Fin 2)) *
          ((layerMeasure (Fin 2)).real (H ∩ ballSet (Fin 2) n) /
            (layerMeasure (Fin 2)).real (ballSet (Fin 2) n)))
      Filter.atTop (nhds 0) := by
    have hsub := hlim.sub htrue
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    ring
  have hM : layerRatioConst (Fin 2) = 4 / 3 := by
    rw [layerRatioConst_eq_fintypeCard]; norm_num
  have hW : (layerMeasure (Fin 2)).real W = 1 / 4 := by
    simp only [W]
    rw [layerMeasure_real_singleton_eq (ne_one_of_mem_signedAlphabet hx), wordLen_of]
    norm_num
  set c : ℝ := layerRatioConst (Fin 2) * (layerMeasure (Fin 2)).real W -
    (layerMeasure (Fin 2)).real W / layerRatioConst (Fin 2)
  have hc_pos : 0 < c := by simp only [c, hM, hW]; norm_num
  obtain ⟨δ, hδ_pos, hHδ⟩ := (isDenseSubset_def H).mp hHdense
  have hev_lb : ∀ᶠ n : ℕ in Filter.atTop,
      c * δ ≤ c * ((layerMeasure (Fin 2)).real (H ∩ ballSet (Fin 2) n) /
        (layerMeasure (Fin 2)).real (ballSet (Fin 2) n)) := by
    refine hHδ.mono fun n hn ↦ ?_
    have hb_pos : 0 < (layerMeasure (Fin 2)).real (ballSet (Fin 2) n) := by
      rw [layerMeasure_real_ballSet]; positivity
    exact mul_le_mul_of_nonneg_left ((lt_div_iff₀ hb_pos).mpr hn).le hc_pos.le
  have hle0 := ge_of_tendsto hdiff hev_lb
  linarith [mul_pos hc_pos hδ_pos]

/-! ### 3. $\varepsilon$-Regularity and Unique Products in Right Cones -/

section EpsRegular

variable {α : Type*}

/-- A subset `S` is `ε`-regular in the right cone `coneSet x y w` if restricting to any subcone
`coneSet x y (w * w')` (`w' ∈ endpointSubsemigroup x y`) increases relative upper density by at
most `ε`. -/
def IsEpsRegular (x y w : FreeGroup α) (ε : ℝ) (S : Set (FreeGroup α)) : Prop :=
  ∀ w' ∈ endpointSubsemigroup x y,
    relUpperLayerDensity (coneSet x y (w * w')) (S ∩ coneSet x y (w * w')) ≤
      relUpperLayerDensity (coneSet x y w) S + ε

lemma isEpsRegular_def (x y w : FreeGroup α) (ε : ℝ) (S : Set (FreeGroup α)) :
    IsEpsRegular x y w ε S =
      (∀ w' ∈ endpointSubsemigroup x y,
        relUpperLayerDensity (coneSet x y (w * w')) (S ∩ coneSet x y (w * w')) ≤
          relUpperLayerDensity (coneSet x y w) S + ε) := rfl

@[grind =] lemma isEpsRegular_iff {x y w : FreeGroup α} {ε : ℝ} {S : Set (FreeGroup α)} :
    IsEpsRegular x y w ε S ↔
      ∀ w' ∈ endpointSubsemigroup x y,
        relUpperLayerDensity (coneSet x y (w * w')) (S ∩ coneSet x y (w * w')) ≤
          relUpperLayerDensity (coneSet x y w) S + ε := Iff.rfl

/-- If `S ⊆ coneSet x y w` is `ε`-regular in `coneSet x y w`, then `0 ≤ ε`. -/
theorem IsEpsRegular.nonneg {x y w : FreeGroup α} {ε : ℝ} {S : Set (FreeGroup α)}
    (h : IsEpsRegular x y w ε S) (hSw : S ⊆ coneSet x y w) : 0 ≤ ε := by
  have h1 := isEpsRegular_iff.mp h 1 (one_mem_endpointSubsemigroup x y)
  rw [mul_one, Set.inter_eq_left.mpr hSw] at h1
  linarith

/-- `IsEpsRegular` is monotone in the error tolerance `ε`. -/
theorem IsEpsRegular.mono_eps {x y w : FreeGroup α} {ε₁ ε₂ : ℝ} {S : Set (FreeGroup α)}
    (h : IsEpsRegular x y w ε₁ S) (hε : ε₁ ≤ ε₂) : IsEpsRegular x y w ε₂ S :=
  fun w' hw' ↦ (isEpsRegular_iff.mp h w' hw').trans (by linarith)

private lemma singleton_prefix_of_prefix {β : Type*} {p : β} {l₁ l₂ : List β}
    (hp : [p] <+: l₂) (h12 : l₁ <+: l₂) (hne : l₁ ≠ []) : [p] <+: l₁ := by
  obtain ⟨t₁, ht₁⟩ := hp
  obtain ⟨t₂, rfl⟩ := h12
  cases l₁ with
  | nil => exact absurd rfl hne
  | cons a l =>
    have : p = a := by simpa using congrArg List.head? ht₁
    subst this
    exact ⟨l, rfl⟩

private lemma singleton_suffix_of_suffix {β : Type*} {p : β} {l₁ l₂ : List β}
    (hp : [p] <:+ l₂) (h12 : l₁ <:+ l₂) (hne : l₁ ≠ []) : [p] <:+ l₁ := by
  have hrev := singleton_prefix_of_prefix
    (by simpa using hp.reverse) h12.reverse (by simpa using hne)
  simpa using hrev.reverse

/-- If `W ⊆ coneSet x y w` has length-gap separation greater than `(wordLen w)` between elements of
distinct lengths and is divisor-free in `coneSet x y w \ {1}`, then `W` has unique products in
`coneSet x y w`. -/
theorem hasUniqueMulProductsIn_coneSet_of_isMulDivisorFreeIn {x y w : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    (hw : w ∈ endpointSubsemigroup x y) {W : Set (FreeGroup α)}
    (hWsub : W ⊆ coneSet x y w)
    (hgap : ∀ u ∈ W, ∀ v ∈ W,
      (wordLen u) = (wordLen v) ∨ (wordLen u) + (wordLen w) < (wordLen v) ∨
        (wordLen v) + (wordLen w) < (wordLen u))
    (hdiv : Set.IsMulDivisorFreeIn W (coneSet x y w \ {1})) :
    Set.HasUniqueMulProductsIn W (coneSet x y w) := by
  have hcone_sub := coneSet_subset_endpointSubsemigroup hx hy hxy hw
  have hno_lt : ∀ {u u' a a' : FreeGroup α}, u ∈ W → a ∈ coneSet x y w →
      u' ∈ W → a' ∈ coneSet x y w → u * a = u' * a' →
      (wordLen u) + (wordLen w) < (wordLen u') → False := by
    intro u u' a a' hu ha hu' ha' heq hlt
    have hrw_eq : (reducedWord u) ++ (reducedWord a) = (reducedWord u') ++ (reducedWord a') := by
      rw [← reducedWord_mul_of_mem_endpointSubsemigroup hx hy hxy
            (hcone_sub (hWsub hu)) (hcone_sub ha),
          ← reducedWord_mul_of_mem_endpointSubsemigroup hx hy hxy
            (hcone_sub (hWsub hu')) (hcone_sub ha'), heq]
    have hu_le : (reducedWord u).length ≤ (reducedWord u').length := by
      simp only [wordLen_def] at hlt; omega
    let tL : List (α × Bool) :=
      (reducedWord a).take ((reducedWord u').length - (reducedWord u).length)
    have hu'_eq : (reducedWord u') = (reducedWord u) ++ tL := by
      have htake := congrArg (List.take (reducedWord u').length) hrw_eq
      rw [List.take_left, List.take_append, List.take_of_length_le hu_le] at htake
      exact htake.symm
    have htL_gt : (reducedWord w).length < tL.length := by
      have := congrArg List.length hu'_eq
      rw [List.length_append] at this
      simp only [wordLen_def] at hlt; omega
    have htL_red : IsReduced tL := (List.isChain_append.mp (hu'_eq ▸ isReduced_reducedWord u')).2.1
    obtain ⟨g, hg, rfl⟩ := mem_coneSet_iff.mp ha
    obtain ⟨rest, hrest⟩ : tL <+: (reducedWord w) ++ (reducedWord g) :=
      reducedWord_mul_of_mem_endpointSubsemigroup hx hy hxy hw hg ▸ List.take_prefix _ _
    let rL : List (α × Bool) := tL.drop (reducedWord w).length
    have htL_eq : tL = (reducedWord w) ++ rL := by
      have htake := congrArg (List.take (reducedWord w).length) hrest
      rw [List.take_left, List.take_append_of_le_length (Nat.le_of_lt htL_gt)] at htake
      rw [← List.take_append_drop (reducedWord w).length tL, htake]
    have hrL_pref : rL <+: (reducedWord g) :=
      ⟨rest, List.append_cancel_left (as := (reducedWord w))
        (by rw [← List.append_assoc, ← htL_eq, hrest])⟩
    have hrL_ne : rL ≠ [] := fun hnil ↦ by
      have := congrArg List.length htL_eq; simp [hnil] at this; omega
    have hg_ne1 : g ≠ 1 := by
      rintro rfl; rw [reducedWord_one] at hrL_pref
      exact hrL_ne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hrL_pref.length_le))
    have hu'_ne1 : u' ≠ 1 := by rintro rfl; rw [wordLen_one] at hlt; omega
    obtain ⟨px, hpx, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hx
    obtain ⟨py, hpy, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hy
    have hrL_x : (reducedWord x) <+: rL := hpx ▸ singleton_prefix_of_prefix
      (hpx ▸ ((mem_endpointSubsemigroup_iff.mp hg).resolve_left hg_ne1).1) hrL_pref hrL_ne
    have hrL_suf : rL <:+ (reducedWord u') :=
      ⟨(reducedWord u) ++ (reducedWord w), by rw [hu'_eq, htL_eq, List.append_assoc]⟩
    have hrL_y : (reducedWord y) <:+ rL := hpy ▸ singleton_suffix_of_suffix
      (hpy ▸ ((mem_endpointSubsemigroup_iff.mp (hcone_sub (hWsub hu'))).resolve_left hu'_ne1).2)
      hrL_suf hrL_ne
    let r : FreeGroup α := mk rL
    have hr_rw : (reducedWord r) = rL :=
      reducedWord_mk_of_isReduced (List.isChain_append.mp (htL_eq ▸ htL_red)).2.1
    have hr_mem : r ∈ endpointSubsemigroup x y :=
      mem_endpointSubsemigroup_iff.mpr (Or.inr ⟨hr_rw.symm ▸ hrL_x, hr_rw.symm ▸ hrL_y⟩)
    let t : FreeGroup α := w * r
    have ht_cone : t ∈ coneSet x y w := mem_coneSet_iff.mpr ⟨r, hr_mem, rfl⟩
    have ht_rw : (reducedWord t) = tL := by
      rw [reducedWord_mul_of_mem_endpointSubsemigroup hx hy hxy hw hr_mem, hr_rw, ← htL_eq]
    have ht_ne1 : t ≠ 1 := fun h1 ↦ by
      have : tL = [] := by rw [← ht_rw, h1, reducedWord_one]
      simp [this] at htL_gt
    have hut : u * t = u' := reducedWord_injective <| by
      rw [reducedWord_mul_of_mem_endpointSubsemigroup hx hy hxy
        (hcone_sub (hWsub hu)) (hcone_sub ht_cone), ht_rw, ← hu'_eq]
    exact Set.isMulDivisorFreeIn_iff.mp hdiv hu hu' ⟨ht_cone, ht_ne1⟩ hut
  intro u hu a ha u' hu' a' ha' heq
  rcases hgap u hu u' hu' with hlen | hlt | hgt
  · have hrw_eq : (reducedWord u) ++ (reducedWord a) = (reducedWord u') ++ (reducedWord a') := by
      rw [← reducedWord_mul_of_mem_endpointSubsemigroup hx hy hxy
            (hcone_sub (hWsub hu)) (hcone_sub ha),
          ← reducedWord_mul_of_mem_endpointSubsemigroup hx hy hxy
            (hcone_sub (hWsub hu')) (hcone_sub ha'), heq]
    have hu_eq : u = u' := reducedWord_injective (List.append_inj_left hrw_eq hlen)
    exact ⟨hu_eq, mul_left_cancel (hu_eq ▸ heq)⟩
  · exact False.elim (hno_lt hu ha hu' ha' heq hlt)
  · exact False.elim (hno_lt hu' ha' hu ha heq.symm hgt)

end EpsRegular

/-! ### 4. Pseudorandom Strongly $k$-Product-Free Bound -/

section PseudorandomBound

variable {α : Type*} [Finite α]

private lemma mul_natCast_le_one_of_geom_le {k : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ ε : ℝ, 0 < ε → d * ∑ i ∈ Finset.range k, (d / (d + 2 * ε)) ^ i ≤ 1) :
    d * (k : ℝ) ≤ 1 := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp
  · let seq : ℕ → ℝ := fun n ↦
      d * ∑ i ∈ Finset.range k, (d / (d + 2 * (1 / ((n : ℝ) + 1)))) ^ i
    have hseq_le : ∀ n : ℕ, seq n ≤ 1 := fun n ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
    have hbase : Filter.Tendsto (fun n : ℕ ↦ d / (d + 2 * (1 / ((n : ℝ) + 1))))
        Filter.atTop (nhds 1) := by
      have hden : Filter.Tendsto (fun n : ℕ ↦ d + 2 * (1 / ((n : ℝ) + 1)))
          Filter.atTop (nhds d) := by
        have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := d)).add ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv)
      have hdiv : Filter.Tendsto (fun n : ℕ ↦ d / (d + 2 * (1 / ((n : ℝ) + 1))))
          Filter.atTop (nhds (d / d)) := (tendsto_const_nhds (x := d)).div hden hd_pos.ne'
      rwa [div_self hd_pos.ne'] at hdiv
    have hsum : ∀ m : ℕ, Filter.Tendsto
        (fun n : ℕ ↦ ∑ i ∈ Finset.range m, (d / (d + 2 * (1 / ((n : ℝ) + 1)))) ^ i)
        Filter.atTop (nhds (m : ℝ)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        simp_rw [Finset.sum_range_succ, Nat.cast_succ]
        exact ih.add (by simpa using hbase.pow m)
    exact le_of_tendsto ((tendsto_const_nhds (x := d)).mul (hsum k))
      (Filter.Eventually.of_forall hseq_le)

private lemma union_sphere_diff_good {x y w : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    (hw : w ∈ endpointSubsemigroup x y) {S W : Set (FreeGroup α)}
    (hSw : S ⊆ coneSet x y w) (hWS : W ⊆ S) (hWfin : W.Finite)
    (hgap : ∀ u ∈ W, ∀ v ∈ W,
      (wordLen u) = (wordLen v) ∨ (wordLen u) + (wordLen w) < (wordLen v) ∨
        (wordLen v) + (wordLen w) < (wordLen u))
    (hdiv : Set.IsMulDivisorFreeIn W (coneSet x y w \ {1}))
    {ℓ : ℕ} (hKℓ : hWfin.toFinset.sup wordLen + (wordLen w) + 1 ≤ ℓ) :
    let N := (S \ (W * coneSet x y w)) ∩ sphereSet α ℓ
    (W ∪ N) ⊆ S ∧ (W ∪ N).Finite ∧
      (∀ u ∈ W ∪ N, ∀ v ∈ W ∪ N,
        (wordLen u) = (wordLen v) ∨ (wordLen u) + (wordLen w) < (wordLen v) ∨
          (wordLen v) + (wordLen w) < (wordLen u)) ∧
      Set.IsMulDivisorFreeIn (W ∪ N) (coneSet x y w \ {1}) ∧
      (layerMeasure α).real (W ∪ N) = (layerMeasure α).real W + (layerMeasure α).real N := by
  intro N
  have hHsub := coneSet_subset_endpointSubsemigroup hx hy hxy hw
  have hNfin : N.Finite := (finite_sphereSet α ℓ).subset Set.inter_subset_right
  have hWN_disj : Disjoint W N := Set.disjoint_left.mpr fun u huW huN ↦ by
    have := Finset.le_sup (f := wordLen) (hWfin.mem_toFinset.mpr huW)
    have : (wordLen u) = ℓ := mem_sphereSet_iff.mp huN.2; omega
  refine ⟨Set.union_subset hWS (Set.inter_subset_left.trans Set.sdiff_subset),
    hWfin.union hNfin, ?_, ?_, layerMeasure_real_union hWN_disj hWfin hNfin⟩
  · intro u hu v hv
    rcases hu with huW | huN <;> rcases hv with hvW | hvN
    · exact hgap u huW v hvW
    · have := Finset.le_sup (f := wordLen) (hWfin.mem_toFinset.mpr huW)
      have : (wordLen v) = ℓ := mem_sphereSet_iff.mp hvN.2; exact Or.inr (Or.inl (by omega))
    · have : (wordLen u) = ℓ := mem_sphereSet_iff.mp huN.2
      have := Finset.le_sup (f := wordLen) (hWfin.mem_toFinset.mpr hvW)
      exact Or.inr (Or.inr (by omega))
    · exact Or.inl ((mem_sphereSet_iff.mp huN.2).trans (mem_sphereSet_iff.mp hvN.2).symm)
  · intro u hu v hv t ⟨htH, ht1⟩ hut
    have hulen_lt : (wordLen u) < (wordLen v) := by
      have huH := hSw (hu.elim (fun h ↦ hWS h) (fun h ↦ h.1.1))
      have hlen := wordLen_mul_of_mem_endpointSubsemigroup hx hy hxy (hHsub huH) (hHsub htH)
      have := wordLen_pos_of_ne_one ht1; rw [← hut, hlen]; omega
    rcases hu with huW | huN <;> rcases hv with hvW | hvN
    · exact Set.isMulDivisorFreeIn_iff.mp hdiv huW hvW ⟨htH, ht1⟩ hut
    · exact hvN.1.2 (hut ▸ Set.mul_mem_mul huW htH)
    · have : (wordLen u) = ℓ := mem_sphereSet_iff.mp huN.2
      have := Finset.le_sup (f := wordLen) (hWfin.mem_toFinset.mpr hvW); omega
    · have : (wordLen u) = ℓ := mem_sphereSet_iff.mp huN.2
      have : (wordLen v) = ℓ := mem_sphereSet_iff.mp hvN.2; omega

variable [Nonempty α]

private lemma eventually_mul_coneSet_inter_le {x y w : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    (hw : w ∈ endpointSubsemigroup x y) {ε η : ℝ} (hη : 0 < η)
    {S W : Set (FreeGroup α)} (hreg : IsEpsRegular x y w ε S)
    (hWsub : W ⊆ coneSet x y w) (hWfin : W.Finite)
    (hWuniq : Set.HasUniqueMulProductsIn W (coneSet x y w)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (layerMeasure α).real ((S ∩ (W * coneSet x y w)) ∩ ballSet α n) ≤
        (relUpperLayerDensity (coneSet x y w) S + ε + η) *
          (layerMeasure α).real ((W * coneSet x y w) ∩ ballSet α n) := by
  let H : Set (FreeGroup α) := coneSet x y w
  let d : ℝ := relUpperLayerDensity H S
  have hsingle : ∀ u ∈ hWfin.toFinset, ∀ᶠ n : ℕ in Filter.atTop,
      (layerMeasure α).real ((S ∩ ({u} * H)) ∩ ballSet α n) ≤
        (d + ε + η) * (layerMeasure α).real (({u} * H) ∩ ballSet α n) := by
    intro u hu
    obtain ⟨g, hg, rfl⟩ := mem_coneSet_iff.mp (hWsub (hWfin.mem_toFinset.mp hu))
    have hgw := mul_mem_endpointSubsemigroup hx hy hxy hg hw
    have hcone_eq : ({w * g} * H : Set (FreeGroup α)) = coneSet x y (w * (g * w)) := by
      ext z; simp only [H, Set.singleton_mul, Set.mem_image, mem_coneSet_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by simp [mul_assoc]⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨w * t, ⟨t, ht, rfl⟩, by simp [mul_assoc]⟩
    have hreg_u : relUpperLayerDensity ({w * g} * H) (S ∩ ({w * g} * H)) < d + ε + η := by
      rw [hcone_eq]; exact (isEpsRegular_iff.mp hreg (g * w) hgw).trans_lt (by linarith)
    have hlt := Filter.eventually_lt_of_limsup_lt (u := fun n : ℕ ↦
      (layerMeasure α).real ((S ∩ ({w * g} * H)) ∩ ballSet α n) /
        (layerMeasure α).real (({w * g} * H) ∩ ballSet α n))
      (by rwa [← relUpperLayerDensity_def])
      (isBoundedUnder_relUpperLayerDensity Set.inter_subset_right)
    have hdense_u : IsDenseSubset ({w * g} * H) := hcone_eq ▸
      isDenseSubset_coneSet hx hy hxy (mul_mem_endpointSubsemigroup hx hy hxy hw hgw)
    filter_upwards [hlt, eventually_layerMeasure_real_inter_ballSet_pos hdense_u] with n hdiv hpos
    exact ((div_lt_iff₀ hpos).mp hdiv).le
  refine ((Filter.eventually_all_finset hWfin.toFinset).mpr hsingle).mono fun n hn ↦ ?_
  have hdisj : (hWfin.toFinset : Set (FreeGroup α)).PairwiseDisjoint
      (fun u ↦ ({u} * H) ∩ ballSet α n) := fun u₁ hu₁ u₂ hu₂ hne ↦ Set.disjoint_left.mpr <| by
    rintro z ⟨⟨_, rfl, h₁, hh₁, rfl⟩, -⟩ ⟨⟨_, rfl, h₂, hh₂, heq⟩, -⟩
    exact hne (Set.hasUniqueMulProductsIn_iff.mp hWuniq
      (hWfin.mem_toFinset.mp hu₁) hh₁ (hWfin.mem_toFinset.mp hu₂) hh₂ heq.symm).1
  have hU_eq : (W * H) ∩ ballSet α n = ⋃ u ∈ hWfin.toFinset, ({u} * H) ∩ ballSet α n := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_mul, Set.mem_iUnion, hWfin.mem_toFinset,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, hu, h, hh, rfl⟩, hzn⟩; exact ⟨u, hu, ⟨u, rfl, h, hh, rfl⟩, hzn⟩
    · rintro ⟨u, hu, ⟨u', hu', h, hh, rfl⟩, hzn⟩; subst hu'; exact ⟨⟨u', hu, h, hh, rfl⟩, hzn⟩
  have hSU_eq : (S ∩ (W * H)) ∩ ballSet α n =
      ⋃ u ∈ hWfin.toFinset, (S ∩ ({u} * H)) ∩ ballSet α n := by
    rw [Set.inter_assoc, hU_eq, Set.inter_iUnion₂]
    exact Set.iUnion₂_congr fun _ _ ↦ (Set.inter_assoc _ _ _).symm
  have hSdisj : (hWfin.toFinset : Set (FreeGroup α)).PairwiseDisjoint
      (fun u ↦ (S ∩ ({u} * H)) ∩ ballSet α n) := fun _ hu₁ _ hu₂ hne ↦ (hdisj hu₁ hu₂ hne).mono
    (Set.inter_subset_inter_left _ Set.inter_subset_right)
    (Set.inter_subset_inter_left _ Set.inter_subset_right)
  rw [hSU_eq, hU_eq,
    layerMeasure_real_biUnion hWfin.toFinset hSdisj
      (fun _ _ ↦ (finite_ballSet α n).subset Set.inter_subset_right),
    layerMeasure_real_biUnion hWfin.toFinset hdisj
      (fun _ _ ↦ (finite_ballSet α n).subset Set.inter_subset_right), Finset.mul_sum]
  exact Finset.sum_le_sum hn

private lemma exists_sphere_diff_mul_coneSet_ge {x y w : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    (hw : w ∈ endpointSubsemigroup x y) {ε θ η δ c : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hc : 0 < c) {K : ℕ} (hKpos : 1 ≤ K)
    {S W : Set (FreeGroup α)} (hSw : S ⊆ coneSet x y w) (hreg : IsEpsRegular x y w ε S)
    (hHδ : ∀ᶠ n : ℕ in Filter.atTop,
      δ * (layerMeasure α).real (ballSet α n) <
        (layerMeasure α).real (coneSet x y w ∩ ballSet α n))
    (hc_def : c = (relUpperLayerDensity (coneSet x y w) S - η) -
      (relUpperLayerDensity (coneSet x y w) S + ε + η) * θ)
    (hWS : W ⊆ S) (hWfin : W.Finite) (hWuniq : Set.HasUniqueMulProductsIn W (coneSet x y w))
    (hWle : layerRatioConst α * (layerMeasure α).real W ≤ θ) :
    ∃ ℓ : ℕ, K ≤ ℓ ∧
      c * δ / 2 ≤ (layerMeasure α).real ((S \ (W * coneSet x y w)) ∩ sphereSet α ℓ) := by
  let H : Set (FreeGroup α) := coneSet x y w
  let d : ℝ := relUpperLayerDensity H S
  have hHsub := coneSet_subset_endpointSubsemigroup hx hy hxy hw
  have hd_nn : 0 ≤ d := relUpperLayerDensity_nonneg hSw
  have hε_nn : 0 ≤ ε := hreg.nonneg hSw
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop,
      d - η < (layerMeasure α).real (S ∩ ballSet α n) / (layerMeasure α).real (H ∩ ballSet α n) :=
    Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_relUpperLayerDensity H S) (by
      rw [← relUpperLayerDensity_def]; linarith)
  have hev_prod := eventually_mul_coneSet_inter_le hx hy hxy hw hη hreg (hWS.trans hSw) hWfin hWuniq
  have hev_K : ∀ᶠ n : ℕ in Filter.atTop, (K : ℝ) ≤ (c * δ / 2) * ((n : ℝ) + 1) :=
    (Filter.Tendsto.const_mul_atTop (by positivity)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).eventually_ge_atTop (K : ℝ)
  obtain ⟨n, hn_gt, hKn, hHnδ, hSWH_le, hK_le⟩ := (hfreq.and_eventually
    ((Filter.eventually_ge_atTop K).and (hHδ.and (hev_prod.and hev_K)))).exists
  rw [layerMeasure_real_ballSet] at hHnδ
  have hHpos : 0 < (layerMeasure α).real (H ∩ ballSet α n) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
  have hS_lb := (lt_div_iff₀ hHpos).mp hn_gt
  have hWH_ub := (layerMeasure_real_mul_inter_ballSet_le hx hy hxy
    ((hWS.trans hSw).trans hHsub) hWfin hHsub n).trans
    (mul_le_mul_of_nonneg_right hWle MeasureTheory.measureReal_nonneg)
  have hSWH_ub : (layerMeasure α).real ((S ∩ (W * H)) ∩ ballSet α n) ≤
      (d + ε + η) * θ * (layerMeasure α).real (H ∩ ballSet α n) := by
    have h1 := hSWH_le.trans (mul_le_mul_of_nonneg_left hWH_ub (by linarith)); rwa [mul_assoc]
  let E : Set (FreeGroup α) := S \ (W * H)
  have hE_lb : c * (layerMeasure α).real (H ∩ ballSet α n) ≤
      (layerMeasure α).real (E ∩ ballSet α n) := by
    have hcov : S ∩ ballSet α n ⊆ (E ∩ ballSet α n) ∪ ((S ∩ (W * H)) ∩ ballSet α n) := by
      rintro z ⟨hzS, hzn⟩; by_cases hzWH : z ∈ W * H
      · exact Or.inr ⟨⟨hzS, hzWH⟩, hzn⟩
      · exact Or.inl ⟨⟨hzS, hzWH⟩, hzn⟩
    have hmono := (layerMeasure_real_mono hcov
      (((finite_ballSet α n).subset Set.inter_subset_right).union
        ((finite_ballSet α n).subset Set.inter_subset_right))).trans
      (MeasureTheory.measureReal_union_le _ _)
    rw [hc_def, sub_mul]; linarith
  have hsum_Icc_lb : (c * δ / 2) * ((n : ℝ) + 1) ≤
      ∑ ℓ ∈ Finset.Icc K n, (layerMeasure α).real (E ∩ sphereSet α ℓ) := by
    have hball_eq : (layerMeasure α).real (E ∩ ballSet α n) =
        (layerMeasure α).real (E ∩ ballSet α (K - 1)) +
          ∑ ℓ ∈ Finset.Icc K n, (layerMeasure α).real (E ∩ sphereSet α ℓ) := by
      rw [layerMeasure_real_inter_ballSet E n, layerMeasure_real_inter_ballSet E (K - 1)]
      have hdisj_idx : Disjoint (Finset.range K) (Finset.Icc K n) := Finset.disjoint_left.mpr
        fun i h1 h2 ↦ by rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
      have hunion_idx : Finset.range (n + 1) = Finset.range K ∪ Finset.Icc K n := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      rw [show K - 1 + 1 = K by omega, hunion_idx, Finset.sum_union hdisj_idx]
    have hinit_ub : (layerMeasure α).real (E ∩ ballSet α (K - 1)) ≤ (K : ℝ) := by
      have h1 := layerMeasure_real_mono (Set.inter_subset_right (s := E) (t := ballSet α (K - 1)))
        (finite_ballSet α (K - 1))
      rw [layerMeasure_real_ballSet] at h1
      have : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast (by omega : K - 1 + 1 = K)
      linarith
    nlinarith
  by_contra hall_lt; push Not at hall_lt
  have hne : (Finset.Icc K n).Nonempty := ⟨K, Finset.mem_Icc.mpr ⟨le_rfl, hKn⟩⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne fun ℓ hℓ ↦ hall_lt ℓ (Finset.mem_Icc.mp hℓ).1
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at hlt
  have hcard_le : ((n + 1 - K : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (show n + 1 - K ≤ n + 1 by omega)
  nlinarith

/-- Geometric-series relative upper density bound for an `ε`-regular strongly `k`-product-free
subset `S ⊆ coneSet x y w`. -/
theorem relUpperLayerDensity_coneSet_mul_geom_le {x y w : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    (hw : w ∈ endpointSubsemigroup x y) {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    {S : Set (FreeGroup α)} (hSw : S ⊆ coneSet x y w) (hS : S.IsStronglyMulFree k)
    (hreg : IsEpsRegular x y w ε S) :
    let d := relUpperLayerDensity (coneSet x y w) S
    d * ∑ i ∈ Finset.range k, (d / (d + 2 * ε)) ^ i ≤ 1 := by
  intro d
  have hd_nn : 0 ≤ d := relUpperLayerDensity_nonneg hSw
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · simp [← hd0]
  have hpos_case : ∀ {ε' : ℝ}, 0 < ε' → IsEpsRegular x y w ε' S →
      d * ∑ i ∈ Finset.range k, (d / (d + 2 * ε')) ^ i ≤ 1 := by
    intro ε' hε' hreg'
    let H : Set (FreeGroup α) := coneSet x y w
    let M : ℝ := layerRatioConst α
    have hM_pos : 0 < M := zero_lt_one.trans (one_lt_layerRatioConst α)
    let θ : ℝ := d / (d + 2 * ε')
    have hθ_pos : 0 < θ := div_pos hd_pos (by linarith)
    have hg_pos : 0 < d - (d + ε') * θ := by
      have hid : d - (d + ε') * θ = d * ε' / (d + 2 * ε') := by
        simp only [θ]; field_simp [(show d + 2 * ε' ≠ 0 by linarith)]; ring
      rw [hid]; positivity
    let η : ℝ := (d - (d + ε') * θ) / (2 * (1 + θ))
    have hη_pos : 0 < η := div_pos hg_pos (by positivity)
    let c : ℝ := (d - η) - (d + ε' + η) * θ
    have hc_pos : 0 < c := by
      have hid : c = (d - (d + ε') * θ) / 2 := by
        simp only [c, η]; field_simp [(show (1 + θ) ≠ 0 by linarith)]; ring
      rw [hid]; positivity
    have hHdense : IsDenseSubset H := isDenseSubset_coneSet hx hy hxy hw
    obtain ⟨δ, hδ_pos, hHδ⟩ := (isDenseSubset_def H).mp hHdense
    let Good : Set (FreeGroup α) → Prop := fun W ↦
      W ⊆ S ∧ W.Finite ∧
      (∀ u ∈ W, ∀ v ∈ W, (wordLen u) = (wordLen v) ∨ (wordLen u) + (wordLen w) < (wordLen v) ∨
        (wordLen v) + (wordLen w) < (wordLen u)) ∧ Set.IsMulDivisorFreeIn W (H \ {1})
    have hstep_ind : ∀ m : ℕ, (∃ W, Good W ∧ θ < M * (layerMeasure α).real W) ∨
        (∃ W, Good W ∧ (m : ℝ) * (c * δ / 2) ≤ (layerMeasure α).real W) := by
      intro m; induction m with
      | zero =>
        exact Or.inr ⟨∅, ⟨Set.empty_subset S, Set.finite_empty, fun _ h ↦ h.elim,
          Set.isMulDivisorFreeIn_empty_left _⟩, by simp⟩
      | succ m ih =>
        rcases ih with hdone | ⟨W, ⟨hWS, hWfin, hWgap, hWdiv⟩, hWm⟩
        · exact Or.inl hdone
        · by_cases hgt : θ < M * (layerMeasure α).real W
          · exact Or.inl ⟨W, ⟨hWS, hWfin, hWgap, hWdiv⟩, hgt⟩
          · have hWuniq := hasUniqueMulProductsIn_coneSet_of_isMulDivisorFreeIn hx hy hxy hw
              (hWS.trans hSw) hWgap hWdiv
            obtain ⟨ℓ, hKℓ, hℓ_lb⟩ := exists_sphere_diff_mul_coneSet_ge hx hy hxy hw hη_pos hδ_pos
              hc_pos (K := hWfin.toFinset.sup wordLen + (wordLen w) + 1) (by omega) hSw hreg' hHδ
              rfl hWS hWfin hWuniq (not_lt.mp hgt)
            obtain ⟨hW'S, hW'fin, hW'gap, hW'div, hW'meas⟩ :=
              union_sphere_diff_good hx hy hxy hw hSw hWS hWfin hWgap hWdiv hKℓ
            refine Or.inr ⟨W ∪ ((S \ (W * H)) ∩ sphereSet α ℓ), ⟨hW'S, hW'fin, hW'gap, hW'div⟩, ?_⟩
            push_cast; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (θ / (M * (c * δ / 2)))
    have hex : ∃ W, Good W ∧ θ < M * (layerMeasure α).real W := by
      rcases hstep_ind m with hdone | ⟨W, hWgood, hWm⟩
      · exact hdone
      · refine ⟨W, hWgood, ?_⟩
        have h1 : θ < (m : ℝ) * (M * (c * δ / 2)) := (div_lt_iff₀ (by positivity)).mp hm
        have h2 := mul_le_mul_of_nonneg_left hWm hM_pos.le
        linarith
    obtain ⟨W, ⟨hWS, hWfin, hWgap, hWdiv⟩, hθ_lt⟩ := hex
    have hlem5 := relUpperLayerDensity_le_of_hasUniqueMulProductsIn hx hy hxy
      (coneSet_subset_endpointSubsemigroup hx hy hxy hw) (coneSet_mul_subset hx hy hxy hw)
      hHdense hk hSw hS hWS hWfin
      (hasUniqueMulProductsIn_coneSet_of_isMulDivisorFreeIn hx hy hxy hw (hWS.trans hSw)
        hWgap hWdiv)
    have hsum_le : ∑ i ∈ Finset.range k, θ ^ i ≤
        ∑ i ∈ Finset.range k, (M * (layerMeasure α).real W) ^ i :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hθ_pos.le hθ_lt.le i
    have hsum_pos : 0 < ∑ i ∈ Finset.range k, (M * (layerMeasure α).real W) ^ i :=
      sum_range_pow_pos (by omega) (mul_nonneg hM_pos.le MeasureTheory.measureReal_nonneg)
    exact (mul_le_mul_of_nonneg_left hsum_le hd_nn).trans ((le_div_iff₀ hsum_pos).mp hlem5)
  rcases eq_or_lt_of_le (hreg.nonneg hSw) with hε0 | hε_pos
  · rw [← hε0, mul_zero, add_zero, div_self hd_pos.ne']
    simpa using mul_natCast_le_one_of_geom_le hd_nn
      fun ε' hε' ↦ hpos_case hε' (hreg.mono_eps (by linarith))
  · exact hpos_case hε_pos hreg

end PseudorandomBound

/-! ### 5. Endpoint Subsemigroup Bound -/

section EndpointBound

variable {α : Type*} [Finite α]

private lemma exists_epsRegular_coneSet {x y : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    {ε : ℝ} (hε : 0 < ε) {S : Set (FreeGroup α)} (hSG : S ⊆ endpointSubsemigroup x y) :
    ∃ w ∈ endpointSubsemigroup x y,
      IsEpsRegular x y w ε (S ∩ coneSet x y w) ∧
      relUpperLayerDensity (endpointSubsemigroup x y) S ≤
        relUpperLayerDensity (coneSet x y w) (S ∩ coneSet x y w) := by
  have hind : ∀ m : ℕ, ∀ w ∈ endpointSubsemigroup x y,
      1 - relUpperLayerDensity (coneSet x y w) (S ∩ coneSet x y w) < (m : ℝ) * ε →
      ∃ v ∈ endpointSubsemigroup x y, IsEpsRegular x y v ε (S ∩ coneSet x y v) ∧
        relUpperLayerDensity (coneSet x y w) (S ∩ coneSet x y w) ≤
          relUpperLayerDensity (coneSet x y v) (S ∩ coneSet x y v) := by
    intro m; induction m with
    | zero =>
      intro w _ hlt
      have hle := relUpperLayerDensity_le_one (Set.inter_subset_right (s := S) (t := coneSet x y w))
      simp only [Nat.cast_zero, zero_mul] at hlt; linarith
    | succ m ih =>
      intro w hw hlt
      by_cases hreg : IsEpsRegular x y w ε (S ∩ coneSet x y w)
      · exact ⟨w, hw, hreg, le_rfl⟩
      · rw [isEpsRegular_iff] at hreg; push Not at hreg
        obtain ⟨w', hw', hinc⟩ := hreg
        rw [Set.inter_assoc, Set.inter_eq_right.mpr (coneSet_mul_subset_coneSet hx hy hxy hw')]
          at hinc
        have hlt' : 1 - relUpperLayerDensity (coneSet x y (w * w'))
            (S ∩ coneSet x y (w * w')) < (m : ℝ) * ε := by push_cast at hlt; linarith
        obtain ⟨v, hv, hv_reg, hv_le⟩ :=
          ih (w * w') (mul_mem_endpointSubsemigroup hx hy hxy hw hw') hlt'
        exact ⟨v, hv, hv_reg, by linarith⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have h1_lt : 1 - relUpperLayerDensity (coneSet x y 1) (S ∩ coneSet x y 1) < (m : ℝ) * ε := by
    have hnn := relUpperLayerDensity_nonneg (Set.inter_subset_right (s := S) (t := coneSet x y 1))
    have h1m : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
    linarith
  obtain ⟨v, hv, hv_reg, hv_le⟩ := hind m 1 (one_mem_endpointSubsemigroup x y) h1_lt
  rw [coneSet_one, Set.inter_eq_left.mpr hSG] at hv_le
  exact ⟨v, hv, hv_reg, hv_le⟩

private lemma mul_geom_mono {k : ℕ} {ε t₁ t₂ : ℝ} (hε : 0 < ε) (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    t₁ * ∑ i ∈ Finset.range k, (t₁ / (t₁ + 2 * ε)) ^ i ≤
      t₂ * ∑ i ∈ Finset.range k, (t₂ / (t₂ + 2 * ε)) ^ i := by
  have hq : t₁ / (t₁ + 2 * ε) ≤ t₂ / (t₂ + 2 * ε) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  exact mul_le_mul h12
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (div_nonneg ht₁ (by linarith)) hq i)
    (Finset.sum_nonneg fun i _ ↦ pow_nonneg (div_nonneg ht₁ (by linarith)) i) (ht₁.trans h12)

/-- Sharp `1 / k` relative upper density bound for strongly `k`-product-free subsets of an
endpoint subsemigroup `endpointSubsemigroup x y` (`x, y ∈ signedAlphabet α`, `x ≠ y⁻¹`,
`k ≥ 2`). -/
theorem relUpperLayerDensity_endpointSubsemigroup_le [Nonempty α] {x y : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    {k : ℕ} (hk : 2 ≤ k) {S : Set (FreeGroup α)}
    (hSG : S ⊆ endpointSubsemigroup x y) (hS : S.IsStronglyMulFree k) :
    relUpperLayerDensity (endpointSubsemigroup x y) S ≤ 1 / (k : ℝ) := by
  let d : ℝ := relUpperLayerDensity (endpointSubsemigroup x y) S
  have hd_nn : 0 ≤ d := relUpperLayerDensity_nonneg hSG
  have hdk : d * (k : ℝ) ≤ 1 := by
    refine mul_natCast_le_one_of_geom_le hd_nn fun ε hε ↦ ?_
    obtain ⟨w, hw, hreg, hle⟩ := exists_epsRegular_coneSet hx hy hxy hε hSG
    have hlem6 := relUpperLayerDensity_coneSet_mul_geom_le hx hy hxy hw hk
      Set.inter_subset_right (hS.mono Set.inter_subset_left) hreg
    exact (mul_geom_mono hε hd_nn hle).trans hlem6
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (le_div_iff₀ hk_pos).mpr hdk

/-- Sharp `1 / k` relative upper density bound for strongly `k`-product-free subsets of
`endpointSubsemigroup x y \ {1}` (`x, y ∈ signedAlphabet α`, `x ≠ y⁻¹`, `k ≥ 2`). -/
theorem relUpperLayerDensity_endpointSubsemigroup_diff_one_le [Nonempty α] {x y : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    {k : ℕ} (hk : 2 ≤ k) {S : Set (FreeGroup α)}
    (hSG : S ⊆ endpointSubsemigroup x y \ {1}) (hS : S.IsStronglyMulFree k) :
    relUpperLayerDensity (endpointSubsemigroup x y \ {1}) S ≤ 1 / (k : ℝ) := by
  rw [relUpperLayerDensity_endpointSubsemigroup_diff_singleton_one hx hy hxy]
  exact relUpperLayerDensity_endpointSubsemigroup_le hx hy hxy hk (hSG.trans Set.sdiff_subset) hS

end EndpointBound

/-! ### 6. Non-Vacuity Witnesses on `FreeGroup (Fin 2)` -/

section NonVacuityWitnesses

private lemma fin2_zero_mem_signedAlphabet :
    (of (0 : Fin 2) : FreeGroup (Fin 2)) ∈ signedAlphabet (Fin 2) :=
  Set.mem_union_left _ (Set.mem_range_self (0 : Fin 2))

private lemma fin2_zero_ne_inv :
    (of (0 : Fin 2) : FreeGroup (Fin 2)) ≠ (of (0 : Fin 2))⁻¹ := by
  intro h
  have hrw := congrArg reducedWord h
  rw [reducedWord_of, reducedWord_inv, reducedWord_of] at hrw
  simp [FreeGroup.invRev] at hrw

private lemma pow_mem_endpointSubsemigroup_self {α : Type*} {x : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hxy : x ≠ x⁻¹) :
    ∀ m : ℕ, x ^ m ∈ endpointSubsemigroup x x
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ]
    exact mul_mem_endpointSubsemigroup hx hx hxy
      (pow_mem_endpointSubsemigroup_self hx hxy m)
      ((self_mem_endpointSubsemigroup_iff hx hx).mpr rfl)

private lemma wordLen_pow_self {α : Type*} {x : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hxy : x ≠ x⁻¹) :
    ∀ m : ℕ, (wordLen (x ^ m)) = m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, wordLen_mul_of_mem_endpointSubsemigroup hx hx hxy
      (pow_mem_endpointSubsemigroup_self hx hxy m)
      ((self_mem_endpointSubsemigroup_iff hx hx).mpr rfl),
      wordLen_pow_self hx hxy m]
    obtain ⟨p, hp, -⟩ := existsUnique_reducedWord_singleton_of_mem_signedAlphabet hx
    rw [wordLen_def, hp, List.length_singleton]

private lemma list_prod_mem_endpointSubsemigroup_and_wordLen {α : Type*} {x y : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹) :
    ∀ l : List (FreeGroup α), (∀ u ∈ l, u ∈ endpointSubsemigroup x y) →
      l.prod ∈ endpointSubsemigroup x y ∧ (wordLen l.prod) = (l.map wordLen).sum
  | [], _ => ⟨one_mem_endpointSubsemigroup x y, by simp⟩
  | u :: t, hl => by
    have hu := hl u List.mem_cons_self
    obtain ⟨ht_mem, ht_len⟩ := list_prod_mem_endpointSubsemigroup_and_wordLen hx hy hxy t
      fun v hv ↦ hl v (List.mem_cons_of_mem u hv)
    refine ⟨mul_mem_endpointSubsemigroup hx hy hxy hu ht_mem, ?_⟩
    rw [List.prod_cons, wordLen_mul_of_mem_endpointSubsemigroup hx hy hxy hu ht_mem,
      ht_len, List.map_cons, List.sum_cons]

private lemma isStronglyMulFree_endpointSubsemigroup_mod_one {α : Type*} {x y : FreeGroup α}
    (hx : x ∈ signedAlphabet α) (hy : y ∈ signedAlphabet α) (hxy : x ≠ y⁻¹)
    {k : ℕ} (hk : 2 ≤ k) :
    ({w ∈ endpointSubsemigroup x y | (wordLen w) % k = 1} :
      Set (FreeGroup α)).IsStronglyMulFree k := by
  intro ℓ h2ℓ hℓk
  rw [Set.isKMulFree_iff_forall_list (by omega : 1 ≤ ℓ)]
  intro l hlen hmem hprod
  obtain ⟨_, hprod_len⟩ := list_prod_mem_endpointSubsemigroup_and_wordLen hx hy hxy l
    fun u hu ↦ (hmem u hu).1
  have hsum_mod : ∀ t : List (FreeGroup α),
      (∀ u ∈ t, (wordLen u) % k = 1) → (t.map wordLen).sum % k = t.length % k := by
    intro t ht
    induction t with
    | nil => simp
    | cons u t ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mod,
        ht u List.mem_cons_self, ih fun v hv ↦ ht v (List.mem_cons_of_mem u hv)]
      simp only [Nat.add_mod_mod, Nat.add_comm 1 t.length]
  have hmod1 : ℓ % k = 1 := by
    have h1 : (wordLen l.prod) % k = 1 := hprod.2
    rw [hprod_len, hsum_mod l fun u hu ↦ (hmem u hu).2, hlen] at h1
    exact h1
  rcases lt_or_eq_of_le hℓk with hlt | rfl
  · rw [Nat.mod_eq_of_lt hlt] at hmod1; omega
  · simp at hmod1

/-- Unconditional non-degenerate joint-hypothesis witness on `FreeGroup (Fin 2)` for
`relUpperLayerDensity_endpointSubsemigroup_le`: for every `k ≥ 2`, with
`x = y = of (0 : Fin 2)`, `S = {w ∈ endpointSubsemigroup x x | wordLen w % k = 1}` is nonempty,
strongly `k`-product-free, and contained in `endpointSubsemigroup x x`. -/
theorem nonvacuity_relUpperLayerDensity_endpointSubsemigroup_le {k : ℕ} (hk : 2 ≤ k) :
    let x : FreeGroup (Fin 2) := of (0 : Fin 2)
    let S : Set (FreeGroup (Fin 2)) := {w ∈ endpointSubsemigroup x x | (wordLen w) % k = 1}
    2 ≤ Nat.card (Fin 2) ∧
      x ∈ signedAlphabet (Fin 2) ∧
      x ≠ x⁻¹ ∧
      S.Nonempty ∧
      S ⊆ endpointSubsemigroup x x ∧
      S.IsStronglyMulFree k ∧
      relUpperLayerDensity (endpointSubsemigroup x x) S ≤ 1 / (k : ℝ) := by
  intro x S
  have hx := fin2_zero_mem_signedAlphabet
  have hxy := fin2_zero_ne_inv
  have hxS : x ∈ S := ⟨(self_mem_endpointSubsemigroup_iff hx hx).mpr rfl,
    by rw [wordLen_of]; exact Nat.mod_eq_of_lt (by omega)⟩
  have hSG : S ⊆ endpointSubsemigroup x x := fun _ hw ↦ hw.1
  have hS : S.IsStronglyMulFree k := isStronglyMulFree_endpointSubsemigroup_mod_one hx hx hxy hk
  exact ⟨by simp, hx, hxy, ⟨x, hxS⟩, hSG, hS,
    relUpperLayerDensity_endpointSubsemigroup_le hx hx hxy hk hSG hS⟩

/-- Unconditional non-degenerate joint-hypothesis witness on `FreeGroup (Fin 2)` for
`relUpperLayerDensity_le_of_hasUniqueMulProductsIn` and
`relUpperLayerDensity_le_div_layerRatioConst_of_hasUniqueMulProductsIn`: for every `k ≥ 2`, with
`x = y = of (0 : Fin 2)`,
`H = endpointSubsemigroup x x`, `S = {w ∈ H | wordLen w % k = 1}`, and `W = {x}`, `W` is
nonempty and finite with unique products in `H` and `S` is nonempty and strongly `k`-product-free.
-/
theorem nonvacuity_relUpperLayerDensity_le_of_hasUniqueMulProductsIn {k : ℕ} (hk : 2 ≤ k) :
    let x : FreeGroup (Fin 2) := of (0 : Fin 2)
    let H : Set (FreeGroup (Fin 2)) := endpointSubsemigroup x x
    let S : Set (FreeGroup (Fin 2)) := {w ∈ H | (wordLen w) % k = 1}
    let W : Set (FreeGroup (Fin 2)) := {x}
    2 ≤ Nat.card (Fin 2) ∧
      x ∈ signedAlphabet (Fin 2) ∧
      x ≠ x⁻¹ ∧
      H ⊆ endpointSubsemigroup x x ∧
      H * H ⊆ H ∧
      IsDenseSubset H ∧
      S.Nonempty ∧
      S ⊆ H ∧
      S.IsStronglyMulFree k ∧
      W.Nonempty ∧
      W ⊆ S ∧
      W.Finite ∧
      Set.HasUniqueMulProductsIn W H ∧
      relUpperLayerDensity H S ≤
        1 / ∑ i ∈ Finset.range k, (layerRatioConst (Fin 2) * (layerMeasure (Fin 2)).real W) ^ i ∧
      relUpperLayerDensity H S ≤
        1 / ∑ i ∈ Finset.range k,
          ((layerMeasure (Fin 2)).real W / layerRatioConst (Fin 2)) ^ i := by
  intro x H S W
  have hx := fin2_zero_mem_signedAlphabet
  have hxy := fin2_zero_ne_inv
  have hHmul : H * H ⊆ H := endpointSubsemigroup_mul_subset hx hx hxy
  have hHdense : IsDenseSubset H := isDenseSubset_endpointSubsemigroup hx hx hxy
  have hxS : x ∈ S := ⟨(self_mem_endpointSubsemigroup_iff hx hx).mpr rfl,
    by rw [wordLen_of]; exact Nat.mod_eq_of_lt (by omega)⟩
  have hSH : S ⊆ H := fun _ hw ↦ hw.1
  have hS : S.IsStronglyMulFree k := isStronglyMulFree_endpointSubsemigroup_mod_one hx hx hxy hk
  have hWS : W ⊆ S := Set.singleton_subset_iff.mpr hxS
  have hWfin : W.Finite := Set.finite_singleton x
  have hWuniq : Set.HasUniqueMulProductsIn W H := Set.hasUniqueMulProductsIn_singleton_left x H
  exact ⟨by simp, hx, hxy, subset_rfl, hHmul, hHdense, ⟨x, hxS⟩, hSH, hS, ⟨x, rfl⟩,
    hWS, hWfin, hWuniq,
    relUpperLayerDensity_le_of_hasUniqueMulProductsIn hx hx hxy subset_rfl hHmul hHdense hk
      hSH hS hWS hWfin hWuniq,
    relUpperLayerDensity_le_div_layerRatioConst_of_hasUniqueMulProductsIn hx hx hxy subset_rfl
      hHmul hHdense hk hSH hS hWS hWfin hWuniq⟩

/-- Unconditional non-degenerate joint-hypothesis witness on `FreeGroup (Fin 2)` for
`relUpperLayerDensity_coneSet_mul_geom_le`: for every `k ≥ 2`
and `ε > 0`, applying `exists_epsRegular_coneSet` to `S = {u ∈ endpointSubsemigroup x x |
wordLen u % k = 1}` (`x = of (0 : Fin 2)`) yields `w ∈ endpointSubsemigroup x x` such that
`S' = S ∩ coneSet x x w` is nonempty (containing `w * x ^ (k + 1 - wordLen w % k)`), strongly
`k`-product-free, and `ε`-regular in `coneSet x x w`. -/
theorem nonvacuity_relUpperLayerDensity_coneSet_mul_geom_le {k : ℕ} (hk : 2 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    let x : FreeGroup (Fin 2) := of (0 : Fin 2)
    let S : Set (FreeGroup (Fin 2)) := {u ∈ endpointSubsemigroup x x | (wordLen u) % k = 1}
    ∃ w : FreeGroup (Fin 2),
      let S' : Set (FreeGroup (Fin 2)) := S ∩ coneSet x x w
      let d : ℝ := relUpperLayerDensity (coneSet x x w) S'
      2 ≤ Nat.card (Fin 2) ∧
        x ∈ signedAlphabet (Fin 2) ∧
        x ≠ x⁻¹ ∧
        w ∈ endpointSubsemigroup x x ∧
        S'.Nonempty ∧
        S' ⊆ coneSet x x w ∧
        S'.IsStronglyMulFree k ∧
        IsEpsRegular x x w ε S' ∧
        d * ∑ i ∈ Finset.range k, (d / (d + 2 * ε)) ^ i ≤ 1 := by
  intro x S
  have hx := fin2_zero_mem_signedAlphabet
  have hxy := fin2_zero_ne_inv
  have hSG : S ⊆ endpointSubsemigroup x x := fun _ hu ↦ hu.1
  have hS : S.IsStronglyMulFree k := isStronglyMulFree_endpointSubsemigroup_mod_one hx hx hxy hk
  obtain ⟨w, hwH, hreg, _⟩ := exists_epsRegular_coneSet hx hx hxy hε hSG
  let S' : Set (FreeGroup (Fin 2)) := S ∩ coneSet x x w
  let m : ℕ := k + 1 - (wordLen w) % k
  have hm_mem : x ^ m ∈ endpointSubsemigroup x x := pow_mem_endpointSubsemigroup_self hx hxy m
  have hwxm_cone : w * x ^ m ∈ coneSet x x w := mem_coneSet_iff.mpr ⟨x ^ m, hm_mem, rfl⟩
  have hwxm_H : w * x ^ m ∈ endpointSubsemigroup x x :=
    mul_mem_endpointSubsemigroup hx hx hxy hwH hm_mem
  have hwxm_mod : (wordLen (w * x ^ m)) % k = 1 := by
    rw [wordLen_mul_of_mem_endpointSubsemigroup hx hx hxy hwH hm_mem, wordLen_pow_self hx hxy m]
    have hlt : (wordLen w) % k < k := Nat.mod_lt _ (by omega)
    have hdiv : (wordLen w) + m = k * ((wordLen w) / k + 1) + 1 := by
      have h1 := Nat.div_add_mod (wordLen w) k
      have h2 : k * ((wordLen w) / k + 1) = k * ((wordLen w) / k) + k := by ring
      dsimp only [m]
      omega
    rw [hdiv, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hS'ne : S'.Nonempty := ⟨w * x ^ m, ⟨hwxm_H, hwxm_mod⟩, hwxm_cone⟩
  have hS'sub : S' ⊆ coneSet x x w := Set.inter_subset_right
  have hS'strong : S'.IsStronglyMulFree k := hS.mono Set.inter_subset_left
  exact ⟨w, by simp, hx, hxy, hwH, hS'ne, hS'sub, hS'strong, hreg,
    relUpperLayerDensity_coneSet_mul_geom_le hx hx hxy hwH hk hS'sub hS'strong hreg⟩

end NonVacuityWitnesses

end FG

end Papers.arxiv_2302_03748
