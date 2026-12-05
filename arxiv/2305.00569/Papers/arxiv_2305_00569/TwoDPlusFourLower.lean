module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Antal Joós,
"Covering the Crosspolytope with Crosspolytopes", arXiv:2305.00569 (v1),
https://arxiv.org/abs/2305.00569v1. Original paper copyright (c) 2023 Antal Joós,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2305_00569/README.md.
-/

public import PaperLib.Geometry.Convex.HomotheticCovering.Basic
public import PaperLib.Geometry.Convex.HomotheticCovering.ChordDistance
public import PaperLib.Geometry.Convex.HomotheticCovering.CrossPolytope
public import PaperLib.Geometry.Convex.HomotheticCovering.CrossPolytopeFacets
public import Papers.arxiv_2305_00569.TwoDPlusFourUpper

/-!
# Four-Dimensional $12$-Translate Lower Bound and Exact Value $\gamma_{12}^4(K^4) = 5/7$

Lean 4 formalization of the four-dimensional $64$-node-point lower-bound analysis and exact
evaluation $\gamma_{12}^4(K^4) = 5/7$ from Antal Joós, *Covering the Crosspolytope with
Crosspolytopes* (`arXiv:2305.00569v1`, lines 494–518).

## Main declarations

- **Vertex-covering exclusion in dimension $4$**:
  `Papers.arxiv_2305_00569.crossFacetNodePoint_four_not_mem_of_crossVertex_mem`.
- **$64$-node-point cap per homothetic copy of ratio $\mu < 5/7$**:
  `Papers.arxiv_2305_00569.card_nodePoints_four_mem_le_fourteen`.
- **Exact covering functional $\gamma_{12}^4(K^4) = 5/7$**:
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_twelve_four`.

## Source correspondence (`arXiv:2305.00569v1`, `main.tex`)

- Lines 494–518 ($d = 4$ lower bound $\gamma_{12}^4(K^4) = 5/7$):
  `Papers.arxiv_2305_00569.crossFacetNodePoint_four_not_mem_of_crossVertex_mem`,
  `Papers.arxiv_2305_00569.card_nodePoints_four_mem_le_fourteen`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_twelve_four`.

## Formalization Notes

- **Formalization note (`main.tex`, lines 511–518)**: In the $d = 4$ lower-bound argument, the
  source verifies pairwise $\ell_1$-distance $10/7$ on four named node points and concludes
  directly that four homothetic copies of ratio $\mu < 5/7$ cannot cover them. Because any four
  points can be covered by four copies centred at the points themselves (see
  `Papers.arxiv_2305_00569.joosFourNodes_covered_by_four_half` in `TheoremFive`),
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_twelve_four` proves the lower
  bound $\gamma_{12}^4(K^4) \ge 5/7$ unconditionally via the full $64$-point family
  $n_{\sigma, k}$, showing in `Papers.arxiv_2305_00569.card_nodePoints_four_mem_le_fourteen`
  that each non-vertex copy covers at most $14$ node points ($4 \cdot 14 = 56 < 64$).
-/

@[expose] public section

namespace Papers.arxiv_2305_00569

open Convex Set

/-! ### 1. Exact lower bound and equality $\gamma_{12}^4(K^4) = 5 / 7$ -/

section DimensionFourLowerBound

private lemma l1Norm_sub_opp_crossVertex_of_mem_crossFacet {d : ℕ} {σ : Fin d → Bool}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ crossFacet σ) (i : Fin d) :
    l1Norm (x - crossVertex i (!σ i)) = 2 := by
  rw [mem_crossFacet_iff] at hx
  rw [l1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hi_term : |(x - crossVertex i (!σ i)) i| = signVal (σ i) * x i + 1 := by
    simp only [PiLp.sub_apply, crossVertex_apply, ↓reduceIte, signVal_not, sub_neg_eq_add]
    have hprod : signVal (σ i) * (x i + signVal (σ i)) = signVal (σ i) * x i + 1 := by
      rw [mul_add, signVal_mul_self]
    have habs : |x i + signVal (σ i)| = |signVal (σ i) * (x i + signVal (σ i))| := by
      rw [abs_mul, abs_signVal, one_mul]
    rw [habs, hprod, abs_of_nonneg (by linarith [hx.1 i])]
  have hrest : ∑ j ∈ Finset.univ.erase i, |(x - crossVertex i (!σ i)) j| =
      1 - signVal (σ i) * x i := by
    have hcongr : ∀ j ∈ Finset.univ.erase i,
        |(x - crossVertex i (!σ i)) j| = signVal (σ j) * x j := fun j hj ↦ by
      simp only [PiLp.sub_apply, crossVertex_apply, (Finset.mem_erase.mp hj).1, ↓reduceIte,
        sub_zero]
      exact abs_eq_signVal_mul_of_nonneg (hx.1 j)
    rw [Finset.sum_congr rfl hcongr]
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ signVal (σ j) * x j)
      (Finset.mem_univ i)
    linarith [hx.2]
  linarith

/-- In dimension `4`, any homothetic copy of ratio `μ < 5 / 7` covering a vertex `crossVertex i b`
contains no facet node point `crossFacetNodePoint σ k`. -/
theorem crossFacetNodePoint_four_not_mem_of_crossVertex_mem {μ : ℝ} (hμ : μ < 5 / 7)
    {u : EuclideanSpace ℝ (Fin 4)} {i : Fin 4} {b : Bool}
    (hvu : crossVertex i b ∈ homotheticCrossPolytope μ u) (σ : Fin 4 → Bool) (k : Fin 4) :
    crossFacetNodePoint σ k ∉ homotheticCrossPolytope μ u := fun hnu ↦ by
  have hn_facet : crossFacetNodePoint σ k ∈ crossFacet σ :=
    crossFacetNodePoint_mem_crossFacet (by omega) σ k
  by_cases hb : b = σ i
  · subst hb
    have hle := one_sub_le_signVal_mul_of_crossVertex_mem hn_facet hnu hvu
    have hval : signVal (σ i) * crossFacetNodePoint σ k i ≤ 2 / 7 := by
      rw [crossFacetNodePoint_apply, mul_div_assoc', ← mul_assoc, signVal_mul_self, one_mul]
      norm_num; split_ifs <;> norm_num
    linarith
  · have hb' : b = !σ i := by cases b <;> cases hσ : σ i <;> simp_all
    rw [hb', mem_homotheticCrossPolytope_iff] at hvu
    rw [mem_homotheticCrossPolytope_iff] at hnu
    have h2 : (2 : ℝ) ≤ 2 * μ := calc
      (2 : ℝ) = l1Norm (crossFacetNodePoint σ k - crossVertex i (!σ i)) :=
        (l1Norm_sub_opp_crossVertex_of_mem_crossFacet hn_facet i).symm
      _ ≤ l1Norm (crossFacetNodePoint σ k - u) + l1Norm (u - crossVertex i (!σ i)) :=
        l1Norm_triangle _ _ _
      _ = l1Norm (crossFacetNodePoint σ k - u) + l1Norm (crossVertex i (!σ i) - u) := by
        rw [l1Norm_sub_comm u]
      _ ≤ μ + μ := add_le_add hnu hvu
      _ = 2 * μ := by ring
    linarith

private def diffSet (σ₁ σ₂ : Fin 4 → Bool) : Finset (Fin 4) :=
  Finset.univ.filter fun j ↦ σ₁ j ≠ σ₂ j
private def flipBit (σ : Fin 4 → Bool) (i : Fin 4) : Fin 4 → Bool :=
  fun j ↦ if j = i then !(σ j) else σ j
private def xorSign (σ₀ σ : Fin 4 → Bool) : Fin 4 → Bool :=
  fun j ↦ xor (σ₀ j) (σ j)
private def singleBit (i : Fin 4) : Fin 4 → Bool := fun j ↦ decide (j = i)
private def zeroSign : Fin 4 → Bool := fun _ ↦ false
private def suppSign (y : Fin 4 → Bool) : Finset (Fin 4) :=
  Finset.univ.filter fun j ↦ y j = true
private def compSign (y : Fin 4 → Bool) : Fin 4 → Bool := fun j ↦ !(y j)

private lemma xorSign_involutive (σ₀ : Fin 4 → Bool) : Function.Involutive (xorSign σ₀) := by
  intro σ; funext j; simp only [xorSign]; cases σ₀ j <;> cases σ j <;> rfl

private lemma xorSign_self (σ₀ : Fin 4 → Bool) : xorSign σ₀ σ₀ = zeroSign := by
  funext j; simp only [xorSign, zeroSign]; cases σ₀ j <;> rfl

private lemma diffSet_xorSign (σ₀ σ₁ σ₂ : Fin 4 → Bool) :
    diffSet (xorSign σ₀ σ₁) (xorSign σ₀ σ₂) = diffSet σ₁ σ₂ := by
  ext j
  simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and, xorSign]
  cases h0 : σ₀ j <;> cases h1 : σ₁ j <;> cases h2 : σ₂ j <;> simp [h1, h2]

private lemma xorSign_flipBit (σ₀ σ : Fin 4 → Bool) (i : Fin 4) :
    xorSign σ₀ (flipBit σ i) = flipBit (xorSign σ₀ σ) i := by
  funext j; by_cases hj : j = i
  · subst hj; simp only [xorSign, flipBit, ↓reduceIte]; cases σ₀ j <;> cases σ j <;> rfl
  · simp [xorSign, flipBit, hj]

private lemma diffSet_zeroSign (y : Fin 4 → Bool) : diffSet zeroSign y = suppSign y := by
  ext j
  simp only [diffSet, suppSign, zeroSign, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hy : y j <;> simp [hy]

private lemma suppSign_injective : Function.Injective suppSign := by
  intro y₁ y₂ h; funext j
  have hj := Finset.ext_iff.mp h j
  simp only [suppSign, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  cases h1 : y₁ j <;> cases h2 : y₂ j <;> simp_all

private lemma suppSign_singleBit (i : Fin 4) : suppSign (singleBit i) = {i} := by
  ext j; simp [suppSign, singleBit]

private lemma diffSet_flipBit_self (c : Fin 4 → Bool) (i : Fin 4) :
    diffSet c (flipBit c i) = {i} := by
  ext j; by_cases hj : j = i
  · subst hj; simp [diffSet, flipBit]
  · simp [diffSet, flipBit, hj]

private lemma diffSet_flipBit_flipBit (c : Fin 4 → Bool) {i₁ i₂ : Fin 4} (h : i₁ ≠ i₂) :
    diffSet (flipBit c i₁) (flipBit c i₂) = {i₁, i₂} := by
  ext j
  rw [diffSet, Finset.mem_filter]
  simp only [flipBit, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  by_cases hj1 : j = i₁
  · subst hj1; simp [h]
  · by_cases hj2 : j = i₂
    · subst hj2; simp [h.symm]
    · simp [hj1, hj2]

private lemma flipBit_injective (c : Fin 4 → Bool) : Function.Injective (flipBit c) := by
  intro i₁ i₂ h
  have hset : ({i₁} : Finset (Fin 4)) = {i₂} := by
    rw [← diffSet_flipBit_self c i₁, ← diffSet_flipBit_self c i₂, h]
  exact Finset.singleton_injective hset

private lemma self_notMem_image_flipBit (c : Fin 4 → Bool) :
    c ∉ Finset.univ.image (flipBit c) := by
  rintro hc
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hc
  have hset : ({i} : Finset (Fin 4)) = ∅ := by
    rw [← diffSet_flipBit_self c i, hi]
    ext j; simp [diffSet]
  exact Finset.singleton_ne_empty i hset

private lemma card_diffSet_eq_one_iff {σ₁ σ₂ : Fin 4 → Bool} :
    (diffSet σ₁ σ₂).card = 1 ↔ ∃ i : Fin 4, σ₂ = flipBit σ₁ i := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ by rw [hi, diffSet_flipBit_self, Finset.card_singleton]⟩
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i, ?_⟩; funext j
  have hj := Finset.ext_iff.mp hi j
  simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj
  by_cases hji : j = i
  · subst hji; have hne : σ₁ j ≠ σ₂ j := hj.mpr rfl
    simp only [flipBit, ↓reduceIte]; cases h1 : σ₁ j <;> cases h2 : σ₂ j <;> simp_all
  · have heq : σ₁ j = σ₂ j := not_ne_iff.mp fun hne ↦ hji (hj.mp hne)
    simp [flipBit, hji, heq]

private lemma l1Norm_nodePoint_term_diff {σ₁ σ₂ : Fin 4 → Bool} {k₁ k₂ j : Fin 4}
    (hj : σ₁ j ≠ σ₂ j) :
    |(crossFacetNodePoint σ₁ k₁ - crossFacetNodePoint σ₂ k₂) j| =
      ((if j = k₁ then (1 : ℝ) else 2) + (if j = k₂ then (1 : ℝ) else 2)) / 7 := by
  have h2 : σ₂ j = !σ₁ j := by cases h1 : σ₁ j <;> cases h2' : σ₂ j <;> simp_all
  rw [PiLp.sub_apply, crossFacetNodePoint_apply, crossFacetNodePoint_apply, h2, signVal_not,
    show (2 * ((4 : ℕ) : ℝ) - 1) = 7 by norm_num]
  set a : ℝ := if j = k₁ then 1 else 2
  set b : ℝ := if j = k₂ then 1 else 2
  rw [show signVal (σ₁ j) * a / 7 - -signVal (σ₁ j) * b / 7 =
      signVal (σ₁ j) * ((a + b) / 7) by ring, abs_mul, abs_signVal, one_mul]
  exact abs_of_pos (by simp only [a, b]; split_ifs <;> positivity)

private lemma l1Norm_nodePoint_term_same {σ₁ σ₂ : Fin 4 → Bool} {k₁ k₂ j : Fin 4}
    (hj : σ₁ j = σ₂ j) :
    |(crossFacetNodePoint σ₁ k₁ - crossFacetNodePoint σ₂ k₂) j| =
      |(if j = k₁ then (1 : ℝ) else 2) - (if j = k₂ then (1 : ℝ) else 2)| / 7 := by
  rw [PiLp.sub_apply, crossFacetNodePoint_apply, crossFacetNodePoint_apply, hj,
    show (2 * ((4 : ℕ) : ℝ) - 1) = 7 by norm_num]
  set a : ℝ := if j = k₁ then 1 else 2
  set b : ℝ := if j = k₂ then 1 else 2
  rw [show signVal (σ₂ j) * a / 7 - signVal (σ₂ j) * b / 7 =
      signVal (σ₂ j) * ((a - b) / 7) by ring,
    abs_mul, abs_signVal, one_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 7)]

private lemma ten_sevenths_le_l1Norm_of_three_le_diffSet {σ₁ σ₂ : Fin 4 → Bool} {k₁ k₂ : Fin 4}
    (hD : 3 ≤ (diffSet σ₁ σ₂).card) :
    (10 / 7 : ℝ) ≤ l1Norm (crossFacetNodePoint σ₁ k₁ - crossFacetNodePoint σ₂ k₂) := by
  let D := diffSet σ₁ σ₂
  have hsum_single (k : Fin 4) : (5 : ℝ) ≤ ∑ j ∈ D, (if j = k then (1 : ℝ) else 2) := by
    have hrew : ∀ j ∈ D, (if j = k then (1 : ℝ) else 2) = 2 - if j = k then 1 else 0 :=
      fun j _ ↦ by split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite_eq']
    have hD3 : (3 : ℝ) ≤ D.card := by exact_mod_cast hD
    split_ifs <;> linarith
  rw [l1Norm_def]
  calc (10 / 7 : ℝ) = (5 + 5) / 7 := by norm_num
    _ ≤ ((∑ j ∈ D, if j = k₁ then (1 : ℝ) else 2) +
          (∑ j ∈ D, if j = k₂ then (1 : ℝ) else 2)) / 7 := by
        linarith [hsum_single k₁, hsum_single k₂]
    _ = ∑ j ∈ D, ((if j = k₁ then (1 : ℝ) else 2) + (if j = k₂ then (1 : ℝ) else 2)) / 7 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ = ∑ j ∈ D, |(crossFacetNodePoint σ₁ k₁ - crossFacetNodePoint σ₂ k₂) j| :=
        Finset.sum_congr rfl fun j hj ↦
          (l1Norm_nodePoint_term_diff (Finset.mem_filter.mp hj).2).symm
    _ ≤ ∑ j : Fin 4, |(crossFacetNodePoint σ₁ k₁ - crossFacetNodePoint σ₂ k₂) j| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun _ _ _ ↦ abs_nonneg _

private lemma ten_sevenths_le_l1Norm_of_diffSet_eq_two {σ₁ σ₂ : Fin 4 → Bool} {k₁ k₂ : Fin 4}
    (hD : (diffSet σ₁ σ₂).card = 2) (hk₁ : k₁ ∉ diffSet σ₁ σ₂) (hk₂ : k₂ ∉ diffSet σ₁ σ₂)
    (hne : k₁ ≠ k₂) :
    (10 / 7 : ℝ) ≤ l1Norm (crossFacetNodePoint σ₁ k₁ - crossFacetNodePoint σ₂ k₂) := by
  let D := diffSet σ₁ σ₂
  have h1 : σ₁ k₁ = σ₂ k₁ :=
    not_ne_iff.mp fun h ↦ hk₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have h2 : σ₁ k₂ = σ₂ k₂ :=
    not_ne_iff.mp fun h ↦ hk₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hk₁_not : k₁ ∉ insert k₂ D := fun hm ↦ by
    rcases Finset.mem_insert.mp hm with heq | hmD
    · exact hne heq
    · exact hk₁ hmD
  have ht1 : |(crossFacetNodePoint σ₁ k₁ - crossFacetNodePoint σ₂ k₂) k₁| = 1 / 7 := by
    rw [l1Norm_nodePoint_term_same h1]; simp [hne]; norm_num
  have ht2 : |(crossFacetNodePoint σ₁ k₁ - crossFacetNodePoint σ₂ k₂) k₂| = 1 / 7 := by
    rw [l1Norm_nodePoint_term_same h2]; simp [hne.symm]; norm_num
  have htD : ∑ j ∈ D, |(crossFacetNodePoint σ₁ k₁ - crossFacetNodePoint σ₂ k₂) j| = 8 / 7 := by
    have hcongr : ∀ j ∈ D,
        |(crossFacetNodePoint σ₁ k₁ - crossFacetNodePoint σ₂ k₂) j| = 4 / 7 := fun j hj ↦ by
      rw [l1Norm_nodePoint_term_diff (Finset.mem_filter.mp hj).2]
      have hjk1 : j ≠ k₁ := fun h ↦ hk₁ (h ▸ hj)
      have hjk2 : j ≠ k₂ := fun h ↦ hk₂ (h ▸ hj)
      simp [hjk1, hjk2]; norm_num
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hD]; norm_num
  rw [l1Norm_def]
  calc (10 / 7 : ℝ) = 1 / 7 + (1 / 7 + 8 / 7) := by norm_num
    _ = ∑ j ∈ insert k₁ (insert k₂ D),
          |(crossFacetNodePoint σ₁ k₁ - crossFacetNodePoint σ₂ k₂) j| := by
        rw [Finset.sum_insert hk₁_not, Finset.sum_insert hk₂, ht1, ht2, htD]
    _ ≤ ∑ j : Fin 4, |(crossFacetNodePoint σ₁ k₁ - crossFacetNodePoint σ₂ k₂) j| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _

private lemma card_weight_two_signs :
    (Finset.univ.filter fun y : Fin 4 → Bool ↦ (suppSign y).card = 2).card = 6 := by decide
private lemma card_weight_two_le_three_of_no_singletons {B₂ : Finset (Fin 4 → Bool)}
    (hB₂ : ∀ y ∈ B₂, (suppSign y).card = 2)
    (hdist : ∀ y₁ ∈ B₂, ∀ y₂ ∈ B₂, (diffSet y₁ y₂).card ≤ 2) : B₂.card ≤ 3 := by
  let W₂ : Finset (Fin 4 → Bool) := Finset.univ.filter fun y ↦ (suppSign y).card = 2
  have hB₂_sub : B₂ ⊆ W₂ := fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hB₂ y hy⟩
  have hcomp_inj : Function.Injective compSign := fun y₁ y₂ h ↦ by
    funext j; have hj := congr_fun h j
    cases h1 : y₁ j <;> cases h2 : y₂ j <;> simp_all [compSign]
  have hcomp_sub : B₂.image compSign ⊆ W₂ := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    have hsc : suppSign (compSign y) = (suppSign y)ᶜ := by
      ext j; rw [suppSign, Finset.mem_compl, suppSign, Finset.mem_filter, Finset.mem_filter]
      simp only [compSign, Finset.mem_univ, true_and]; cases y j <;> simp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hsc, Finset.card_compl, Fintype.card_fin, hB₂ y hy]⟩
  have hdisj : Disjoint B₂ (B₂.image compSign) := Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
    obtain ⟨y', hy', hy_eq⟩ := Finset.mem_image.mp hy2
    have h4 : (diffSet y' y).card = 4 := by
      have huniv : diffSet y' y = Finset.univ := by
        ext j; rw [diffSet, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, iff_true, ← hy_eq, compSign]; cases y' j <;> simp
      rw [huniv]; simp
    have hle2 := hdist y' hy' y hy1
    omega
  have h2B₂ : B₂.card + B₂.card ≤ 6 := by
    calc B₂.card + B₂.card = B₂.card + (B₂.image compSign).card := by
          rw [Finset.card_image_of_injective B₂ hcomp_inj]
      _ = (B₂ ∪ B₂.image compSign).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ W₂.card := Finset.card_le_card (Finset.union_subset hB₂_sub hcomp_sub)
      _ = 6 := card_weight_two_signs
  omega

private lemma subset_ball_singleBit_of_unique_singleton {B : Finset (Fin 4 → Bool)}
    {i₀ : Fin 4} (hwt : ∀ y ∈ B, (suppSign y).card ≤ 2)
    (hsub : ∀ y ∈ B, (suppSign y).card = 2 → i₀ ∈ suppSign y)
    (hB₁ : ∀ y ∈ B, (suppSign y).card = 1 → y = singleBit i₀) :
    B ⊆ insert (singleBit i₀) (Finset.univ.image (flipBit (singleBit i₀))) := by
  intro y hyB
  rcases Nat.eq_or_lt_of_le (hwt y hyB) with h2 | hlt2
  · have hi0_mem : i₀ ∈ suppSign y := hsub y hyB h2
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show ((suppSign y).erase i₀).card = 1 by
      rw [Finset.card_erase_of_mem hi0_mem, h2])
    have hj_mem_erase : j ∈ (suppSign y).erase i₀ := by rw [hj]; simp
    have hji0 : j ≠ i₀ := (Finset.mem_erase.mp hj_mem_erase).1
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
    funext r; by_cases hrj : r = j
    · subst hrj
      simp [flipBit, singleBit, hji0, (Finset.mem_filter.mp (Finset.mem_erase.mp hj_mem_erase).2).2]
    · by_cases hri : r = i₀
      · subst hri; simp [flipBit, singleBit, hrj, (Finset.mem_filter.mp hi0_mem).2]
      · have hr_not : r ∉ suppSign y := fun hr_mem ↦
          hrj (Finset.mem_singleton.mp ((Finset.ext_iff.mp hj r).mp
            (Finset.mem_erase.mpr ⟨hri, hr_mem⟩)))
        have hry : y r = false := by
          cases h : y r
          · rfl
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩) hr_not
        simp [flipBit, singleBit, hrj, hri, hry]
  · rcases Nat.eq_zero_or_pos (suppSign y).card with h0 | hpos
    · have hy0 : y = zeroSign := suppSign_injective (by rw [Finset.card_eq_zero.mp h0]; decide)
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, ?_⟩)
      funext r; by_cases hri : r = i₀ <;> simp [hy0, flipBit, singleBit, zeroSign, hri]
    · exact Finset.mem_insert.mpr (Or.inl (hB₁ y hyB (by omega)))

private lemma card_le_five_and_ball_of_diffSet_le_two {S : Finset (Fin 4 → Bool)}
    (hS : ∀ σ₁ ∈ S, ∀ σ₂ ∈ S, (diffSet σ₁ σ₂).card ≤ 2) :
    S.card ≤ 5 ∧
      (S.card = 5 → ∃ c : Fin 4 → Bool, S ⊆ insert c (Finset.univ.image (flipBit c))) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨σ₀, hσ₀⟩
  · exact ⟨by simp, fun h ↦ by simp at h⟩
  let B : Finset (Fin 4 → Bool) := S.image (xorSign σ₀)
  have hB_card : B.card = S.card :=
    Finset.card_image_of_injective S (xorSign_involutive σ₀).injective
  have h0B : zeroSign ∈ B := Finset.mem_image.mpr ⟨σ₀, hσ₀, xorSign_self σ₀⟩
  have hB_dist : ∀ y₁ ∈ B, ∀ y₂ ∈ B, (diffSet y₁ y₂).card ≤ 2 := by
    intro y₁ hy₁ y₂ hy₂
    obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨σ₂, hσ₂, rfl⟩ := Finset.mem_image.mp hy₂
    rw [diffSet_xorSign]; exact hS σ₁ hσ₁ σ₂ hσ₂
  have hB_wt : ∀ y ∈ B, (suppSign y).card ≤ 2 := fun y hy ↦ by
    rw [← diffSet_zeroSign]; exact hB_dist zeroSign h0B y hy
  let B₀ : Finset (Fin 4 → Bool) := B.filter fun y ↦ (suppSign y).card = 0
  let B₁ : Finset (Fin 4 → Bool) := B.filter fun y ↦ (suppSign y).card = 1
  let B₂ : Finset (Fin 4 → Bool) := B.filter fun y ↦ (suppSign y).card = 2
  have hB_split : B.card = B₀.card + B₁.card + B₂.card := by
    have hU : B = (B₀ ∪ B₁) ∪ B₂ := by
      ext y; simp only [B₀, B₁, B₂, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hy ↦ ?_, by rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy⟩
      have hwt := hB_wt y hy
      by_cases h0 : (suppSign y).card = 0
      · exact Or.inl (Or.inl ⟨hy, h0⟩)
      · by_cases h1 : (suppSign y).card = 1
        · exact Or.inl (Or.inr ⟨hy, h1⟩)
        · exact Or.inr ⟨hy, by omega⟩
    have hd01 : Disjoint B₀ B₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    have hd012 : Disjoint (B₀ ∪ B₁) B₂ := Finset.disjoint_left.mpr fun y hy01 hy2 ↦ by
      simp only [B₀, B₁, B₂, Finset.mem_union, Finset.mem_filter] at hy01 hy2
      rcases hy01 with ⟨_, h0⟩ | ⟨_, h1⟩ <;> omega
    rw [hU, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
  have hB₀_card : B₀.card = 1 := by
    have hB₀_eq : B₀ = {zeroSign} := by
      ext y; simp only [B₀, Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨_, h0⟩ ↦ suppSign_injective ?_, fun hy ↦ ⟨hy ▸ h0B, by subst hy; decide⟩⟩
      rw [Finset.card_eq_zero.mp h0]; decide
    rw [hB₀_eq, Finset.card_singleton]
  let I : Finset (Fin 4) := Finset.univ.filter fun i ↦ singleBit i ∈ B
  have hB₁_eq : B₁ = I.image singleBit := by
    ext y; simp only [B₁, I, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hyB, h1⟩ ↦ ?_,
      fun ⟨i, hiB, hy⟩ ↦ ⟨hy ▸ hiB, by rw [← hy, suppSign_singleBit]; simp⟩⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    exact ⟨i, (suppSign_injective (hi.trans (suppSign_singleBit i).symm)) ▸ hyB,
      (suppSign_injective (hi.trans (suppSign_singleBit i).symm)).symm⟩
  have hB₁_card : B₁.card = I.card := by
    rw [hB₁_eq]
    refine Finset.card_image_of_injective I fun i j hij ↦ ?_
    exact Finset.singleton_injective (by rw [← suppSign_singleBit i, ← suppSign_singleBit j, hij])
  have hI_sub : ∀ y ∈ B₂, I ⊆ suppSign y := fun y hy i hi ↦ by
    obtain ⟨hyB, hy2⟩ := Finset.mem_filter.mp hy
    have hiB : singleBit i ∈ B := (Finset.mem_filter.mp hi).2
    by_contra hi_not
    have hdiff : diffSet (singleBit i) y = insert i (suppSign y) := by
      ext j; rw [diffSet, suppSign, Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
      simp only [singleBit, Finset.mem_univ, true_and]
      by_cases hji : j = i
      · subst hji
        have hyi : y j = false := by
          cases hyj : y j
          · rfl
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyj⟩) hi_not
        simp [hyi]
      · simp only [hji, decide_false, eq_comm]; cases y j <;> simp
    have hcard3 : (diffSet (singleBit i) y).card = 3 := by
      rw [hdiff, Finset.card_insert_of_notMem hi_not, hy2]
    have hle2 := hB_dist (singleBit i) hiB y hyB
    omega
  have htrans (c₀ : Fin 4 → Bool) (hball : B ⊆ insert c₀ (Finset.univ.image (flipBit c₀))) :
      S.card ≤ 5 ∧
        (S.card = 5 → ∃ c : Fin 4 → Bool, S ⊆ insert c (Finset.univ.image (flipBit c))) := by
    have hcard5 : S.card ≤ 5 := by
      rw [← hB_card]
      exact (Finset.card_le_card hball).trans ((Finset.card_insert_le _ _).trans (by
        have := Finset.card_image_le (s := (Finset.univ : Finset (Fin 4))) (f := flipBit c₀)
        simp only [Finset.card_univ, Fintype.card_fin] at this; omega))
    refine ⟨hcard5, fun _ ↦ ⟨xorSign σ₀ c₀, fun σ hσ ↦ ?_⟩⟩
    have hmem := hball (Finset.mem_image_of_mem (xorSign σ₀) hσ)
    rcases Finset.mem_insert.mp hmem with heq | himg
    · exact Finset.mem_insert.mpr (Or.inl (by rw [← xorSign_involutive σ₀ σ, heq]))
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp himg
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
      rw [← xorSign_flipBit, hj, xorSign_involutive σ₀ σ]
  have hI_le4 : I.card ≤ 4 := (Finset.card_le_univ I).trans (by simp)
  by_cases hI0 : I.card = 0
  · have hB₂_le3 : B₂.card ≤ 3 := card_weight_two_le_three_of_no_singletons
      (fun y hy ↦ (Finset.mem_filter.mp hy).2)
      (fun y₁ hy₁ y₂ hy₂ ↦ hB_dist y₁ (Finset.mem_filter.mp hy₁).1 y₂ (Finset.mem_filter.mp hy₂).1)
    exact ⟨by omega, fun h ↦ by omega⟩
  · by_cases hI1 : I.card = 1
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hI1
      refine htrans (singleBit i₀) (subset_ball_singleBit_of_unique_singleton hB_wt
        (fun y hyB hy2 ↦ hI_sub y (Finset.mem_filter.mpr ⟨hyB, hy2⟩)
          (hi₀ ▸ Finset.mem_singleton_self i₀))
        (fun y hyB hy1 ↦ by
          have hyB₁ : y ∈ B₁ := Finset.mem_filter.mpr ⟨hyB, hy1⟩
          rw [hB₁_eq, hi₀, Finset.image_singleton] at hyB₁
          exact Finset.mem_singleton.mp hyB₁))
    · by_cases hI2 : I.card = 2
      · have hB₂_le1 : B₂.card ≤ 1 := Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ by
          have hs1 : I = suppSign y₁ := Finset.eq_of_subset_of_card_le (hI_sub y₁ hy₁)
            (by rw [hI2, (Finset.mem_filter.mp hy₁).2])
          have hs2 : I = suppSign y₂ := Finset.eq_of_subset_of_card_le (hI_sub y₂ hy₂)
            (by rw [hI2, (Finset.mem_filter.mp hy₂).2])
          exact suppSign_injective (hs1.symm.trans hs2)
        exact ⟨by omega, fun h ↦ by omega⟩
      · have hB₂_zero : B₂.card = 0 := Finset.card_eq_zero.mpr
          (Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
            have hle := Finset.card_le_card (hI_sub y hy)
            have hy2 := (Finset.mem_filter.mp hy).2
            omega)
        by_cases hI3 : I.card = 3
        · exact ⟨by omega, fun h ↦ by omega⟩
        · refine htrans zeroSign fun y hyB ↦ ?_
          have hwt := hB_wt y hyB
          have hne2 : (suppSign y).card ≠ 2 := fun h2 ↦
            Finset.notMem_empty y
              (Finset.card_eq_zero.mp hB₂_zero ▸ Finset.mem_filter.mpr ⟨hyB, h2⟩)
          rcases Nat.eq_zero_or_pos (suppSign y).card with h0 | hpos
          · exact Finset.mem_insert.mpr (Or.inl (suppSign_injective (by
              rw [Finset.card_eq_zero.mp h0]; decide)))
          · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : (suppSign y).card = 1)
            refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩)
            refine suppSign_injective ?_
            rw [hi]; ext r; by_cases hri : r = i <;> simp [suppSign, flipBit, zeroSign, hri]

private def offDiagInvolution : Fin 4 × Fin 4 → Fin 4 × Fin 4
  | (0, 1) => (2, 3)
  | (2, 3) => (0, 1)
  | (1, 0) => (3, 2)
  | (3, 2) => (1, 0)
  | (0, 2) => (1, 3)
  | (1, 3) => (0, 2)
  | (2, 0) => (3, 1)
  | (3, 1) => (2, 0)
  | (0, 3) => (1, 2)
  | (1, 2) => (0, 3)
  | (3, 0) => (2, 1)
  | (2, 1) => (3, 0)
  | q => q

private lemma offDiagInvolution_involutive : Function.Involutive offDiagInvolution := by
  have h : ∀ q : Fin 4 × Fin 4, offDiagInvolution (offDiagInvolution q) = q := by decide
  exact h

private lemma offDiagInvolution_props :
    ∀ q : Fin 4 × Fin 4, q.1 ≠ q.2 →
      (offDiagInvolution q).1 ≠ (offDiagInvolution q).2 ∧
      q.1 ≠ (offDiagInvolution q).1 ∧
      q.2 ≠ (offDiagInvolution q).2 ∧
      q.2 ≠ (offDiagInvolution q).1 ∧
      (offDiagInvolution q).2 ≠ q.1 := by decide

private lemma card_diag_fin4 :
    (Finset.univ.filter fun q : Fin 4 × Fin 4 ↦ q.1 = q.2).card = 4 := by decide

private lemma card_offDiag_fin4 :
    (Finset.univ.filter fun q : Fin 4 × Fin 4 ↦ q.1 ≠ q.2).card = 12 := by decide

private lemma sum_fiber_pair_le_six_of_diffSet_eq_two
    {P : Finset ((Fin 4 → Bool) × Fin 4)}
    (hP_lt : ∀ p ∈ P, ∀ q ∈ P,
      l1Norm (crossFacetNodePoint p.1 p.2 - crossFacetNodePoint q.1 q.2) < 10 / 7)
    {σ₁ σ₂ : Fin 4 → Bool} (hD2 : (diffSet σ₁ σ₂).card = 2) :
    (Finset.univ.filter fun k ↦ (σ₁, k) ∈ P).card +
      (Finset.univ.filter fun k ↦ (σ₂, k) ∈ P).card ≤ 6 := by
  let fiber (σ : Fin 4 → Bool) : Finset (Fin 4) := Finset.univ.filter fun k ↦ (σ, k) ∈ P
  change (fiber σ₁).card + (fiber σ₂).card ≤ 6
  let D := diffSet σ₁ σ₂
  have hDc : Dᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hD2]
  obtain ⟨i₁, i₂, hi12, hDc_eq⟩ := Finset.card_eq_two.mp hDc
  have hi₁ : i₁ ∉ D := Finset.mem_compl.mp (hDc_eq ▸ Finset.mem_insert_self i₁ {i₂})
  have hi₂ : i₂ ∉ D :=
    Finset.mem_compl.mp (hDc_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂))
  have hnot12 : ¬ (i₁ ∈ fiber σ₁ ∧ i₂ ∈ fiber σ₂) := fun ⟨h1, h2⟩ ↦ by
    linarith [hP_lt _ (Finset.mem_filter.mp h1).2 _ (Finset.mem_filter.mp h2).2,
      ten_sevenths_le_l1Norm_of_diffSet_eq_two hD2 hi₁ hi₂ hi12]
  have hnot21 : ¬ (i₂ ∈ fiber σ₁ ∧ i₁ ∈ fiber σ₂) := fun ⟨h1, h2⟩ ↦ by
    linarith [hP_lt _ (Finset.mem_filter.mp h1).2 _ (Finset.mem_filter.mp h2).2,
      ten_sevenths_le_l1Norm_of_diffSet_eq_two hD2 hi₂ hi₁ hi12.symm]
  have hsplit (σ : Fin 4 → Bool) :
      (fiber σ).card = (fiber σ ∩ D).card + (fiber σ ∩ Dᶜ).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun k hk1 hk2 ↦
      Finset.mem_compl.mp (Finset.mem_inter.mp hk2).2 (Finset.mem_inter.mp hk1).2)]
    congr 1; ext k; simp
  have hinter_le (σ : Fin 4 → Bool) : (fiber σ ∩ D).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq hD2
  have hcomp_card (σ : Fin 4 → Bool) :
      (fiber σ ∩ Dᶜ).card =
        (if i₁ ∈ fiber σ then 1 else 0) + (if i₂ ∈ fiber σ then 1 else 0) := by
    rw [hDc_eq, Finset.inter_comm]
    have hdisj : Disjoint ({i₁} ∩ fiber σ) ({i₂} ∩ fiber σ) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦
        hi12 ((Finset.mem_singleton.mp (Finset.mem_inter.mp hk1).1).symm.trans
          (Finset.mem_singleton.mp (Finset.mem_inter.mp hk2).1))
    have hunion : ({i₁, i₂} : Finset (Fin 4)) ∩ fiber σ =
        ({i₁} ∩ fiber σ) ∪ ({i₂} ∩ fiber σ) := by
      ext k; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      tauto
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      show ({i₁} ∩ fiber σ).card = if i₁ ∈ fiber σ then 1 else 0 by
        by_cases h : i₁ ∈ fiber σ <;> simp [h],
      show ({i₂} ∩ fiber σ).card = if i₂ ∈ fiber σ then 1 else 0 by
        by_cases h : i₂ ∈ fiber σ <;> simp [h]]
  have h1 : (if i₁ ∈ fiber σ₁ then 1 else 0) + (if i₂ ∈ fiber σ₂ then 1 else 0) ≤ 1 := by
    by_cases a : i₁ ∈ fiber σ₁ <;> by_cases b : i₂ ∈ fiber σ₂ <;> simp_all
  have h2 : (if i₂ ∈ fiber σ₁ then 1 else 0) + (if i₁ ∈ fiber σ₂ then 1 else 0) ≤ 1 := by
    by_cases a : i₂ ∈ fiber σ₁ <;> by_cases b : i₁ ∈ fiber σ₂ <;> simp_all
  rw [hsplit σ₁, hsplit σ₂, hcomp_card σ₁, hcomp_card σ₂]
  linarith [hinter_le σ₁, hinter_le σ₂]

private lemma exists_diffSet_eq_two_of_card_four {S : Finset (Fin 4 → Bool)}
    (hS4 : S.card = 4) (hS_dist : ∀ σ₁ ∈ S, ∀ σ₂ ∈ S, (diffSet σ₁ σ₂).card ≤ 2) :
    ∃ σ₁ ∈ S, ∃ σ₂ ∈ S, (diffSet σ₁ σ₂).card = 2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  by_cases h2a : ∃ b ∈ S.erase a, (diffSet a b).card = 2
  · obtain ⟨b, hb, h2⟩ := h2a; exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, h2⟩
  · push Not at h2a
    have hcard3 : 1 < (S.erase a).card := by rw [Finset.card_erase_of_mem ha, hS4]; omega
    obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp hcard3
    have h1_of_erase : ∀ x ∈ S.erase a, (diffSet a x).card = 1 := fun x hx ↦ by
      have hle := hS_dist a ha x (Finset.mem_of_mem_erase hx)
      have hne := h2a x hx
      have hpos : 0 < (diffSet a x).card := Finset.card_pos.mpr <| by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp (Finset.ne_of_mem_erase hx).symm
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      omega
    obtain ⟨ib, rfl⟩ := card_diffSet_eq_one_iff.mp (h1_of_erase b hb)
    obtain ⟨ic, rfl⟩ := card_diffSet_eq_one_iff.mp (h1_of_erase c hc)
    have hibc : ib ≠ ic := fun h ↦ hbc (congr_arg (flipBit a) h)
    refine ⟨flipBit a ib, Finset.mem_of_mem_erase hb, flipBit a ic,
      Finset.mem_of_mem_erase hc, ?_⟩
    rw [diffSet_flipBit_flipBit a hibc, Finset.card_pair hibc]

private lemma sum_fiber_flipBit_le_ten
    {P : Finset ((Fin 4 → Bool) × Fin 4)}
    (hP_lt : ∀ p ∈ P, ∀ q ∈ P,
      l1Norm (crossFacetNodePoint p.1 p.2 - crossFacetNodePoint q.1 q.2) < 10 / 7)
    (c : Fin 4 → Bool) :
    ∑ i : Fin 4, (Finset.univ.filter fun k ↦ (flipBit c i, k) ∈ P).card ≤ 10 := by
  let fiber (σ : Fin 4 → Bool) : Finset (Fin 4) := Finset.univ.filter fun k ↦ (σ, k) ∈ P
  change ∑ i : Fin 4, (fiber (flipBit c i)).card ≤ 10
  let Q : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun q ↦ (flipBit c q.1, q.2) ∈ P
  have hQ_card : Q.card = ∑ i : Fin 4, (fiber (flipBit c i)).card := by
    have hQ_eq : Q = (Finset.univ : Finset (Fin 4)).biUnion
        fun i ↦ (fiber (flipBit c i)).image fun k ↦ (i, k) := by
      ext ⟨i, k⟩; simp [Q, fiber]
    rw [hQ_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    · intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun q hq1 hq2 ↦ ?_
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hq1
      obtain ⟨_, -, h2⟩ := Finset.mem_image.mp hq2
      exact hne (Prod.mk.inj h2).1.symm
  let Q_diag : Finset (Fin 4 × Fin 4) := Q.filter fun q ↦ q.1 = q.2
  let Q_off : Finset (Fin 4 × Fin 4) := Q.filter fun q ↦ q.1 ≠ q.2
  have hQ_split : Q.card = Q_diag.card + Q_off.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
      Finset.filter_union_filter_not_eq]
  have hQ_diag_le : Q_diag.card ≤ 4 :=
    (Finset.card_le_card fun q hq ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, (Finset.mem_filter.mp hq).2⟩).trans_eq
      card_diag_fin4
  let Off : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun q ↦ q.1 ≠ q.2
  have hQ_off_sub : Q_off ⊆ Off := fun q hq ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ q, (Finset.mem_filter.mp hq).2⟩
  have himg_sub : Q_off.image offDiagInvolution ⊆ Off := fun r hr ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (offDiagInvolution_props q (Finset.mem_filter.mp hq).2).1⟩
  have hdisj : Disjoint Q_off (Q_off.image offDiagInvolution) :=
    Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
      obtain ⟨q, hq, hr_eq⟩ := Finset.mem_image.mp hr2
      have hq_ne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      obtain ⟨hτ_ne, h11, h22, h21, h12⟩ := offDiagInvolution_props q hq_ne
      have hpq : (flipBit c q.1, q.2) ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have hpr : (flipBit c (offDiagInvolution q).1, (offDiagInvolution q).2) ∈ P :=
        hr_eq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).2
      have hD : diffSet (flipBit c q.1) (flipBit c (offDiagInvolution q).1) =
          {q.1, (offDiagInvolution q).1} := diffSet_flipBit_flipBit c h11
      have hD2 : (diffSet (flipBit c q.1) (flipBit c (offDiagInvolution q).1)).card = 2 := by
        rw [hD, Finset.card_pair h11]
      have hk1 : q.2 ∉ diffSet (flipBit c q.1) (flipBit c (offDiagInvolution q).1) := by
        rw [hD]; simp [hq_ne.symm, h21]
      have hk2 : (offDiagInvolution q).2 ∉
          diffSet (flipBit c q.1) (flipBit c (offDiagInvolution q).1) := by
        rw [hD]; simp [h12, hτ_ne.symm]
      linarith [hP_lt _ hpq _ hpr, ten_sevenths_le_l1Norm_of_diffSet_eq_two hD2 hk1 hk2 h22]
  have h2Q_off : Q_off.card + Q_off.card ≤ 12 := by
    calc Q_off.card + Q_off.card = Q_off.card + (Q_off.image offDiagInvolution).card := by
          rw [Finset.card_image_of_injective Q_off offDiagInvolution_involutive.injective]
      _ = (Q_off ∪ Q_off.image offDiagInvolution).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ Off.card := Finset.card_le_card (Finset.union_subset hQ_off_sub himg_sub)
      _ = 12 := card_offDiag_fin4
  omega

/-- In dimension `4`, any homothetic translate `homotheticCrossPolytope μ u` of ratio `μ < 5 / 7`
contains at most `14` of the `64` facet node points `crossFacetNodePoint p.1 p.2`. -/
theorem card_nodePoints_four_mem_le_fourteen {μ : ℝ} (hμ : μ < 5 / 7)
    (u : EuclideanSpace ℝ (Fin 4))
    [DecidablePred fun p : (Fin 4 → Bool) × Fin 4 ↦
      crossFacetNodePoint p.1 p.2 ∈ homotheticCrossPolytope μ u] :
    (Finset.univ.filter fun p : (Fin 4 → Bool) × Fin 4 ↦
      crossFacetNodePoint p.1 p.2 ∈ homotheticCrossPolytope μ u).card ≤ 14 := by
  classical
  let P : Finset ((Fin 4 → Bool) × Fin 4) :=
    Finset.univ.filter fun p ↦ crossFacetNodePoint p.1 p.2 ∈ homotheticCrossPolytope μ u
  change P.card ≤ 14
  have hP_lt : ∀ p ∈ P, ∀ q ∈ P,
      l1Norm (crossFacetNodePoint p.1 p.2 - crossFacetNodePoint q.1 q.2) < 10 / 7 := by
    intro p hp q hq
    have hp' : l1Norm (crossFacetNodePoint p.1 p.2 - u) ≤ μ :=
      mem_homotheticCrossPolytope_iff.mp (Finset.mem_filter.mp hp).2
    have hq' : l1Norm (crossFacetNodePoint q.1 q.2 - u) ≤ μ :=
      mem_homotheticCrossPolytope_iff.mp (Finset.mem_filter.mp hq).2
    calc l1Norm (crossFacetNodePoint p.1 p.2 - crossFacetNodePoint q.1 q.2)
        ≤ l1Norm (crossFacetNodePoint p.1 p.2 - u) +
            l1Norm (u - crossFacetNodePoint q.1 q.2) := l1Norm_triangle _ _ _
      _ = l1Norm (crossFacetNodePoint p.1 p.2 - u) +
            l1Norm (crossFacetNodePoint q.1 q.2 - u) := by rw [l1Norm_sub_comm u]
      _ ≤ μ + μ := add_le_add hp' hq'
      _ < 10 / 7 := by linarith
  let S : Finset (Fin 4 → Bool) := P.image Prod.fst
  let fiber (σ : Fin 4 → Bool) : Finset (Fin 4) := Finset.univ.filter fun k ↦ (σ, k) ∈ P
  have hfiber_le : ∀ σ : Fin 4 → Bool, (fiber σ).card ≤ 4 := fun σ ↦
    (Finset.card_le_univ _).trans (by simp)
  have hP_sum : P.card = ∑ σ ∈ S, (fiber σ).card := by
    have hP_eq : P = S.biUnion (fun σ ↦ (fiber σ).image (fun k ↦ (σ, k))) := by
      ext ⟨σ, k⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, fiber, S, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun hp ↦ ⟨σ, ⟨(σ, k), hp, rfl⟩, k, hp, rfl⟩, ?_⟩
      rintro ⟨σ', -, k', hp', heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact hp'
    rw [hP_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun σ _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    · intro σ₁ _ σ₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, -, h2⟩ := Finset.mem_image.mp hp2
      exact hne (Prod.mk.inj h2).1.symm
  have hS_dist : ∀ σ₁ ∈ S, ∀ σ₂ ∈ S, (diffSet σ₁ σ₂).card ≤ 2 := by
    intro σ₁ hσ₁ σ₂ hσ₂
    obtain ⟨⟨τ₁, k₁⟩, hp₁, hτ₁⟩ := Finset.mem_image.mp hσ₁
    dsimp only at hτ₁; subst hτ₁
    obtain ⟨⟨τ₂, k₂⟩, hp₂, hτ₂⟩ := Finset.mem_image.mp hσ₂
    dsimp only at hτ₂; subst hτ₂
    by_contra hgt
    linarith [hP_lt (τ₁, k₁) hp₁ (τ₂, k₂) hp₂,
      ten_sevenths_le_l1Norm_of_three_le_diffSet (σ₁ := τ₁) (σ₂ := τ₂) (k₁ := k₁) (k₂ := k₂)
        (by omega)]
  obtain ⟨hS_le5, hS_ball⟩ := card_le_five_and_ball_of_diffSet_le_two hS_dist
  by_cases hS3 : S.card ≤ 3
  · rw [hP_sum]
    calc ∑ σ ∈ S, (fiber σ).card ≤ ∑ _σ ∈ S, 4 := Finset.sum_le_sum fun σ _ ↦ hfiber_le σ
      _ = S.card * 4 := by simp
      _ ≤ 14 := by omega
  · by_cases hS4 : S.card = 4
    · obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hD2⟩ := exists_diffSet_eq_two_of_card_four hS4 hS_dist
      have hne12 : σ₁ ≠ σ₂ := fun h ↦ by subst h; simp [diffSet] at hD2
      have hσ₂' : σ₂ ∈ S.erase σ₁ := Finset.mem_erase.mpr ⟨hne12.symm, hσ₂⟩
      rw [hP_sum, ← Finset.add_sum_erase _ _ hσ₁, ← Finset.add_sum_erase _ _ hσ₂']
      have hrest : ∑ σ ∈ (S.erase σ₁).erase σ₂, (fiber σ).card ≤ 8 := by
        calc ∑ σ ∈ (S.erase σ₁).erase σ₂, (fiber σ).card
            ≤ ∑ _σ ∈ (S.erase σ₁).erase σ₂, 4 := Finset.sum_le_sum fun σ _ ↦ hfiber_le σ
          _ = ((S.erase σ₁).erase σ₂).card * 4 := by simp
          _ = 8 := by rw [Finset.card_erase_of_mem hσ₂', Finset.card_erase_of_mem hσ₁, hS4]
      linarith [sum_fiber_pair_le_six_of_diffSet_eq_two hP_lt hD2]
    · have hS5 : S.card = 5 := by omega
      obtain ⟨c, hc_sub⟩ := hS_ball hS5
      have hP_le : P.card ≤ (fiber c).card + ∑ i : Fin 4, (fiber (flipBit c i)).card := by
        rw [hP_sum]
        calc ∑ σ ∈ S, (fiber σ).card
            ≤ ∑ σ ∈ insert c (Finset.univ.image (flipBit c)), (fiber σ).card :=
              Finset.sum_le_sum_of_subset hc_sub
          _ = (fiber c).card + ∑ σ ∈ Finset.univ.image (flipBit c), (fiber σ).card :=
              Finset.sum_insert (self_notMem_image_flipBit c)
          _ = (fiber c).card + ∑ i : Fin 4, (fiber (flipBit c i)).card := by
              rw [Finset.sum_image fun i _ j _ h ↦ flipBit_injective c h]
      have hc4 := hfiber_le c
      have h10 : ∑ i : Fin 4, (fiber (flipBit c i)).card ≤ 10 :=
        sum_fiber_flipBit_le_ten hP_lt c
      omega

/-- Exact value $\gamma_{12}^4(K^4) = 5 / 7$ for covering the `4`-dimensional unit crosspolytope
by `12` homothetic copies. -/
theorem coveringFunctional_unitCrossPolytope_twelve_four :
    coveringFunctional (unitCrossPolytope 4) 12 = 5 / 7 := by
  classical
  have hcov_upper : IsHomotheticCover (unitCrossPolytope 4) 12 (5 / 7)
      (twoMulAddFourCenters 4 (by omega)) := by
    have h := isHomotheticCover_unitCrossPolytope_two_mul_add_four (d := 4) (by omega)
    convert h using 1; norm_num
  refine coveringFunctional_eq_of_isHomotheticCover hcov_upper fun μ X hcov ↦ ?_
  by_contra hlt; push Not at hlt
  have hcov_ball : unitCrossPolytope 4 ⊆ ⋃ u ∈ X, homotheticCrossPolytope μ u :=
    ((isHomotheticCover_unitCrossPolytope_iff hcov.lam_pos).mp hcov).2
  choose fv hfvX hfv_mem using fun v : Fin 4 × Bool ↦
    mem_iUnion₂.mp (hcov_ball (crossVertex_mem_unitCrossPolytope v.1 v.2))
  have hfv_inj : Function.Injective fv := fun v₁ v₂ hEq ↦ by
    by_contra hne
    have h1 : (1 : ℝ) ≤ μ := one_le_of_two_crossVertices_mem hne (hfv_mem v₁) (hEq ▸ hfv_mem v₂)
    linarith
  let V : Finset (EuclideanSpace ℝ (Fin 4)) := Finset.univ.image fv
  have hV_sub : V ⊆ X := fun u hu ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hu; exact hfvX v
  have hV_card : V.card = 8 := by
    rw [Finset.card_image_of_injective _ hfv_inj]; simp
  let R : Finset (EuclideanSpace ℝ (Fin 4)) := X \ V
  have hR_card : R.card ≤ 4 := by
    have hadd : R.card + V.card = X.card := Finset.card_sdiff_add_card_eq_card hV_sub
    have hX12 : X.card ≤ 12 := hcov.card_le
    omega
  let coverNode (u : EuclideanSpace ℝ (Fin 4)) : Finset ((Fin 4 → Bool) × Fin 4) :=
    Finset.univ.filter fun p ↦ crossFacetNodePoint p.1 p.2 ∈ homotheticCrossPolytope μ u
  have huniv_sub : (Finset.univ : Finset ((Fin 4 → Bool) × Fin 4)) ⊆ R.biUnion coverNode := by
    intro p _
    have hp_mem : crossFacetNodePoint p.1 p.2 ∈ unitCrossPolytope 4 :=
      crossFacet_subset_unitCrossPolytope p.1
        (crossFacetNodePoint_mem_crossFacet (by omega) p.1 p.2)
    obtain ⟨u, huX, hpu⟩ := mem_iUnion₂.mp (hcov_ball hp_mem)
    have hu_notV : u ∉ V := fun huV ↦ by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp huV
      exact crossFacetNodePoint_four_not_mem_of_crossVertex_mem hlt (hfv_mem v) p.1 p.2 hpu
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huX, hu_notV⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpu⟩⟩
  have h64 : (Finset.univ : Finset ((Fin 4 → Bool) × Fin 4)).card = 64 := by
    simp [Fintype.card_prod]
  have hbound : 64 ≤ R.card * 14 := calc
    64 = (Finset.univ : Finset ((Fin 4 → Bool) × Fin 4)).card := h64.symm
    _ ≤ (R.biUnion coverNode).card := Finset.card_le_card huniv_sub
    _ ≤ ∑ u ∈ R, (coverNode u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ R, 14 := Finset.sum_le_sum fun u _ ↦
        card_nodePoints_four_mem_le_fourteen hlt u
    _ = R.card * 14 := by simp
  omega

end DimensionFourLowerBound

end Papers.arxiv_2305_00569
