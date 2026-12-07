module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Szilárd Gy. Révész, "Kahane's upper density and syndetic sets in LCA groups",
arXiv:2309.06088 (v2), https://arxiv.org/abs/2309.06088v2. Original paper copyright (c) 2023
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2309_06088.Defs

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Papers.arxiv_2309_06088.Rudin

/-!
# Syndetic Difference Sets and Generalized Upper Densities on LCA Groups

This module formalizes the syndetic difference-set theorems, packing and fattening inequalities,
bounded-degree difference-avoiding partitions, and witness-size bounds from Sections 1, 8, and 9
of Szilárd Gy. Révész, "Kahane's upper density and syndetic sets in LCA groups"
(`arXiv:2309.06088v2`).

## Main declarations

- `exists_finset_sub_add_eq_univ_of_finAuudSet_pos`,
  `exists_finset_sub_add_eq_univ_natFloor_of_finAuudSet_pos`: finite covering of
  $G$ by at most $\lfloor 1 / \overline{\Delta}(A) \rfloor$ translates of $A - A$ when
  $\overline{\Delta}(A) > 0$.
- `exists_finset_iUnion_sub_add_eq_univ_euclidean`: Euclidean specialization on
  `EuclideanSpace ℝ (Fin d)`.
- `exists_finset_sub_add_eq_univ_of_auudSet_pos`,
  `isCompactAddSyndetic_sub_of_auudSet_pos`: compact syndeticity and finite covering
  bound for $S - S$ when $\overline{D}(S) > 0$.
- `cor_genFurst_literal_add_counterexample`: counterexample on $(\mathbb{R}, \lambda)$
  showing that $S + K = \mathbb{R}$ fails for every compact $K$ when $S = [0, \infty)$ despite
  $\overline{D}(S) = 1$.
- `finite_inter_of_auudCount_lt_top`,
  `isClosed_add_isCompact_of_auudCount_lt_top`: local finiteness and closedness of
  compact sumsets $S + H$ when $\overline{D}^{\#}(S) < \infty$.
- `measure_le_inv_auudCount_of_packing_subset`,
  `measure_le_inv_auudCount_of_packing`,
  `measure_toReal_le_one_div_auudCount_of_packing`: packing upper bound
  $\mu(H) \le 1 / \overline{D}^{\#}(S)$.
- `auudCount_mul_measure_le_auudSet_add`: fattening lower bound
  $\overline{D}^{\#}(S) \cdot \mu(H) \le \overline{D}(S + H)$.
- `exists_finset_add_sub_add_sub_eq_univ_of_packing_subset`,
  `exists_finset_add_sub_add_sub_eq_univ_of_packing`: compact syndeticity of $S - S$
  with explicit witness $B + (H - H)$ under the packing condition.
- `exists_partition_sub_inter_sub_eq_singleton_zero`,
  `exists_isPrecompactOpen_partition_card_le`: finite disjoint difference-avoiding
  partitions of sets with $0 < \overline{D}^{\#}(S) < \infty$ and Rudin-optimized part count bound.
- `isCompactAddSyndetic_sub_of_auudCount_pos_lt_top`: compact syndeticity of $S - S$
  whenever $0 < \overline{D}^{\#}(S) < \infty$.
- `auudCount_inv_nat_eq_top_and_not_syndetic`: sharpness of the finiteness hypothesis
  $\overline{D}^{\#}(S) < \infty$ via $S = \{1 / n : n \ge 1\} \subseteq \mathbb{R}$.
- `exists_syndetic_witness_measure_le_of_auudCount`,
  `rem_Ksize_printed_bound_counterexample`: sharp repaired measure bound
  $(1 + \varepsilon) \mu(H - H)^2 / \mu(H)$ on compact syndeticity witnesses and counterexample to
  the printed expression $(1 + \varepsilon) \mu(H - H) / \mu(H)$ on $(\mathbb{R}, \lambda)$.
- `auudCount_mul_intRange_real_eq`,
  `auudCount_intRange_real_eq_one`: exact counting upper density of scaled integer
  lattices $c \mathbb{Z} \subseteq \mathbb{R}$, witnessing $0 < \overline{D}^{\#}(\mathbb{Z}) = 1
  < \infty$ on $(\mathbb{R}, \lambda)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.06088v2`):
- `Theorem 1` (`thm:intorgenth`, Section 1): `isCompactAddSyndetic_sub_of_auudSet_pos`.
- `Theorem 4` (`th:general-hegyvari`) and `Corollary 1` (Section 8):
  `exists_finset_sub_add_eq_univ_of_finAuudSet_pos`,
  `exists_finset_sub_add_eq_univ_natFloor_of_finAuudSet_pos`,
  `exists_finset_iUnion_sub_add_eq_univ_euclidean`.
- `Corollary 2` (`cor:genFurst`, Section 8): `exists_finset_sub_add_eq_univ_of_auudSet_pos`.
- `Theorem 5` (`thm:strongFurst`) and the subsequent finiteness remark (Section 9):
  `isCompactAddSyndetic_sub_of_auudCount_pos_lt_top`,
  `auudCount_inv_nat_eq_top_and_not_syndetic`.
- `Lemma 2` (`l:packdensity`, Section 9):
  `measure_le_inv_auudCount_of_packing_subset`,
  `measure_le_inv_auudCount_of_packing`,
  `measure_toReal_le_one_div_auudCount_of_packing`.
- `Lemma 3` (`l:fattening`, Section 9): `auudCount_mul_measure_le_auudSet_add`.
- `Lemma 4` (`l:ifclearthengood`, Section 9):
  `exists_finset_add_sub_add_sub_eq_univ_of_packing_subset`,
  `exists_finset_add_sub_add_sub_eq_univ_of_packing`.
- `Lemma 5` (`l:partition`, Section 9):
  `exists_partition_sub_inter_sub_eq_singleton_zero`,
  `exists_isPrecompactOpen_partition_card_le`.
- `Remark 6` (`rem:Ksize`, Section 9):
  `exists_syndetic_witness_measure_le_of_auudCount`.

## Formalization Notes

1. In `Corollary 2` (`cor:genFurst`, `main.tex`, line 678, `arXiv:2309.06088v2`), the second clause
   writes $G = S + K$ rather than $G = (S - S) + K$. The repaired statement is proved in
   `exists_finset_sub_add_eq_univ_of_auudSet_pos`, and
   `cor_genFurst_literal_add_counterexample` shows that $S = [0, \infty) \subseteq
   \mathbb{R}$ has $\overline{D}(S) = 1$ while $S + K \neq \mathbb{R}$ for every compact
   $K \subseteq \mathbb{R}$.
2. In `Remark 6` (`rem:Ksize`, `main.tex`, line 857, `arXiv:2309.06088v2`), the printed measure
   bound reads $(1 + \varepsilon) \mu(H - H) / \mu(H)$, omitting one factor of $\mu(H - H)$ when
   multiplying $\# B \le (n / \rho) / \mu(H)$ by $\mu(H - H)$. The repaired bound
   $(1 + \varepsilon) \mu(H - H)^2 / \mu(H)$ is proved in
   `exists_syndetic_witness_measure_le_of_auudCount`, and
   `rem_Ksize_printed_bound_counterexample` gives a counterexample to the printed
   expression on $(\mathbb{R}, \lambda)$.
-/

public section

namespace Papers.arxiv_2309_06088

open Set Filter MeasureTheory
open scoped ENNReal NNReal Pointwise Topology

/-! ### Finite-set upper density $\overline{\Delta}$ and finite difference-set coverings -/

section FinAuudDifferenceCover

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]

/-- Measurability of a left translate `g +ᵥ s` of a measurable set `s` in a Borel topological
additive group. -/
private lemma measurableSet_vadd_of_measurableSet (g : G) {s : Set G} (hs : MeasurableSet s) :
    MeasurableSet (g +ᵥ s) := by
  have hpre : g +ᵥ s = ((-g) + ·) ⁻¹' s := by
    ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  exact hpre ▸ hs.preimage (continuous_const_add (-g)).measurable

/-- Packing bound for finite subsets against a measurable set $A$ of positive finite-set upper
density: if $((L - L) \cap (A - A)) \subseteq \{0\}$, then $\# L \le 1 / \overline{\Delta}(A)$. -/
private lemma card_le_inv_finAuudSet_of_packing {A : Set G} (hA : MeasurableSet A)
    {L : Finset G} (hpack : ((L : Set G) - (L : Set G)) ∩ (A - A) ⊆ {0}) :
    (L.card : ℝ≥0∞) ≤ (finAuudSet μ A)⁻¹ := by
  rw [ENNReal.le_inv_iff_mul_le]
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · simp
  · by_contra hlt
    push Not at hlt
    have hcard_ne0 : (L.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hLne.card_pos.ne'
    have hcard_netop : (L.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top L.card
    have hinv_lt : (L.card : ℝ≥0∞)⁻¹ < finAuudSet μ A := by
      calc
        (L.card : ℝ≥0∞)⁻¹ = (L.card : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
        _ < (L.card : ℝ≥0∞)⁻¹ * ((L.card : ℝ≥0∞) * finAuudSet μ A) :=
          ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr hcard_netop)
            (ENNReal.inv_ne_top.mpr hcard_ne0) hlt
        _ = finAuudSet μ A := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hcard_ne0 hcard_netop, one_mul]
    rw [finAuudSet_def] at hinv_lt
    obtain ⟨V, hV, hVlt⟩ := exists_isPrecompactOpen_mul_lt_of_lt_finAuud hinv_lt hLne
    rw [Measure.restrict_apply hV.measurableSet] at hVlt
    have hsub : (⋃ b ∈ L, b +ᵥ (V ∩ A)) ⊆ (L : Set G) + V := by
      rintro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨b, hb, y, ⟨hyV, _⟩, rfl⟩
      exact ⟨b, hb, y, hyV, rfl⟩
    have hdisj : Set.PairwiseDisjoint (L : Set G) (fun b ↦ b +ᵥ (V ∩ A)) := by
      intro b₁ hb₁ b₂ hb₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro z ⟨a₁, ⟨_, ha₁A⟩, rfl⟩ ⟨a₂, ⟨_, ha₂A⟩, heq⟩
      change b₂ + a₂ = b₁ + a₁ at heq
      have hsub_eq : b₁ - b₂ = a₂ - a₁ := by
        calc
          b₁ - b₂ = (b₁ + a₁) - (b₂ + a₁) := by abel
          _ = (b₂ + a₂) - (b₂ + a₁) := by rw [heq]
          _ = a₂ - a₁ := by abel
      exact hne (sub_eq_zero.mp (Set.mem_singleton_iff.mp
        (hpack ⟨Set.sub_mem_sub hb₁ hb₂, hsub_eq ▸ Set.sub_mem_sub ha₂A ha₁A⟩)))
    have hmeas : ∀ b ∈ L, MeasurableSet (b +ᵥ (V ∩ A)) := fun b _ ↦
      measurableSet_vadd_of_measurableSet b (hV.measurableSet.inter hA)
    have hmeas_le : (L.card : ℝ≥0∞) * μ (V ∩ A) ≤ μ ((L : Set G) + V) := by
      calc
        (L.card : ℝ≥0∞) * μ (V ∩ A) = ∑ b ∈ L, μ (b +ᵥ (V ∩ A)) := by simp [measure_vadd]
        _ = μ (⋃ b ∈ L, b +ᵥ (V ∩ A)) := (measure_biUnion_finset hdisj hmeas).symm
        _ ≤ μ ((L : Set G) + V) := measure_mono hsub
    have hle : μ (V ∩ A) ≤ (L.card : ℝ≥0∞)⁻¹ * μ ((L : Set G) + V) := by
      calc
        μ (V ∩ A) = ((L.card : ℝ≥0∞)⁻¹ * (L.card : ℝ≥0∞)) * μ (V ∩ A) := by
          rw [ENNReal.inv_mul_cancel hcard_ne0 hcard_netop, one_mul]
        _ = (L.card : ℝ≥0∞)⁻¹ * ((L.card : ℝ≥0∞) * μ (V ∩ A)) := mul_assoc _ _ _
        _ ≤ (L.card : ℝ≥0∞)⁻¹ * μ ((L : Set G) + V) := mul_le_mul_right hmeas_le _
    exact (hle.trans_lt hVlt).false

/-- If a measurable subset $A \subseteq G$ has positive finite-set asymptotic uniform upper density
$\overline{\Delta}(A) > 0$ with respect to an additive Haar measure $\mu$, then there exists a
finite subset $B \subseteq G$ with $(A - A) + B = G$ and $\# B \le (\overline{\Delta}(A))^{-1}$. -/
theorem exists_finset_sub_add_eq_univ_of_finAuudSet_pos {A : Set G} (hA : MeasurableSet A)
    (hpos : 0 < finAuudSet μ A) :
    ∃ B : Finset G, (A - A) + (B : Set G) = Set.univ ∧
      (B.card : ℝ≥0∞) ≤ (finAuudSet μ A)⁻¹ := by
  classical
  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at hpos
  have hinv_netop : (finAuudSet μ A)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hpos.ne'
  let K : ℕ := Nat.floor ((finAuudSet μ A)⁻¹.toReal)
  let P : ℕ → Prop := fun n ↦
    ∃ B : Finset G, ((B : Set G) - (B : Set G)) ∩ (A - A) ⊆ {0} ∧ B.card = n
  have hP_le : ∀ {B : Finset G}, ((B : Set G) - (B : Set G)) ∩ (A - A) ⊆ {0} → B.card ≤ K := by
    intro B hB
    refine Nat.le_floor ?_
    simpa using ENNReal.toReal_mono hinv_netop (card_le_inv_finAuudSet_of_packing hA hB)
  have h0_pack : ((({0} : Finset G) : Set G) - (({0} : Finset G) : Set G)) ∩ (A - A) ⊆ {0} := by
    rintro x ⟨⟨a, ha, b, hb, rfl⟩, _⟩; simp at ha hb; simp [ha, hb]
  have hP1 : P 1 := ⟨{0}, h0_pack, Finset.card_singleton 0⟩
  obtain ⟨B, hB_pack, hB_card⟩ := Nat.findGreatest_spec (by simpa using hP_le h0_pack) hP1
  refine ⟨B, Set.eq_univ_iff_forall.mpr fun y ↦ ?_, card_le_inv_finAuudSet_of_packing hA hB_pack⟩
  by_cases hyB : y ∈ B
  · obtain ⟨a₀, ha₀⟩ := hAne
    exact ⟨0, ⟨a₀, ha₀, a₀, ha₀, sub_self a₀⟩, y, hyB, zero_add y⟩
  · have hnot_pack : ¬ (((insert y B : Finset G) : Set G) - ((insert y B : Finset G) : Set G)) ∩
        (A - A) ⊆ {0} := by
      intro hins_pack
      have hgt : Nat.findGreatest P K < (insert y B).card := by
        rw [Finset.card_insert_of_notMem hyB, hB_card]; exact Nat.lt_succ_self _
      exact hgt.not_ge (Nat.le_findGreatest (hP_le hins_pack) ⟨insert y B, hins_pack, rfl⟩)
    obtain ⟨z, ⟨⟨b₁, hb₁, b₂, hb₂, rfl⟩, hzA⟩, hz0⟩ := Set.not_subset.mp hnot_pack
    have hz_ne0 : b₁ - b₂ ≠ 0 := by simpa using hz0
    rw [Finset.coe_insert, Set.mem_insert_iff] at hb₁ hb₂
    rcases hb₁ with hb₁_eq | hb₁B
    · rcases hb₂ with hb₂_eq | hb₂B
      · rw [hb₁_eq, hb₂_eq, sub_self] at hz_ne0; exact (hz_ne0 rfl).elim
      · rw [hb₁_eq] at hzA; exact ⟨y - b₂, hzA, b₂, hb₂B, sub_add_cancel y b₂⟩
    · rcases hb₂ with hb₂_eq | hb₂B
      · rcases hzA with ⟨a₁, ha₁, a₂, ha₂, ha_eq⟩
        change a₁ - a₂ = b₁ - b₂ at ha_eq
        have hnegA : y - b₁ ∈ A - A := by
          refine ⟨a₂, ha₂, a₁, ha₁, ?_⟩
          change a₂ - a₁ = y - b₁
          rw [← neg_sub a₁ a₂, ha_eq, hb₂_eq, neg_sub]
        exact ⟨y - b₁, hnegA, b₁, hb₁B, sub_add_cancel y b₁⟩
      · exact (hz_ne0 (Set.mem_singleton_iff.mp (hB_pack ⟨Set.sub_mem_sub hb₁B hb₂B, hzA⟩))).elim

/-- Floor-cardinality form of `exists_finset_sub_add_eq_univ_of_finAuudSet_pos`: if a
measurable subset $A \subseteq G$ has $\overline{\Delta}(A) > 0$, then $(A - A) + B = G$ for some
finite set $B$ with $\# B \le \lfloor 1 / \overline{\Delta}(A) \rfloor$. -/
theorem exists_finset_sub_add_eq_univ_natFloor_of_finAuudSet_pos {A : Set G} (hA : MeasurableSet A)
    (hpos : 0 < finAuudSet μ A) :
    ∃ B : Finset G, (A - A) + (B : Set G) = Set.univ ∧
      B.card ≤ Nat.floor (1 / (finAuudSet μ A).toReal) := by
  obtain ⟨B, hB_univ, hB_card⟩ := exists_finset_sub_add_eq_univ_of_finAuudSet_pos hA hpos
  have hreal : (B.card : ℝ) ≤ (finAuudSet μ A)⁻¹.toReal := by
    simpa using ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hpos.ne') hB_card
  rw [ENNReal.toReal_inv, inv_eq_one_div] at hreal
  exact ⟨B, hB_univ, Nat.le_floor hreal⟩

/-- If a measurable subset $S \subseteq G$ has positive asymptotic uniform upper density
$\overline{D}(S) > 0$, then $S - S$ is compactly syndetic and there exists a finite set $K$ with
$(S - S) + K = G$ and $\# K \le \lfloor 1 / \overline{D}(S) \rfloor$. -/
theorem exists_finset_sub_add_eq_univ_of_auudSet_pos {S : Set G} (hS : MeasurableSet S)
    (hpos : 0 < auudSet μ S) :
    IsCompactAddSyndetic (S - S) ∧
      ∃ K : Finset G, (S - S) + (K : Set G) = Set.univ ∧
        K.card ≤ Nat.floor (1 / (auudSet μ S).toReal) := by
  have hle : auudSet μ S ≤ finAuudSet μ S := auudSet_le_finAuudSet μ S
  obtain ⟨K, hK_univ, hK_card⟩ :=
    exists_finset_sub_add_eq_univ_natFloor_of_finAuudSet_pos hS (hpos.trans_le hle)
  have hfin_netop : finAuudSet μ S ≠ ⊤ := ((finAuudSet_le_one μ S).trans_lt ENNReal.one_lt_top).ne
  have hauud_pos : 0 < (auudSet μ S).toReal :=
    ENNReal.toReal_pos hpos.ne' (hle.trans_lt hfin_netop.lt_top).ne
  refine ⟨isCompactAddSyndetic_of_exists_finset_add_eq_univ ⟨K, hK_univ⟩, K, hK_univ, ?_⟩
  exact hK_card.trans (Nat.floor_mono
    (one_div_le_one_div_of_le hauud_pos (ENNReal.toReal_mono hfin_netop hle)))

/-- If a measurable subset $S \subseteq G$ has positive asymptotic uniform upper density
$\overline{D}(S) > 0$, then its difference set $S - S$ is compactly syndetic. -/
theorem isCompactAddSyndetic_sub_of_auudSet_pos {S : Set G} (hS : MeasurableSet S)
    (hpos : 0 < auudSet μ S) :
    IsCompactAddSyndetic (S - S) :=
  (exists_finset_sub_add_eq_univ_of_auudSet_pos hS hpos).1

end FinAuudDifferenceCover

section EuclideanCorollary

/-- If a measurable subset $A \subseteq \mathbb{R}^d$ has $\overline{\Delta}(A) > 0$ with respect to
Lebesgue measure, then $\mathbb{R}^d$ is covered by at most
$\lfloor 1 / \overline{\Delta}(A) \rfloor$ translates of $A - A$. -/
theorem exists_finset_iUnion_sub_add_eq_univ_euclidean {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    (hpos : 0 < finAuudSet volume A) :
    ∃ B : Finset (EuclideanSpace ℝ (Fin d)),
      B.card ≤ Nat.floor (1 / (finAuudSet volume A).toReal) ∧
        (⋃ b ∈ B, (A - A) + {b}) = Set.univ := by
  obtain ⟨B, hB_univ, hB_card⟩ := exists_finset_sub_add_eq_univ_natFloor_of_finAuudSet_pos hA hpos
  refine ⟨B, hB_card, ?_⟩
  rw [← hB_univ]
  ext x
  simp only [Set.mem_iUnion, exists_prop, Set.mem_add, Set.mem_singleton_iff, Finset.mem_coe]
  exact ⟨fun ⟨b, hb, a, ha, _, hb_eq, hx⟩ ↦ ⟨a, ha, b, hb, hb_eq ▸ hx⟩,
    fun ⟨a, ha, b, hb, hx⟩ ↦ ⟨b, hb, a, ha, b, rfl, hx⟩⟩

/-- Every nonempty bounded open interval $(a, b) \subseteq \mathbb{R}$ ($a < b$) is precompact
open. -/
private lemma isPrecompactOpen_Ioo {a b : ℝ} (hab : a < b) : IsPrecompactOpen (Set.Ioo a b) :=
  ⟨isOpen_Ioo, ⟨(a + b) / 2, by linarith, by linarith⟩,
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc)⟩

/-- Every compact subset of $\mathbb{R}$ is contained in $[-M, M]$ for some $M \ge 1$. -/
private lemma exists_subset_Icc_neg_pos_of_isCompact {C : Set ℝ} (hC : IsCompact C) :
    ∃ M : ℝ, 1 ≤ M ∧ C ⊆ Set.Icc (-M) M := by
  obtain ⟨a, ha⟩ := hC.bddBelow
  obtain ⟨b, hb⟩ := hC.bddAbove
  refine ⟨max (|a|) (|b|) + 1, ?_, fun x hx ↦ ?_⟩
  · linarith [le_trans (abs_nonneg a) (le_max_left (|a|) (|b|))]
  · exact ⟨by linarith [neg_abs_le a, ha hx, le_max_left (|a|) (|b|)],
      by linarith [hb hx, le_abs_self b, le_max_right (|a|) (|b|)]⟩

/-- On $(\mathbb{R}, \lambda)$, the half-line $S = [0, \infty)$ is measurable and satisfies
$\overline{D}(S) = 1$, yet $S + K \neq \mathbb{R}$ for every compact subset $K \subseteq \mathbb{R}$
(showing that the difference set $S - S$ cannot be replaced by $S$ in the sumset covering
conclusion). -/
theorem cor_genFurst_literal_add_counterexample :
    MeasurableSet (Set.Ici (0 : ℝ)) ∧
      auudSet volume (Set.Ici (0 : ℝ)) = 1 ∧
      (∀ K : Set ℝ, IsCompact K → Set.Ici (0 : ℝ) + K ≠ Set.univ) := by
  refine ⟨measurableSet_Ici, ?_, ?_⟩
  · apply le_antisymm (auudSet_le_one volume (Set.Ici (0 : ℝ)))
    rw [auudSet_def]
    refine le_auud_of_forall_isCompact_nonempty fun C hC hCne ↦ le_of_forall_lt fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · let V₀ : Set ℝ := Set.Ioo (1 : ℝ) 2
      have hV₀ : IsPrecompactOpen V₀ := isPrecompactOpen_Ioo (by norm_num)
      have hV₀_sub : V₀ ⊆ Set.Ici (0 : ℝ) := fun x hx ↦ show (0 : ℝ) ≤ x by linarith [hx.1]
      have hpos_num : 0 < (volume.restrict (Set.Ici (0 : ℝ))) V₀ := by
        rw [Measure.restrict_apply hV₀.measurableSet, Set.inter_eq_left.mpr hV₀_sub]
        exact hV₀.measure_pos
      exact (ENNReal.div_pos hpos_num.ne' (hV₀.measure_add_ne_top hC hCne)).trans_le
        (le_iSup_of_le V₀ (le_iSup (fun _ ↦ _ / volume (C + V₀)) hV₀))
    · have hr_netop : r ≠ ⊤ := (hr.trans_le le_top).ne
      have hr_lt1 : r.toReal < 1 := by
        simpa using (ENNReal.toReal_lt_toReal hr_netop ENNReal.one_ne_top).mpr hr
      obtain ⟨M, hM_pos, hC_sub⟩ := exists_subset_Icc_neg_pos_of_isCompact hC
      let L : ℝ := 2 * M / (1 - r.toReal) + 1
      have h1mr : 0 < 1 - r.toReal := by linarith
      have hL_pos : 0 < L := add_pos_of_nonneg_of_pos (div_nonneg (by linarith) h1mr.le) zero_lt_one
      let V : Set ℝ := Set.Ioo M (M + L)
      have hV : IsPrecompactOpen V := isPrecompactOpen_Ioo (by linarith)
      have hV_sub : V ⊆ Set.Ici (0 : ℝ) := fun x hx ↦ show (0 : ℝ) ≤ x by linarith [hx.1]
      have hCV_sub : C + V ⊆ Set.Ioo 0 (2 * M + L) := by
        rintro _ ⟨c, hc, v, hv, rfl⟩
        exact ⟨by linarith [(hC_sub hc).1, hv.1], by linarith [(hC_sub hc).2, hv.2]⟩
      have hnum : (volume.restrict (Set.Ici (0 : ℝ))) V = ENNReal.ofReal L := by
        rw [Measure.restrict_apply hV.measurableSet, Set.inter_eq_left.mpr hV_sub, Real.volume_Ioo]
        ring_nf
      have hden : volume (C + V) ≤ ENNReal.ofReal (2 * M + L) := by
        simpa [Real.volume_Ioo] using measure_mono (μ := volume) hCV_sub
      have hden_pos : 0 < 2 * M + L := by linarith
      have hfrac_gt : r.toReal < L / (2 * M + L) := by
        rw [lt_div_iff₀ hden_pos]
        nlinarith [ENNReal.toReal_pos hr0 hr_netop, (div_lt_iff₀ h1mr).mp (show 2 * M /
          (1 - r.toReal) < L by linarith)]
      have henn_gt : r < ENNReal.ofReal L / ENNReal.ofReal (2 * M + L) := by
        rw [← ENNReal.ofReal_div_of_pos hden_pos, ← ENNReal.ofReal_toReal hr_netop]
        exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hL_pos hden_pos)).mpr hfrac_gt
      have hle_div : ENNReal.ofReal L / ENNReal.ofReal (2 * M + L) ≤
          (volume.restrict (Set.Ici (0 : ℝ))) V / volume (C + V) := by
        rw [hnum]; exact ENNReal.div_le_div_left hden _
      exact (henn_gt.trans_le hle_div).trans_le
        (le_iSup_of_le V (le_iSup (fun _ ↦ _ / volume (C + V)) hV))
  · intro K hK huniv
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp only [Set.add_empty] at huniv
      exact Set.notMem_empty (0 : ℝ) (huniv ▸ Set.mem_univ 0)
    · obtain ⟨m, hm⟩ := hK.bddBelow
      rcases (huniv ▸ Set.mem_univ (m - 1) : m - 1 ∈ Set.Ici (0 : ℝ) + K) with ⟨s, hs, k, hk, h⟩
      linarith [show (0 : ℝ) ≤ s from hs, hm hk]

end EuclideanCorollary

/-! ### Counting upper density $\overline{D}^{\#}$: local finiteness, packing, and fattening -/

section AuudCountPackingAndFattening

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]

/-- If a subset $S \subseteq G$ has finite counting-measure upper density
$\overline{D}^{\#}(S) < \infty$, then $S \cap V$ is finite for every precompact open set
$V \in \mathcal{B}_0$. -/
theorem finite_inter_of_auudCount_lt_top {S V : Set G} (hfin : auudCount μ S < ⊤)
    (hV : IsPrecompactOpen V) : (S ∩ V).Finite := by
  have hlt : auud μ (Measure.count.restrict S) < auudCount μ S + 1 := by
    rw [← auudCount_def]; exact ENNReal.lt_add_right hfin.ne one_ne_zero
  obtain ⟨C, hC, hCne, hle⟩ := exists_isCompact_nonempty_forall_le_of_auud_lt hlt
  have hVle := hle V hV
  rw [Measure.restrict_apply hV.measurableSet, Set.inter_comm] at hVle
  have hCV_lt_top : μ (C + V) < ⊤ := hV.measure_add_lt_top hC hCne
  have hcount_le : Measure.count (S ∩ V) ≤ (auudCount μ S + 1) * μ (C + V) :=
    (ENNReal.div_le_iff_le_mul (Or.inl (hV.measure_add_ne_zero hC hCne))
      (Or.inl hCV_lt_top.ne)).mp hVle
  exact Measure.count_apply_lt_top.mp (hcount_le.trans_lt
    (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.one_lt_top⟩) hCV_lt_top))

/-- Under the packing condition $((F - F) \cap (H - H)) \subseteq \{0\}$ for a finite set $F$ and a
compact set $H$, the translates $s + H$ ($s \in F$) are pairwise disjoint, so
$\mu(F + H) = \# F \cdot \mu(H)$. -/
private lemma measure_finset_add_eq_card_mul_of_packing {F : Finset G} {H : Set G}
    (hH : IsCompact H) (hpack : ((F : Set G) - (F : Set G)) ∩ (H - H) ⊆ {0}) :
    μ ((F : Set G) + H) = (F.card : ℝ≥0∞) * μ H := by
  have hEq : (F : Set G) + H = ⋃ s ∈ F, s +ᵥ H := by
    ext x
    simp only [Set.mem_add, Finset.mem_coe, Set.mem_iUnion, exists_prop, Set.mem_vadd_set,
      vadd_eq_add]
  have hdisj : Set.PairwiseDisjoint (F : Set G) (fun s ↦ s +ᵥ H) := by
    intro s₁ hs₁ s₂ hs₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, heq⟩
    change s₂ + h₂ = s₁ + h₁ at heq
    have hsub_eq : s₁ - s₂ = h₂ - h₁ := by
      calc
        s₁ - s₂ = (s₁ + h₁) - (s₂ + h₁) := by abel
        _ = (s₂ + h₂) - (s₂ + h₁) := by rw [heq]
        _ = h₂ - h₁ := by abel
    exact hne (sub_eq_zero.mp (Set.mem_singleton_iff.mp
      (hpack ⟨Set.sub_mem_sub hs₁ hs₂, hsub_eq ▸ Set.sub_mem_sub hh₂ hh₁⟩)))
  have hmeas : ∀ s ∈ F, MeasurableSet (s +ᵥ H) := fun s _ ↦
    measurableSet_vadd_of_measurableSet s hH.isClosed.measurableSet
  rw [hEq, measure_biUnion_finset hdisj hmeas]
  simp [measure_vadd]

/-- Packing inequality in $\mathbb{R}_{\ge 0}^\infty$: if $\overline{D}^{\#}(S) < \infty$, $H$ is
compact, and $(H - H) \cap (S - S) \subseteq \{0\}$, then $\mu(H) \le (\overline{D}^{\#}(S))^{-1}$.
-/
theorem measure_le_inv_auudCount_of_packing_subset {S H : Set G} (hfin : auudCount μ S < ⊤)
    (hH : IsCompact H) (hpack : (H - H) ∩ (S - S) ⊆ {0}) :
    μ H ≤ (auudCount μ S)⁻¹ := by
  rw [ENNReal.le_inv_iff_mul_le]
  by_contra hlt
  push Not at hlt
  have hμH_ne0 : μ H ≠ 0 := fun h0 ↦ by simp [h0] at hlt
  have hHne : H.Nonempty := by
    rcases H.eq_empty_or_nonempty with rfl | hne
    · exact (hμH_ne0 measure_empty).elim
    · exact hne
  have hμH_netop : μ H ≠ ⊤ := hH.measure_lt_top.ne
  have hinv_lt : (μ H)⁻¹ < auudCount μ S := by
    calc
      (μ H)⁻¹ = (μ H)⁻¹ * 1 := (mul_one _).symm
      _ < (μ H)⁻¹ * (μ H * auudCount μ S) :=
        ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr hμH_netop)
          (ENNReal.inv_ne_top.mpr hμH_ne0) hlt
      _ = auudCount μ S := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hμH_ne0 hμH_netop, one_mul]
  rw [auudCount_def] at hinv_lt
  obtain ⟨V, hV, hVlt⟩ := exists_isPrecompactOpen_mul_lt_of_lt_auud hinv_lt hH hHne
  have hSV_fin : (S ∩ V).Finite := finite_inter_of_auudCount_lt_top hfin hV
  let F : Finset G := hSV_fin.toFinset
  rw [Measure.restrict_apply hV.measurableSet, Set.inter_comm,
    Measure.count_apply_finite _ hSV_fin] at hVlt
  have hF_pack : ((F : Set G) - (F : Set G)) ∩ (H - H) ⊆ {0} := by
    intro x hx
    have hF_sub : (F : Set G) ⊆ S := by rw [Set.Finite.coe_toFinset]; exact Set.inter_subset_left
    exact hpack ⟨hx.2, Set.sub_subset_sub hF_sub hF_sub hx.1⟩
  have hFH_sub : (F : Set G) + H ⊆ H + V := by
    rw [add_comm H V]
    exact Set.add_subset_add_right (by rw [Set.Finite.coe_toFinset]; exact Set.inter_subset_right)
  have hcard_le : (F.card : ℝ≥0∞) ≤ (μ H)⁻¹ * μ (H + V) := by
    calc
      (F.card : ℝ≥0∞) = ((μ H)⁻¹ * μ H) * (F.card : ℝ≥0∞) := by
        rw [ENNReal.inv_mul_cancel hμH_ne0 hμH_netop, one_mul]
      _ = (μ H)⁻¹ * ((F.card : ℝ≥0∞) * μ H) := by ring
      _ = (μ H)⁻¹ * μ ((F : Set G) + H) := by
        rw [measure_finset_add_eq_card_mul_of_packing hH hF_pack]
      _ ≤ (μ H)⁻¹ * μ (H + V) := mul_le_mul_right (measure_mono hFH_sub) _
  exact (hcard_le.trans_lt hVlt).false

/-- Packing inequality under exact zero intersection $(H - H) \cap (S - S) = \{0\}$: for any
compact set $H$ and subset $S$ with $\overline{D}^{\#}(S) < \infty$,
$\mu(H) \le (\overline{D}^{\#}(S))^{-1}$. -/
theorem measure_le_inv_auudCount_of_packing {S H : Set G} (hfin : auudCount μ S < ⊤)
    (hH : IsCompact H) (hpack : (H - H) ∩ (S - S) = {0}) :
    μ H ≤ (auudCount μ S)⁻¹ :=
  measure_le_inv_auudCount_of_packing_subset hfin hH hpack.le

/-- Real-valued packing inequality: if $0 < \overline{D}^{\#}(S) < \infty$, $H$ is compact, and
$(H - H) \cap (S - S) \subseteq \{0\}$, then $\mu(H) \le 1 / \overline{D}^{\#}(S)$ in $\mathbb{R}$.
-/
theorem measure_toReal_le_one_div_auudCount_of_packing {S H : Set G} (hpos : 0 < auudCount μ S)
    (hfin : auudCount μ S < ⊤) (hH : IsCompact H) (hpack : (H - H) ∩ (S - S) ⊆ {0}) :
    (μ H).toReal ≤ 1 / (auudCount μ S).toReal := by
  have hreal := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hpos.ne')
    (measure_le_inv_auudCount_of_packing_subset hfin hH hpack)
  rwa [ENNReal.toReal_inv, inv_eq_one_div] at hreal

/-- Fattening inequality: if $\overline{D}^{\#}(S) < \infty$, $H$ is compact, and
$(S - S) \cap (H - H) \subseteq \{0\}$, then
$\overline{D}^{\#}(S) \cdot \mu(H) \le \overline{D}(S + H)$. -/
theorem auudCount_mul_measure_le_auudSet_add {S H : Set G} (hfin : auudCount μ S < ⊤)
    (hH : IsCompact H) (hpack : (S - S) ∩ (H - H) ⊆ {0}) :
    auudCount μ S * μ H ≤ auudSet μ (S + H) := by
  by_cases hμH0 : μ H = 0
  · simp [hμH0]
  · have hHne : H.Nonempty := by
      rcases H.eq_empty_or_nonempty with rfl | hne
      · exact (hμH0 measure_empty).elim
      · exact hne
    have hμH_netop : μ H ≠ ⊤ := hH.measure_lt_top.ne
    rw [auudSet_def]
    refine le_auud_of_forall_isCompact_nonempty fun C hC hCne ↦ le_of_forall_lt fun r hr ↦ ?_
    have hdiv_lt : r / μ H < auud μ (Measure.count.restrict S) := by
      rw [← auudCount_def]
      exact (ENNReal.div_lt_iff (Or.inl hμH0) (Or.inl hμH_netop)).mpr hr
    obtain ⟨U, hU, hUlt⟩ :=
      exists_isPrecompactOpen_mul_lt_of_lt_auud hdiv_lt (hC.add hH) (hCne.add hHne)
    let V : Set G := U + H
    have hV : IsPrecompactOpen V := hU.add_isCompact_right hH hHne
    have hSU_fin : (S ∩ U).Finite := finite_inter_of_auudCount_lt_top hfin hU
    let F : Finset G := hSU_fin.toFinset
    rw [Measure.restrict_apply hU.measurableSet, Set.inter_comm,
      Measure.count_apply_finite _ hSU_fin, show C + H + U = C + V by rw [add_assoc, add_comm H U]]
      at hUlt
    have hF_pack : ((F : Set G) - (F : Set G)) ∩ (H - H) ⊆ {0} := by
      intro x hx
      have hF_sub : (F : Set G) ⊆ S := by
        rw [Set.Finite.coe_toFinset]; exact Set.inter_subset_left
      exact hpack ⟨Set.sub_subset_sub hF_sub hF_sub hx.1, hx.2⟩
    have hFH_sub : (F : Set G) + H ⊆ V ∩ (S + H) := by
      rintro _ ⟨s, hs, h, hh, rfl⟩
      have hsSU : s ∈ S ∩ U := hSU_fin.mem_toFinset.mp (Finset.mem_coe.mp hs)
      exact ⟨⟨s, hsSU.2, h, hh, rfl⟩, ⟨s, hsSU.1, h, hh, rfl⟩⟩
    have hmul_lt : r * μ (C + V) < (μ.restrict (S + H)) V := by
      calc
        r * μ (C + V) = (r / μ H * μ H) * μ (C + V) := by
          rw [ENNReal.div_mul_cancel hμH0 hμH_netop]
        _ = (r / μ H * μ (C + V)) * μ H := by ring
        _ < (F.card : ℝ≥0∞) * μ H := ENNReal.mul_lt_mul_left hμH0 hμH_netop hUlt
        _ = μ ((F : Set G) + H) := (measure_finset_add_eq_card_mul_of_packing hH hF_pack).symm
        _ ≤ μ (V ∩ (S + H)) := measure_mono hFH_sub
        _ = (μ.restrict (S + H)) V := (Measure.restrict_apply hV.measurableSet).symm
    exact ((ENNReal.lt_div_iff_mul_lt (Or.inl (hV.measure_add_ne_zero hC hCne))
      (Or.inl (hV.measure_add_ne_top hC hCne))).mpr hmul_lt).trans_le
      (le_iSup_of_le V (le_iSup (fun _ ↦ (μ.restrict (S + H)) V / μ (C + V)) hV))

end AuudCountPackingAndFattening

/-! ### Bounded-degree coloring and difference-avoiding partitions -/

section BoundedDegreeColoring

/-- Partial proper `k`-coloring of a binary relation `R` on `X`. -/
private def IsPartialColoring {X : Type*} (R : X → X → Prop) (k : ℕ)
    (p : Set (X × Fin k)) : Prop :=
  (∀ x a b, (x, a) ∈ p → (x, b) ∈ p → a = b) ∧
    (∀ x y a b, (x, a) ∈ p → (y, b) ∈ p → R x y → a ≠ b)

/-- Every symmetric irreflexive binary relation of maximum out-degree strictly less than `k > 0`
admits a proper `k`-coloring, proved via Zorn's lemma on partial proper colorings. -/
private lemma exists_coloring_of_card_neighbors_lt {X : Type*} {R : X → X → Prop}
    (hsymm : ∀ x y, R x y → R y x) (hirrefl : ∀ x, ¬ R x x) {k : ℕ} (hk : 0 < k)
    (hdeg : ∀ x : X, ∃ N : Finset X, (∀ y, R x y → y ∈ N) ∧ N.card < k) :
    ∃ c : X → Fin k, ∀ x y, R x y → c x ≠ c y := by
  classical
  let C : Set (Set (X × Fin k)) := {p | IsPartialColoring R k p}
  have hzorn : ∀ ch ⊆ C, IsChain (· ⊆ ·) ch → ∃ ub ∈ C, ∀ p ∈ ch, p ⊆ ub := by
    intro ch hch_sub hchain
    refine ⟨⋃₀ ch, ⟨?_, ?_⟩, fun p hp ↦ Set.subset_sUnion_of_mem hp⟩
    · rintro x a b ⟨p₁, hp₁, hxa⟩ ⟨p₂, hp₂, hxb⟩
      rcases hchain.total hp₁ hp₂ with h12 | h21
      · exact (hch_sub hp₂).1 x a b (h12 hxa) hxb
      · exact (hch_sub hp₁).1 x a b hxa (h21 hxb)
    · rintro x y a b ⟨p₁, hp₁, hxa⟩ ⟨p₂, hp₂, hyb⟩ hxy
      rcases hchain.total hp₁ hp₂ with h12 | h21
      · exact (hch_sub hp₂).2 x y a b (h12 hxa) hyb hxy
      · exact (hch_sub hp₁).2 x y a b hxa (h21 hyb) hxy
  obtain ⟨m, hm⟩ := zorn_subset C hzorn
  have htot : ∀ x : X, ∃ a : Fin k, (x, a) ∈ m := by
    intro x
    by_contra hx_none
    obtain ⟨N, hN_mem, hN_card⟩ := hdeg x
    let f : X → Fin k := fun y ↦
      if h : ∃ a : Fin k, (y, a) ∈ m then Classical.choose h else ⟨0, hk⟩
    have hnot_sub : ¬ (Finset.univ : Finset (Fin k)) ⊆ N.image f := fun hsub ↦
      ((show k ≤ (N.image f).card by simpa using Finset.card_le_card hsub).trans_lt
        (Finset.card_image_le.trans_lt hN_card)).false
    obtain ⟨a₀, _, ha₀_not_img⟩ := Finset.not_subset.mp hnot_sub
    have ha₀_unused : ∀ y, R x y → (y, a₀) ∉ m := by
      intro y hxy hya₀
      have hex : ∃ a : Fin k, (y, a) ∈ m := ⟨a₀, hya₀⟩
      have hfy : f y = a₀ := by
        dsimp only [f]; split_ifs
        exact hm.1.1 y (Classical.choose hex) a₀ (Classical.choose_spec hex) hya₀
      exact ha₀_not_img (Finset.mem_image.mpr ⟨y, hN_mem y hxy, hfy⟩)
    have hm'_mem : insert (x, a₀) m ∈ C := by
      refine ⟨?_, ?_⟩
      · rintro z b₁ b₂ (h1 | h1) (h2 | h2)
        · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
        · obtain ⟨hz, _⟩ := Prod.mk.inj h1; rw [hz] at h2; exact (hx_none ⟨b₂, h2⟩).elim
        · obtain ⟨hz, _⟩ := Prod.mk.inj h2; rw [hz] at h1; exact (hx_none ⟨b₁, h1⟩).elim
        · exact hm.1.1 z b₁ b₂ h1 h2
      · rintro z₁ z₂ b₁ b₂ (h1 | h1) (h2 | h2) hz₁z₂
        · obtain ⟨hz1, _⟩ := Prod.mk.inj h1
          obtain ⟨hz2, _⟩ := Prod.mk.inj h2
          rw [hz1, hz2] at hz₁z₂
          exact (hirrefl x hz₁z₂).elim
        · obtain ⟨hz1, hb1⟩ := Prod.mk.inj h1
          intro hb
          rw [hz1] at hz₁z₂
          rw [← hb, hb1] at h2
          exact ha₀_unused z₂ hz₁z₂ h2
        · obtain ⟨hz2, hb2⟩ := Prod.mk.inj h2
          intro hb
          rw [hz2] at hz₁z₂
          rw [hb, hb2] at h1
          exact ha₀_unused z₁ (hsymm z₁ x hz₁z₂) h1
        · exact hm.1.2 z₁ z₂ b₁ b₂ h1 h2 hz₁z₂
    exact hx_none ⟨a₀, hm.2 hm'_mem (Set.subset_insert _ _) (Set.mem_insert _ _)⟩
  exact ⟨fun x ↦ Classical.choose (htot x), fun x y hxy ↦
    hm.1.2 x y _ _ (Classical.choose_spec (htot x)) (Classical.choose_spec (htot y)) hxy⟩

/-- Combinatorial difference-avoiding partition: if $S, H \subseteq G$ are nonempty and for every
$s \in S$ the intersection $S \cap (s + (H - H))$ is contained in a finite set of cardinality at
most $k$, then $S$ splits into $1 \le n \le k$ pairwise disjoint subsets $P_j$ each satisfying
$(P_j - P_j) \cap (H - H) = \{0\}$. -/
private lemma exists_partition_of_card_inter_vadd_sub_le {G : Type*} [AddCommGroup G]
    {S H : Set G} (hS_ne : S.Nonempty) (hH_ne : H.Nonempty) {k : ℕ}
    (hbound : ∀ s ∈ S, ∃ M : Finset G, S ∩ (s +ᵥ (H - H)) ⊆ (M : Set G) ∧ M.card ≤ k) :
    ∃ (n : ℕ) (P : Fin n → Set G),
      0 < n ∧ n ≤ k ∧ (⋃ j, P j) = S ∧ Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        ∀ j, (P j - P j) ∩ (H - H) = {0} := by
  classical
  obtain ⟨s₀, hs₀⟩ := hS_ne
  obtain ⟨h₀, hh₀⟩ := hH_ne
  have h0_HH : (0 : G) ∈ H - H := ⟨h₀, hh₀, h₀, hh₀, sub_self h₀⟩
  have hs_self : ∀ s ∈ S, s ∈ S ∩ (s +ᵥ (H - H)) := fun s hs ↦ ⟨hs, 0, h0_HH, add_zero s⟩
  have hk_pos : 0 < k := by
    obtain ⟨M₀, hM₀_sub, hM₀_card⟩ := hbound s₀ hs₀
    exact (Finset.card_pos.mpr ⟨s₀, Finset.mem_coe.mp (hM₀_sub (hs_self s₀ hs₀))⟩).trans_le
      hM₀_card
  let R : G → G → Prop := fun x y ↦ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ y ∈ x +ᵥ (H - H)
  have hsymm : ∀ x y : G, R x y → R y x := by
    rintro x y ⟨hxS, hyS, hne, _, ⟨h₁, hh₁, h₂, hh₂, rfl⟩, hd⟩
    change x + (h₁ - h₂) = y at hd
    refine ⟨hyS, hxS, hne.symm, h₂ - h₁, Set.sub_mem_sub hh₂ hh₁, ?_⟩
    change y + (h₂ - h₁) = x; rw [← hd]; abel
  have hdeg : ∀ x : G, ∃ N : Finset G, (∀ y, R x y → y ∈ N) ∧ N.card < k := by
    intro x
    by_cases hxS : x ∈ S
    · obtain ⟨M, hM_sub, hM_card⟩ := hbound x hxS
      have hxM : x ∈ M := Finset.mem_coe.mp (hM_sub (hs_self x hxS))
      exact ⟨M.erase x, fun y hy ↦ Finset.mem_erase.mpr
        ⟨hy.2.2.1.symm, Finset.mem_coe.mp (hM_sub ⟨hy.2.1, hy.2.2.2⟩)⟩,
        (Finset.card_erase_lt_of_mem hxM).trans_le hM_card⟩
    · exact ⟨∅, fun _ hy ↦ (hxS hy.1).elim, hk_pos⟩
  obtain ⟨c, hc⟩ := exists_coloring_of_card_neighbors_lt hsymm (fun _ h ↦ h.2.2.1 rfl) hk_pos hdeg
  let C : Fin k → Set G := fun a ↦ {s ∈ S | c s = a}
  let active : Finset (Fin k) := Finset.univ.filter (fun a ↦ (C a).Nonempty)
  have hact_ne : active.Nonempty :=
    ⟨c s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₀, hs₀, rfl⟩⟩
  let n : ℕ := active.card
  let e : Fin n ≃ active := (Finset.equivFin active).symm
  let P : Fin n → Set G := fun j ↦ C (e j).1
  have hn_le : n ≤ k := by
    simpa [n] using Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun a ↦ (C a).Nonempty)
  refine ⟨n, P, hact_ne.card_pos, hn_le, ?_, ?_, ?_⟩
  · ext s
    simp only [Set.mem_iUnion]
    refine ⟨fun ⟨_, hsP⟩ ↦ hsP.1, fun hsS ↦ ?_⟩
    have hmem_act : c s ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hsS, rfl⟩
    exact ⟨e.symm ⟨c s, hmem_act⟩, by dsimp [P, C]; simp [hsS]⟩
  · intro i j hij
    rw [Set.disjoint_left]
    exact fun _ hsi hsj ↦ hij (e.injective (Subtype.ext (hsi.2.symm.trans hsj.2)))
  · intro j
    apply Set.Subset.antisymm
    · rintro z ⟨⟨s₁, hs₁, s₂, hs₂, rfl⟩, hzHH⟩
      change s₁ - s₂ ∈ ({0} : Set G)
      rw [Set.mem_singleton_iff, sub_eq_zero]
      by_contra hne
      exact hc s₂ s₁ ⟨hs₂.1, hs₁.1, Ne.symm hne, s₁ - s₂, hzHH, add_sub_cancel s₂ s₁⟩
        (hs₂.2.trans hs₁.2.symm)
    · intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      obtain ⟨s₁, hs₁⟩ := (Finset.mem_filter.mp (e j).2).2
      exact ⟨⟨s₁, hs₁, s₁, hs₁, sub_self s₁⟩, h0_HH⟩

end BoundedDegreeColoring

section PartitionPrecompact

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]

/-- For every precompact open set $H \in \mathcal{B}_0$ and every subset $S \subseteq G$ with
$0 < \overline{D}^{\#}(S) < \infty$, there exists a finite pairwise disjoint partition
$S = \bigcup_{j = 1}^n P_j$ ($n \ge 1$) such that $(P_j - P_j) \cap (H - H) = \{0\}$ for all $j$. -/
theorem exists_partition_sub_inter_sub_eq_singleton_zero {S H : Set G}
    (hH : IsPrecompactOpen H) (hpos : 0 < auudCount μ S) (hfin : auudCount μ S < ⊤) :
    ∃ (n : ℕ) (P : Fin n → Set G),
      0 < n ∧ (⋃ j, P j) = S ∧ Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        ∀ j, (P j - P j) ∩ (H - H) = {0} := by
  have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at hpos
  have hlt : auud μ (Measure.count.restrict S) < auudCount μ S + 1 := by
    rw [← auudCount_def]; exact ENNReal.lt_add_right hfin.ne one_ne_zero
  obtain ⟨C, hC, hCne, hle⟩ := exists_isCompact_nonempty_forall_le_of_auud_lt hlt
  let Q : Set G := H - H
  have hQ : IsPrecompactOpen Q := hH.sub hH
  have hCQ_lt_top : μ (C + Q) < ⊤ := hQ.measure_add_lt_top hC hCne
  have hCQ_ne0 : μ (C + Q) ≠ 0 := hQ.measure_add_ne_zero hC hCne
  let Bnd : ℝ≥0∞ := (auudCount μ S + 1) * μ (C + Q)
  have hBnd_netop : Bnd ≠ ⊤ :=
    (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.one_lt_top⟩) hCQ_lt_top).ne
  have hbound : ∀ s ∈ S, ∃ M : Finset G,
      S ∩ (s +ᵥ (H - H)) ⊆ (M : Set G) ∧ M.card ≤ Nat.floor Bnd.toReal := by
    intro s _
    have hRs : IsPrecompactOpen (s +ᵥ Q) := hQ.vadd s
    have hfin_s : (S ∩ (s +ᵥ Q)).Finite := finite_inter_of_auudCount_lt_top hfin hRs
    refine ⟨hfin_s.toFinset, by simp [Q], Nat.le_floor ?_⟩
    have hdiv_le := hle (s +ᵥ Q) hRs
    have hmeas_eq : μ (C + (s +ᵥ Q)) = μ (C + Q) := by
      rw [add_comm C (s +ᵥ Q), vadd_add_assoc, add_comm Q C, measure_vadd]
    rw [Measure.restrict_apply hRs.measurableSet, Set.inter_comm,
      Measure.count_apply_finite _ hfin_s, hmeas_eq] at hdiv_le
    simpa using ENNReal.toReal_mono hBnd_netop
      ((ENNReal.div_le_iff_le_mul (Or.inl hCQ_ne0) (Or.inl hCQ_lt_top.ne)).mp hdiv_le)
  obtain ⟨n, P, hn_pos, _, hU, hdisj, hpack⟩ :=
    exists_partition_of_card_inter_vadd_sub_le hS_ne hH.nonempty hbound
  exact ⟨n, P, hn_pos, hU, hdisj, hpack⟩

end PartitionPrecompact

/-! ### Strong Fürstenberg theorem, witness-size estimate, and sharpness -/

section StrongFurstenbergLCA

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure]

/-- Compact inner approximation of a precompact open set under an arbitrary additive Haar measure
(derived from regularity of `Measure.addHaar` and Haar uniqueness on sets with compact closure,
without assuming `[μ.InnerRegular]`). -/
private lemma exists_isCompact_subset_measure_lt {H : Set G} (hH : IsPrecompactOpen H)
    {r : ℝ≥0∞} (hr : r < μ H) :
    ∃ K : Set G, K ⊆ H ∧ IsCompact K ∧ r < μ K := by
  let ν : Measure G := Measure.addHaar
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ ν
  have hμH_eq : μ H = (c : ℝ≥0∞) * ν H := by
    simpa [c, ENNReal.smul_def] using
      Measure.measure_isAddInvariant_eq_smul_of_isCompact_closure μ ν hH.isCompact_closure
  have hc_ne0 : (c : ℝ≥0∞) ≠ 0 := fun hc0 ↦ by
    have hpos : 0 < μ H := hH.measure_pos; rw [hμH_eq, hc0, zero_mul] at hpos; exact hpos.false
  have hc_netop : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  rw [hμH_eq, mul_comm] at hr
  obtain ⟨K, hKH, hK_comp, hνK_gt⟩ := Measure.Regular.innerRegular hH.isOpen _
    ((ENNReal.div_lt_iff (Or.inl hc_ne0) (Or.inl hc_netop)).mpr hr)
  have hK_cl : IsCompact (closure K) := by rw [hK_comp.isClosed.closure_eq]; exact hK_comp
  have hμK_eq : μ K = (c : ℝ≥0∞) * ν K := by
    simpa [c, ENNReal.smul_def] using
      Measure.measure_isAddInvariant_eq_smul_of_isCompact_closure μ ν hK_cl
  refine ⟨K, hKH, hK_comp, ?_⟩
  rw [hμK_eq]
  calc
    r = (c : ℝ≥0∞) * (r / (c : ℝ≥0∞)) := by
      rw [mul_comm, ENNReal.div_mul_cancel hc_ne0 hc_netop]
    _ < (c : ℝ≥0∞) * ν K := ENNReal.mul_lt_mul_right hc_ne0 hc_netop hνK_gt

/-- In a locally compact Hausdorff abelian group, if $\overline{D}^{\#}(S) < \infty$ and $H$ is
compact, then the sumset $S + H$ is closed (and hence Borel measurable). -/
theorem isClosed_add_isCompact_of_auudCount_lt_top {S H : Set G} (hfin : auudCount μ S < ⊤)
    (hH : IsCompact H) : IsClosed (S + H) := by
  rcases H.eq_empty_or_nonempty with rfl | hHne
  · simp
  · refine closure_subset_iff_isClosed.mp fun x hx ↦ ?_
    obtain ⟨V, hV, hxV⟩ := exists_isPrecompactOpen_mem_nhds x
    have hSW_fin : (S ∩ ((-H) + V)).Finite :=
      finite_inter_of_auudCount_lt_top hfin (hV.add_isCompact_left hH.neg hHne.neg)
    let F : Set G := S ∩ ((-H) + V)
    have hinter_sub : (S + H) ∩ V ⊆ F + H := by
      rintro y ⟨⟨s, hs, h, hh, rfl⟩, hyV⟩
      refine ⟨s, ⟨hs, -h, Set.neg_mem_neg.mpr hh, s + h, hyV, ?_⟩, h, hh, rfl⟩
      change (-h) + (s + h) = s; abel
    have hxFH : x ∈ F + H := by
      by_contra hx_not
      obtain ⟨y, ⟨hyV, hy_not⟩, hySH⟩ := mem_closure_iff.mp hx (V \ (F + H))
        (hV.isOpen.sdiff (hSW_fin.isCompact.add hH).isClosed) ⟨hxV, hx_not⟩
      exact hy_not (hinter_sub ⟨hySH, hyV⟩)
    exact Set.add_subset_add_right Set.inter_subset_left hxFH

/-- If $0 < \overline{D}^{\#}(S) < \infty$, $H$ is compact with $\mu(H) > 0$, and
$(S - S) \cap (H - H) \subseteq \{0\}$, then there exists a finite set $B \subseteq G$ of
cardinality at most $\lfloor 1 / (\overline{D}^{\#}(S) \cdot \mu(H)) \rfloor$ such that
$B + (H - H) + (S - S) = G$; in particular, $S - S$ is compactly syndetic with compact witness
$B + (H - H)$. -/
theorem exists_finset_add_sub_add_sub_eq_univ_of_packing_subset {S H : Set G}
    (hpos : 0 < auudCount μ S) (hfin : auudCount μ S < ⊤) (hH : IsCompact H) (hμH : 0 < μ H)
    (hpack : (S - S) ∩ (H - H) ⊆ {0}) :
    ∃ B : Finset G,
      B.card ≤ Nat.floor (1 / (auudCount μ S * μ H).toReal) ∧
        (B : Set G) + (H - H) + (S - S) = Set.univ ∧
        IsCompact ((B : Set G) + (H - H)) ∧
        IsCompactAddSyndetic (S - S) := by
  let A : Set G := S + H
  have hA_meas : MeasurableSet A :=
    (isClosed_add_isCompact_of_auudCount_lt_top hfin hH).measurableSet
  have hle_auud : auudCount μ S * μ H ≤ auudSet μ A :=
    auudCount_mul_measure_le_auudSet_add hfin hH hpack
  have hprod_pos : 0 < auudCount μ S * μ H := ENNReal.mul_pos hpos.ne' hμH.ne'
  obtain ⟨_, B, hB_univ, hB_card⟩ :=
    exists_finset_sub_add_eq_univ_of_auudSet_pos hA_meas (hprod_pos.trans_le hle_auud)
  have hA_netop : auudSet μ A ≠ ⊤ := ((auudSet_le_one μ A).trans_lt ENNReal.one_lt_top).ne
  have hprod_real_pos : 0 < (auudCount μ S * μ H).toReal :=
    ENNReal.toReal_pos hprod_pos.ne' (hle_auud.trans_lt hA_netop.lt_top).ne
  have hcard_le : B.card ≤ Nat.floor (1 / (auudCount μ S * μ H).toReal) :=
    hB_card.trans (Nat.floor_mono
      (one_div_le_one_div_of_le hprod_real_pos (ENNReal.toReal_mono hA_netop hle_auud)))
  have hAA_eq : (A - A) + (B : Set G) = (B : Set G) + (H - H) + (S - S) := by
    ext x
    constructor
    · rintro ⟨_, ⟨_, ⟨s₁, hs₁, h₁, hh₁, rfl⟩, _, ⟨s₂, hs₂, h₂, hh₂, rfl⟩, rfl⟩, b, hb, rfl⟩
      refine ⟨b + (h₁ - h₂), ⟨b, hb, h₁ - h₂, Set.sub_mem_sub hh₁ hh₂, rfl⟩,
        s₁ - s₂, Set.sub_mem_sub hs₁ hs₂, ?_⟩
      change (b + (h₁ - h₂)) + (s₁ - s₂) = ((s₁ + h₁) - (s₂ + h₂)) + b; abel
    · rintro ⟨_, ⟨b, hb, _, ⟨h₁, hh₁, h₂, hh₂, rfl⟩, rfl⟩, _, ⟨s₁, hs₁, s₂, hs₂, rfl⟩, rfl⟩
      refine ⟨(s₁ + h₁) - (s₂ + h₂),
        Set.sub_mem_sub ⟨s₁, hs₁, h₁, hh₁, rfl⟩ ⟨s₂, hs₂, h₂, hh₂, rfl⟩, b, hb, ?_⟩
      change ((s₁ + h₁) - (s₂ + h₂)) + b = (b + (h₁ - h₂)) + (s₁ - s₂); abel
  rw [hAA_eq] at hB_univ
  have hK_comp : IsCompact ((B : Set G) + (H - H)) :=
    B.finite_toSet.isCompact.add (sub_eq_add_neg H H ▸ hH.add hH.neg)
  refine ⟨B, hcard_le, hB_univ, hK_comp, ?_⟩
  exact isCompactAddSyndetic_iff_exists_isCompact_add_eq_univ.mpr
    ⟨(B : Set G) + (H - H), hK_comp, add_comm (S - S) _ ▸ hB_univ⟩

/-- Exact-equality form of
`exists_finset_add_sub_add_sub_eq_univ_of_packing_subset` under
$(S - S) \cap (H - H) = \{0\}$. -/
theorem exists_finset_add_sub_add_sub_eq_univ_of_packing {S H : Set G}
    (hpos : 0 < auudCount μ S) (hfin : auudCount μ S < ⊤) (hH : IsCompact H) (hμH : 0 < μ H)
    (hpack : (S - S) ∩ (H - H) = {0}) :
    ∃ B : Finset G,
      B.card ≤ Nat.floor (1 / (auudCount μ S * μ H).toReal) ∧
        (B : Set G) + (H - H) + (S - S) = Set.univ ∧
        IsCompact ((B : Set G) + (H - H)) ∧
        IsCompactAddSyndetic (S - S) :=
  exists_finset_add_sub_add_sub_eq_univ_of_packing_subset hpos hfin hH hμH hpack.le

/-- Rudin-optimized difference-avoiding partition: for every subset $S \subseteq G$ with
$0 < \overline{D}^{\#}(S) < \infty$ and every $\varepsilon > 0$, there exist $H \in \mathcal{B}_0$
and a pairwise disjoint partition $S = \bigcup_{j = 1}^n P_j$ ($n \ge 1$) with
$(P_j - P_j) \cap (H - H) = \{0\}$ and $n \le (1 + \varepsilon) \overline{D}^{\#}(S) \mu(H - H)$. -/
theorem exists_isPrecompactOpen_partition_card_le {S : Set G} {ε : ℝ}
    (hpos : 0 < auudCount μ S) (hfin : auudCount μ S < ⊤) (hε : 0 < ε) :
    ∃ (H : Set G) (n : ℕ) (P : Fin n → Set G),
      IsPrecompactOpen H ∧ 0 < n ∧ (⋃ j, P j) = S ∧
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        (∀ j, (P j - P j) ∩ (H - H) = {0}) ∧
        (n : ℝ) ≤ (1 + ε) * (auudCount μ S).toReal * (μ (H - H)).toReal := by
  have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at hpos
  let ρ : ℝ := (auudCount μ S).toReal
  have hρ_pos : 0 < ρ := ENNReal.toReal_pos hpos.ne' hfin.ne
  let δ : ℝ := min (ε / 3) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  have hsq_le : (1 + δ) * (1 + δ) ≤ 1 + ε := by
    nlinarith [min_le_right (ε / 3) 1, min_le_left (ε / 3) 1]
  let c : ℝ≥0∞ := ENNReal.ofReal ((1 + δ) * ρ)
  have hc_gt : auud μ (Measure.count.restrict S) < c := by
    rw [← auudCount_def, ← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith) hρ_pos)).mpr (by nlinarith)
  obtain ⟨C, hC, hCne, hle⟩ := exists_isCompact_nonempty_forall_le_of_auud_lt hc_gt
  obtain ⟨H, hH_open, h0_H, hH_cl, hRudin⟩ :=
    exists_precompactOpen_sub_measure_add_lt_toReal μ hC hδ_pos
  have hH : IsPrecompactOpen H := ⟨hH_open, ⟨0, h0_H⟩, hH_cl⟩
  let Q : Set G := H - H
  have hQ : IsPrecompactOpen Q := hH.sub hH
  have hCQ_lt_top : μ (C + Q) < ⊤ := hQ.measure_add_lt_top hC hCne
  have hCQ_ne0 : μ (C + Q) ≠ 0 := hQ.measure_add_ne_zero hC hCne
  let Bnd_real : ℝ := (1 + ε) * ρ * (μ Q).toReal
  have hBnd_nonneg : 0 ≤ Bnd_real := by positivity
  have hbound : ∀ s ∈ S, ∃ M : Finset G,
      S ∩ (s +ᵥ (H - H)) ⊆ (M : Set G) ∧ M.card ≤ Nat.floor Bnd_real := by
    intro s _
    have hRs : IsPrecompactOpen (s +ᵥ Q) := hQ.vadd s
    have hfin_s : (S ∩ (s +ᵥ Q)).Finite := finite_inter_of_auudCount_lt_top hfin hRs
    refine ⟨hfin_s.toFinset, by simp [Q], Nat.le_floor ?_⟩
    have hdiv_le := hle (s +ᵥ Q) hRs
    have hmeas_eq : μ (C + (s +ᵥ Q)) = μ (C + Q) := by
      rw [add_comm C (s +ᵥ Q), vadd_add_assoc, add_comm Q C, measure_vadd]
    rw [Measure.restrict_apply hRs.measurableSet, Set.inter_comm,
      Measure.count_apply_finite _ hfin_s, hmeas_eq] at hdiv_le
    have hcard_enn : (hfin_s.toFinset.card : ℝ≥0∞) ≤ c * μ (C + Q) :=
      (ENNReal.div_le_iff_le_mul (Or.inl hCQ_ne0) (Or.inl hCQ_lt_top.ne)).mp hdiv_le
    have hcard_real : (hfin_s.toFinset.card : ℝ) ≤ (c * μ (C + Q)).toReal := by
      simpa using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCQ_lt_top.ne) hcard_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), add_comm C Q] at hcard_real
    calc
      (hfin_s.toFinset.card : ℝ) ≤ (1 + δ) * ρ * (μ (Q + C)).toReal := hcard_real
      _ ≤ (1 + δ) * ρ * ((1 + δ) * (μ Q).toReal) := by gcongr
      _ = ((1 + δ) * (1 + δ)) * ρ * (μ Q).toReal := by ring
      _ ≤ (1 + ε) * ρ * (μ Q).toReal := by gcongr
  obtain ⟨n, P, hn_pos, hn_le_k, hU, hdisj, hpack⟩ :=
    exists_partition_of_card_inter_vadd_sub_le hS_ne hH.nonempty hbound
  exact ⟨H, n, P, hH, hn_pos, hU, hdisj, hpack,
    (Nat.cast_le.mpr hn_le_k).trans (Nat.floor_le hBnd_nonneg)⟩

/-- If a subset $S \subseteq G$ of a locally compact Hausdorff abelian group has positive and finite
counting-measure asymptotic uniform upper density $0 < \overline{D}^{\#}(S) < \infty$, then its
difference set $S - S$ is compactly syndetic. -/
theorem isCompactAddSyndetic_sub_of_auudCount_pos_lt_top {S : Set G}
    (hpos : 0 < auudCount μ S) (hfin : auudCount μ S < ⊤) :
    IsCompactAddSyndetic (S - S) := by
  obtain ⟨H, hH, _⟩ := exists_isPrecompactOpen_mem_nhds (0 : G)
  obtain ⟨n, P, _, hU, _, hpack⟩ := exists_partition_sub_inter_sub_eq_singleton_zero hH hpos hfin
  have hbiU : (⋃ j ∈ (Finset.univ : Finset (Fin n)), P j) = S := by simpa using hU
  have hsum_pos : 0 < ∑ j ∈ (Finset.univ : Finset (Fin n)), auudCount μ (P j) := by
    calc
      0 < auudCount μ S := hpos
      _ = auudCount μ (⋃ j ∈ (Finset.univ : Finset (Fin n)), P j) := by rw [hbiU]
      _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)), auudCount μ (P j) :=
        auudCount_biUnion_le μ Finset.univ P
  obtain ⟨j, _, hj_pos⟩ : ∃ j ∈ (Finset.univ : Finset (Fin n)), 0 < auudCount μ (P j) := by
    by_contra hall
    push Not at hall
    exact hsum_pos.ne' (Finset.sum_eq_zero fun j hj ↦ nonpos_iff_eq_zero.mp (hall j hj))
  have hPj_sub : P j ⊆ S := hU ▸ Set.subset_iUnion P j
  obtain ⟨Hc, hHc_sub, hHc_comp, hHc_pos⟩ :=
    exists_isCompact_subset_measure_lt hH (hH.measure_pos (μ := μ))
  have hpack_c : (P j - P j) ∩ (Hc - Hc) ⊆ {0} :=
    (Set.inter_subset_inter_right _ (Set.sub_subset_sub hHc_sub hHc_sub)).trans (hpack j).le
  obtain ⟨_, _, _, _, hPj_synd⟩ := exists_finset_add_sub_add_sub_eq_univ_of_packing_subset
    hj_pos ((auudCount_mono μ hPj_sub).trans_lt hfin) hHc_comp hHc_pos hpack_c
  exact hPj_synd.mono (Set.sub_subset_sub hPj_sub hPj_sub)

/-- Quantitative syndeticity witness estimate: for every subset $S \subseteq G$ with
$0 < \overline{D}^{\#}(S) < \infty$ and every $\varepsilon > 0$, there exist $H \in \mathcal{B}_0$,
a compact set $K \subseteq G$, and a finite set $B \subseteq G$ such that $(S - S) + K = G$,
$K \subseteq B + (H - H)$, and both $\mu(K)$ and $\mu(B + (H - H))$ are bounded above by
$(1 + \varepsilon) \mu(H - H)^2 / \mu(H)$. -/
theorem exists_syndetic_witness_measure_le_of_auudCount {S : Set G} {ε : ℝ}
    (hpos : 0 < auudCount μ S) (hfin : auudCount μ S < ⊤) (hε : 0 < ε) :
    ∃ (H K : Set G) (B : Finset G),
      IsPrecompactOpen H ∧ IsCompact K ∧
        (S - S) + K = Set.univ ∧
        K ⊆ (B : Set G) + (H - H) ∧
        (μ K).toReal ≤ (1 + ε) * (μ (H - H)).toReal ^ 2 / (μ H).toReal ∧
        (μ ((B : Set G) + (H - H))).toReal ≤
          (1 + ε) * (μ (H - H)).toReal ^ 2 / (μ H).toReal := by
  let δ : ℝ := min (ε / 3) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  have hsq_le : (1 + δ) * (1 + δ) ≤ 1 + ε := by
    nlinarith [min_le_right (ε / 3) 1, min_le_left (ε / 3) 1]
  obtain ⟨H, n, P, hH, hn_pos, hU, _, hpack, hn_bound⟩ :=
    exists_isPrecompactOpen_partition_card_le hpos hfin hδ_pos
  let ρ : ℝ := (auudCount μ S).toReal
  have hρ_pos : 0 < ρ := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hPj_sub : ∀ j : Fin n, P j ⊆ S := fun j ↦ hU ▸ Set.subset_iUnion P j
  have hPj_netop : ∀ j : Fin n, auudCount μ (P j) ≠ ⊤ := fun j ↦
    ((auudCount_mono μ (hPj_sub j)).trans_lt hfin).ne
  have hsum_enn : auudCount μ S ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)), auudCount μ (P j) := by
    have hbiU : (⋃ j ∈ (Finset.univ : Finset (Fin n)), P j) = S := by simpa using hU
    exact hbiU ▸ auudCount_biUnion_le μ Finset.univ P
  have hsum_real : ρ ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)), (auudCount μ (P j)).toReal := by
    have hmono := ENNReal.toReal_mono
      (ENNReal.sum_lt_top.mpr fun j _ ↦ (hPj_netop j).lt_top).ne hsum_enn
    rwa [ENNReal.toReal_sum (fun j _ ↦ hPj_netop j)] at hmono
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  obtain ⟨j, hj_ge⟩ : ∃ j : Fin n, ρ / (n : ℝ) ≤ (auudCount μ (P j)).toReal := by
    by_contra hall
    push Not at hall
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
    have hlt_sum := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin n))
      fun j _ ↦ hall j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ ρ hn_real_pos.ne'] at hlt_sum
    exact (hsum_real.trans_lt hlt_sum).false
  have hj_real_pos : 0 < (auudCount μ (P j)).toReal := (div_pos hρ_pos hn_real_pos).trans_le hj_ge
  have hj_pos : 0 < auudCount μ (P j) := by
    by_contra h0
    simp [nonpos_iff_eq_zero.mp (not_lt.mp h0)] at hj_real_pos
  have hμH_real_pos : 0 < (μ H).toReal := ENNReal.toReal_pos hH.measure_ne_zero hH.measure_ne_top
  have h1d_pos : 0 < 1 + δ := by linarith
  have hr_lt_enn : ENNReal.ofReal ((μ H).toReal / (1 + δ)) < μ H := by
    conv_rhs => rw [← ENNReal.ofReal_toReal hH.measure_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hμH_real_pos).mpr (div_lt_self hμH_real_pos (by linarith))
  obtain ⟨Hc, hHc_sub, hHc_comp, hHc_gt⟩ := exists_isCompact_subset_measure_lt hH hr_lt_enn
  have hHc_pos : 0 < μ Hc := pos_of_gt hHc_gt
  have hHc_netop : μ Hc ≠ ⊤ := hHc_comp.measure_lt_top.ne
  have hHc_real_gt : (μ H).toReal / (1 + δ) ≤ (μ Hc).toReal := by
    have hmono := ENNReal.toReal_mono hHc_netop hHc_gt.le
    rwa [ENNReal.toReal_ofReal (div_pos hμH_real_pos h1d_pos).le] at hmono
  have hHc_real_pos : 0 < (μ Hc).toReal := ENNReal.toReal_pos hHc_pos.ne' hHc_netop
  have hpack_c : (P j - P j) ∩ (Hc - Hc) ⊆ {0} :=
    (Set.inter_subset_inter_right _ (Set.sub_subset_sub hHc_sub hHc_sub)).trans (hpack j).le
  obtain ⟨B, hB_card, hB_univ, hK_comp, _⟩ :=
    exists_finset_add_sub_add_sub_eq_univ_of_packing_subset hj_pos (hPj_netop j).lt_top hHc_comp
      hHc_pos hpack_c
  let K : Set G := (B : Set G) + (Hc - Hc)
  have hK_sub : K ⊆ (B : Set G) + (H - H) :=
    Set.add_subset_add_left (Set.sub_subset_sub hHc_sub hHc_sub)
  have hSK_univ : (S - S) + K = Set.univ :=
    Set.eq_univ_of_subset (Set.add_subset_add_right
      (Set.sub_subset_sub (hPj_sub j) (hPj_sub j))) (add_comm (P j - P j) K ▸ hB_univ)
  have hQ : IsPrecompactOpen (H - H) := hH.sub hH
  have hBHH_enn : μ ((B : Set G) + (H - H)) ≤ (B.card : ℝ≥0∞) * μ (H - H) := by
    have hcov : (B : Set G) + (H - H) ⊆ ⋃ b ∈ B, b +ᵥ (H - H) := by
      rintro _ ⟨b, hb, q, hq, rfl⟩; exact Set.mem_iUnion₂.mpr ⟨b, hb, q, hq, rfl⟩
    calc
      μ ((B : Set G) + (H - H)) ≤ μ (⋃ b ∈ B, b +ᵥ (H - H)) := measure_mono hcov
      _ ≤ ∑ b ∈ B, μ (b +ᵥ (H - H)) := measure_biUnion_finset_le B (fun b ↦ b +ᵥ (H - H))
      _ = (B.card : ℝ≥0∞) * μ (H - H) := by simp [measure_vadd]
  have hprod_B_netop : (B.card : ℝ≥0∞) * μ (H - H) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hQ.measure_ne_top
  have hBHH_real_le_card :
      (μ ((B : Set G) + (H - H))).toReal ≤ (B.card : ℝ) * (μ (H - H)).toReal := by
    have hmono := ENNReal.toReal_mono hprod_B_netop hBHH_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hmono
  have hB_card_real : (B.card : ℝ) ≤ 1 / ((auudCount μ (P j)).toReal * (μ Hc).toReal) := by
    have hfl := (Nat.cast_le.mpr hB_card).trans
      (Nat.floor_le (show 0 ≤ 1 / (auudCount μ (P j) * μ Hc).toReal by positivity))
    rwa [ENNReal.toReal_mul] at hfl
  have hinv_rhoj : 1 / (auudCount μ (P j)).toReal ≤ (1 + δ) * (μ (H - H)).toReal := by
    calc
      1 / (auudCount μ (P j)).toReal ≤ 1 / (ρ / (n : ℝ)) :=
        one_div_le_one_div_of_le (div_pos hρ_pos hn_real_pos) hj_ge
      _ = (n : ℝ) / ρ := one_div_div ρ (n : ℝ)
      _ ≤ ((1 + δ) * ρ * (μ (H - H)).toReal) / ρ :=
        div_le_div_of_nonneg_right hn_bound hρ_pos.le
      _ = (1 + δ) * (μ (H - H)).toReal := by field_simp [hρ_pos.ne']
  have hinv_Hc : 1 / (μ Hc).toReal ≤ (1 + δ) / (μ H).toReal := by
    calc
      1 / (μ Hc).toReal ≤ 1 / ((μ H).toReal / (1 + δ)) :=
        one_div_le_one_div_of_le (div_pos hμH_real_pos h1d_pos) hHc_real_gt
      _ = (1 + δ) / (μ H).toReal := one_div_div (μ H).toReal (1 + δ)
  have hBHH_bound : (μ ((B : Set G) + (H - H))).toReal ≤
      (1 + ε) * (μ (H - H)).toReal ^ 2 / (μ H).toReal := by
    calc
      (μ ((B : Set G) + (H - H))).toReal ≤ (B.card : ℝ) * (μ (H - H)).toReal := hBHH_real_le_card
      _ ≤ (1 / ((auudCount μ (P j)).toReal * (μ Hc).toReal)) * (μ (H - H)).toReal := by gcongr
      _ = (1 / (auudCount μ (P j)).toReal) * (1 / (μ Hc).toReal) * (μ (H - H)).toReal := by ring
      _ ≤ ((1 + δ) * (μ (H - H)).toReal) * ((1 + δ) / (μ H).toReal) * (μ (H - H)).toReal := by
        gcongr
      _ = ((1 + δ) * (1 + δ)) * (μ (H - H)).toReal ^ 2 / (μ H).toReal := by ring
      _ ≤ (1 + ε) * (μ (H - H)).toReal ^ 2 / (μ H).toReal := by gcongr
  have hK_bound : (μ K).toReal ≤ (1 + ε) * (μ (H - H)).toReal ^ 2 / (μ H).toReal :=
    (ENNReal.toReal_mono (hBHH_enn.trans_lt hprod_B_netop.lt_top).ne
      (measure_mono hK_sub)).trans hBHH_bound
  exact ⟨H, K, B, hH, hK_comp, hSK_univ, hK_sub, hK_bound, hBHH_bound⟩

end StrongFurstenbergLCA

/-! ### Sharpness, erratum counterexample, and lattice non-vacuity witnesses on $\mathbb{R}$ -/

section RealWitnessesAndCounterexamples

/-- On $(\mathbb{R}, \lambda)$, the set $S = \{1 / n : n \in \mathbb{N},\, n \ge 1\}$ has
$\overline{D}^{\#}(S) = \infty$, while its difference set $S - S \subseteq [-1, 1]$ is not compactly
syndetic, demonstrating that the finiteness hypothesis $\overline{D}^{\#}(S) < \infty$ cannot be
omitted. -/
theorem auudCount_inv_nat_eq_top_and_not_syndetic :
    auudCount volume {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ)⁻¹} = ⊤ ∧
      ¬ IsCompactAddSyndetic
        ({x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ)⁻¹} -
          {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ)⁻¹}) := by
  let S : Set ℝ := {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ)⁻¹}
  change auudCount volume S = ⊤ ∧ ¬ IsCompactAddSyndetic (S - S)
  refine ⟨?_, ?_⟩
  · rw [auudCount_def, auud_def, eq_top_iff]
    refine le_iInf fun C ↦ le_iInf fun hC ↦ le_iInf fun hCne ↦ ?_
    let V : Set ℝ := Set.Ioo (-1 : ℝ) 2
    have hV : IsPrecompactOpen V := isPrecompactOpen_Ioo (by norm_num)
    let f : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)⁻¹
    have hf_inj : Function.Injective f := fun _ _ hkm ↦
      Nat.succ.inj (Nat.cast_injective (inv_injective hkm))
    have hf_mem : ∀ k : ℕ, f k ∈ V ∩ S := fun k ↦ by
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hinv_le1 : f k ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
      exact ⟨⟨by linarith [inv_pos.mpr hk_pos], by linarith⟩, ⟨k + 1, Nat.succ_pos k, rfl⟩⟩
    have htop_div : (Measure.count.restrict S) V / volume (C + V) = ⊤ := by
      rw [Measure.restrict_apply hV.measurableSet,
        Measure.count_apply_infinite (Set.infinite_of_injective_forall_mem hf_inj hf_mem),
        ENNReal.top_div_of_ne_top (hV.measure_add_ne_top hC hCne)]
    exact htop_div ▸ le_iSup_of_le V (le_iSup (fun _ ↦ _ / volume (C + V)) hV)
  · intro hsynd
    obtain ⟨K, hK, huniv⟩ := isCompactAddSyndetic_iff_exists_isCompact_add_eq_univ.mp hsynd
    have hS_sub : S ⊆ Set.Icc (0 : ℝ) 1 := by
      rintro _ ⟨n, hn, rfl⟩
      exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hn)⟩
    have hSS_sub : S - S ⊆ Set.Icc (-1 : ℝ) 1 := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact ⟨by linarith [(hS_sub ha).1, (hS_sub hb).2], by linarith [(hS_sub ha).2, (hS_sub hb).1]⟩
    obtain ⟨M, hM⟩ := (isCompact_Icc.add hK).bddAbove
    linarith [hM (Set.add_subset_add_right hSS_sub (huniv ▸ Set.mem_univ (M + 1)))]

/-- For every $c > 0$, the scaled integer lattice $c \mathbb{Z} = \{c z : z \in \mathbb{Z}\}
\subseteq \mathbb{R}$ has counting-measure asymptotic uniform upper density
$\overline{D}^{\#}(c \mathbb{Z}) = 1 / c$ with respect to Lebesgue measure. -/
theorem auudCount_mul_intRange_real_eq {c : ℝ} (hc : 0 < c) :
    auudCount volume {x : ℝ | ∃ z : ℤ, x = c * (z : ℝ)} = ENNReal.ofReal (1 / c) := by
  let Λ : Set ℝ := {x : ℝ | ∃ z : ℤ, x = c * (z : ℝ)}
  change auudCount volume Λ = ENNReal.ofReal (1 / c)
  rw [auudCount_def]
  apply le_antisymm
  · let C₀ : Set ℝ := Set.Icc (0 : ℝ) c
    have hC₀_comp : IsCompact C₀ := isCompact_Icc
    have hC₀_ne : C₀.Nonempty := ⟨0, le_rfl, hc.le⟩
    refine auud_le_of_isCompact_nonempty hC₀_comp hC₀_ne fun V hV ↦ ?_
    have hdisj_all : Set.PairwiseDisjoint Λ (fun x ↦ x +ᵥ Set.Ioo (0 : ℝ) c) := by
      rintro x₁ ⟨z₁, rfl⟩ x₂ ⟨z₂, rfl⟩ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hy_eq⟩
      change c * (z₂ : ℝ) + t₂ = c * (z₁ : ℝ) + t₁ at hy_eq
      rcases lt_or_gt_of_ne (fun h : z₁ = z₂ ↦ hne (by rw [h])) with hlt | hgt
      · nlinarith [show (z₁ : ℝ) + 1 ≤ (z₂ : ℝ) by exact_mod_cast Int.add_one_le_iff.mpr hlt,
          ht₁.2, ht₂.1]
      · nlinarith [show (z₂ : ℝ) + 1 ≤ (z₁ : ℝ) by exact_mod_cast Int.add_one_le_iff.mpr hgt,
          ht₁.1, ht₂.2]
    have hcard_mul_le : ∀ F : Finset ℝ, (F : Set ℝ) ⊆ V ∩ Λ →
        (F.card : ℝ≥0∞) * ENNReal.ofReal c ≤ volume (C₀ + V) := by
      intro F hF
      have hsub_CV : (⋃ x ∈ F, x +ᵥ Set.Ioo (0 : ℝ) c) ⊆ C₀ + V := by
        intro y hy
        rcases Set.mem_iUnion₂.mp hy with ⟨x, hxF, t, ht, rfl⟩
        exact ⟨t, Set.Ioo_subset_Icc_self ht, x, (hF hxF).1, add_comm t x⟩
      have hmeasF : ∀ x ∈ F, MeasurableSet (x +ᵥ Set.Ioo (0 : ℝ) c) := fun x _ ↦
        measurableSet_vadd_of_measurableSet x measurableSet_Ioo
      calc
        (F.card : ℝ≥0∞) * ENNReal.ofReal c = ∑ x ∈ F, volume (x +ᵥ Set.Ioo (0 : ℝ) c) := by
          simp [measure_vadd, Real.volume_Ioo]
        _ = volume (⋃ x ∈ F, x +ᵥ Set.Ioo (0 : ℝ) c) :=
          (measure_biUnion_finset (hdisj_all.subset fun x hx ↦ (hF hx).2) hmeasF).symm
        _ ≤ volume (C₀ + V) := measure_mono hsub_CV
    have hCV_lt_top : volume (C₀ + V) < ⊤ := hV.measure_add_lt_top hC₀_comp hC₀_ne
    have hofc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
    have hfin_VΛ : (V ∩ Λ).Finite := by
      by_contra hinf
      change (V ∩ Λ).Infinite at hinf
      let N : ℕ := Nat.floor ((volume (C₀ + V) / ENNReal.ofReal c).toReal) + 1
      obtain ⟨F, hF_sub, hF_card⟩ := hinf.exists_subset_card_eq N
      have hle_div : (F.card : ℝ≥0∞) ≤ volume (C₀ + V) / ENNReal.ofReal c :=
        (ENNReal.le_div_iff_mul_le (Or.inl hofc_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
          (hcard_mul_le F hF_sub)
      have hreal : (N : ℝ) ≤ (volume (C₀ + V) / ENNReal.ofReal c).toReal := by
        rw [← hF_card]
        simpa using ENNReal.toReal_mono (ENNReal.div_ne_top hCV_lt_top.ne hofc_ne0) hle_div
      exact (hreal.trans_lt (by dsimp [N]; push_cast; exact Nat.lt_floor_add_one _)).false
    rw [Measure.restrict_apply hV.measurableSet, Measure.count_apply_finite _ hfin_VΛ]
    refine (ENNReal.div_le_iff_le_mul (Or.inl (hV.measure_add_ne_zero hC₀_comp hC₀_ne))
      (Or.inl hCV_lt_top.ne)).mpr ?_
    calc
      (hfin_VΛ.toFinset.card : ℝ≥0∞) =
          ((hfin_VΛ.toFinset.card : ℝ≥0∞) * ENNReal.ofReal c) * (ENNReal.ofReal c)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hofc_ne0 ENNReal.ofReal_ne_top, mul_one]
      _ ≤ volume (C₀ + V) * (ENNReal.ofReal c)⁻¹ :=
        mul_le_mul_left (hcard_mul_le hfin_VΛ.toFinset (by simp)) _
      _ = ENNReal.ofReal (1 / c) * volume (C₀ + V) := by
        rw [mul_comm, ← one_div, ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_one, one_div]
  · refine le_auud_of_forall_isCompact_nonempty fun C hC hCne ↦ le_of_forall_lt fun r hr ↦ ?_
    obtain ⟨M, hM_pos, hC_sub⟩ := exists_subset_Icc_neg_pos_of_isCompact hC
    rcases eq_or_ne r 0 with rfl | hr0
    · let V₁ : Set ℝ := Set.Ioo (-1 : ℝ) 1
      have hV₁ : IsPrecompactOpen V₁ := isPrecompactOpen_Ioo (by norm_num)
      have hnum_ne0 : (Measure.count.restrict Λ) V₁ ≠ 0 := by
        rw [Measure.restrict_apply hV₁.measurableSet]
        exact Measure.count_ne_zero ⟨0, ⟨by norm_num, by norm_num⟩, ⟨0, by simp⟩⟩
      exact (ENNReal.div_pos hnum_ne0 (hV₁.measure_add_ne_top hC hCne)).trans_le
        (le_iSup_of_le V₁ (le_iSup (fun _ ↦ _ / volume (C + V₁)) hV₁))
    · have hr_netop : r ≠ ⊤ := (hr.trans ENNReal.ofReal_lt_top).ne
      have hr_lt : r.toReal < 1 / c := by
        have hlt := (ENNReal.toReal_lt_toReal hr_netop ENNReal.ofReal_ne_top).mpr hr
        rwa [ENNReal.toReal_ofReal (by positivity)] at hlt
      have hgap : 0 < 1 - r.toReal * c := by linarith [(lt_div_iff₀ hc).mp hr_lt]
      let N : ℕ := Nat.floor (r.toReal * (2 * M + 2) / (1 - r.toReal * c)) + 1
      let V : Set ℝ := Set.Ioo (-1 : ℝ) ((N : ℝ) * c + 1)
      have hV : IsPrecompactOpen V :=
        isPrecompactOpen_Ioo (by linarith [show 0 < (N : ℝ) * c by positivity])
      let φ : Fin N → ℝ := fun k ↦ c * (k.1 : ℝ)
      have hφ_inj : Function.Injective φ := fun i j hij ↦
        Fin.ext (Nat.cast_injective (mul_left_cancel₀ hc.ne' hij))
      let imgN : Finset ℝ := Finset.univ.image φ
      have himg_sub : (imgN : Set ℝ) ⊆ V ∩ Λ := by
        rintro x hx
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨k, _, rfl⟩
        have hk_lt : (k.1 : ℝ) < (N : ℝ) := by exact_mod_cast k.2
        exact ⟨⟨by linarith [show 0 ≤ c * (k.1 : ℝ) by positivity], by nlinarith⟩,
          ⟨(k.1 : ℤ), by simp [φ]⟩⟩
      have hcount_ge : (N : ℝ≥0∞) ≤ (Measure.count.restrict Λ) V := by
        rw [Measure.restrict_apply hV.measurableSet]
        calc
          (N : ℝ≥0∞) = (imgN.card : ℝ≥0∞) := by
            rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
          _ = Measure.count (imgN : Set ℝ) := (Measure.count_apply_finset imgN).symm
          _ ≤ Measure.count (V ∩ Λ) := measure_mono himg_sub
      have hCV_sub : C + V ⊆ Set.Ioo (-M - 1) (M + (N : ℝ) * c + 1) := by
        rintro _ ⟨x, hx, v, hv, rfl⟩
        exact ⟨by linarith [(hC_sub hx).1, hv.1], by linarith [(hC_sub hx).2, hv.2]⟩
      have hden_le : volume (C + V) ≤ ENNReal.ofReal ((N : ℝ) * c + 2 * M + 2) := by
        calc
          volume (C + V) ≤ volume (Set.Ioo (-M - 1) (M + (N : ℝ) * c + 1)) := measure_mono hCV_sub
          _ = ENNReal.ofReal ((N : ℝ) * c + 2 * M + 2) := by rw [Real.volume_Ioo]; ring_nf
      have hden_pos : 0 < (N : ℝ) * c + 2 * M + 2 := by positivity
      have hfrac_gt : r.toReal < (N : ℝ) / ((N : ℝ) * c + 2 * M + 2) := by
        rw [lt_div_iff₀ hden_pos]
        have hN_gt : r.toReal * (2 * M + 2) / (1 - r.toReal * c) < (N : ℝ) := by
          dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
        nlinarith [ENNReal.toReal_pos hr0 hr_netop, (div_lt_iff₀ hgap).mp hN_gt]
      have henn_gt : r < (N : ℝ≥0∞) / ENNReal.ofReal ((N : ℝ) * c + 2 * M + 2) := by
        rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_div_of_pos hden_pos,
          ← ENNReal.ofReal_toReal hr_netop]
        exact (ENNReal.ofReal_lt_ofReal_iff
          (div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hden_pos)).mpr hfrac_gt
      exact (henn_gt.trans_le (ENNReal.div_le_div hcount_ge hden_le)).trans_le
        (le_iSup_of_le V (le_iSup (fun _ ↦ _ / volume (C + V)) hV))

/-- On $(\mathbb{R}, \lambda)$, the integer lattice $\mathbb{Z} \subseteq \mathbb{R}$ has
counting-measure asymptotic uniform upper density $\overline{D}^{\#}(\mathbb{Z}) = 1$, providing a
canonical non-vacuity witness with $0 < \overline{D}^{\#}(\mathbb{Z}) < \infty$. -/
theorem auudCount_intRange_real_eq_one :
    auudCount volume (Set.range (Int.cast : ℤ → ℝ)) = 1 := by
  have hset : Set.range (Int.cast : ℤ → ℝ) = {x : ℝ | ∃ z : ℤ, x = 1 * (z : ℝ)} := by
    ext x; simp [eq_comm]
  rw [hset, auudCount_mul_intRange_real_eq zero_lt_one]
  simp

/-- Counterexample on $(\mathbb{R}, \lambda)$ to the printed witness-measure expression
$(1 + \varepsilon) \mu(H - H) / \mu(H)$: for $S = 100 \mathbb{Z}$, $\varepsilon = 1 / 2$, and
$H = (-500, 500) \in \mathcal{B}_0$, we have $0 < \overline{D}^{\#}(S) = 1 / 100 < \infty$ and
$(1 + \varepsilon) \lambda(H - H) / \lambda(H) = 3$, whereas every compact set $K \subseteq
\mathbb{R}$ satisfying $(S - S) + K = \mathbb{R}$ has $\lambda(K) \ge 100$. -/
theorem rem_Ksize_printed_bound_counterexample :
    0 < auudCount volume {x : ℝ | ∃ z : ℤ, x = 100 * (z : ℝ)} ∧
      auudCount volume {x : ℝ | ∃ z : ℤ, x = 100 * (z : ℝ)} < ⊤ ∧
      IsPrecompactOpen (Set.Ioo (-500 : ℝ) 500) ∧
      (1 + (1 / 2 : ℝ)) *
          (volume (Set.Ioo (-500 : ℝ) 500 - Set.Ioo (-500 : ℝ) 500)).toReal /
          (volume (Set.Ioo (-500 : ℝ) 500)).toReal = 3 ∧
      ∀ K : Set ℝ, IsCompact K →
        ({x : ℝ | ∃ z : ℤ, x = 100 * (z : ℝ)} -
          {x : ℝ | ∃ z : ℤ, x = 100 * (z : ℝ)}) + K = Set.univ →
        100 ≤ (volume K).toReal := by
  let S : Set ℝ := {x : ℝ | ∃ z : ℤ, x = 100 * (z : ℝ)}
  let H : Set ℝ := Set.Ioo (-500 : ℝ) 500
  have hS_dens : auudCount volume S = ENNReal.ofReal (1 / 100) :=
    auudCount_mul_intRange_real_eq (by norm_num : (0 : ℝ) < 100)
  have hHH_eq : H - H = Set.Ioo (-1000 : ℝ) 1000 := by
    ext x
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
    · intro hx
      refine ⟨x / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        -(x / 2), ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      change x / 2 - -(x / 2) = x; ring
  have hratio : (1 + (1 / 2 : ℝ)) * (volume (H - H)).toReal / (volume H).toReal = 3 := by
    rw [hHH_eq]; dsimp [H]; rw [Real.volume_Ioo, Real.volume_Ioo]; norm_num
  refine ⟨hS_dens ▸ ENNReal.ofReal_pos.mpr (by norm_num), hS_dens ▸ ENNReal.ofReal_lt_top,
    isPrecompactOpen_Ioo (by norm_num), hratio, fun K hK huniv ↦ ?_⟩
  let I : ℤ → Set ℝ := fun z ↦ Set.Ico (100 * (z : ℝ)) (100 * ((z : ℝ) + 1))
  have hcov : Set.Ico (0 : ℝ) 100 ⊆ ⋃ z : ℤ, (-100 * (z : ℝ)) +ᵥ (K ∩ I z) := by
    intro y hy
    rcases (huniv ▸ Set.mem_univ y : y ∈ (S - S) + K) with
      ⟨_, ⟨_, ⟨z₁, rfl⟩, _, ⟨z₂, rfl⟩, rfl⟩, k, hk, hk_eq⟩
    change (100 * (z₁ : ℝ) - 100 * (z₂ : ℝ)) + k = y at hk_eq
    let z : ℤ := z₂ - z₁
    have hk_val : k = 100 * (z : ℝ) + y := by dsimp [z]; push_cast; linarith
    refine Set.mem_iUnion.mpr ⟨z, k, ⟨hk, ?_⟩, ?_⟩
    · rw [hk_val]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · change -100 * (z : ℝ) + k = y; linarith
  have hdisj_I : Pairwise (fun z₁ z₂ : ℤ ↦ Disjoint (K ∩ I z₁) (K ∩ I z₂)) := by
    intro z₁ z₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨_, hx₁⟩ ⟨_, hx₂⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [show (z₁ : ℝ) + 1 ≤ (z₂ : ℝ) by exact_mod_cast Int.add_one_le_iff.mpr hlt,
        hx₁.2, hx₂.1]
    · linarith [show (z₂ : ℝ) + 1 ≤ (z₁ : ℝ) by exact_mod_cast Int.add_one_le_iff.mpr hgt,
        hx₁.1, hx₂.2]
  have hmeas_KI : ∀ z : ℤ, MeasurableSet (K ∩ I z) := fun _ ↦
    hK.isClosed.measurableSet.inter measurableSet_Ico
  have h100_le : ENNReal.ofReal 100 ≤ volume K := by
    calc
      ENNReal.ofReal 100 = volume (Set.Ico (0 : ℝ) 100) := by simp [Real.volume_Ico]
      _ ≤ volume (⋃ z : ℤ, (-100 * (z : ℝ)) +ᵥ (K ∩ I z)) := measure_mono hcov
      _ ≤ ∑' z : ℤ, volume ((-100 * (z : ℝ)) +ᵥ (K ∩ I z)) := measure_iUnion_le _
      _ = ∑' z : ℤ, volume (K ∩ I z) := by simp [measure_vadd]
      _ = volume (⋃ z : ℤ, K ∩ I z) := (measure_iUnion hdisj_I hmeas_KI).symm
      _ ≤ volume K := measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
  have hreal := ENNReal.toReal_mono hK.measure_lt_top.ne h100_le
  rwa [ENNReal.toReal_ofReal (by norm_num)] at hreal

end RealWitnessesAndCounterexamples

end Papers.arxiv_2309_06088
