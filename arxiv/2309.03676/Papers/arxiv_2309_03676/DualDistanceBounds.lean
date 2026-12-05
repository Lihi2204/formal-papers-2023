module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anina Gruica, Benjamin Jany, and Alberto Ravagnani, "LRCs: Duality, LP Bounds, and Field Size",
arXiv:2309.03676 (v1), https://arxiv.org/abs/2309.03676. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2309_03676.Defs
public import Papers.arxiv_2309_03676.RefinedWeightDuality

import TauCeti.InformationTheory.Coding.Elementary.Basic

/-!
# Field-Size Support-Weight Bounds and Dual-Distance Bounds for LRCs

This module formalizes the first part of Section 5 (`\label{sec:fieldsize}`, lines 979–1062) of
Gruica, Jany, and Ravagnani, *"LRCs: Duality, LP Bounds, and Field Size"* (`arXiv:2309.03676v1`),
covering:

* **Proposition 5.1**: for any nonzero linear code
  $\mathcal{C} \le \mathbb{F}_q^n$ of dimension $k$ and minimum distance $d$, and any coordinate
  subset $S \subseteq [n]$ with $|S| \le k - 1$ and $\mathcal{C}(S, [n]) \ne \emptyset$, there
  exists a codeword $x \in \mathcal{C}(S, [n])$ with
  $$w_{\mathrm{H}}(x) \le n - k + |S| - \frac{d - q}{q}.$$
* **Corollary 5.2**: for any linear code
  $\mathcal{C} \le \mathbb{F}_q^n$ of dimension $k \ge 2$ and minimum distance $d$,
  $$d \le n - k + 1 - \frac{d - q}{q},$$
  improving the Singleton bound when $d \ge q$ and implying $d \le q$ for every linear MDS code of
  dimension $k \ge 2$.
* **Example 5.3**: for the binary $[7, 3, 4]$ simplex code
  (`simplexCode`), every $2$-element subset $S \subseteq [7]$ has
  $\mathcal{C}(S, [7]) \ne \emptyset$ with every codeword in $\mathcal{C}(S, [7])$ of weight $4$,
  whereas $d_2(\mathcal{C}) = 6 > 7 - 3 + 2 - (4 - 2) / 2 = 5$, showing that Proposition 5.1 does
  not in general bound the $|S|$-th generalized Hamming weight when $|S| \ge 2$.
* **Corollary 5.4**: for any nonzero linear code $\mathcal{C} \le \mathbb{F}_q^n$ of locality
  $r \ge 1$ and codimension $n - k \ge 2$, the dual distance $d^\perp = d(\mathcal{C}^\perp)$
  satisfies $d^\perp \le r + 1$ and
  $$d^\perp - 1 + \frac{d^\perp - q}{q} \le n - (d - 2) - \left\lceil \frac{k}{r} \right\rceil.$$

## Main declarations

* `Papers.arxiv_2309_03676.ne_zero_of_mem_supportBoundedSet`,
  `Papers.arxiv_2309_03676.exists_ne_zero_hammingNorm_le_of_supportBoundedSet_nonempty`,
  `Papers.arxiv_2309_03676.exists_hammingNorm_le_of_supportBoundedSet_nonempty`:
  Proposition 5.1.
* `Papers.arxiv_2309_03676.hammingMinDist_le_sharper_singleton_bound`,
  `Papers.arxiv_2309_03676.sharper_singleton_bound_le_singleton_bound_of_card_field_le`,
  `Papers.arxiv_2309_03676.hammingMinDist_le_card_field_of_isMDS`:
  Corollary 5.2 and its MDS consequence (line 1022).
* `Papers.arxiv_2309_03676.repCode3`, `Papers.arxiv_2309_03676.finrank_repCode3`,
  `Papers.arxiv_2309_03676.hammingMinDist_repCode3`,
  `Papers.arxiv_2309_03676.repCode3_counterexample_sharper_singleton_bound`:
  $k = 1$ counterexample to Corollary 5.2 (`[3, 1, 3]` binary repetition code).
* `Papers.arxiv_2309_03676.forall_card_two_exists_mem_supportBoundedSet_simplexCode`,
  `Papers.arxiv_2309_03676.generalizedHammingWeight_simplexCode_two`,
  `Papers.arxiv_2309_03676.generalizedHammingWeight_simplexCode_two_gt_weight_bound`,
  `Papers.arxiv_2309_03676.weight_bound_lt_generalizedHammingWeight_simplexCode_two`:
  Example 5.3.
* `Papers.arxiv_2309_03676.dual_hammingMinDist_le_add_one_of_hasLocality`,
  `Papers.arxiv_2309_03676.dual_hammingMinDist_bound_of_hasLocality`,
  `Papers.arxiv_2309_03676.dual_hammingMinDist_bound_nonvacuous_simplexCode`:
  Corollary 5.4 (lines 1043–1061) and its non-vacuity witness on `simplexCode`.
* `Papers.arxiv_2309_03676.parityCode3`, `Papers.arxiv_2309_03676.finrank_parityCode3`,
  `Papers.arxiv_2309_03676.hammingMinDist_parityCode3`,
  `Papers.arxiv_2309_03676.dual_hammingMinDist_parityCode3`,
  `Papers.arxiv_2309_03676.hasLocality_parityCode3`,
  `Papers.arxiv_2309_03676.not_hasLocality_parityCode3_one`,
  `Papers.arxiv_2309_03676.parityCode3_counterexample_dual_hammingMinDist_bound`:
  $n - k = 1$ counterexample to Corollary 5.4 (`[3, 2, 2]` binary parity-check code).

## Source correspondence

* `GJR.tex`, Section 5 (`\label{sec:fieldsize}`, lines 979–1062):
  * Proposition 5.1 (`\label{prop:weightbound}`, lines 993–1012):
    `exists_hammingNorm_le_of_supportBoundedSet_nonempty`,
    `exists_ne_zero_hammingNorm_le_of_supportBoundedSet_nonempty`.
  * Corollary 5.2 (`\label{cor:sharperSinglbound}`, lines 1017–1022):
    `hammingMinDist_le_sharper_singleton_bound`, `hammingMinDist_le_card_field_of_isMDS`.
  * Example 5.3 (`\label{ex:simplex}`, lines 1030–1039):
    `forall_card_two_exists_mem_supportBoundedSet_simplexCode`,
    `generalizedHammingWeight_simplexCode_two`,
    `generalizedHammingWeight_simplexCode_two_gt_weight_bound`.
  * Corollary 5.4 (lines 1043–1061):
    `dual_hammingMinDist_le_add_one_of_hasLocality`,
    `dual_hammingMinDist_bound_of_hasLocality`,
    `dual_hammingMinDist_bound_nonvacuous_simplexCode`.

## Formalization Notes

* In Corollary 5.2 (`\label{cor:sharperSinglbound}`, lines 1017–1020), the proof applies
  Proposition 5.1 to a singleton set $S$ of cardinality $1$, which requires $1 = |S| \le k - 1$,
  i.e., $k \ge 2$. For $k = 1$, the non-degenerate, non-trivial $[3, 1, 3]$ binary repetition code
  (`repCode3`) has $d = 3 > 3 - 1 + 1 - (3 - 2) / 2 = 5 / 2$ (and is an MDS code with
  $d = 3 > 2 = q$); see `repCode3_counterexample_sharper_singleton_bound`.
* In Corollary 5.4 (lines 1043–1061), the proof applies Corollary 5.2 to the dual code
  $\mathcal{C}^\perp$ (line 1052), which has dimension $n - k$ and therefore requires
  $\dim(\mathcal{C}^\perp) = n - k \ge 2$ rather than the stated hypothesis $k \ge 2$ (line 1046).
  When $n - k = 1$ and $k \ge 2$, the non-degenerate, non-trivial $[3, 2, 2]$ binary parity-check
  code (`parityCode3`) has $k = 2 \ge 2$, $d = 2$, locality $r = 2$, and dual distance
  $d^\perp = 3$, giving $d^\perp - 1 + (d^\perp - q) / q = 5 / 2 > 2 =
  n - (d - 2) - \lceil k / r \rceil$; see `parityCode3_counterexample_dual_hammingMinDist_bound`.
-/

public section

open TauCeti
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)
open scoped Matrix

namespace Papers.arxiv_2309_03676

/-! ### 1. Proposition 5.1: Refined-Support Weight Upper Bound -/

section WeightBound

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]

/-- Every codeword `x ∈ supportBoundedSet C S T` is nonzero whenever `S` is nonempty. -/
theorem ne_zero_of_mem_supportBoundedSet {C : LinearCode F ι} {S T : Finset ι} {x : ι → F}
    (hx : x ∈ supportBoundedSet C S T) (hS : S.Nonempty) :
    x ≠ 0 := by
  obtain ⟨_, hSx, _⟩ := mem_supportBoundedSet.mp hx
  obtain ⟨i, hiS⟩ := hS
  intro hx0
  have hxi : x i ≠ 0 := mem_wordSupport.mp (hSx hiS)
  exact hxi (by simp [hx0])

omit [Fintype F] [Fintype ι] [DecidableEq F] in
/-- If `C : LinearCode F ι` and `A : Finset ι` has `A.card < Module.finrank F C`, then there exists
a nonzero codeword `y ∈ C` vanishing on `A`. -/
private lemma exists_ne_zero_mem_and_eq_zero_on [Finite ι] {C : LinearCode F ι} {A : Finset ι}
    (hA : A.card < Module.finrank F C) :
    ∃ y ∈ C, y ≠ 0 ∧ ∀ i ∈ A, y i = 0 := by
  let _ := Fintype.ofFinite ι
  let φ : C →ₗ[F] (↥A → F) :=
    (LinearMap.funLeft F F (Subtype.val : ↥A → ι)).comp C.subtype
  have hrn := φ.finrank_range_add_finrank_ker
  have hrange : Module.finrank F (LinearMap.range φ) ≤ A.card := by
    refine (Submodule.finrank_le (LinearMap.range φ)).trans ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hker_pos : 0 < Module.finrank F (LinearMap.ker φ) := by omega
  obtain ⟨v, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  refine ⟨v.1.1, v.1.2, ?_, fun i hiA ↦ ?_⟩
  · intro hy0
    apply hv0
    ext1
    exact Subtype.ext hy0
  · exact congrFun (LinearMap.mem_ker.mp v.2) ⟨i, hiA⟩

/-- **Proposition 5.1 (`\label{prop:weightbound}`, nonempty-support form)**: Let
$\mathcal{C} \le \mathbb{F}_q^n$ be a linear code of dimension $k$ and minimum distance $d$, and let
$S \subseteq [n]$ be a nonempty coordinate subset with $|S| \le k - 1$. If
$\mathcal{C}(S, [n]) \ne \emptyset$, then there exists a nonzero codeword
$x \in \mathcal{C}(S, [n])$ such that
$$w_{\mathrm{H}}(x) \le n - k + |S| - \frac{d - q}{q}.$$ -/
theorem exists_ne_zero_hammingNorm_le_of_supportBoundedSet_nonempty {C : LinearCode F ι}
    {S : Finset ι} (hS_ne : S.Nonempty) (hS : S.card ≤ Module.finrank F C - 1)
    (hne : (supportBoundedSet C S Finset.univ).Nonempty) :
    ∃ x ∈ supportBoundedSet C S Finset.univ, x ≠ 0 ∧
      (hammingNorm x : ℝ) ≤
        (Fintype.card ι : ℝ) - (Module.finrank F C : ℝ) + (S.card : ℝ) -
          (((C : Set (ι → F)).hammingMinDist : ℝ) - (Fintype.card F : ℝ)) /
            (Fintype.card F : ℝ) := by
  classical
  obtain ⟨x, hx_mem, hx_min⟩ :=
    Finset.exists_min_image (supportBoundedSet C S Finset.univ) hammingNorm hne
  have hx0 : x ≠ 0 := ne_zero_of_mem_supportBoundedSet hx_mem hS_ne
  obtain ⟨hxC, hST, _⟩ := mem_supportBoundedSet.mp hx_mem
  let T : Finset ι := wordSupport x
  let t : ℕ := hammingNorm x
  let s : ℕ := S.card
  let k : ℕ := Module.finrank F C
  let n : ℕ := Fintype.card ι
  let d : ℕ := (C : Set (ι → F)).hammingMinDist
  let q : ℕ := Fintype.card F
  have hT_card : T.card = t := card_wordSupport x
  have hs_pos : 1 ≤ s := hS_ne.card_pos
  have hsk : s + 1 ≤ k := by omega
  have ht_le_n : t ≤ n := by
    rw [← hT_card]
    exact Finset.card_le_univ T
  let u : ℕ := min (n - t) (k - s - 1)
  have hu_le_compl : u ≤ Tᶜ.card := by
    rw [Finset.card_compl, hT_card]
    exact Nat.min_le_left (n - t) (k - s - 1)
  obtain ⟨U, hUTc, hU_card⟩ := Finset.exists_subset_card_eq hu_le_compl
  have hdisj_SU : Disjoint S U :=
    Finset.disjoint_of_subset_left hST
      (Finset.disjoint_of_subset_right hUTc disjoint_compl_right)
  have hSU_lt_k : (S ∪ U).card < k := by
    rw [Finset.card_union_of_disjoint hdisj_SU, hU_card]
    have hu_le : u ≤ k - s - 1 := Nat.min_le_right (n - t) (k - s - 1)
    omega
  obtain ⟨y, hyC, hy0, hy_van⟩ := exists_ne_zero_mem_and_eq_zero_on hSU_lt_k
  let M : Finset ι := wordSupport y ∩ (T \ S)
  let R : Finset ι := wordSupport y ∩ (Tᶜ \ U)
  have hdisj_MR : Disjoint M R := by
    refine Finset.disjoint_of_subset_left (Finset.inter_subset_right.trans Finset.sdiff_subset) ?_
    exact Finset.disjoint_of_subset_right (Finset.inter_subset_right.trans Finset.sdiff_subset)
      disjoint_compl_right
  have hsupp_y : wordSupport y = M ∪ R := by
    ext j
    simp only [M, R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl]
    constructor
    · intro hjy
      have hyj : y j ≠ 0 := mem_wordSupport.mp hjy
      have hjS : j ∉ S := fun h ↦ hyj (hy_van j (Finset.mem_union_left U h))
      have hjU : j ∉ U := fun h ↦ hyj (hy_van j (Finset.mem_union_right S h))
      by_cases hjT : j ∈ T
      · exact Or.inl ⟨hjy, hjT, hjS⟩
      · exact Or.inr ⟨hjy, hjT, hjU⟩
    · rintro (⟨hjy, _⟩ | ⟨hjy, _⟩) <;> exact hjy
  have hy_wt : hammingNorm y = M.card + R.card := by
    rw [← card_wordSupport, hsupp_y, Finset.card_union_of_disjoint hdisj_MR]
  have hd_le_y : d ≤ M.card + R.card := by
    rw [← hy_wt]
    exact Set.hammingMinDist_le_hammingNorm C.zero_mem hyC hy0
  have hR_le : R.card ≤ n - t - u := by
    calc
      R.card ≤ (Tᶜ \ U).card := Finset.card_le_card Finset.inter_subset_right
      _ = Tᶜ.card - U.card := Finset.card_sdiff_of_subset hUTc
      _ = n - t - u := by rw [Finset.card_compl, hT_card, hU_card]
  let Fstar : Finset F := (Finset.univ : Finset F).erase 0
  have hq_ge : 2 ≤ q := Fintype.one_lt_card
  have hFstar_card : Fstar.card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hFstar_ne : Fstar.Nonempty :=
    ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩⟩
  let fiber : F → Finset ι := fun β ↦ M.filter fun j ↦ y j / x j = β
  obtain ⟨β, hβ_mem, hβ_max⟩ :=
    Finset.exists_max_image Fstar (fun γ ↦ (fiber γ).card) hFstar_ne
  have hβ0 : β ≠ 0 := (Finset.mem_erase.mp hβ_mem).1
  have hM_sum : M.card = ∑ γ ∈ Fstar, (fiber γ).card := by
    refine Finset.card_eq_sum_card_fiberwise fun j hjM ↦ ?_
    obtain ⟨hjy, hjTS⟩ := Finset.mem_inter.mp hjM
    have hyj : y j ≠ 0 := mem_wordSupport.mp hjy
    have hxj : x j ≠ 0 := mem_wordSupport.mp (Finset.mem_sdiff.mp hjTS).1
    exact Finset.mem_coe.mpr
      (Finset.mem_erase.mpr ⟨div_ne_zero hyj hxj, Finset.mem_univ _⟩)
  have hM_le_fiber : M.card ≤ (q - 1) * (fiber β).card := by
    rw [hM_sum, ← hFstar_card]
    calc
      ∑ γ ∈ Fstar, (fiber γ).card ≤ ∑ _γ ∈ Fstar, (fiber β).card :=
        Finset.sum_le_sum fun γ hγ ↦ hβ_max γ hγ
      _ = Fstar.card * (fiber β).card := by rw [Finset.sum_const, smul_eq_mul]
  let x' : ι → F := β • x - y
  have hx'C : x' ∈ C := C.sub_mem (C.smul_mem β hxC) hyC
  have hx'_mem : x' ∈ supportBoundedSet C S Finset.univ := by
    rw [mem_supportBoundedSet]
    refine ⟨hx'C, fun i hiS ↦ ?_, Finset.subset_univ _⟩
    rw [mem_wordSupport]
    have hyi : y i = 0 := hy_van i (Finset.mem_union_left U hiS)
    have hxi : x i ≠ 0 := mem_wordSupport.mp (hST hiS)
    change β * x i - y i ≠ 0
    rw [hyi, sub_zero]
    exact mul_ne_zero hβ0 hxi
  have ht_le_x' : t ≤ hammingNorm x' := hx_min x' hx'_mem
  have hsupp_x' : wordSupport x' ⊆ (T \ fiber β) ∪ R := by
    intro j hjx'
    have hxj'_ne : x' j ≠ 0 := mem_wordSupport.mp hjx'
    change β * x j - y j ≠ 0 at hxj'_ne
    by_cases hjT : j ∈ T
    · refine Finset.mem_union_left R (Finset.mem_sdiff.mpr ⟨hjT, fun hjfib ↦ hxj'_ne ?_⟩)
      have hdiv : y j / x j = β := (Finset.mem_filter.mp hjfib).2
      have hxj : x j ≠ 0 := mem_wordSupport.mp hjT
      have hyj : y j = β * x j := (div_eq_iff hxj).mp hdiv
      rw [hyj, sub_self]
    · refine Finset.mem_union_right (T \ fiber β) ?_
      have hxj0 : x j = 0 := by
        by_contra hne0
        exact hjT (mem_wordSupport.mpr hne0)
      have hyj : y j ≠ 0 := by
        intro hy0'
        rw [hxj0, mul_zero, hy0', sub_self] at hxj'_ne
        exact hxj'_ne rfl
      have hjy : j ∈ wordSupport y := mem_wordSupport.mpr hyj
      have hjU : j ∉ U := fun h ↦ hyj (hy_van j (Finset.mem_union_right S h))
      exact Finset.mem_inter.mpr ⟨hjy, Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hjT, hjU⟩⟩
  have hfib_sub_T : fiber β ⊆ T :=
    (Finset.filter_subset _ M).trans
      (Finset.inter_subset_right.trans Finset.sdiff_subset)
  have hfib_card_le_t : (fiber β).card ≤ t := by
    rw [← hT_card]
    exact Finset.card_le_card hfib_sub_T
  have hx'_wt_le : hammingNorm x' ≤ (t - (fiber β).card) + R.card := by
    rw [← card_wordSupport]
    calc
      (wordSupport x').card ≤ ((T \ fiber β) ∪ R).card := Finset.card_le_card hsupp_x'
      _ ≤ (T \ fiber β).card + R.card := Finset.card_union_le _ _
      _ = (t - (fiber β).card) + R.card := by
        rw [Finset.card_sdiff_of_subset hfib_sub_T, hT_card]
  have hfib_le_R : (fiber β).card ≤ R.card := by omega
  have hM_le_R : M.card ≤ (q - 1) * R.card :=
    hM_le_fiber.trans (Nat.mul_le_mul_left (q - 1) hfib_le_R)
  have hd_le_qR : d ≤ q * R.card := by
    have hq_mul : (q - 1) * R.card + R.card = q * R.card := by
      calc
        (q - 1) * R.card + R.card = ((q - 1) + 1) * R.card := by ring
        _ = q * R.card := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
    omega
  have hd_le_q_sub : d ≤ q * (n - t - u) :=
    hd_le_qR.trans (Nat.mul_le_mul_left q hR_le)
  have hd_pos : 1 ≤ d := by
    have hnt : (C : Set (ι → F)).Nontrivial := ⟨0, C.zero_mem, x, hxC, hx0.symm⟩
    exact Set.hammingMinDist_pos_iff.mpr hnt
  have hntu_pos : 1 ≤ n - t - u := by
    by_contra h0
    have hzero : n - t - u = 0 := by omega
    rw [hzero, mul_zero] at hd_le_q_sub
    omega
  have hu_eq : u = k - s - 1 := by
    have hlt : u < n - t := by omega
    have hle : k - s - 1 ≤ n - t := by
      by_contra hgt
      have heq : u = n - t := Nat.min_eq_left (by omega)
      omega
    exact Nat.min_eq_right hle
  have htk_le : t + (k - s - 1) < n := by omega
  have hnat_bound : d ≤ q * (n - t - (k - s - 1)) := by
    rwa [hu_eq] at hd_le_q_sub
  refine ⟨x, hx_mem, hx0, ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hcast_bound : (d : ℝ) ≤ (q : ℝ) * ((n : ℝ) - (k : ℝ) + (s : ℝ) + 1 - (t : ℝ)) := by
    have hsub_eq : ((n - t - (k - s - 1) : ℕ) : ℝ) =
        (n : ℝ) - (k : ℝ) + (s : ℝ) + 1 - (t : ℝ) := by
      have h1 : k - s - 1 ≤ n - t := by omega
      have h2 : s + 1 ≤ k := hsk
      push_cast [Nat.cast_sub h1, Nat.cast_sub ht_le_n,
        Nat.cast_sub (by omega : 1 ≤ k - s), Nat.cast_sub (by omega : s ≤ k)]
      ring
    rw [← hsub_eq, ← Nat.cast_mul]
    exact_mod_cast hnat_bound
  have hdiv : ((d : ℝ) - (q : ℝ)) / (q : ℝ) ≤ (n : ℝ) - (k : ℝ) + (s : ℝ) - (t : ℝ) := by
    rw [div_le_iff₀ hq_pos]
    linarith
  dsimp only [t, n, k, s, d, q] at hdiv
  linarith

/-- **Proposition 5.1**: Let $\mathcal{C} \le \mathbb{F}_q^n$ be a
nonzero linear code of dimension $k$ and minimum distance $d$, and let $S \subseteq [n]$ with
$|S| \le k - 1$. If $|\mathcal{C}(S, [n])| > 0$, then there exists $x \in \mathcal{C}(S, [n])$ such
that
$$w_{\mathrm{H}}(x) \le n - k + |S| - \frac{d - q}{q}.$$ -/
theorem exists_hammingNorm_le_of_supportBoundedSet_nonempty {C : LinearCode F ι}
    (hC : C ≠ ⊥) {S : Finset ι} (hS : S.card ≤ Module.finrank F C - 1)
    (hne : (supportBoundedSet C S Finset.univ).Nonempty) :
    ∃ x ∈ supportBoundedSet C S Finset.univ,
      (hammingNorm x : ℝ) ≤
        (Fintype.card ι : ℝ) - (Module.finrank F C : ℝ) + (S.card : ℝ) -
          (((C : Set (ι → F)).hammingMinDist : ℝ) - (Fintype.card F : ℝ)) /
            (Fintype.card F : ℝ) := by
  by_cases hS_ne : S.Nonempty
  · obtain ⟨x, hx_mem, _, hx_bound⟩ :=
      exists_ne_zero_hammingNorm_le_of_supportBoundedSet_nonempty hS_ne hS hne
    exact ⟨x, hx_mem, hx_bound⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS_ne
    subst hS_ne
    refine ⟨0, ?_, ?_⟩
    · rw [mem_supportBoundedSet]
      exact ⟨C.zero_mem, Finset.empty_subset _, Finset.subset_univ _⟩
    · rw [hammingNorm_zero, Nat.cast_zero, Finset.card_empty, Nat.cast_zero, add_zero]
      have hsing := finrank_add_hammingMinDist_le_card_add_one hC
      have hq_ge : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
        exact_mod_cast (Fintype.one_lt_card (α := F))
      have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
      have hsing_cast : ((Module.finrank F C : ℝ) +
          ((C : Set (ι → F)).hammingMinDist : ℝ)) ≤ (Fintype.card ι : ℝ) + 1 := by
        exact_mod_cast hsing
      have hd_div : (((C : Set (ι → F)).hammingMinDist : ℝ) - (Fintype.card F : ℝ)) /
          (Fintype.card F : ℝ) ≤ ((C : Set (ι → F)).hammingMinDist : ℝ) - 1 := by
        rw [div_le_iff₀ hq_pos]
        have hd_nonneg : (0 : ℝ) ≤ ((C : Set (ι → F)).hammingMinDist : ℝ) := by positivity
        nlinarith
      linarith

end WeightBound

/-! ### 2. Corollary 5.2: Sharper Singleton Bound, MDS Field Bound, and `k = 1` Counterexample -/

section SharperSingletonBound

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]

/-- **Corollary 5.2**: Let $\mathcal{C} \le \mathbb{F}_q^n$ be a
linear code of dimension $k \ge 2$ and minimum distance $d$. Then
$$d \le n - k + 1 - \frac{d - q}{q}.$$ -/
theorem hammingMinDist_le_sharper_singleton_bound {C : LinearCode F ι}
    (hk : 2 ≤ Module.finrank F C) :
    ((C : Set (ι → F)).hammingMinDist : ℝ) ≤
      (Fintype.card ι : ℝ) - (Module.finrank F C : ℝ) + 1 -
        (((C : Set (ι → F)).hammingMinDist : ℝ) - (Fintype.card F : ℝ)) /
          (Fintype.card F : ℝ) := by
  have hC : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hk
    omega
  have hadd_ne : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  obtain ⟨x₀, hx₀C, hx₀_ne, hx₀_dist⟩ := Set.exists_hammingNorm_eq_hammingMinDist hadd_ne
  have hsupp_ne : (wordSupport x₀).Nonempty := by
    rw [← Finset.card_pos, card_wordSupport]
    exact hammingNorm_pos_iff.mpr hx₀_ne
  obtain ⟨i₀, hi₀⟩ := hsupp_ne
  let S : Finset ι := {i₀}
  have hS_ne : S.Nonempty := Finset.singleton_nonempty i₀
  have hS_card : S.card ≤ Module.finrank F C - 1 := by
    rw [Finset.card_singleton]
    omega
  have hne : (supportBoundedSet C S Finset.univ).Nonempty :=
    ⟨x₀, mem_supportBoundedSet.mpr
      ⟨hx₀C, Finset.singleton_subset_iff.mpr hi₀, Finset.subset_univ _⟩⟩
  obtain ⟨x, hx_mem, hx0, hx_bound⟩ :=
    exists_ne_zero_hammingNorm_le_of_supportBoundedSet_nonempty hS_ne hS_card hne
  have hd_le_x : (C : Set (ι → F)).hammingMinDist ≤ hammingNorm x :=
    Set.hammingMinDist_le_hammingNorm C.zero_mem (mem_supportBoundedSet.mp hx_mem).1 hx0
  have hd_le_x_cast : ((C : Set (ι → F)).hammingMinDist : ℝ) ≤ (hammingNorm x : ℝ) := by
    exact_mod_cast hd_le_x
  rw [Finset.card_singleton, Nat.cast_one] at hx_bound
  exact hd_le_x_cast.trans hx_bound

/-- When $d \ge q$, the upper bound $n - k + 1 - (d - q)/q$ of Corollary 5.2 is at most the
classical Singleton bound $n - k + 1$, and strictly improves on it whenever $d > q$ (line 1022). -/
theorem sharper_singleton_bound_le_singleton_bound_of_card_field_le {C : LinearCode F ι}
    (hdq : Fintype.card F ≤ (C : Set (ι → F)).hammingMinDist) :
    (Fintype.card ι : ℝ) - (Module.finrank F C : ℝ) + 1 -
        (((C : Set (ι → F)).hammingMinDist : ℝ) - (Fintype.card F : ℝ)) /
          (Fintype.card F : ℝ) ≤
      (Fintype.card ι : ℝ) - (Module.finrank F C : ℝ) + 1 := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by positivity
  have hdq_cast : (0 : ℝ) ≤ ((C : Set (ι → F)).hammingMinDist : ℝ) - (Fintype.card F : ℝ) := by
    have : (Fintype.card F : ℝ) ≤ ((C : Set (ι → F)).hammingMinDist : ℝ) := by exact_mod_cast hdq
    linarith
  have hdiv_nonneg : (0 : ℝ) ≤
      (((C : Set (ι → F)).hammingMinDist : ℝ) - (Fintype.card F : ℝ)) /
        (Fintype.card F : ℝ) := div_nonneg hdq_cast hq_pos.le
  linarith

/-- **MDS Field-Size Bound (Section 5, line 1022)**: Every linear MDS code
$\mathcal{C} \le \mathbb{F}_q^n$ of dimension $k \ge 2$ satisfies $d(\mathcal{C}) \le q$. -/
theorem hammingMinDist_le_card_field_of_isMDS {C : LinearCode F ι}
    (hMDS : IsMDS C) (hk : 2 ≤ Module.finrank F C) :
    (C : Set (ι → F)).hammingMinDist ≤ Fintype.card F := by
  have hbound := hammingMinDist_le_sharper_singleton_bound hk
  have hsing := hMDS.finrank_add_hammingMinDist
  have hsing_cast : (Module.finrank F C : ℝ) + ((C : Set (ι → F)).hammingMinDist : ℝ) =
      (Fintype.card ι : ℝ) + 1 := by
    exact_mod_cast hsing
  have hdiv_le : (((C : Set (ι → F)).hammingMinDist : ℝ) - (Fintype.card F : ℝ)) /
      (Fintype.card F : ℝ) ≤ 0 := by
    linarith
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by positivity
  rw [div_le_iff₀ hq_pos, zero_mul] at hdiv_le
  have hd_le_q : ((C : Set (ι → F)).hammingMinDist : ℝ) ≤ (Fintype.card F : ℝ) := by linarith
  exact_mod_cast hd_le_q

/-- The $[3, 1, 3]$ binary repetition code over $\mathbb{F}_2$, used as the $k = 1$ counterexample
to Corollary 5.2. -/
abbrev repCode3 : LinearCode (ZMod 2) (Fin 3) :=
  repetitionCode (ZMod 2) (Fin 3)

/-- The $[3, 1, 3]$ binary repetition code `repCode3` has dimension `1`. -/
theorem finrank_repCode3 :
    Module.finrank (ZMod 2) repCode3 = 1 :=
  finrank_repetitionCode

/-- The $[3, 1, 3]$ binary repetition code `repCode3` has minimum Hamming distance `3`. -/
theorem hammingMinDist_repCode3 :
    (repCode3 : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 := by
  rw [hammingMinDist_repetitionCode, Fintype.card_fin]

/-- Counterexample to Corollary 5.2 at $k = 1$: the $[3, 1, 3]$
binary repetition code `repCode3` is non-degenerate, non-trivial, and MDS of dimension $k = 1$ and
minimum distance $d = 3 > 2 = q$, violating both $d \le n - k + 1 - (d - q)/q$ and $d \le q$. -/
theorem repCode3_counterexample_sharper_singleton_bound :
    IsNondegenerate repCode3 ∧
      ¬ IsTrivialCode repCode3 ∧
      IsMDS repCode3 ∧
      Module.finrank (ZMod 2) repCode3 = 1 ∧
      (repCode3 : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 ∧
      (Fintype.card (Fin 3) : ℝ) - (Module.finrank (ZMod 2) repCode3 : ℝ) + 1 -
          (((repCode3 : Set (Fin 3 → ZMod 2)).hammingMinDist : ℝ) -
            (Fintype.card (ZMod 2) : ℝ)) / (Fintype.card (ZMod 2) : ℝ) <
        ((repCode3 : Set (Fin 3 → ZMod 2)).hammingMinDist : ℝ) ∧
      Fintype.card (ZMod 2) < (repCode3 : Set (Fin 3 → ZMod 2)).hammingMinDist := by
  refine ⟨?_, ?_, isMDS_repetitionCode, finrank_repCode3, hammingMinDist_repCode3, ?_, ?_⟩
  · rw [isNondegenerate_iff]
    intro i
    refine ⟨fun _ ↦ 1, (mem_repetitionCode (ZMod 2) (Fin 3)).mpr ⟨1, rfl⟩, one_ne_zero⟩
  · rw [not_isTrivialCode_iff]
    refine ⟨isMDS_repetitionCode.ne_bot, fun htop ↦ ?_⟩
    have hdim := finrank_repCode3
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    omega
  · rw [finrank_repCode3, hammingMinDist_repCode3, Fintype.card_fin, ZMod.card]
    norm_num
  · rw [hammingMinDist_repCode3, ZMod.card]
    decide

end SharperSingletonBound

/-! ### 3. Example 5.3: The Binary `[7, 3, 4]` Simplex Code -/

section SimplexExample

/-- For every pair of coordinates `i, j : Fin 7`, there exists a message vector
`u : Fin 3 → ZMod 2` whose simplex codeword is nonzero at both `i` and `j`. -/
private lemma exists_vecMul_simplexGeneratorMatrix_pair_ne_zero :
    ∀ i j : Fin 7, ∃ u : Fin 3 → ZMod 2,
      (u ᵥ* simplexGeneratorMatrix) i ≠ 0 ∧ (u ᵥ* simplexGeneratorMatrix) j ≠ 0 := by
  rw [simplexGeneratorMatrix_def]
  decide

/-- **Example 5.3 (`\label{ex:simplex}`, lines 1030–1037)**: For every subset
$S \subseteq \mathrm{Fin}\ 7$ with $|S| = 2$, the set $\mathcal{C}(S, [7])$ for the binary
$[7, 3, 4]$ simplex code `simplexCode` is nonempty and every codeword in $\mathcal{C}(S, [7])$ has
Hamming weight $4$. -/
theorem forall_card_two_exists_mem_supportBoundedSet_simplexCode :
    ∀ S : Finset (Fin 7), S.card = 2 →
      (supportBoundedSet simplexCode S Finset.univ).Nonempty ∧
        ∀ x ∈ supportBoundedSet simplexCode S Finset.univ, hammingNorm x = 4 := by
  intro S hScard
  refine ⟨?_, fun x hx ↦ ?_⟩
  · obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp hScard
    obtain ⟨u, hui, huj⟩ := exists_vecMul_simplexGeneratorMatrix_pair_ne_zero i j
    refine ⟨u ᵥ* simplexGeneratorMatrix, mem_supportBoundedSet.mpr
      ⟨mem_simplexCode_iff.mpr ⟨u, rfl⟩, ?_, Finset.subset_univ _⟩⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hkj
    · exact mem_wordSupport.mpr hui
    · rw [Finset.mem_singleton.mp hkj]
      exact mem_wordSupport.mpr huj
  · have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hx0 : x ≠ 0 := ne_zero_of_mem_supportBoundedSet hx hS_ne
    exact hammingNorm_eq_four_of_mem_simplexCode x (mem_supportBoundedSet.mp hx).1 hx0

/-- Any two distinct nonzero codewords of `simplexCode` have combined support of cardinality `6`. -/
private lemma six_le_card_union_wordSupport_simplexGeneratorMatrix :
    ∀ u v : Fin 3 → ZMod 2, u ≠ 0 → v ≠ 0 → u ≠ v →
      6 ≤ (wordSupport (u ᵥ* simplexGeneratorMatrix) ∪
        wordSupport (v ᵥ* simplexGeneratorMatrix)).card := by
  rw [simplexGeneratorMatrix_def]
  decide

/-- **Example 5.3 (`\label{ex:simplex}`, line 1038)**: The second generalized Hamming weight
$d_2(\mathcal{C})$ of the binary $[7, 3, 4]$ simplex code `simplexCode` equals $6$. -/
theorem generalizedHammingWeight_simplexCode_two :
    generalizedHammingWeight simplexCode 2 = 6 := by
  have hdim : Module.finrank (ZMod 2) simplexCode = 3 := finrank_simplexCode
  have hle : generalizedHammingWeight simplexCode 2 ≤ 6 := by
    have hsing := generalizedHammingWeight_le_card_sub_finrank_add simplexCode (r := 2) (by omega)
    rw [Fintype.card_fin, hdim] at hsing
    omega
  refine le_antisymm hle ?_
  rw [le_generalizedHammingWeight_iff (by omega : 2 ≤ Module.finrank (ZMod 2) simplexCode)]
  intro D hDC hDdim
  obtain ⟨v₁, hv₁0⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank (ZMod 2) D)
  have hx0 : (v₁ : Fin 7 → ZMod 2) ≠ 0 := fun h ↦ hv₁0 (Subtype.ext h)
  have hnot_le : ¬ (D ≤ Submodule.span (ZMod 2) {(v₁ : Fin 7 → ZMod 2)}) := by
    intro hle_span
    have hspan_dim : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) {(v₁ : Fin 7 → ZMod 2)}) = 1 := finrank_span_singleton hx0
    have hD_le := Submodule.finrank_mono hle_span
    omega
  obtain ⟨y, hyD, hy_not_span⟩ := Set.not_subset.mp hnot_le
  have hy0 : y ≠ 0 := fun h ↦ hy_not_span (h ▸ Submodule.zero_mem _)
  have hxy : (v₁ : Fin 7 → ZMod 2) ≠ y :=
    fun h ↦ hy_not_span (h ▸ Submodule.mem_span_singleton_self _)
  obtain ⟨u, hu⟩ := mem_simplexCode_iff.mp (hDC v₁.2)
  obtain ⟨w, hw⟩ := mem_simplexCode_iff.mp (hDC hyD)
  have hu0 : u ≠ 0 := fun h ↦ hx0 (by rw [← hu, h, Matrix.zero_vecMul])
  have hw0 : w ≠ 0 := fun h ↦ hy0 (by rw [← hw, h, Matrix.zero_vecMul])
  have huw : u ≠ w := fun h ↦ hxy (by rw [← hu, ← hw, h])
  have hcard6 := six_le_card_union_wordSupport_simplexGeneratorMatrix u w hu0 hw0 huw
  rw [hu, hw] at hcard6
  have hsub : ((wordSupport (v₁ : Fin 7 → ZMod 2) ∪ wordSupport y : Finset (Fin 7)) :
      Set (Fin 7)) ⊆ subcodeSupport D := by
    intro i hi
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hi) with hix | hiy
    · exact mem_subcodeSupport.mpr ⟨v₁.1, v₁.2, mem_wordSupport.mp hix⟩
    · exact mem_subcodeSupport.mpr ⟨y, hyD, mem_wordSupport.mp hiy⟩
  calc
    6 ≤ (wordSupport (v₁ : Fin 7 → ZMod 2) ∪ wordSupport y).card := hcard6
    _ = (((wordSupport (v₁ : Fin 7 → ZMod 2) ∪ wordSupport y : Finset (Fin 7)) :
          Set (Fin 7))).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ (subcodeSupport D).ncard := Set.ncard_le_ncard hsub

/-- **Example 5.3 (`\label{ex:simplex}`, lines 1038–1039)**: For the $[7, 3, 4]$ binary simplex
code ($n = 7, k = 3, d = 4, q = 2$) and $|S| = 2$, the right-hand side of Proposition 5.1 equals
$7 - 3 + 2 - (4 - 2) / 2 = 5$, which is strictly smaller than $d_2(\mathcal{C}) = 6$. -/
theorem generalizedHammingWeight_simplexCode_two_gt_weight_bound :
    (5 : ℝ) = (7 : ℝ) - 3 + 2 - (4 - 2) / 2 ∧
      (5 : ℝ) < (generalizedHammingWeight simplexCode 2 : ℝ) := by
  rw [generalizedHammingWeight_simplexCode_two]
  constructor <;> norm_num

/-- Symbolic parameter form of **Example 5.3 (`\label{ex:simplex}`, lines 1038–1039)**: the upper
bound $n - k + 2 - (d - q) / q$ of Proposition 5.1 is strictly smaller than
$d_2(\text{simplexCode}) = 6$. -/
theorem weight_bound_lt_generalizedHammingWeight_simplexCode_two :
    (Fintype.card (Fin 7) : ℝ) - (Module.finrank (ZMod 2) simplexCode : ℝ) + 2 -
        (((simplexCode : Set (Fin 7 → ZMod 2)).hammingMinDist : ℝ) -
          (Fintype.card (ZMod 2) : ℝ)) / (Fintype.card (ZMod 2) : ℝ) <
      (generalizedHammingWeight simplexCode 2 : ℝ) := by
  rw [Fintype.card_fin, finrank_simplexCode, hammingMinDist_simplexCode, ZMod.card,
    generalizedHammingWeight_simplexCode_two]
  norm_num

end SimplexExample

/-! ### 4. Corollary 5.4: Dual-Distance Bounds from Locality and `n - k = 1` Counterexample -/

section DualDistanceBound

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]

omit [Fintype F] in
/-- **Corollary 5.4 (proof step, line 1052)**: If a proper linear code `C : LinearCode F ι`
(`C ≠ ⊤`) has locality `r`, then its Euclidean dual has minimum Hamming distance at most `r + 1`. -/
theorem dual_hammingMinDist_le_add_one_of_hasLocality {C : LinearCode F ι} (hC_top : C ≠ ⊤)
    {r : ℕ} (hloc : HasLocality (C : Set (ι → F)) r) :
    (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist ≤ r + 1 := by
  have hne_ι : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hC_top (Subsingleton.elim C ⊤)
  obtain ⟨i⟩ := hne_ι
  obtain ⟨x, hx_dual, hi_supp, hx_wt⟩ := hasLocality_iff_exists_dual_support.mp hloc i
  have hx0 : x ≠ 0 := by
    intro h0
    exact (mem_wordSupport.mp hi_supp) (by simp [h0])
  exact (Set.hammingMinDist_le_hammingNorm (Submodule.euclideanDual C).zero_mem hx_dual hx0).trans
    hx_wt

/-- **Corollary 5.4 (lines 1043–1061)**: Let $\mathcal{C} \le \mathbb{F}_q^n$ be a nonzero linear
code of dimension $k$, codimension $n - k \ge 2$, minimum distance $d$, and locality $r \ge 1$.
Let $d^\perp = d(\mathcal{C}^\perp)$. Then
$$d^\perp - 1 + \frac{d^\perp - q}{q} \le n - (d - 2) - \left\lceil \frac{k}{r} \right\rceil.$$ -/
theorem dual_hammingMinDist_bound_of_hasLocality {C : LinearCode F ι} (hC : C ≠ ⊥)
    {r : ℕ} (hr : 1 ≤ r) (hloc : HasLocality (C : Set (ι → F)) r)
    (hcodim : 2 ≤ Fintype.card ι - Module.finrank F C) :
    ((Submodule.euclideanDual C : Set (ι → F)).hammingMinDist : ℝ) - 1 +
        (((Submodule.euclideanDual C : Set (ι → F)).hammingMinDist : ℝ) -
          (Fintype.card F : ℝ)) / (Fintype.card F : ℝ) ≤
      (Fintype.card ι : ℝ) - (((C : Set (ι → F)).hammingMinDist : ℝ) - 2) -
        (⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ : ℝ) := by
  have hdual_dim : Module.finrank F (Submodule.euclideanDual C) =
      Fintype.card ι - Module.finrank F C := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    omega
  have hk_dual : 2 ≤ Module.finrank F (Submodule.euclideanDual C) := by
    rw [hdual_dim]
    exact hcodim
  have hsharper := hammingMinDist_le_sharper_singleton_bound hk_dual
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hdual_dim_cast : (Module.finrank F (Submodule.euclideanDual C) : ℝ) =
      (Fintype.card ι : ℝ) - (Module.finrank F C : ℝ) := by
    rw [hdual_dim, Nat.cast_sub hk_le]
  rw [hdual_dim_cast] at hsharper
  have hsing := generalized_singleton_bound_add hC hr hloc
  have hsing_cast : (Module.finrank F C : ℝ) +
      (⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ : ℝ) +
      ((C : Set (ι → F)).hammingMinDist : ℝ) ≤ (Fintype.card ι : ℝ) + 2 := by
    exact_mod_cast hsing
  linarith

/-- The $[3, 2, 2]$ binary parity-check code $\mathcal{C} = (\text{repCode}_3)^\perp$, used as the
$n - k = 1$ counterexample to Corollary 5.4. -/
noncomputable abbrev parityCode3 : LinearCode (ZMod 2) (Fin 3) :=
  Submodule.euclideanDual (repetitionCode (ZMod 2) (Fin 3))

/-- `parityCode3` coincides with `singleParityCheckCode (ZMod 2) (Fin 3)`. -/
theorem parityCode3_eq_singleParityCheckCode :
    parityCode3 = singleParityCheckCode (ZMod 2) (Fin 3) :=
  euclideanDual_repetitionCode (ZMod 2) (Fin 3)

/-- The $[3, 2, 2]$ binary parity-check code `parityCode3` has dimension `2`. -/
theorem finrank_parityCode3 :
    Module.finrank (ZMod 2) parityCode3 = 2 := by
  rw [parityCode3_eq_singleParityCheckCode, finrank_singleParityCheckCode, Fintype.card_fin]

/-- The $[3, 2, 2]$ binary parity-check code `parityCode3` has minimum Hamming distance `2`. -/
theorem hammingMinDist_parityCode3 :
    (parityCode3 : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 := by
  rw [parityCode3_eq_singleParityCheckCode, hammingMinDist_singleParityCheckCode (by decide)]

/-- The Euclidean dual of `parityCode3` has minimum Hamming distance `3`. -/
theorem dual_hammingMinDist_parityCode3 :
    (Submodule.euclideanDual parityCode3 : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 := by
  rw [Submodule.euclideanDual_euclideanDual, hammingMinDist_repetitionCode, Fintype.card_fin]

/-- The $[3, 2, 2]$ binary parity-check code `parityCode3` has locality `2`. -/
theorem hasLocality_parityCode3 :
    HasLocality (parityCode3 : Set (Fin 3 → ZMod 2)) 2 := by
  rw [hasLocality_iff_exists_dual_support, Submodule.euclideanDual_euclideanDual]
  intro i
  refine ⟨fun _ ↦ 1, (mem_repetitionCode (ZMod 2) (Fin 3)).mpr ⟨1, rfl⟩, ?_, ?_⟩
  · rw [mem_wordSupport]
    exact one_ne_zero
  · decide

/-- `parityCode3` does not have locality `1`, so its minimum locality is `2`. -/
theorem not_hasLocality_parityCode3_one :
    ¬ HasLocality (parityCode3 : Set (Fin 3 → ZMod 2)) 1 := by
  rw [LinearCode.hasLocality_iff_forall_eq_zero]
  intro h
  obtain ⟨S, h0S, hScard, hzero⟩ := h 0
  have hsub : ∃ k : Fin 3, k ≠ 0 ∧ S ⊆ {k} := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hScard with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]
      exact ⟨1, by decide, Finset.empty_subset _⟩
    · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨k, fun hk ↦ h0S (hk ▸ Finset.mem_singleton_self k), Finset.Subset.refl _⟩
  obtain ⟨k, hk0, hSk⟩ := hsub
  have hex : ∀ j : Fin 3, j ≠ 0 → ∃ x : Fin 3 → ZMod 2,
      x ∈ parityCode3 ∧ x j = 0 ∧ x 0 ≠ 0 := by
    intro j hj
    simp only [parityCode3_eq_singleParityCheckCode, mem_singleParityCheckCode]
    fin_cases j
    · exact absurd rfl hj
    · exact ⟨![1, 0, 1], by decide, rfl, by decide⟩
    · exact ⟨![1, 1, 0], by decide, rfl, by decide⟩
  obtain ⟨x, hxC, hxk, hx0⟩ := hex k hk0
  exact hx0 (hzero x hxC fun j hj ↦ (Finset.mem_singleton.mp (hSk hj)) ▸ hxk)

/-- Counterexample to Corollary 5.4 when $n - k = 1$: the $[3, 2, 2]$ binary parity-check code
`parityCode3` is non-degenerate, non-trivial, has dimension $k = 2 \ge 2$, minimum distance
$d = 2$, locality $r = 2$, and dual minimum distance $d^\perp = 3$, yet violates the inequality of
Corollary 5.4 ($5 / 2 > 2$). -/
theorem parityCode3_counterexample_dual_hammingMinDist_bound :
    IsNondegenerate parityCode3 ∧
      ¬ IsTrivialCode parityCode3 ∧
      2 ≤ Module.finrank (ZMod 2) parityCode3 ∧
      HasLocality (parityCode3 : Set (Fin 3 → ZMod 2)) 2 ∧
      (Fintype.card (Fin 3) : ℝ) - (((parityCode3 : Set (Fin 3 → ZMod 2)).hammingMinDist : ℝ) - 2) -
          (⌈(Module.finrank (ZMod 2) parityCode3 : ℚ) / (2 : ℚ)⌉₊ : ℝ) <
        ((Submodule.euclideanDual parityCode3 : Set (Fin 3 → ZMod 2)).hammingMinDist : ℝ) - 1 +
          (((Submodule.euclideanDual parityCode3 : Set (Fin 3 → ZMod 2)).hammingMinDist : ℝ) -
            (Fintype.card (ZMod 2) : ℝ)) / (Fintype.card (ZMod 2) : ℝ) := by
  have hne_bot : parityCode3 ≠ ⊥ := by
    intro hbot
    have hdim := finrank_parityCode3
    rw [hbot, finrank_bot] at hdim
    omega
  have hne_top : parityCode3 ≠ ⊤ := by
    intro htop
    have hdim := finrank_parityCode3
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    omega
  refine ⟨?_, not_isTrivialCode_iff.mpr ⟨hne_bot, hne_top⟩, ?_, hasLocality_parityCode3, ?_⟩
  · rw [isNondegenerate_iff_two_le_hammingMinDist_euclideanDual hne_top,
      dual_hammingMinDist_parityCode3]
    omega
  · rw [finrank_parityCode3]
  · rw [Fintype.card_fin, finrank_parityCode3, hammingMinDist_parityCode3,
      dual_hammingMinDist_parityCode3, ZMod.card]
    norm_num

/-- Non-vacuity witness for **Corollary 5.4**: the binary $[7, 3, 4]$ simplex code
`simplexCode` ($n = 7$, $k = 3$, $r = 2$, $q = 2$) is non-degenerate, nonzero, and non-trivial,
has locality $2$ and codimension $n - k = 4 \ge 2$, satisfies $d(\mathcal{C}^\perp) \le 2 + 1$,
and satisfies the inequality of Corollary 5.4. -/
theorem dual_hammingMinDist_bound_nonvacuous_simplexCode :
    IsNondegenerate simplexCode ∧
      simplexCode ≠ ⊥ ∧
      ¬ IsTrivialCode simplexCode ∧
      HasLocality (simplexCode : Set (Fin 7 → ZMod 2)) 2 ∧
      2 ≤ Fintype.card (Fin 7) - Module.finrank (ZMod 2) simplexCode ∧
      (Submodule.euclideanDual simplexCode : Set (Fin 7 → ZMod 2)).hammingMinDist ≤ 2 + 1 ∧
      ((Submodule.euclideanDual simplexCode : Set (Fin 7 → ZMod 2)).hammingMinDist : ℝ) - 1 +
          (((Submodule.euclideanDual simplexCode : Set (Fin 7 → ZMod 2)).hammingMinDist : ℝ) -
            (Fintype.card (ZMod 2) : ℝ)) / (Fintype.card (ZMod 2) : ℝ) ≤
        (Fintype.card (Fin 7) : ℝ) -
          (((simplexCode : Set (Fin 7 → ZMod 2)).hammingMinDist : ℝ) - 2) -
          (⌈(Module.finrank (ZMod 2) simplexCode : ℚ) / (2 : ℚ)⌉₊ : ℝ) := by
  have hne_top : simplexCode ≠ ⊤ := by
    intro htop
    have hdim := finrank_simplexCode
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    omega
  have hcodim : 2 ≤ Fintype.card (Fin 7) - Module.finrank (ZMod 2) simplexCode := by
    rw [Fintype.card_fin, finrank_simplexCode]
    decide
  refine ⟨isNondegenerate_simplexCode, simplexCode_ne_bot,
    not_isTrivialCode_iff.mpr ⟨simplexCode_ne_bot, hne_top⟩, hasLocality_simplexCode, hcodim,
    dual_hammingMinDist_le_add_one_of_hasLocality hne_top hasLocality_simplexCode,
    dual_hammingMinDist_bound_of_hasLocality simplexCode_ne_bot (by decide)
      hasLocality_simplexCode hcodim⟩

end DualDistanceBound

end Papers.arxiv_2309_03676
