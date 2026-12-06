module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anina Gruica, Benjamin Jany, and Alberto Ravagnani, "LRCs: Duality, LP Bounds, and Field Size",
arXiv:2309.03676 (v1), https://arxiv.org/abs/2309.03676. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.InformationTheory.GeneralizedHammingWeight.WeiDuality
public import Papers.arxiv_2309_03676.Defs
public import Papers.arxiv_2309_03676.RefinedWeightDuality

/-!
# Generalized Weights, the Parameters $\mu_i$, and Field-Size Bounds for LRCs

This module formalizes Section 5, Part 2 (Definition 5.5 through Remark 5.22, lines 1063–1350) of
Gruica, Jany, and Ravagnani, *"LRCs: Duality, LP Bounds, and Field Size"* (`arXiv:2309.03676v1`),
covering:

* Generalized Hamming weights $d_i(\mathcal{C})$ (Definition 5.5), the generalized Singleton bound
  $d_i(\mathcal{C}) \le n - k + i$ (Theorem 5.6(i)), and the Helleseth--Kløve--Ytrehus bound
  $(q^i - 1) d_{i-1}(\mathcal{C}) \le (q^i - q) d_i(\mathcal{C})$ (Theorem 5.6(ii)).
* Field-size bounds from the first two generalized weights: $d \le s q$ when $d_2 = d + s$
  (Theorem 5.7) and $d \le \frac{q}{q + 1}(n - k + 2)$ (Corollary 5.8).
* The dual subcode parameters $\mu_i(\mathcal{C})$ (Notation 5.9), puncture and
  shortening duality identities (Lemma 5.11), and the exact duality relation
  $d_i(\mathcal{C}) = n - k + i + 1 - \mu_i(\mathcal{C})$ proved via Claim B and Claim C
  (Theorem 5.12).
* The locality lower bound $\mu_i(\mathcal{C}) \ge \lceil (k - (i - 1)) / r \rceil$ (Lemma 5.13),
  the dual generalized weight characterization of optimal LRCs
  $d^\perp_{\lceil k / r \rceil} = n - k^\perp + \lceil k / r \rceil$ (Corollary 5.14), and the
  LRC generalized weight bound
  $d_i(\mathcal{C}) \le n - k + i - (\lceil (k - (i - 1)) / r \rceil - 1)$ (Corollary 5.15).
* Second generalized weight and field-size bounds for LRCs and optimal LRCs: Proposition 5.17,
  Corollary 5.18, Remark 5.19 (attained by `simplexCode`), Proposition 5.20, Corollary 5.21, and
  Remark 5.22.

## Main declarations

* `Papers.arxiv_2309_03676.generalizedWeight_one_eq_hammingMinDist`,
  `Papers.arxiv_2309_03676.generalizedWeight_strictMono`,
  `Papers.arxiv_2309_03676.generalizedHammingWeight_le_singleton_bound`,
  `Papers.arxiv_2309_03676.helleseth_generalizedHammingWeight_bound`: Definition 5.5 and
  Theorem 5.6(i)--(ii).
* `Papers.arxiv_2309_03676.hammingMinDist_le_mul_card_of_generalizedHammingWeight_two`,
  `Papers.arxiv_2309_03676.hammingMinDist_le_field_div_add_one_mul_singleton`,
  `Papers.arxiv_2309_03676.repCode3_counterexample_generalizedHammingWeight_two_bound`,
  `Papers.arxiv_2309_03676.repCode3_counterexample_field_div_add_one_mul_singleton`:
  Theorem 5.7, Corollary 5.8, and $k = 1$ boundary/counterexamples.
* `Papers.arxiv_2309_03676.finrank_shortenedSubcode_add_finrank_puncture_compl`,
  `Papers.arxiv_2309_03676.euclideanDual_puncture_eq_shorten_euclideanDual`: Lemma 5.11.
* `Papers.arxiv_2309_03676.muParam`,
  `Papers.arxiv_2309_03676.le_muParam_claim_a`,
  `Papers.arxiv_2309_03676.muParam_le_claim_b`,
  `Papers.arxiv_2309_03676.muParam_eq_sub_generalizedHammingWeight`,
  `Papers.arxiv_2309_03676.generalizedHammingWeight_eq_sub_muParam`,
  `Papers.arxiv_2309_03676.muParam_eq_sInf_generalizedHammingWeight_euclideanDual`:
  Notation 5.9 and Theorem 5.12 (with Claim B and Claim C).
* `Papers.arxiv_2309_03676.ceil_sub_div_le_muParam`,
  `Papers.arxiv_2309_03676.isOptimalLRC_iff_dual_generalizedHammingWeight`,
  `Papers.arxiv_2309_03676.generalizedHammingWeight_le_lrc_bound`: Lemma 5.13, Corollary 5.14,
  and Corollary 5.15.
* `Papers.arxiv_2309_03676.generalizedHammingWeight_two_of_isOptimalLRC_of_not_modEq`,
  `Papers.arxiv_2309_03676.generalizedHammingWeight_two_le_of_isOptimalLRC_of_modEq`,
  `Papers.arxiv_2309_03676.hammingMinDist_le_card_of_isOptimalLRC_of_not_modEq`,
  `Papers.arxiv_2309_03676.hammingMinDist_le_two_mul_card_of_isOptimalLRC_of_modEq`,
  `Papers.arxiv_2309_03676.hammingMinDist_simplexCode_eq_two_mul_card`,
  `Papers.arxiv_2309_03676.hammingMinDist_le_lrc_field_singleton_bound`,
  `Papers.arxiv_2309_03676.card_le_three_mul_card_of_isOptimalLRC_of_not_modEq`,
  `Papers.arxiv_2309_03676.card_le_four_mul_card_add_one_of_isOptimalLRC_of_modEq`,
  `Papers.arxiv_2309_03676.not_isOptimalLRC_of_finrank_le_card_lt`,
  `Papers.arxiv_2309_03676.not_isOptimalLRC_of_finrank_le_card_lt_real`,
  `Papers.arxiv_2309_03676.repCode5_counterexample_optimalLRC_field_bounds`,
  `Papers.arxiv_2309_03676.repCode10_counterexample_optimalLRC_length_bound`,
  `Papers.arxiv_2309_03676.cor520_nonvacuous_witness_not_modEq`,
  `Papers.arxiv_2309_03676.cor520_nonvacuous_witness_modEq`: Proposition 5.17 through
  Remark 5.22, Corollary 5.21 non-vacuity witnesses, and $k = 1$ counterexamples.

## Source correspondence

* `GJR.tex`, Section 5 (lines 1063–1350):
  * Definition 5.5 (lines 1065–1069):
    `generalizedWeight_one_eq_hammingMinDist`, `generalizedWeight_strictMono`.
  * Theorem 5.6 (lines 1071–1078):
    `generalizedHammingWeight_le_singleton_bound`, `helleseth_generalizedHammingWeight_bound`.
  * Theorem 5.7 (lines 1086–1095):
    `hammingMinDist_le_mul_card_of_generalizedHammingWeight_two`,
    `repCode3_counterexample_generalizedHammingWeight_two_bound`.
  * Corollary 5.8 (lines 1100–1112):
    `hammingMinDist_le_field_div_add_one_mul_singleton`,
    `repCode3_counterexample_field_div_add_one_mul_singleton`.
  * Notation 5.9 (lines 1123–1129): `muParam`,
    `muParam_eq_sInf_generalizedHammingWeight_euclideanDual`.
  * Lemma 5.11 (lines 1138–1144):
    `finrank_shortenedSubcode_add_finrank_puncture_compl`,
    `euclideanDual_puncture_eq_shorten_euclideanDual`.
  * Theorem 5.12 (lines 1149–1212; Claim B lines 1158–1168, Claim C lines 1172–1210):
    `le_muParam_claim_a`, `muParam_le_claim_b`, `muParam_eq_sub_generalizedHammingWeight`,
    `generalizedHammingWeight_eq_sub_muParam`.
  * Lemma 5.13 (lines 1217–1231): `ceil_sub_div_le_muParam`.
  * Corollary 5.14 (lines 1235–1241): `isOptimalLRC_iff_dual_generalizedHammingWeight`.
  * Corollary 5.15 (lines 1243–1254):
    `generalizedHammingWeight_le_lrc_bound`.
  * Proposition 5.17 (lines 1268–1285):
    `generalizedHammingWeight_two_of_isOptimalLRC_of_not_modEq`,
    `generalizedHammingWeight_two_le_of_isOptimalLRC_of_modEq`.
  * Corollary 5.18 (lines 1292–1298) and Remark 5.19 (lines 1302–1305):
    `hammingMinDist_le_card_of_isOptimalLRC_of_not_modEq`,
    `hammingMinDist_le_two_mul_card_of_isOptimalLRC_of_modEq`,
    `hammingMinDist_simplexCode_eq_two_mul_card`,
    `repCode5_counterexample_optimalLRC_field_bounds`.
  * Proposition 5.20 (lines 1309–1320):
    `hammingMinDist_le_lrc_field_singleton_bound`,
    `repCode5_counterexample_optimalLRC_field_bounds`.
  * Corollary 5.21 (lines 1324–1344) and Remark 5.22 (lines 1346–1349):
    `card_le_three_mul_card_of_isOptimalLRC_of_not_modEq`,
    `card_le_four_mul_card_add_one_of_isOptimalLRC_of_modEq`,
    `not_isOptimalLRC_of_finrank_le_card_lt`, `not_isOptimalLRC_of_finrank_le_card_lt_real`,
    `cor520_nonvacuous_witness_not_modEq`, `cor520_nonvacuous_witness_modEq`,
    `repCode10_counterexample_optimalLRC_length_bound`.

## Formalization Notes

* In Theorem 5.7, Corollary 5.8, Proposition 5.17(ii),
  Corollary 5.18(ii), Proposition 5.20,
  Corollary 5.21(ii), and Remark 5.22, the proofs invoke the second generalized weight
  $d_2(\mathcal{C})$, which is defined by Definition 5.5 for $1 \le i \le k$ and therefore requires
  $k = \dim(\mathcal{C}) \ge 2$ (`2 ≤ Module.finrank F C`). In the $k \not\equiv 1 \pmod r$ cases
  of Proposition 5.17(i), Corollary 5.18(i), and Corollary 5.21(i), `2 ≤ Module.finrank F C`
  follows automatically from `IsOptimalLRC C r` (`1 ≤ k`) and $k \not\equiv 1 \pmod r$, so no
  extra dimension hypothesis is needed. At $k = 1$, non-degenerate, non-trivial binary repetition
  codes (which are also optimal $1$-LRCs) yield counterexamples to Corollary 5.8
  (`repCode3_counterexample_field_div_add_one_mul_singleton`), Corollary 5.18(ii) and
  Proposition 5.20 (`repCode5_counterexample_optimalLRC_field_bounds`), and Corollary 5.21(ii) and
  Remark 5.22 (`repCode10_counterexample_optimalLRC_length_bound`), while
  `repCode3_counterexample_generalizedHammingWeight_two_bound` documents the $k = 1$ boundary for
  Theorem 5.7.
* In Notation 5.9 (lines 1123–1129), when $d_i(\mathcal{C}) = i$ we have
  $\mu_i(\mathcal{C}) = n - k + 1 > k^\perp$, so the restricted index set $1 \le t \le n - k$ is
  empty; the verbal subcode-support definition (`muParam`) holds unconditionally and satisfies
  Theorem 5.12 for all $1 \le i \le k$, and agrees with the restricted dual generalized weight
  minimum whenever $i + 1 \le d_i(\mathcal{C})$
  (`muParam_eq_sInf_generalizedHammingWeight_euclideanDual`).
* In Proposition 5.17 (line 1284), the proof writes
  $\lceil k / r \rceil = \lceil (k - 1) / r \rceil - 1$ instead of $\lceil (k - 1) / r \rceil + 1$
  when $k \equiv 1 \pmod r$; the statement $d_2 \le d_1 + 2$ holds when $k \ge 2$.
-/

public section

open TauCeti
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

namespace Papers.arxiv_2309_03676

/-! ### 1. Generalized Weights and Classical Bounds (Definition 5.5, Theorem 5.6) -/

section GeneralizedWeightBounds

variable {F ι : Type*} [Field F]

/-- **Definition 5.5 (line 1068)**: for any nonzero linear code
$\mathcal{C}$, its first generalized Hamming weight equals its minimum Hamming distance:
$d_1(\mathcal{C}) = d(\mathcal{C})$. -/
theorem generalizedWeight_one_eq_hammingMinDist [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} (hC : C ≠ ⊥) :
    generalizedHammingWeight C 1 = (C : Set (ι → F)).hammingMinDist :=
  generalizedHammingWeight_one_eq_hammingMinDist hC

/-- **Definition 5.5 (line 1069)**: the generalized Hamming weights of a
linear code $\mathcal{C}$ are strictly increasing:
$d_i(\mathcal{C}) < d_j(\mathcal{C})$ for $i < j \le \dim(\mathcal{C})$. -/
theorem generalizedWeight_strictMono [Finite ι] (C : LinearCode F ι) {i j : ℕ}
    (hij : i < j) (hj : j ≤ Module.finrank F C) :
    generalizedHammingWeight C i < generalizedHammingWeight C j :=
  generalizedHammingWeight_strictMonoOn C hij hj

/-- **Theorem 5.6(i) (Generalized Singleton Bound)**: for any linear
code $\mathcal{C} \le \mathbb{F}_q^n$ of dimension $k$ and $i \le k$,
$$d_i(\mathcal{C}) \le n - k + i.$$ -/
theorem generalizedHammingWeight_le_singleton_bound [Fintype ι] (C : LinearCode F ι) {i : ℕ}
    (hi : i ≤ Module.finrank F C) :
    generalizedHammingWeight C i ≤ Fintype.card ι - Module.finrank F C + i :=
  generalizedHammingWeight_le_card_sub_finrank_add C hi

/-- **Theorem 5.6(ii) (Helleseth--Kløve--Ytrehus Bound)**: for any
linear code $\mathcal{C} \le \mathbb{F}_q^n$ and $1 \le i \le \dim(\mathcal{C})$,
$$(q^i - 1) d_{i-1}(\mathcal{C}) \le (q^i - q) d_i(\mathcal{C}).$$ -/
theorem helleseth_generalizedHammingWeight_bound [Fintype F] [Finite ι]
    (C : LinearCode F ι) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ Module.finrank F C) :
    (Fintype.card F ^ i - 1) * generalizedHammingWeight C (i - 1) ≤
      (Fintype.card F ^ i - Fintype.card F) * generalizedHammingWeight C i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨D, hDC, hDdim, hDsupp⟩ := exists_subcode_ncard_subcodeSupport_eq C hi
  let _ : Finite D := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Fintype D := Fintype.ofFinite D
  let _ : Finite (D →ₗ[F] F) :=
    Finite.of_injective (fun φ : D →ₗ[F] F ↦ (φ : D → F)) DFunLike.coe_injective
  let _ : Fintype (D →ₗ[F] F) := Fintype.ofFinite (D →ₗ[F] F)
  have hVdim : Module.finrank F (D →ₗ[F] F) = i := by
    change Module.finrank F (Module.Dual F D) = i; rw [Subspace.dual_finrank_eq, hDdim]
  have hVcard : Fintype.card (D →ₗ[F] F) = Fintype.card F ^ i := by
    rw [← Nat.card_eq_fintype_card (α := D →ₗ[F] F), ← Nat.card_eq_fintype_card (α := F),
      Module.natCard_eq_pow_finrank (K := F), hVdim]
  let V_nz : Finset (D →ₗ[F] F) := Finset.univ.erase 0
  have hV_nz_card : V_nz.card = Fintype.card F ^ i - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hVcard]
  let H : (D →ₗ[F] F) → LinearCode F ι := fun φ ↦ (LinearMap.ker φ).map D.subtype
  have hH_le_D : ∀ φ : D →ₗ[F] F, H φ ≤ D := fun φ ↦ Submodule.map_subtype_le D (LinearMap.ker φ)
  have hH_supp_sub : ∀ φ : D →ₗ[F] F, subcodeSupport (H φ) ⊆ subcodeSupport D :=
    fun φ ↦ subcodeSupport_mono (hH_le_D φ)
  have hH_dim : ∀ φ ∈ V_nz, Module.finrank F (H φ) = i - 1 := by
    intro φ hφ
    have hφ0 : φ ≠ 0 := (Finset.mem_erase.mp hφ).1
    have hex : ∃ v : D, φ v ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ0 (LinearMap.ext hall)
    obtain ⟨v, hv⟩ := hex
    have hrange : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun a _ ↦
      ⟨(a / φ v) • v, by simp [div_mul_cancel₀ a hv]⟩
    have hrn := φ.finrank_range_add_finrank_ker
    rw [hrange, finrank_top, Module.finrank_self, hDdim] at hrn
    rw [Submodule.finrank_map_subtype_eq]; omega
  let S : Finset ι := (subcodeSupport D).toFinset
  have hScard : S.card = generalizedHammingWeight C i := by
    rw [← Set.ncard_eq_toFinset_card' (subcodeSupport D), hDsupp]
  have hrow : ∀ φ ∈ V_nz, generalizedHammingWeight C (i - 1) ≤
      ∑ j ∈ S, if j ∈ subcodeSupport (H φ) then 1 else 0 := by
    intro φ hφ
    have hle := generalizedHammingWeight_le_ncard_subcodeSupport
      ((hH_le_D φ).trans hDC) (hH_dim φ hφ)
    have hnc : (subcodeSupport (H φ)).ncard =
        (S.filter fun j ↦ j ∈ subcodeSupport (H φ)).card := by
      rw [Set.ncard_eq_toFinset_card' (subcodeSupport (H φ))]
      congr 1; ext j; simp only [Set.mem_toFinset, Finset.mem_filter, S]
      exact ⟨fun hj ↦ ⟨hH_supp_sub φ hj, hj⟩, fun h ↦ h.2⟩
    rw [Finset.sum_boole, Nat.cast_id, ← hnc]; exact hle
  have hcol : ∀ j ∈ S, (∑ φ ∈ V_nz, if j ∈ subcodeSupport (H φ) then 1 else 0) ≤
      Fintype.card F ^ i - Fintype.card F := by
    intro j hj
    obtain ⟨x₀, hx₀D, hx₀j⟩ := mem_subcodeSupport.mp (Set.mem_toFinset.mp hj)
    let ψ : D →ₗ[F] F := (LinearMap.proj j).comp D.subtype
    let F_nz : Finset F := Finset.univ.erase 0
    have hF_nz_card : F_nz.card = Fintype.card F - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    have hinj : Set.InjOn (fun c : F ↦ c • ψ) (F_nz : Set F) := fun c₁ _ c₂ _ hc ↦
      mul_right_cancel₀ hx₀j (congrArg (fun f : D →ₗ[F] F ↦ f ⟨x₀, hx₀D⟩) hc)
    have hsub_neg : F_nz.image (fun c : F ↦ c • ψ) ⊆
        V_nz.filter (fun φ ↦ j ∉ subcodeSupport (H φ)) := by
      intro φ hφ
      rcases Finset.mem_image.mp hφ with ⟨c, hc, rfl⟩
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
      have hφ_ne : c • ψ ≠ 0 := fun h0 ↦
        mul_ne_zero hc0 hx₀j (congrArg (fun f : D →ₗ[F] F ↦ f ⟨x₀, hx₀D⟩) h0)
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hφ_ne, Finset.mem_univ _⟩, fun hj_mem ↦ ?_⟩
      obtain ⟨y, hy, hyj⟩ := mem_subcodeSupport.mp hj_mem
      rcases Submodule.mem_map.mp hy with ⟨u, hu_ker, rfl⟩
      have hu0 : c * u.1 j = 0 := LinearMap.mem_ker.mp hu_ker
      exact hyj ((mul_eq_zero.mp hu0).resolve_left hc0)
    have hneg_card : Fintype.card F - 1 ≤
        (V_nz.filter (fun φ ↦ j ∉ subcodeSupport (H φ))).card := by
      rw [← hF_nz_card, ← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub_neg
    have hpart := Finset.card_filter_add_card_filter_not
      (s := V_nz) (p := fun φ ↦ j ∈ subcodeSupport (H φ))
    have hq_pos : 1 ≤ Fintype.card F := Fintype.card_pos
    have hq_le_pow : Fintype.card F ≤ Fintype.card F ^ i :=
      Nat.le_self_pow (by omega : i ≠ 0) (Fintype.card F)
    rw [Finset.sum_boole, Nat.cast_id]; omega
  calc
    (Fintype.card F ^ i - 1) * generalizedHammingWeight C (i - 1)
      = ∑ _φ ∈ V_nz, generalizedHammingWeight C (i - 1) := by
          rw [Finset.sum_const, smul_eq_mul, hV_nz_card]
    _ ≤ ∑ φ ∈ V_nz, ∑ j ∈ S, if j ∈ subcodeSupport (H φ) then 1 else 0 := Finset.sum_le_sum hrow
    _ = ∑ j ∈ S, ∑ φ ∈ V_nz, if j ∈ subcodeSupport (H φ) then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _j ∈ S, (Fintype.card F ^ i - Fintype.card F) := Finset.sum_le_sum hcol
    _ = (Fintype.card F ^ i - Fintype.card F) * generalizedHammingWeight C i := by
          rw [Finset.sum_const, smul_eq_mul, hScard, mul_comm]

end GeneralizedWeightBounds

private lemma repetitionCode_fin_isOptimalLRC_one {m : ℕ} (hm : 2 ≤ m) :
    IsNondegenerate (repetitionCode (ZMod 2) (Fin m)) ∧
      ¬ IsTrivialCode (repetitionCode (ZMod 2) (Fin m)) ∧
      Module.finrank (ZMod 2) (repetitionCode (ZMod 2) (Fin m)) = 1 ∧
      (repetitionCode (ZMod 2) (Fin m) : Set (Fin m → ZMod 2)).hammingMinDist = m ∧
      IsOptimalLRC (repetitionCode (ZMod 2) (Fin m)) 1 := by
  have _ : NeZero m := ⟨by omega⟩
  let C := repetitionCode (ZMod 2) (Fin m)
  have hdim : Module.finrank (ZMod 2) C = 1 := finrank_repetitionCode
  have hd : (C : Set (Fin m → ZMod 2)).hammingMinDist = m := by
    rw [hammingMinDist_repetitionCode, Fintype.card_fin]
  have hbot : C ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  have htop : C ≠ ⊤ := fun h ↦ by
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim; omega
  have hnd : IsNondegenerate C := isNondegenerate_iff.mpr fun _ ↦
    ⟨fun _ ↦ 1, (mem_repetitionCode (ZMod 2) (Fin m)).mpr ⟨1, rfl⟩, one_ne_zero⟩
  have hloc : HasLocality (C : Set (Fin m → ZMod 2)) 1 := by
    rw [LinearCode.hasLocality_iff_forall_eq_zero]
    intro i
    let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    refine ⟨{j}, ?_, by simp, fun x hx hvan ↦ ?_⟩
    · simp only [Finset.mem_singleton]
      intro hij
      have hval := congrArg Fin.val hij
      dsimp only [j] at hval
      rcases (by omega : i.val + 1 < m ∨ i.val + 1 = m) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [heq, Nat.mod_self] at hval; omega
    · rcases (mem_repetitionCode (ZMod 2) (Fin m)).mp hx with ⟨a, rfl⟩
      exact hvan j (Finset.mem_singleton_self _)
  have hopt : IsOptimalLRC C 1 := by
    rw [isOptimalLRC_def]
    refine ⟨hbot, le_rfl, hloc, ?_⟩
    rw [hdim, hd, Fintype.card_fin]
    norm_num
    omega
  exact ⟨hnd, not_isTrivialCode_iff.mpr ⟨hbot, htop⟩, hdim, hd, hopt⟩

/-! ### 2. Field-Size Bounds from $d_1$ and $d_2$ (Theorem 5.7, Corollary 5.8) -/

section FirstTwoWeightsFieldBounds

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]

/-- **Theorem 5.7**: let $\mathcal{C} \le \mathbb{F}_q^n$ be a linear code
of dimension $k \ge 2$ and minimum distance $d$. If $d_2(\mathcal{C}) = d + s$, then
$$d \le s q.$$ -/
theorem hammingMinDist_le_mul_card_of_generalizedHammingWeight_two
    {C : LinearCode F ι} (hk : 2 ≤ Module.finrank F C) {s : ℕ}
    (hd2 : generalizedHammingWeight C 2 = (C : Set (ι → F)).hammingMinDist + s) :
    (C : Set (ι → F)).hammingMinDist ≤ s * Fintype.card F := by
  have hC : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hk; omega
  have hd1 := generalizedHammingWeight_one_eq_hammingMinDist hC
  have hhk := helleseth_generalizedHammingWeight_bound C (by decide : 1 ≤ 2) hk
  rw [hd1, hd2] at hhk
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hhk_int : ((Fintype.card F : ℤ) ^ 2 - 1) * ((C : Set (ι → F)).hammingMinDist : ℤ) ≤
      ((Fintype.card F : ℤ) ^ 2 - (Fintype.card F : ℤ)) *
        (((C : Set (ι → F)).hammingMinDist : ℤ) + (s : ℤ)) := by
    have hq2 : Fintype.card F ≤ Fintype.card F ^ 2 := by nlinarith
    have h1 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
    exact_mod_cast hhk
  have hq_int : (2 : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hq
  have hle_int : ((C : Set (ι → F)).hammingMinDist : ℤ) ≤ (s : ℤ) * (Fintype.card F : ℤ) := by
    nlinarith
  exact_mod_cast hle_int

/-- Shared gap helper for $d = d_1(\mathcal{C}) < d_2(\mathcal{C})$ and
$d \le (d_2(\mathcal{C}) - d) q$ when $\dim(\mathcal{C}) \ge 2$. -/
private lemma hammingMinDist_lt_and_le_sub_mul_card
    {C : LinearCode F ι} (hk : 2 ≤ Module.finrank F C) :
    1 ≤ (C : Set (ι → F)).hammingMinDist ∧
      (C : Set (ι → F)).hammingMinDist < generalizedHammingWeight C 2 ∧
      (C : Set (ι → F)).hammingMinDist ≤
        (generalizedHammingWeight C 2 - (C : Set (ι → F)).hammingMinDist) * Fintype.card F := by
  have hC : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hk; omega
  have hd1 := generalizedHammingWeight_one_eq_hammingMinDist hC
  have hd_pos : 1 ≤ generalizedHammingWeight C 1 :=
    one_le_generalizedHammingWeight C le_rfl (by omega)
  have hlt : generalizedHammingWeight C 1 < generalizedHammingWeight C 2 :=
    generalizedHammingWeight_lt_succ C hk
  rw [hd1] at hd_pos hlt
  have hd2_eq : generalizedHammingWeight C 2 =
      (C : Set (ι → F)).hammingMinDist +
        (generalizedHammingWeight C 2 - (C : Set (ι → F)).hammingMinDist) := by omega
  exact ⟨hd_pos, hlt, hammingMinDist_le_mul_card_of_generalizedHammingWeight_two hk hd2_eq⟩

/-- **Corollary 5.8 (lines 1100–1112)**: for any linear code $\mathcal{C} \le \mathbb{F}_q^n$ of
dimension $k \ge 2$ and minimum distance $d$,
$$d \le \frac{q}{q + 1}(n - k + 2).$$ -/
theorem hammingMinDist_le_field_div_add_one_mul_singleton
    {C : LinearCode F ι} (hk : 2 ≤ Module.finrank F C) :
    ((C : Set (ι → F)).hammingMinDist : ℝ) ≤
      ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 1)) *
        ((Fintype.card ι : ℝ) - (Module.finrank F C : ℝ) + 2) := by
  obtain ⟨_, hlt, hbound⟩ := hammingMinDist_lt_and_le_sub_mul_card hk
  have hsing := generalizedHammingWeight_le_singleton_bound C hk
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hnat : (Fintype.card F + 1) * (C : Set (ι → F)).hammingMinDist ≤
      Fintype.card F * (Fintype.card ι - Module.finrank F C + 2) := by
    have hs_le : generalizedHammingWeight C 2 - (C : Set (ι → F)).hammingMinDist ≤
        Fintype.card ι - Module.finrank F C + 2 - (C : Set (ι → F)).hammingMinDist := by omega
    have hle := hbound.trans (Nat.mul_le_mul_right (Fintype.card F) hs_le)
    have hd_le : (C : Set (ι → F)).hammingMinDist ≤
        Fintype.card ι - Module.finrank F C + 2 := by omega
    zify [hd_le] at hle ⊢; linarith
  have hreal : ((Fintype.card F : ℝ) + 1) * ((C : Set (ι → F)).hammingMinDist : ℝ) ≤
      (Fintype.card F : ℝ) * ((Fintype.card ι : ℝ) - (Module.finrank F C : ℝ) + 2) := by
    have hcast : ((Fintype.card ι - Module.finrank F C + 2 : ℕ) : ℝ) =
        (Fintype.card ι : ℝ) - (Module.finrank F C : ℝ) + 2 := by
      push_cast [Nat.cast_sub hk_le]; ring
    rw [← hcast]; exact_mod_cast hnat
  have hq1_pos : (0 : ℝ) < (Fintype.card F : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hq1_pos]; linarith

/-- Boundary witness for **Theorem 5.7 (lines 1086–1095)** at $k = 1$:
for the non-degenerate, non-trivial $[3, 1, 3]$ binary repetition code, $d_2$ is undefined in
Definition 5.5 (`1 ≤ i ≤ k`), so its totalized `generalizedHammingWeight` equals `0` and no
$s : \mathbb{N}$ can satisfy $0 = d + s$, while over $\mathbb{Z}$ with $s = -3$ one has
$d_2 = d + s$ yet $s q = -6 < 3 = d$. -/
theorem repCode3_counterexample_generalizedHammingWeight_two_bound :
    let C := repetitionCode (ZMod 2) (Fin 3)
    IsNondegenerate C ∧
      ¬ IsTrivialCode C ∧
      Module.finrank (ZMod 2) C = 1 ∧
      generalizedHammingWeight C 2 = 0 ∧
      (generalizedHammingWeight C 2 : ℤ) =
        ((C : Set (Fin 3 → ZMod 2)).hammingMinDist : ℤ) + (-3 : ℤ) ∧
      (-3 : ℤ) * (Fintype.card (ZMod 2) : ℤ) <
        ((C : Set (Fin 3 → ZMod 2)).hammingMinDist : ℤ) := by
  obtain ⟨hnd, hnt, hdim, hd, _⟩ := repetitionCode_fin_isOptimalLRC_one (m := 3) (by decide)
  let C := repetitionCode (ZMod 2) (Fin 3)
  have hd2 : generalizedHammingWeight C 2 = 0 := by
    rw [generalizedHammingWeight_def]
    have hempty : {n : ℕ | ∃ D : LinearCode (ZMod 2) (Fin 3),
        D ≤ C ∧ Module.finrank (ZMod 2) D = 2 ∧ (subcodeSupport D).ncard = n} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro D hDC hDdim _
      have hle : Module.finrank (ZMod 2) D ≤ Module.finrank (ZMod 2) C :=
        Submodule.finrank_mono hDC
      have hdimC : Module.finrank (ZMod 2) C = 1 := hdim
      omega
    rw [hempty, Nat.sInf_empty]
  refine ⟨hnd, hnt, hdim, hd2, ?_, ?_⟩
  · rw [hd2, hd]; norm_num
  · rw [hd, ZMod.card]; norm_num

/-- Counterexample to literal **Corollary 5.8 (lines 1100–1112)** at $k = 1$: the non-degenerate,
non-trivial $[3, 1, 3]$ binary repetition code `repetitionCode (ZMod 2) (Fin 3)` satisfies all
stated hypotheses with $k = 1$, $n = 3$, $q = 2$, $d = 3$, yet
$\frac{q}{q + 1}(n - k + 2) = \frac{8}{3} < 3 = d$. -/
theorem repCode3_counterexample_field_div_add_one_mul_singleton :
    let C := repetitionCode (ZMod 2) (Fin 3)
    IsNondegenerate C ∧
      ¬ IsTrivialCode C ∧
      Module.finrank (ZMod 2) C = 1 ∧
      (C : Set (Fin 3 → ZMod 2)).hammingMinDist = 3 ∧
      ((Fintype.card (ZMod 2) : ℝ) / ((Fintype.card (ZMod 2) : ℝ) + 1)) *
          ((Fintype.card (Fin 3) : ℝ) - (Module.finrank (ZMod 2) C : ℝ) + 2) <
        ((C : Set (Fin 3 → ZMod 2)).hammingMinDist : ℝ) := by
  obtain ⟨hnd, hnt, hdim, hd, _⟩ := repetitionCode_fin_isOptimalLRC_one (m := 3) (by decide)
  refine ⟨hnd, hnt, hdim, hd, ?_⟩
  rw [hdim, hd, Fintype.card_fin, ZMod.card]
  norm_num

end FirstTwoWeightsFieldBounds

/-! ### 3. The Parameters $\mu_i$, Puncture/Shorten Duality, and Theorem 5.12 -/

section MuParameterAndDuality

variable {F ι : Type*} [Field F]

/-- **Lemma 5.11(1)**: for any linear code
$\mathcal{C} \le \mathbb{F}_q^n$ and $S \subseteq [n]$,
$$\dim(\mathcal{C}(S)) + \dim(\pi_{S^c}(\mathcal{C})) = \dim(\mathcal{C}).$$ -/
theorem finrank_shortenedSubcode_add_finrank_puncture_compl [Finite ι]
    (C : LinearCode F ι) (S : Finset ι) :
    Module.finrank F (shortenedSubcode C S) +
      Module.finrank F (puncture C (S : Set ι)ᶜ) = Module.finrank F C := by
  rw [finrank_shortenedSubcode_eq_shorten, finrank_shorten_add_finrank_puncture_compl]

/-- **Lemma 5.11(2)**: for any linear code
$\mathcal{C} \le \mathbb{F}_q^n$ and $S \subseteq [n]$,
$$\pi_S(\mathcal{C})^\perp = \pi_S(\mathcal{C}^\perp(S)).$$ -/
theorem euclideanDual_puncture_eq_shorten_euclideanDual [Fintype ι]
    (C : LinearCode F ι) (S : Finset ι) :
    Submodule.euclideanDual (puncture C (S : Set ι)) =
      shorten (Submodule.euclideanDual C) (S : Set ι) :=
  euclideanDual_puncture (S : Set ι) C

/-- Subadditivity of punctured code dimension across a union $S \cup A$ (Claim B proof,
lines 1197–1200):
$\dim(\pi_{S \cup A}(\mathcal{C})) \le \dim(\pi_S(\mathcal{C})) + \dim(\pi_A(\mathcal{C})) \le
\dim(\pi_S(\mathcal{C})) + |A|$. -/
private lemma finrank_puncture_union_le [Finite ι] (C : LinearCode F ι) (S A : Set ι) :
    Module.finrank F (puncture C (S ∪ A)) ≤
      Module.finrank F (puncture C S) + Module.finrank F (puncture C A) ∧
    Module.finrank F (puncture C (S ∪ A)) ≤
      Module.finrank F (puncture C S) + A.ncard := by
  let f : puncture C (S ∪ A) →ₗ[F] puncture C S × puncture C A :=
    { toFun := fun u ↦
        (⟨fun j : ↥S ↦ u.1 ⟨j.1, Or.inl j.2⟩, by
            rcases mem_puncture.mp u.2 with ⟨x, hxC, hxu⟩
            exact mem_puncture.mpr ⟨x, hxC, fun j ↦ hxu ⟨j.1, Or.inl j.2⟩⟩⟩,
         ⟨fun j : ↥A ↦ u.1 ⟨j.1, Or.inr j.2⟩, by
            rcases mem_puncture.mp u.2 with ⟨x, hxC, hxu⟩
            exact mem_puncture.mpr ⟨x, hxC, fun j ↦ hxu ⟨j.1, Or.inr j.2⟩⟩⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfinj : Function.Injective f := by
    intro u v huv; ext ⟨j, hj⟩
    rcases hj with hjS | hjA
    · exact congrFun (congrArg Subtype.val (congrArg Prod.fst huv)) ⟨j, hjS⟩
    · exact congrFun (congrArg Subtype.val (congrArg Prod.snd huv)) ⟨j, hjA⟩
  have hle1 : Module.finrank F (puncture C (S ∪ A)) ≤
      Module.finrank F (puncture C S) + Module.finrank F (puncture C A) := by
    have h := LinearMap.finrank_le_finrank_of_injective hfinj
    rwa [Module.finrank_prod] at h
  have hleA : Module.finrank F (puncture C A) ≤ A.ncard := by
    classical
    let _ : Fintype ι := Fintype.ofFinite ι
    have h := Submodule.finrank_le (puncture C A)
    rw [Module.finrank_fintype_fun_eq_card] at h
    have hc : Fintype.card ↥A = A.ncard := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    omega
  exact ⟨hle1, by omega⟩

/-- RREF shortening selection inside $T = S^c$ (Claim B proof, lines 1190–1194): whenever
$i \le \dim(\mathcal{C}(T))$, there exists a coordinate subset $D \subseteq T$ such that
$\dim(\mathcal{C}(D)) = i$ and $d_i(\mathcal{C}) \le |D|$. -/
private lemma exists_subset_finrank_shorten_eq [Finite ι] (C : LinearCode F ι) {T : Set ι} {i : ℕ}
    (hi : i ≤ Module.finrank F (shorten C T)) :
    ∃ D : Set ι, D ⊆ T ∧ Module.finrank F (shorten C D) = i ∧
      generalizedHammingWeight C i ≤ D.ncard := by
  let P : Set ℕ := {c : ℕ | ∃ D : Set ι, D ⊆ T ∧ i ≤ Module.finrank F (shorten C D) ∧ D.ncard = c}
  obtain ⟨D, hDT, hiD, hDcard⟩ := Nat.sInf_mem (s := P) ⟨T.ncard, T, Set.Subset.rfl, hi, rfl⟩
  have hghw : generalizedHammingWeight C i ≤ D.ncard := by
    obtain ⟨W, hWC, hWdim, hWsupp⟩ := exists_subcode_finrank_eq_and_subcodeSupport_subset C hiD
    exact (generalizedHammingWeight_le_ncard_subcodeSupport hWC hWdim).trans
      (Set.ncard_le_ncard hWsupp)
  refine ⟨D, hDT, le_antisymm ?_ hiD, hghw⟩
  by_contra hgt; push Not at hgt
  have hDpos : 0 < D.ncard := by
    by_contra h0
    have hDempty : D = ∅ := (Set.ncard_eq_zero).mp (by omega)
    subst hDempty
    have hdim0 : Module.finrank F (shorten C (∅ : Set ι)) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨i₀, hi₀⟩ : D.Nonempty := (Set.ncard_pos).mp hDpos
  let D' : Set ι := D \ {i₀}
  have hD'T : D' ⊆ T := Set.sdiff_subset.trans hDT
  have hD'card : D'.ncard = D.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hi₀
  let N : LinearCode F ι := C ⊓ Submodule.pi Dᶜ fun _ ↦ (⊥ : Submodule F F)
  let N' : LinearCode F ι := C ⊓ Submodule.pi D'ᶜ fun _ ↦ (⊥ : Submodule F F)
  let φ : N →ₗ[F] F := (LinearMap.proj i₀).comp N.subtype
  have hker_le : (LinearMap.ker φ).map N.subtype ≤ N' := by
    rintro x ⟨u, hu_ker, rfl⟩
    refine ⟨u.2.1, Submodule.mem_pi.mpr fun j hj ↦ ?_⟩
    by_cases hji₀ : j = i₀
    · subst hji₀; simpa [φ] using LinearMap.mem_ker.mp hu_ker
    · exact Submodule.mem_pi.mp u.2.2 j fun hj_in ↦ hj ⟨hj_in, hji₀⟩
  have hrn := φ.finrank_range_add_finrank_ker
  have hrange_le : Module.finrank F (LinearMap.range φ) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
  have hker_dim : Module.finrank F (LinearMap.ker φ) ≤ Module.finrank F N' := by
    rw [← Submodule.finrank_map_subtype_eq]; exact Submodule.finrank_mono hker_le
  have hN : Module.finrank F (shorten C D) = Module.finrank F N := finrank_shorten_eq C D
  have hN' : Module.finrank F (shorten C D') = Module.finrank F N' := finrank_shorten_eq C D'
  have hiD' : i ≤ Module.finrank F (shorten C D') := by omega
  have hmin := Nat.sInf_le (s := P) ⟨D', hD'T, hiD', rfl⟩
  omega

variable [Fintype ι]

/-- **Notation 5.9 (lines 1123–1129)**: the parameter $\mu_i(\mathcal{C})$ of a
linear code $\mathcal{C}$, defined as the smallest positive dimension $t \ge 1$ such that all
$t$-dimensional subcodes $\mathcal{D} \le \mathcal{C}^\perp$ have coordinate support of size at
least $n - k^\perp - (i - 1) + t = k + t - (i - 1)$. -/
noncomputable def muParam (C : LinearCode F ι) (i : ℕ) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧
    ∀ D : LinearCode F ι, D ≤ Submodule.euclideanDual C → Module.finrank F D = t →
      Module.finrank F C + t - (i - 1) ≤ (subcodeSupport D).ncard}

/-- Definitional expansion of `muParam`. -/
theorem muParam_def (C : LinearCode F ι) (i : ℕ) :
    muParam C i =
      sInf {t : ℕ | 1 ≤ t ∧
        ∀ D : LinearCode F ι, D ≤ Submodule.euclideanDual C → Module.finrank F D = t →
          Module.finrank F C + t - (i - 1) ≤ (subcodeSupport D).ncard} := by
  rfl

private lemma muParam_set_nonempty (C : LinearCode F ι) (i : ℕ) :
    {t : ℕ | 1 ≤ t ∧
      ∀ D : LinearCode F ι, D ≤ Submodule.euclideanDual C → Module.finrank F D = t →
        Module.finrank F C + t - (i - 1) ≤ (subcodeSupport D).ncard}.Nonempty := by
  refine ⟨Fintype.card ι + 1, by omega, fun D _ hdim ↦ ?_⟩
  have hle : Module.finrank F D ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le D
  omega

private lemma muParam_mem (C : LinearCode F ι) (i : ℕ) :
    1 ≤ muParam C i ∧
      ∀ D : LinearCode F ι, D ≤ Submodule.euclideanDual C →
        Module.finrank F D = muParam C i →
          Module.finrank F C + muParam C i - (i - 1) ≤ (subcodeSupport D).ncard :=
  Nat.sInf_mem (muParam_set_nonempty C i)

/-- `1 ≤ muParam C i` for every linear code `C` and index `i`. -/
theorem one_le_muParam (C : LinearCode F ι) (i : ℕ) :
    1 ≤ muParam C i :=
  (muParam_mem C i).1

/-- **Claim B (lines 1158–1168)**: for any linear code
$\mathcal{C} \le \mathbb{F}_q^n$ of dimension $k$ and $1 \le i \le k$,
$$\mu_i(\mathcal{C}) \ge n - k + i + 1 - d_i(\mathcal{C}).$$ -/
theorem le_muParam_claim_a (C : LinearCode F ι) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ Module.finrank F C) :
    Fintype.card ι - Module.finrank F C + i + 1 - generalizedHammingWeight C i ≤
      muParam C i := by
  classical
  obtain ⟨hmu1, hmu_all⟩ := muParam_mem C i
  obtain ⟨D, hDC, hDdim, hDsupp⟩ := exists_subcode_ncard_subcodeSupport_eq C hi
  let S : Set ι := subcodeSupport D
  have hi_le_short : i ≤ Module.finrank F (shorten C S) :=
    hDdim ▸ finrank_le_finrank_shorten_of_subcodeSupport_subset hDC Set.Subset.rfl
  have hlem1 := finrank_shorten_add_finrank_puncture_compl C S
  have hdual := Submodule.finrank_add_finrank_euclideanDual (puncture C Sᶜ)
  rw [euclideanDual_puncture Sᶜ C] at hdual
  have hSc_card : Fintype.card ↥Sᶜ = Fintype.card ι - generalizedHammingWeight C i := by
    have hsum := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card, hDsupp] at hsum
    have hc : Sᶜ.ncard = Fintype.card ↥Sᶜ := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    omega
  rw [hSc_card] at hdual
  have hsing := generalizedHammingWeight_le_singleton_bound C hi
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  let t₀ := Fintype.card ι - Module.finrank F C + i - generalizedHammingWeight C i
  have hshort_dual_ge : t₀ ≤ Module.finrank F (shorten (Submodule.euclideanDual C) Sᶜ) := by
    dsimp only [t₀]; omega
  by_contra hlt; push Not at hlt
  have hmu_le_t₀ : muParam C i ≤ t₀ := by dsimp only [t₀] at *; omega
  have ht0_le_dual : t₀ ≤ Module.finrank F (Submodule.euclideanDual C) :=
    hshort_dual_ge.trans (finrank_shorten_le (Submodule.euclideanDual C) Sᶜ)
  obtain ⟨D₀, hD₀C, hD₀dim, hD₀supp⟩ :=
    exists_subcode_finrank_eq_and_subcodeSupport_subset (Submodule.euclideanDual C) hshort_dual_ge
  have hdt0_le : generalizedHammingWeight (Submodule.euclideanDual C) t₀ ≤
      Fintype.card ι - generalizedHammingWeight C i := by
    refine (generalizedHammingWeight_le_ncard_subcodeSupport hD₀C hD₀dim).trans ?_
    refine (Set.ncard_le_ncard hD₀supp).trans ?_
    have hc : Sᶜ.ncard = Fintype.card ↥Sᶜ := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    omega
  have hstep : ∀ d : ℕ, muParam C i + d ≤ t₀ →
      generalizedHammingWeight (Submodule.euclideanDual C) (muParam C i) + d ≤
        generalizedHammingWeight (Submodule.euclideanDual C) (muParam C i + d) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hprev := ih (by omega)
      have hlt_s := generalizedHammingWeight_lt_succ (Submodule.euclideanDual C)
        (r := muParam C i + d)
        (by omega : (muParam C i + d) + 1 ≤ Module.finrank F (Submodule.euclideanDual C))
      have hadd : muParam C i + (d + 1) = (muParam C i + d) + 1 := by omega
      rw [hadd]; omega
  have hgap := hstep (t₀ - muParam C i) (by omega)
  have heq : muParam C i + (t₀ - muParam C i) = t₀ := by omega
  rw [heq] at hgap
  obtain ⟨D_min, hD_minC, hD_mindim, hD_minsupp⟩ :=
    exists_subcode_ncard_subcodeSupport_eq (Submodule.euclideanDual C)
      (hmu_le_t₀.trans ht0_le_dual)
  have hmin_ge := hmu_all D_min hD_minC hD_mindim
  rw [hD_minsupp] at hmin_ge
  dsimp only [t₀] at hgap hdt0_le hmu_le_t₀
  omega

/-- **Claim C (lines 1172–1210)**: for any linear code
$\mathcal{C} \le \mathbb{F}_q^n$ of dimension $k$ and $1 \le i \le k$,
$$\mu_i(\mathcal{C}) \le n - k + i + 1 - d_i(\mathcal{C}).$$ -/
theorem muParam_le_claim_b (C : LinearCode F ι) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ Module.finrank F C) :
    muParam C i ≤
      Fintype.card ι - Module.finrank F C + i + 1 - generalizedHammingWeight C i := by
  classical
  have hsing := generalizedHammingWeight_le_singleton_bound C hi
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rcases eq_or_lt_of_le (one_le_muParam C i) with hEq1 | hmu2
  · omega
  · have hnot : muParam C i - 1 ∉
        {t : ℕ | 1 ≤ t ∧
          ∀ D : LinearCode F ι, D ≤ Submodule.euclideanDual C → Module.finrank F D = t →
            Module.finrank F C + t - (i - 1) ≤ (subcodeSupport D).ncard} := by
      intro hmem; have hle : muParam C i ≤ muParam C i - 1 := Nat.sInf_le hmem; omega
    simp only [Set.mem_ofPred, not_and, not_forall, not_le] at hnot
    obtain ⟨D₀, hD₀C, hD₀dim, hD₀lt⟩ := hnot (by omega)
    have hmu_sub_le : muParam C i - 1 ≤ Module.finrank F (Submodule.euclideanDual C) :=
      hD₀dim ▸ Submodule.finrank_mono hD₀C
    obtain ⟨D, hDC, hDdim, hDsupp⟩ :=
      exists_subcode_ncard_subcodeSupport_eq (Submodule.euclideanDual C) hmu_sub_le
    let S : Set ι := subcodeSupport D
    have hS_le : S.ncard ≤ Module.finrank F C - i + (muParam C i - 1) := by
      have hle := generalizedHammingWeight_le_ncard_subcodeSupport hD₀C hD₀dim
      rw [← hDsupp] at hle; change S.ncard ≤ (subcodeSupport D₀).ncard at hle; omega
    have hshort_eq : Module.finrank F (shorten (Submodule.euclideanDual C) S) =
        muParam C i - 1 := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        obtain ⟨D', hD'C, hD'dim, hD'supp⟩ :=
          exists_subcode_finrank_eq_and_subcodeSupport_subset (Submodule.euclideanDual C)
            (by omega : muParam C i ≤ Module.finrank F (shorten (Submodule.euclideanDual C) S))
        have hmu_le_dual : muParam C i ≤ Module.finrank F (Submodule.euclideanDual C) :=
          hD'dim ▸ Submodule.finrank_mono hD'C
        have hlt_s :
            generalizedHammingWeight (Submodule.euclideanDual C) (muParam C i - 1) <
              generalizedHammingWeight (Submodule.euclideanDual C) ((muParam C i - 1) + 1) :=
          generalizedHammingWeight_lt_succ (Submodule.euclideanDual C)
            (by omega : (muParam C i - 1) + 1 ≤ Module.finrank F (Submodule.euclideanDual C))
        have hadd : (muParam C i - 1) + 1 = muParam C i := by omega
        rw [hadd, ← hDsupp] at hlt_s
        have hle_s : generalizedHammingWeight (Submodule.euclideanDual C) (muParam C i) ≤
            (subcodeSupport D).ncard :=
          (generalizedHammingWeight_le_ncard_subcodeSupport hD'C hD'dim).trans
            (Set.ncard_le_ncard hD'supp)
        omega
      · exact hDdim ▸ finrank_le_finrank_shorten_of_subcodeSupport_subset hDC Set.Subset.rfl
    have hdual_S := Submodule.finrank_add_finrank_euclideanDual (puncture C S)
    rw [euclideanDual_puncture S C, hshort_eq] at hdual_S
    have hcard_S : Fintype.card ↥S = S.ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    rw [hcard_S] at hdual_S
    have hlem1_Sc := finrank_shorten_add_finrank_puncture_compl C Sᶜ
    rw [compl_compl] at hlem1_Sc
    obtain ⟨D_supp, hD_supp_sub, hD_supp_dim, hdi_le⟩ :=
      exists_subset_finrank_shorten_eq C (by omega : i ≤ Module.finrank F (shorten C Sᶜ))
    let A : Set ι := Sᶜ \ D_supp
    have hDc_eq : D_suppᶜ = S ∪ A := by
      ext j; simp only [A, Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
      have := @hD_supp_sub j; tauto
    have hlem1_D := finrank_shorten_add_finrank_puncture_compl C D_supp
    rw [hD_supp_dim, hDc_eq] at hlem1_D
    have hpunc_SA : Module.finrank F (puncture C (S ∪ A)) = Module.finrank F C - i := by omega
    have hA_bound := (finrank_puncture_union_le C S A).2
    rw [hpunc_SA] at hA_bound
    have hunion_card : (S ∪ A).ncard = S.ncard + A.ncard :=
      Set.ncard_union_eq (Set.disjoint_of_subset_right Set.sdiff_subset disjoint_compl_right)
    have hDc_card : D_suppᶜ.ncard = Fintype.card ι - D_supp.ncard := by
      have hsum := Set.ncard_add_ncard_compl D_supp
      rw [Nat.card_eq_fintype_card] at hsum; omega
    rw [hDc_eq] at hDc_card; omega

/-- **Theorem 5.12 (solved for $\mu_i(\mathcal{C})$)**: for any linear
code $\mathcal{C} \le \mathbb{F}_q^n$ of dimension $k$ and $1 \le i \le k$,
$$\mu_i(\mathcal{C}) = n - k + i + 1 - d_i(\mathcal{C}).$$ -/
theorem muParam_eq_sub_generalizedHammingWeight (C : LinearCode F ι) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ Module.finrank F C) :
    muParam C i =
      Fintype.card ι - Module.finrank F C + i + 1 - generalizedHammingWeight C i :=
  le_antisymm (muParam_le_claim_b C hi1 hi) (le_muParam_claim_a C hi1 hi)

/-- **Theorem 5.12**: for any linear code
$\mathcal{C} \le \mathbb{F}_q^n$ of dimension $k$ and $1 \le i \le k$,
$$d_i(\mathcal{C}) = n - k + i + 1 - \mu_i(\mathcal{C}).$$ -/
theorem generalizedHammingWeight_eq_sub_muParam (C : LinearCode F ι) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ Module.finrank F C) :
    generalizedHammingWeight C i =
      Fintype.card ι - Module.finrank F C + i + 1 - muParam C i := by
  have hmu := muParam_eq_sub_generalizedHammingWeight C hi1 hi
  have hsing := generalizedHammingWeight_le_singleton_bound C hi
  omega

/-- **Notation 5.9 (dual GHW formula)**: whenever
$i + 1 \le d_i(\mathcal{C})$ (in particular whenever $d(\mathcal{C}) \ge 2$ and $1 \le i \le k$),
$\mu_i(\mathcal{C}) \le n - k = \dim(\mathcal{C}^\perp)$ and
$$\mu_i(\mathcal{C}) = \min\{t : 1 \le t \le n - k,\ d^\perp_t \ge n - k^\perp - (i - 1) + t\}.$$ -/
theorem muParam_eq_sInf_generalizedHammingWeight_euclideanDual (C : LinearCode F ι) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ Module.finrank F C)
    (hdi : i + 1 ≤ generalizedHammingWeight C i) :
    muParam C i =
      sInf {t : ℕ | 1 ≤ t ∧ t ≤ Fintype.card ι - Module.finrank F C ∧
        Fintype.card ι - (Fintype.card ι - Module.finrank F C) + t - (i - 1) ≤
          generalizedHammingWeight (Submodule.euclideanDual C) t} := by
  have hmu_eq := muParam_eq_sub_generalizedHammingWeight C hi1 hi
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hmu_le_nk : muParam C i ≤ Fintype.card ι - Module.finrank F C := by omega
  have hdual_dim : Module.finrank F (Submodule.euclideanDual C) =
      Fintype.card ι - Module.finrank F C := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C; omega
  have hsub_nk : Fintype.card ι - (Fintype.card ι - Module.finrank F C) =
      Module.finrank F C := by omega
  obtain ⟨hmu1, hmu_all⟩ := muParam_mem C i
  have hmu_in : muParam C i ∈
      {t : ℕ | 1 ≤ t ∧ t ≤ Fintype.card ι - Module.finrank F C ∧
        Fintype.card ι - (Fintype.card ι - Module.finrank F C) + t - (i - 1) ≤
          generalizedHammingWeight (Submodule.euclideanDual C) t} := by
    refine ⟨hmu1, hmu_le_nk, ?_⟩
    rw [hsub_nk, le_generalizedHammingWeight_iff (by omega)]; exact hmu_all
  apply le_antisymm
  · refine le_csInf ⟨muParam C i, hmu_in⟩ fun t ht ↦ ?_
    rcases ht with ⟨ht1, ht_nk, ht_ghw⟩
    rw [hsub_nk, le_generalizedHammingWeight_iff (by omega)] at ht_ghw
    exact Nat.sInf_le ⟨ht1, ht_ghw⟩
  · exact Nat.sInf_le hmu_in

end MuParameterAndDuality

/-! ### 4. Locality Lower Bound on $\mu_i$ and LRC Generalized Weight Bounds (5.13–5.15) -/

section LocalityMuBounds

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Greedy dual-subcode construction (Lemma 5.13 proof, lines 1224–1226): if $\mathcal{C}$ has
locality $r$, then for any $t \ge 1$ with $(t - 1) r < \dim(\mathcal{C})$, there exists a
$t$-dimensional subcode $\mathcal{D} \le \mathcal{C}^\perp$ spanned by $t$ linearly independent
dual codewords of weight at most $r + 1$, so $|\sigma(\mathcal{D})| \le t (r + 1)$. -/
private lemma exists_dual_subcode_finrank_eq_and_ncard_le_of_hasLocality
    {C : LinearCode F ι} {r : ℕ} (hloc : HasLocality (C : Set (ι → F)) r) :
    ∀ t : ℕ, (t = 0 ∨ (t - 1) * r < Module.finrank F C) →
      ∃ D : LinearCode F ι, D ≤ Submodule.euclideanDual C ∧
        Module.finrank F D = t ∧ (subcodeSupport D).ncard ≤ t * (r + 1) := by
  classical
  intro t
  induction t with
  | zero => intro _; exact ⟨⊥, bot_le, finrank_bot F (ι → F), by simp⟩
  | succ t ih =>
    intro ht
    have htr_lt : t * r < Module.finrank F C := by
      rcases ht with h0 | hlt
      · omega
      · simpa using hlt
    obtain ⟨D, hDC, hDdim, hDsupp⟩ := ih (by
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr (lt_of_le_of_lt (Nat.mul_le_mul_right r (by omega)) htr_lt))
    let S : Finset ι := (subcodeSupport D).toFinset
    have hScard : S.card = (subcodeSupport D).ncard :=
      (Set.ncard_eq_toFinset_card' (subcodeSupport D)).symm
    have hD_le_short : t ≤ Module.finrank F (shorten (Submodule.euclideanDual C) (S : Set ι)) :=
      hDdim ▸ finrank_le_finrank_shorten_of_subcodeSupport_subset hDC
        fun j hj ↦ Finset.mem_coe.mpr (Set.mem_toFinset.mpr hj)
    have hdual_S := Submodule.finrank_add_finrank_euclideanDual (puncture C (S : Set ι))
    rw [euclideanDual_puncture (S : Set ι) C] at hdual_S
    have hcard_coe : Fintype.card ↥(S : Set ι) = S.card := Fintype.card_coe S
    rw [hcard_coe] at hdual_S
    have hpunc_lt : Module.finrank F (puncture C (S : Set ι)) < Module.finrank F C := by
      have : t * (r + 1) = t * r + t := by ring
      omega
    have hlem1 := finrank_shorten_add_finrank_puncture_compl C (S : Set ι)ᶜ
    rw [compl_compl] at hlem1
    have hshort_pos : 1 ≤ Module.finrank F (shorten C (S : Set ι)ᶜ) := by omega
    obtain ⟨W, hWC, hWdim, hWsupp⟩ :=
      exists_subcode_finrank_eq_and_subcodeSupport_subset C hshort_pos
    have hW_pos : 0 < (subcodeSupport W).ncard := by
      have h1 := one_le_generalizedHammingWeight W le_rfl (by omega : 1 ≤ Module.finrank F W)
      rw [← hWdim, generalizedHammingWeight_finrank_eq_ncard_subcodeSupport] at h1; omega
    obtain ⟨j₀, hj₀W⟩ : (subcodeSupport W).Nonempty := (Set.ncard_pos).mp hW_pos
    have hj₀_not_D : j₀ ∉ subcodeSupport D := by
      have hj₀Sc : j₀ ∈ (S : Set ι)ᶜ := hWsupp hj₀W; simpa [S] using hj₀Sc
    obtain ⟨x, hx_dual, hj₀x, hwt_x⟩ := (hasLocality_iff_exists_dual_support.mp hloc) j₀
    have hxj₀ : x j₀ ≠ 0 := mem_wordSupport.mp hj₀x
    have hx_not_D : x ∉ D := fun hxD ↦ hj₀_not_D (mem_subcodeSupport.mpr ⟨x, hxD, hxj₀⟩)
    have hx0 : x ≠ 0 := fun h0 ↦ hxj₀ (by simp [h0])
    let D' : LinearCode F ι := D ⊔ Submodule.span F ({x} : Set (ι → F))
    have hD'C : D' ≤ Submodule.euclideanDual C :=
      sup_le hDC (by simpa [Submodule.span_singleton_le_iff_mem] using hx_dual)
    have hinf_bot : (D ⊓ Submodule.span F ({x} : Set (ι → F)) : LinearCode F ι) = ⊥ := by
      rw [eq_bot_iff]; intro y hy; rw [Submodule.mem_bot]
      rcases Submodule.mem_span_singleton.mp hy.2 with ⟨c, rfl⟩
      by_cases hc0 : c = 0
      · simp [hc0]
      · exact False.elim (hx_not_D (by simpa [inv_smul_smul₀ hc0] using D.smul_mem c⁻¹ hy.1))
    have hD'dim : Module.finrank F D' = t + 1 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq D
        (Submodule.span F ({x} : Set (ι → F)))
      rw [hinf_bot, finrank_bot, add_zero, hDdim, finrank_span_singleton hx0] at hsup
      exact hsup
    have hD'supp : (subcodeSupport D').ncard ≤ (t + 1) * (r + 1) := by
      have hsup_eq : subcodeSupport D' = subcodeSupport D ∪ Function.support x := by
        rw [subcodeSupport_sup, subcodeSupport_span_singleton]
      rw [hsup_eq]
      refine (Set.ncard_union_le _ _).trans ?_
      rw [← hammingNorm_eq_ncard_support]
      have : (t + 1) * (r + 1) = t * (r + 1) + (r + 1) := by ring
      omega
    exact ⟨D', hD'C, hD'dim, hD'supp⟩

/-- **Lemma 5.13 (lines 1217–1231)**: let $\mathcal{C} \le \mathbb{F}_q^n$ be an LRC of dimension
$k$ and locality $r \ge 1$. Then for all $1 \le i \le k$,
$$\mu_i(\mathcal{C}) \ge \left\lceil \frac{k - (i - 1)}{r} \right\rceil.$$ -/
theorem ceil_sub_div_le_muParam {C : LinearCode F ι} {r i : ℕ}
    (hr : 1 ≤ r) (hloc : HasLocality (C : Set (ι → F)) r)
    (hi1 : 1 ≤ i) (hi : i ≤ Module.finrank F C) :
    ⌈((Module.finrank F C - (i - 1) : ℕ) : ℚ) / (r : ℚ)⌉₊ ≤ muParam C i := by
  obtain ⟨hmu1, hmu_all⟩ := muParam_mem C i
  by_contra hlt; push Not at hlt
  let m : ℕ := Module.finrank F C - (i - 1)
  have hceil_eq : ⌈((Module.finrank F C - (i - 1) : ℕ) : ℚ) / (r : ℚ)⌉₊ = (m + r - 1) / r :=
    ceil_rat_div_eq m hr
  rw [hceil_eq] at hlt
  have hmu_mul_lt : muParam C i * r < m := by
    have hmul := Nat.mul_le_mul_right r (by omega : muParam C i + 1 ≤ (m + r - 1) / r)
    have hdiv := Nat.div_mul_le_self (m + r - 1) r
    have hexp : (muParam C i + 1) * r = muParam C i * r + r := by ring
    omega
  have hprev_lt : (muParam C i - 1) * r < Module.finrank F C := by
    have hle := Nat.mul_le_mul_right r (Nat.sub_le (muParam C i) 1)
    omega
  obtain ⟨D, hDC, hDdim, hDsupp⟩ :=
    exists_dual_subcode_finrank_eq_and_ncard_le_of_hasLocality hloc (muParam C i) (Or.inr hprev_lt)
  have hge := hmu_all D hDC hDdim
  have hmul_exp : muParam C i * (r + 1) = muParam C i * r + muParam C i := by ring
  dsimp only [m] at hmu_mul_lt; omega

/-- Any nonzero linear code `C : LinearCode F ι` with locality `r` has minimum Hamming distance
at least `2`. -/
private lemma two_le_hammingMinDist_of_hasLocality [DecidableEq F]
    {C : LinearCode F ι} (hC : C ≠ ⊥) {r : ℕ} (hloc : HasLocality (C : Set (ι → F)) r) :
    2 ≤ (C : Set (ι → F)).hammingMinDist := by
  have hadd_ne : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  rw [← Submodule.coe_toAddSubgroup C, Set.le_hammingMinDist_iff_hammingNorm hadd_ne]
  intro x hx hx0
  have hpos : 0 < hammingNorm x := hammingNorm_pos_iff.mpr hx0
  by_contra hlt2
  have hwt1 : hammingNorm x = 1 := by omega
  rw [← card_wordSupport, Finset.card_eq_one] at hwt1
  obtain ⟨i, hi_supp⟩ := hwt1
  have hxi : x i ≠ 0 := mem_wordSupport.mp (by simp [hi_supp])
  obtain ⟨S, hiS, _, hrep⟩ := (LinearCode.hasLocality_iff_forall_eq_zero C r).mp hloc i
  have hvan : ∀ j ∈ S, x j = 0 := fun j hj ↦ by
    by_contra hxj
    have hj_mem : j ∈ wordSupport x := mem_wordSupport.mpr hxj
    rw [hi_supp, Finset.mem_singleton] at hj_mem
    exact hiS (hj_mem ▸ hj)
  exact hxi (hrep x hx hvan)

/-- **Corollary 5.14 (lines 1235–1241)**: let $\mathcal{C} \le \mathbb{F}_q^n$ be a nonzero linear
code of dimension $k$, locality $r \ge 1$, and dual code $\mathcal{C}^\perp$ of dimension
$k^\perp = n - k$. Then $\mathcal{C}$ is an optimal LRC if and only if
$$d^\perp_{\lceil k / r \rceil} = n - k^\perp + \left\lceil \frac{k}{r} \right\rceil.$$ -/
theorem isOptimalLRC_iff_dual_generalizedHammingWeight [DecidableEq F]
    {C : LinearCode F ι} (hC : C ≠ ⊥) {r : ℕ} (hr : 1 ≤ r)
    (hloc : HasLocality (C : Set (ι → F)) r) :
    IsOptimalLRC C r ↔
      generalizedHammingWeight (Submodule.euclideanDual C)
        ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ =
          Fintype.card ι - Module.finrank F (Submodule.euclideanDual C) +
            ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ := by
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hdual_dim : Module.finrank F (Submodule.euclideanDual C) =
      Fintype.card ι - Module.finrank F C := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C; omega
  have hd2 : 2 ≤ (C : Set (ι → F)).hammingMinDist :=
    two_le_hammingMinDist_of_hasLocality hC hloc
  have hsing_add := generalized_singleton_bound_add hC hr hloc
  have hceil : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ ≤ Fintype.card ι - Module.finrank F C := by
    omega
  let m := ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊
  have hm1 : 1 ≤ m := by
    dsimp only [m]; rw [ceil_rat_div_eq _ hr]; exact Nat.div_pos (by omega) (by omega)
  have hm_le_dual : m ≤ Module.finrank F (Submodule.euclideanDual C) := hdual_dim ▸ hceil
  have hd1 := generalizedHammingWeight_one_eq_hammingMinDist hC
  have hthm11 := generalizedHammingWeight_eq_sub_muParam C le_rfl hk1
  have hmu_eq := muParam_eq_sub_generalizedHammingWeight C le_rfl hk1
  rw [hd1] at hthm11 hmu_eq
  have hlem12 := ceil_sub_div_le_muParam hr hloc le_rfl hk1
  simp only [Nat.sub_self, Nat.sub_zero] at hlem12
  change m ≤ muParam C 1 at hlem12
  have hsing_dual := generalizedHammingWeight_le_singleton_bound (Submodule.euclideanDual C)
    hm_le_dual
  have hsub_dual : Fintype.card ι - Module.finrank F (Submodule.euclideanDual C) =
      Module.finrank F C := by omega
  rw [hsub_dual]
  rw [hsub_dual] at hsing_dual
  rw [isOptimalLRC_def]
  constructor
  · rintro ⟨_, _, _, hopt⟩
    have hmu_m : muParam C 1 = m := by dsimp only [m] at *; omega
    obtain ⟨_, hmu_all⟩ := muParam_mem C 1
    rw [hmu_m] at hmu_all; simp only [Nat.sub_self, Nat.sub_zero] at hmu_all
    exact le_antisymm hsing_dual ((le_generalizedHammingWeight_iff hm_le_dual).mpr hmu_all)
  · intro hghw
    refine ⟨hC, hr, hloc, ?_⟩
    have hm_in : m ∈ {t : ℕ | 1 ≤ t ∧
        ∀ D : LinearCode F ι, D ≤ Submodule.euclideanDual C → Module.finrank F D = t →
          Module.finrank F C + t - (1 - 1) ≤ (subcodeSupport D).ncard} := by
      refine ⟨hm1, ?_⟩; simp only [Nat.sub_self, Nat.sub_zero]
      exact (le_generalizedHammingWeight_iff hm_le_dual).mp hghw.ge
    have hmu_m : muParam C 1 = m := le_antisymm (Nat.sInf_le hm_in) hlem12
    have hd_le_sing : (C : Set (ι → F)).hammingMinDist ≤
        Fintype.card ι - Module.finrank F C + 1 :=
      hd1 ▸ generalizedHammingWeight_le_singleton_bound C hk1
    dsimp only [m] at *; omega

/-- **Corollary 5.15 (lines 1243–1254)**: let $\mathcal{C} \le \mathbb{F}_q^n$ be an LRC of
dimension $k$ and locality $r \ge 1$. Then for all $1 \le i \le k$,
$$d_i(\mathcal{C}) \le n - k + i -
  \left(\left\lceil \frac{k - (i - 1)}{r} \right\rceil - 1\right).$$ -/
theorem generalizedHammingWeight_le_lrc_bound {C : LinearCode F ι} {r i : ℕ}
    (hr : 1 ≤ r) (hloc : HasLocality (C : Set (ι → F)) r)
    (hi1 : 1 ≤ i) (hi : i ≤ Module.finrank F C) :
    generalizedHammingWeight C i ≤
      Fintype.card ι - Module.finrank F C + i -
        (⌈((Module.finrank F C - (i - 1) : ℕ) : ℚ) / (r : ℚ)⌉₊ - 1) := by
  have hthm11 := generalizedHammingWeight_eq_sub_muParam C hi1 hi
  have hlem12 := ceil_sub_div_le_muParam hr hloc hi1 hi
  have hceil_pos : 1 ≤ ⌈((Module.finrank F C - (i - 1) : ℕ) : ℚ) / (r : ℚ)⌉₊ := by
    rw [ceil_rat_div_eq _ hr]; exact Nat.div_pos (by omega) (by omega)
  omega

end LocalityMuBounds

/-! ### 5. Second Generalized Weight and Field-Size Bounds for LRCs (5.17–5.22) -/

section OptimalLRCFieldBounds

/-- Ceiling-step identity for $\lceil (k - 1) / r \rceil$ vs $\lceil k / r \rceil$ when
$k \not\equiv 1 \pmod r$ ($k \ge 2$, $r \ge 1$). -/
private lemma ceil_sub_one_div_eq_of_not_modEq {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hmod : ¬ (k ≡ 1 [MOD r])) :
    ⌈((k - 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ = ⌈(k : ℚ) / (r : ℚ)⌉₊ := by
  rw [ceil_rat_div_eq (k - 1) hr, ceil_rat_div_eq k hr]
  have h1 : k - 1 + r - 1 = (k - 2) + r := by omega
  have h2 : k + r - 1 = (k - 1) + r := by omega
  rw [h1, h2, Nat.add_div_right _ (by omega : 0 < r), Nat.add_div_right _ (by omega : 0 < r)]
  have hdiv_mod := Nat.div_add_mod (k - 2) r
  have hrem_lt : (k - 2) % r < r := Nat.mod_lt (k - 2) (by omega)
  have hrem_ne : (k - 2) % r + 1 ≠ r := by
    intro hEq; apply hmod; rw [Nat.ModEq]
    have hk_eq : k = r * ((k - 2) / r + 1) + 1 := by
      have : r * ((k - 2) / r + 1) = r * ((k - 2) / r) + r := by ring
      omega
    rw [hk_eq, Nat.mul_add_mod]
  have hk1_eq : k - 1 = (k - 2) % r + 1 + r * ((k - 2) / r) := by omega
  rw [hk1_eq, Nat.add_mul_div_left _ _ (by omega : 0 < r),
    Nat.div_eq_of_lt (by omega : (k - 2) % r + 1 < r), zero_add]

/-- Ceiling-step identity for $\lceil (k - 1) / r \rceil$ vs $\lceil k / r \rceil$ when
$k \equiv 1 \pmod r$ ($k \ge 2$, $r \ge 1$). -/
private lemma ceil_sub_one_div_add_one_eq_of_modEq {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hmod : k ≡ 1 [MOD r]) :
    ⌈((k - 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ + 1 = ⌈(k : ℚ) / (r : ℚ)⌉₊ := by
  rw [ceil_rat_div_eq (k - 1) hr, ceil_rat_div_eq k hr]
  have h1 : k - 1 + r - 1 = (k - 2) + r := by omega
  have h2 : k + r - 1 = (k - 1) + r := by omega
  rw [h1, h2, Nat.add_div_right _ (by omega : 0 < r), Nat.add_div_right _ (by omega : 0 < r)]
  have hdiv_mod := Nat.div_add_mod (k - 2) r
  have hrem_lt : (k - 2) % r < r := Nat.mod_lt (k - 2) (by omega)
  have hrem_eq : (k - 2) % r + 1 = r := by
    rw [Nat.ModEq] at hmod
    have hk_eq : k = (k - 2) % r + 2 + r * ((k - 2) / r) := by omega
    rw [hk_eq, Nat.add_mul_mod_self_left] at hmod
    rcases eq_or_lt_of_le (by omega : 1 ≤ r) with rfl | hr2
    · omega
    · rw [Nat.mod_eq_of_lt hr2] at hmod
      by_contra hne
      rcases eq_or_lt_of_le (by omega : (k - 2) % r + 2 ≤ r) with hEq | hlt2
      · rw [hEq, Nat.mod_self] at hmod; omega
      · rw [Nat.mod_eq_of_lt hlt2] at hmod; omega
  have hk1_eq : k - 1 = r * ((k - 2) / r + 1) := by
    have : r * ((k - 2) / r + 1) = r * ((k - 2) / r) + r := by ring
    omega
  rw [hk1_eq, Nat.mul_div_right _ (by omega : 0 < r)]

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- **Proposition 5.17(i) (lines 1268–1283)**: for any optimal LRC $\mathcal{C} \le \mathbb{F}_q^n$
of locality $r$ and dimension $k \not\equiv 1 \pmod r$ (which automatically implies $k \ge 2$),
$$d_2(\mathcal{C}) = d_1(\mathcal{C}) + 1 = d(\mathcal{C}) + 1.$$ -/
theorem generalizedHammingWeight_two_of_isOptimalLRC_of_not_modEq
    {C : LinearCode F ι} {r : ℕ} (hopt : IsOptimalLRC C r)
    (hmod : ¬ (Module.finrank F C ≡ 1 [MOD r])) :
    generalizedHammingWeight C 2 = generalizedHammingWeight C 1 + 1 ∧
      generalizedHammingWeight C 2 = (C : Set (ι → F)).hammingMinDist + 1 := by
  rcases (isOptimalLRC_def C r).mp hopt with ⟨hC, hr, hloc, hsing_eq⟩
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hk : 2 ≤ Module.finrank F C := by
    by_contra hlt
    have hk_eq : Module.finrank F C = 1 := by omega
    rw [hk_eq] at hmod
    exact hmod rfl
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hd1 := generalizedHammingWeight_one_eq_hammingMinDist hC
  have hlt : generalizedHammingWeight C 1 < generalizedHammingWeight C 2 :=
    generalizedHammingWeight_lt_succ C hk
  have hd2_le : generalizedHammingWeight C 2 ≤
      Fintype.card ι - Module.finrank F C + 2 -
        (⌈((Module.finrank F C - 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ - 1) :=
    generalizedHammingWeight_le_lrc_bound hr hloc (by decide : 1 ≤ 2) hk
  rw [ceil_sub_one_div_eq_of_not_modEq hk hr hmod] at hd2_le
  rw [← hd1] at hsing_eq
  have hceil_pos : 1 ≤ ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ := by
    rw [ceil_rat_div_eq _ hr]; exact Nat.div_pos (by omega) (by omega)
  have heq1 : generalizedHammingWeight C 2 = generalizedHammingWeight C 1 + 1 := by omega
  exact ⟨heq1, by rw [heq1, hd1]⟩

/-- **Proposition 5.17(ii) (lines 1268–1285)**: for any optimal LRC
$\mathcal{C} \le \mathbb{F}_q^n$ of dimension $k \ge 2$ and locality $r$ with
$k \equiv 1 \pmod r$,
$$d_2(\mathcal{C}) \le d_1(\mathcal{C}) + 2 = d(\mathcal{C}) + 2.$$ -/
theorem generalizedHammingWeight_two_le_of_isOptimalLRC_of_modEq
    {C : LinearCode F ι} {r : ℕ} (hopt : IsOptimalLRC C r)
    (hk : 2 ≤ Module.finrank F C) (hmod : Module.finrank F C ≡ 1 [MOD r]) :
    generalizedHammingWeight C 2 ≤ generalizedHammingWeight C 1 + 2 ∧
      generalizedHammingWeight C 2 ≤ (C : Set (ι → F)).hammingMinDist + 2 := by
  rcases (isOptimalLRC_def C r).mp hopt with ⟨hC, hr, hloc, hsing_eq⟩
  have hd1 := generalizedHammingWeight_one_eq_hammingMinDist hC
  have hd2_le : generalizedHammingWeight C 2 ≤
      Fintype.card ι - Module.finrank F C + 2 -
        (⌈((Module.finrank F C - 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ - 1) :=
    generalizedHammingWeight_le_lrc_bound hr hloc (by decide : 1 ≤ 2) hk
  have hceil := ceil_sub_one_div_add_one_eq_of_modEq hk hr hmod
  rw [← hd1] at hsing_eq
  have hceil_pos : 1 ≤ ⌈((Module.finrank F C - 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ := by
    rw [ceil_rat_div_eq _ hr]; exact Nat.div_pos (by omega) (by omega)
  have hle1 : generalizedHammingWeight C 2 ≤ generalizedHammingWeight C 1 + 2 := by omega
  exact ⟨hle1, by rwa [hd1] at hle1⟩

/-- **Corollary 5.18(i) (lines 1292–1298)**: for any optimal LRC $\mathcal{C} \le \mathbb{F}_q^n$
of minimum distance $d$ and locality $r$ with $k \not\equiv 1 \pmod r$ (automatically $k \ge 2$),
$$d \le q.$$ -/
theorem hammingMinDist_le_card_of_isOptimalLRC_of_not_modEq [Fintype F]
    {C : LinearCode F ι} {r : ℕ} (hopt : IsOptimalLRC C r)
    (hmod : ¬ (Module.finrank F C ≡ 1 [MOD r])) :
    (C : Set (ι → F)).hammingMinDist ≤ Fintype.card F := by
  have hC : C ≠ ⊥ := (isOptimalLRC_def C r).mp hopt |>.1
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hk : 2 ≤ Module.finrank F C := by
    by_contra hlt
    have hk_eq : Module.finrank F C = 1 := by omega
    rw [hk_eq] at hmod
    exact hmod rfl
  have hd2 := (generalizedHammingWeight_two_of_isOptimalLRC_of_not_modEq hopt hmod).2
  simpa using hammingMinDist_le_mul_card_of_generalizedHammingWeight_two hk hd2

/-- **Corollary 5.18(ii) (lines 1292–1298)**: for any optimal LRC
$\mathcal{C} \le \mathbb{F}_q^n$ of dimension $k \ge 2$, minimum distance $d$, and locality $r$
with $k \equiv 1 \pmod r$,
$$d \le 2 q.$$ -/
theorem hammingMinDist_le_two_mul_card_of_isOptimalLRC_of_modEq [Fintype F]
    {C : LinearCode F ι} {r : ℕ} (hopt : IsOptimalLRC C r)
    (hk : 2 ≤ Module.finrank F C) (hmod : Module.finrank F C ≡ 1 [MOD r]) :
    (C : Set (ι → F)).hammingMinDist ≤ 2 * Fintype.card F := by
  have hd2_le := (generalizedHammingWeight_two_le_of_isOptimalLRC_of_modEq hopt hk hmod).2
  obtain ⟨_, _, hbound⟩ := hammingMinDist_lt_and_le_sub_mul_card hk
  exact hbound.trans (Nat.mul_le_mul_right (Fintype.card F) (by omega))

/-- **Remark 5.19 (lines 1302–1305)**: for $q = 2$, the binary $[7, 3, 4]$ simplex code
`simplexCode` of Example 2.4 is an optimal LRC with locality $r = 2$ and
$k = 3 \equiv 1 \pmod 2$ that attains the bound $d = 4 = 2 q$ of Corollary 5.18(ii) with
equality. -/
theorem hammingMinDist_simplexCode_eq_two_mul_card :
    IsOptimalLRC simplexCode 2 ∧
      Module.finrank (ZMod 2) simplexCode ≡ 1 [MOD 2] ∧
      (simplexCode : Set (Fin 7 → ZMod 2)).hammingMinDist = 2 * Fintype.card (ZMod 2) := by
  refine ⟨isOptimalLRC_simplexCode, ?_, ?_⟩
  · rw [finrank_simplexCode]; decide
  · rw [hammingMinDist_simplexCode, ZMod.card]

/-- **Proposition 5.20 (lines 1309–1320)**: for any LRC $\mathcal{C} \le \mathbb{F}_q^n$ of
dimension $k \ge 2$ and locality $r \ge 1$,
$$d \le \frac{q}{q + 1}\left(n - k - \left\lceil \frac{k - 1}{r} \right\rceil + 3\right).$$ -/
theorem hammingMinDist_le_lrc_field_singleton_bound [Fintype F]
    {C : LinearCode F ι} {r : ℕ} (hr : 1 ≤ r) (hloc : HasLocality (C : Set (ι → F)) r)
    (hk : 2 ≤ Module.finrank F C) :
    ((C : Set (ι → F)).hammingMinDist : ℝ) ≤
      ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) + 1)) *
        ((Fintype.card ι : ℝ) - (Module.finrank F C : ℝ) -
          (⌈((Module.finrank F C - 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ : ℝ) + 3) := by
  obtain ⟨hd_pos, hlt, hbound⟩ := hammingMinDist_lt_and_le_sub_mul_card hk
  have hd2_lrc : generalizedHammingWeight C 2 ≤
      Fintype.card ι - Module.finrank F C + 2 -
        (⌈((Module.finrank F C - 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ - 1) :=
    generalizedHammingWeight_le_lrc_bound hr hloc (by decide : 1 ≤ 2) hk
  have hceil_pos : 1 ≤ ⌈((Module.finrank F C - 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ := by
    rw [ceil_rat_div_eq _ hr]; exact Nat.div_pos (by omega) (by omega)
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hceil_le_nk2 : ⌈((Module.finrank F C - 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ ≤
      Fintype.card ι - Module.finrank F C + 3 := by omega
  have hnat : (Fintype.card F + 1) * (C : Set (ι → F)).hammingMinDist ≤
      Fintype.card F *
        (Fintype.card ι - Module.finrank F C + 3 -
          ⌈((Module.finrank F C - 1 : ℕ) : ℚ) / (r : ℚ)⌉₊) := by
    have hs_le : generalizedHammingWeight C 2 - (C : Set (ι → F)).hammingMinDist ≤
        Fintype.card ι - Module.finrank F C + 3 -
          ⌈((Module.finrank F C - 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ -
          (C : Set (ι → F)).hammingMinDist := by omega
    have hle := hbound.trans (Nat.mul_le_mul_right (Fintype.card F) hs_le)
    have hd_le : (C : Set (ι → F)).hammingMinDist ≤
        Fintype.card ι - Module.finrank F C + 3 -
          ⌈((Module.finrank F C - 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ := by omega
    zify [hd_le] at hle ⊢; linarith
  have hreal : ((Fintype.card F : ℝ) + 1) * ((C : Set (ι → F)).hammingMinDist : ℝ) ≤
      (Fintype.card F : ℝ) *
        ((Fintype.card ι : ℝ) - (Module.finrank F C : ℝ) -
          (⌈((Module.finrank F C - 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ : ℝ) + 3) := by
    have hcast :
        ((Fintype.card ι - Module.finrank F C + 3 -
          ⌈((Module.finrank F C - 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ : ℕ) : ℝ) =
        (Fintype.card ι : ℝ) - (Module.finrank F C : ℝ) -
          (⌈((Module.finrank F C - 1 : ℕ) : ℚ) / (r : ℚ)⌉₊ : ℝ) + 3 := by
      rw [Nat.cast_sub hceil_le_nk2, Nat.cast_add, Nat.cast_sub hk_le]; ring
    rw [← hcast]; exact_mod_cast hnat
  have hq1_pos : (0 : ℝ) < (Fintype.card F : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hq1_pos]; linarith

/-- **Corollary 5.21(i) (lines 1324–1342)**: for any optimal LRC $\mathcal{C} \le \mathbb{F}_q^n$
of dimension $k \le q$ and locality $r$ with $k \not\equiv 1 \pmod r$ (automatically $k \ge 2$),
$$n \le 3 q.$$ -/
theorem card_le_three_mul_card_of_isOptimalLRC_of_not_modEq [Fintype F]
    {C : LinearCode F ι} {r : ℕ} (hopt : IsOptimalLRC C r)
    (hkq : Module.finrank F C ≤ Fintype.card F)
    (hmod : ¬ (Module.finrank F C ≡ 1 [MOD r])) :
    Fintype.card ι ≤ 3 * Fintype.card F := by
  rcases (isOptimalLRC_def C r).mp hopt with ⟨_, hr, _, hsing_eq⟩
  have hd_le := hammingMinDist_le_card_of_isOptimalLRC_of_not_modEq hopt hmod
  have hceil_le : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ ≤ Module.finrank F C := by
    rw [ceil_rat_div_eq _ hr, Nat.div_le_iff_le_mul_add_pred (by omega)]
    have hmul := Nat.le_mul_of_pos_left (Module.finrank F C) (by omega : 0 < r); omega
  omega

/-- **Corollary 5.21(ii) (lines 1324–1344)**: for any optimal LRC $\mathcal{C} \le \mathbb{F}_q^n$
of dimension $2 \le k \le q$ and locality $r$ with $k \equiv 1 \pmod r$,
$$n \le 4 q + 1.$$ -/
theorem card_le_four_mul_card_add_one_of_isOptimalLRC_of_modEq [Fintype F]
    {C : LinearCode F ι} {r : ℕ} (hopt : IsOptimalLRC C r)
    (hk : 2 ≤ Module.finrank F C) (hkq : Module.finrank F C ≤ Fintype.card F)
    (hmod : Module.finrank F C ≡ 1 [MOD r]) :
    Fintype.card ι ≤ 4 * Fintype.card F + 1 := by
  rcases (isOptimalLRC_def C r).mp hopt with ⟨_, hr, _, hsing_eq⟩
  have hd_le := hammingMinDist_le_two_mul_card_of_isOptimalLRC_of_modEq hopt hk hmod
  have hceil_le : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ ≤ Module.finrank F C := by
    rw [ceil_rat_div_eq _ hr, Nat.div_le_iff_le_mul_add_pred (by omega)]
    have hmul := Nat.le_mul_of_pos_left (Module.finrank F C) (by omega : 0 < r); omega
  omega

/-- **Remark 5.22 (lines 1346–1349, `ℕ` form)**: an optimal LRC $\mathcal{C} \le \mathbb{F}_q^n$
of dimension $k \ge 2$ cannot exist when $k \le q$ and $4 q + 1 < n$. -/
theorem not_isOptimalLRC_of_finrank_le_card_lt [Fintype F]
    {C : LinearCode F ι} {r : ℕ} (hk : 2 ≤ Module.finrank F C)
    (hkq : Module.finrank F C ≤ Fintype.card F)
    (hcard : 4 * Fintype.card F + 1 < Fintype.card ι) :
    ¬ IsOptimalLRC C r := by
  intro hopt
  by_cases hmod : Module.finrank F C ≡ 1 [MOD r]
  · have hle := card_le_four_mul_card_add_one_of_isOptimalLRC_of_modEq hopt hk hkq hmod; omega
  · have hle := card_le_three_mul_card_of_isOptimalLRC_of_not_modEq hopt hkq hmod; omega

/-- **Remark 5.22 (lines 1346–1349, `ℝ` form)**: an optimal LRC $\mathcal{C} \le \mathbb{F}_q^n$
of dimension $k \ge 2$ cannot exist when $k \le q < (n - 1) / 4$. -/
theorem not_isOptimalLRC_of_finrank_le_card_lt_real [Fintype F]
    {C : LinearCode F ι} {r : ℕ} (hk : 2 ≤ Module.finrank F C)
    (hkq : Module.finrank F C ≤ Fintype.card F)
    (hcard : (Fintype.card F : ℝ) < ((Fintype.card ι : ℝ) - 1) / 4) :
    ¬ IsOptimalLRC C r := by
  refine not_isOptimalLRC_of_finrank_le_card_lt hk hkq ?_
  have hlt_real : (4 * (Fintype.card F : ℝ) + 1) < (Fintype.card ι : ℝ) := by linarith
  exact_mod_cast hlt_real

/-- Counterexample to literal **Corollary 5.18(ii) (lines 1292–1298)** and
**Proposition 5.20 (lines 1309–1320)** at $k = 1$: the non-degenerate, non-trivial $[5, 1, 5]$
binary repetition code `repetitionCode (ZMod 2) (Fin 5)` is an optimal LRC with locality $r = 1$
($k = 1 \equiv 1 \pmod 1$), yet violates both $d \le 2 q = 4$ and
$d \le \frac{q}{q+1}(n - k - \lceil (k - 1) / r \rceil + 3) = \frac{14}{3}$. -/
theorem repCode5_counterexample_optimalLRC_field_bounds :
    let C := repetitionCode (ZMod 2) (Fin 5)
    IsNondegenerate C ∧
      ¬ IsTrivialCode C ∧
      Module.finrank (ZMod 2) C = 1 ∧
      IsOptimalLRC C 1 ∧
      Module.finrank (ZMod 2) C ≡ 1 [MOD 1] ∧
      2 * Fintype.card (ZMod 2) < (C : Set (Fin 5 → ZMod 2)).hammingMinDist ∧
      ((Fintype.card (ZMod 2) : ℝ) / ((Fintype.card (ZMod 2) : ℝ) + 1)) *
          ((Fintype.card (Fin 5) : ℝ) - (Module.finrank (ZMod 2) C : ℝ) -
            (⌈((Module.finrank (ZMod 2) C - 1 : ℕ) : ℚ) / (1 : ℚ)⌉₊ : ℝ) + 3) <
        ((C : Set (Fin 5 → ZMod 2)).hammingMinDist : ℝ) := by
  obtain ⟨hnd, hnt, hdim, hd, hopt⟩ := repetitionCode_fin_isOptimalLRC_one (m := 5) (by decide)
  refine ⟨hnd, hnt, hdim, hopt, ?_, ?_, ?_⟩
  · rw [hdim]
  · rw [hd, ZMod.card]; decide
  · rw [hdim, hd, Fintype.card_fin, ZMod.card]
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, Nat.ceil_zero]
    norm_num

/-- Counterexample to literal **Corollary 5.21(ii) (lines 1324–1344)** and **Remark 5.22
(lines 1346–1349)** at $k = 1$: the non-degenerate, non-trivial $[10, 1, 10]$ binary repetition code
`repetitionCode (ZMod 2) (Fin 10)` is an optimal LRC with locality $r = 1$ satisfying
$k = 1 \le q = 2$ and $k \equiv 1 \pmod 1$, yet has block length $n = 10 > 9 = 4 q + 1$ and
$q = 2 < 9 / 4 = (n - 1) / 4$. -/
theorem repCode10_counterexample_optimalLRC_length_bound :
    let C := repetitionCode (ZMod 2) (Fin 10)
    IsNondegenerate C ∧
      ¬ IsTrivialCode C ∧
      Module.finrank (ZMod 2) C = 1 ∧
      IsOptimalLRC C 1 ∧
      Module.finrank (ZMod 2) C ≤ Fintype.card (ZMod 2) ∧
      Module.finrank (ZMod 2) C ≡ 1 [MOD 1] ∧
      4 * Fintype.card (ZMod 2) + 1 < Fintype.card (Fin 10) ∧
      (Fintype.card (ZMod 2) : ℝ) < ((Fintype.card (Fin 10) : ℝ) - 1) / 4 := by
  obtain ⟨hnd, hnt, hdim, _, hopt⟩ := repetitionCode_fin_isOptimalLRC_one (m := 10) (by decide)
  refine ⟨hnd, hnt, hdim, hopt, ?_, ?_, ?_, ?_⟩
  · rw [hdim, ZMod.card]; decide
  · rw [hdim]
  · rw [Fintype.card_fin, ZMod.card]; decide
  · rw [Fintype.card_fin, ZMod.card]; norm_num

/-- Non-vacuity witness for **Corollary 5.21(i) (lines 1324–1342)**: over $\mathbb{F}_3$, the
single-parity-check code `singleParityCheckCode (ZMod 3) (Fin 4)` is non-degenerate and
non-trivial, is an optimal LRC with locality $r = 3$, has dimension $k = 3 \in [2, q]$ with
$k \not\equiv 1 \pmod 3$, and satisfies $n = 4 \le 9 = 3 q$. -/
theorem cor520_nonvacuous_witness_not_modEq :
    let C := singleParityCheckCode (ZMod 3) (Fin 4)
    IsNondegenerate C ∧
      ¬ IsTrivialCode C ∧
      IsOptimalLRC C 3 ∧
      2 ≤ Module.finrank (ZMod 3) C ∧
      Module.finrank (ZMod 3) C ≤ Fintype.card (ZMod 3) ∧
      ¬ (Module.finrank (ZMod 3) C ≡ 1 [MOD 3]) ∧
      Fintype.card (Fin 4) ≤ 3 * Fintype.card (ZMod 3) := by
  let C := singleParityCheckCode (ZMod 3) (Fin 4)
  have hdim : Module.finrank (ZMod 3) C = 3 := by
    rw [finrank_singleParityCheckCode, Fintype.card_fin]
  have hbot : C ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  have htop : C ≠ ⊤ := fun h ↦ by
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim; omega
  have hnd : IsNondegenerate C := by
    rw [isNondegenerate_iff_two_le_hammingMinDist_euclideanDual htop,
      euclideanDual_singleParityCheckCode, hammingMinDist_repetitionCode, Fintype.card_fin]
    decide
  have hloc : HasLocality (C : Set (Fin 4 → ZMod 3)) 3 :=
    hasLocality_iff_exists_dual_support.mpr fun _ ↦
      ⟨Function.const (Fin 4) 1,
        by rw [euclideanDual_singleParityCheckCode, mem_repetitionCode]; exact ⟨1, rfl⟩,
        mem_wordSupport.mpr one_ne_zero,
        hammingNorm_le_card_fintype.trans (by simp)⟩
  have hd : (C : Set (Fin 4 → ZMod 3)).hammingMinDist = 2 :=
    hammingMinDist_singleParityCheckCode (by decide)
  have hopt : IsOptimalLRC C 3 := by
    rw [isOptimalLRC_def]
    refine ⟨hbot, by decide, hloc, ?_⟩
    rw [hdim, hd, Fintype.card_fin]
    norm_num
  refine ⟨hnd, not_isTrivialCode_iff.mpr ⟨hbot, htop⟩, hopt, ?_, ?_, ?_, ?_⟩
  · rw [hdim]; decide
  · rw [hdim, ZMod.card]
  · rw [hdim]; decide
  · rw [Fintype.card_fin, ZMod.card]; decide

/-- Non-vacuity witness for **Corollary 5.21(ii) (lines 1324–1344)**: over $\mathbb{F}_2$, the
binary $[4, 2, 2]$ code generated by `!![1, 1, 0, 0; 0, 0, 1, 1]` is non-degenerate and
non-trivial, is an optimal LRC with locality $r = 1$, has dimension $k = 2 \le q$ with
$k \equiv 1 \pmod 1$, and satisfies $n = 4 \le 9 = 4 q + 1$. -/
theorem cor520_nonvacuous_witness_modEq :
    let C : LinearCode (ZMod 2) (Fin 4) :=
      (Matrix.of ![![1, 1, 0, 0], ![0, 0, 1, 1]]).generatedBy
    IsNondegenerate C ∧
      ¬ IsTrivialCode C ∧
      IsOptimalLRC C 1 ∧
      2 ≤ Module.finrank (ZMod 2) C ∧
      Module.finrank (ZMod 2) C ≤ Fintype.card (ZMod 2) ∧
      Module.finrank (ZMod 2) C ≡ 1 [MOD 1] ∧
      Fintype.card (Fin 4) ≤ 4 * Fintype.card (ZMod 2) + 1 := by
  let G : Matrix (Fin 2) (Fin 4) (ZMod 2) := Matrix.of ![![1, 1, 0, 0], ![0, 0, 1, 1]]
  let C : LinearCode (ZMod 2) (Fin 4) := G.generatedBy
  have hinj : Function.Injective (fun u : Fin 2 → ZMod 2 ↦ Matrix.vecMul u G) := by decide
  have hdim : Module.finrank (ZMod 2) C = 2 := by
    change Module.finrank (ZMod 2) G.generatedBy = 2
    rw [Matrix.generatedBy_def, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hbot : C ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  have htop : C ≠ ⊤ := fun h ↦ by
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim; omega
  have hnd : IsNondegenerate C := by
    rw [isNondegenerate_iff]
    intro i
    change ∃ x ∈ G.generatedBy, x i ≠ 0
    simp only [Matrix.mem_generatedBy_iff, exists_exists_eq_and]
    revert i
    decide
  have hloc : HasLocality (C : Set (Fin 4 → ZMod 2)) 1 := by
    rw [LinearCode.hasLocality_iff_forall_eq_zero]
    intro i
    let S : Fin 4 → Finset (Fin 4) := ![{1}, {0}, {3}, {2}]
    refine ⟨S i, ?_⟩
    change i ∉ S i ∧ (S i).card ≤ 1 ∧ ∀ x ∈ G.generatedBy, (∀ j ∈ S i, x j = 0) → x i = 0
    simp only [Matrix.mem_generatedBy_iff, forall_exists_index, forall_apply_eq_imp_iff]
    revert i
    decide
  have hadd_ne : C.toAddSubgroup ≠ ⊥ := fun h ↦ hbot (Submodule.toAddSubgroup_injective h)
  have hd_ge : 2 ≤ (C : Set (Fin 4 → ZMod 2)).hammingMinDist := by
    rw [← Submodule.coe_toAddSubgroup C, Set.le_hammingMinDist_iff_hammingNorm hadd_ne]
    intro x hx hx0
    change x ∈ G.generatedBy at hx
    rcases Matrix.mem_generatedBy_iff.mp hx with ⟨u, rfl⟩
    have hu0 : u ≠ 0 := fun h ↦ hx0 (by simp [h])
    clear hx hx0
    revert u hu0
    decide
  have hd_le : (C : Set (Fin 4 → ZMod 2)).hammingMinDist ≤ 2 := by
    let v : Fin 4 → ZMod 2 := Matrix.vecMul (![1, 0] : Fin 2 → ZMod 2) G
    have hv_mem : v ∈ C := Matrix.mem_generatedBy_iff.mpr ⟨![1, 0], rfl⟩
    have hv0 : v ≠ 0 := by decide
    have hv_norm : hammingNorm v = 2 := by decide
    have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem hv_mem hv0
    omega
  have hd : (C : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 := le_antisymm hd_le hd_ge
  have hopt : IsOptimalLRC C 1 := by
    rw [isOptimalLRC_def]
    refine ⟨hbot, le_rfl, hloc, ?_⟩
    rw [hdim, hd, Fintype.card_fin]
    norm_num
  refine ⟨hnd, not_isTrivialCode_iff.mpr ⟨hbot, htop⟩, hopt, ?_, ?_, ?_, ?_⟩
  · rw [hdim]
  · rw [hdim, ZMod.card]
  · exact Nat.modEq_one
  · rw [Fintype.card_fin, ZMod.card]; decide

end OptimalLRCFieldBounds

end Papers.arxiv_2309_03676
