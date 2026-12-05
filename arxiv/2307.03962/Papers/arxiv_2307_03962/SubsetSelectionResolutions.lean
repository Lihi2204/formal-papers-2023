module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Achieving the Exactly Optimal Privacy-Utility Trade-Off with Low Communication Cost via
   Shared Randomness", arXiv:2307.03962, https://arxiv.org/abs/2307.03962. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03962.ResolutionScheme
public import PaperLib.Combinatorics.Design.Resolvable
public import PaperLib.Combinatorics.Hypergraph.BaranyaiPartition

import Mathlib.Tactic.Ring

/-!
# Baranyai's Resolution of Subset Selection Schemes

This module formalizes Subsection `\ref{subsec:Baranyai}`
(`Dec_SS.tex`), constructing Baranyai's resolution of the optimal
subset selection (`SS`) mechanism:

- **Baranyai's theorem**: via Baranyai's hypergraph
  factorization theorem, `(v, k)`-SS admits a `(k / gcd(v, k))`-resolution.
- **Optimal communication cost**: Baranyai's
  resolution achieves unbiased and asymptotic optimal PUT with minimum possible block-design
  resolution communication cost `log₂(v / gcd(v, k*))` bits (which equals `1` bit in the even-`v`
  high-privacy regime `ε ≤ (1/2) ln((v+2)/(v-2))`).

## Main declarations

- `Papers.arxiv_2307_03962.baranyai_partition_hammingWeightVec`,
  `baranyai_finpartition_hammingWeightVec`: Baranyai's theorem on complete `(v, k)`-designs.
- `Papers.arxiv_2307_03962.exists_minAlphaResolution_hammingWeightVec`,
  `Papers.arxiv_2307_03962.resolutionClass_alpha_dvd_and_le`: minimal `k / gcd(v, k)`-resolution
  and divisibility/size lower bounds.
- `Papers.arxiv_2307_03962.exists_baranyai_resolution_optimalSS`,
  `Papers.arxiv_2307_03962.commCost_blockResMech_ge_of_unbiasedOptimalPUT`,
  `Papers.arxiv_2307_03962.commCost_blockResMech_ge_of_asymptoticOptimalPUT`: Baranyai's
  resolution of optimal SS and its communication-cost optimality.
- `Papers.arxiv_2307_03962.baranyaiSS_one_bit_of_even`,
  `Papers.arxiv_2307_03962.baranyaiSS_one_bit_two`: 1-bit communication cost in the even-`v`
  high-privacy regime.

## Source correspondence

From `Dec_SS.tex`:

- `\label{thm:Baranyai}` (`Dec_SS.tex:24-30`):
  `Papers.arxiv_2307_03962.baranyai_partition_hammingWeightVec`,
  `Papers.arxiv_2307_03962.baranyai_finpartition_hammingWeightVec`.
- `\label{cor:min_fac}` (`Dec_SS.tex:32-38`):
  `Papers.arxiv_2307_03962.exists_minAlphaResolution_hammingWeightVec`,
  `Papers.arxiv_2307_03962.resolutionClass_alpha_dvd_and_le`.
- `\label{thm:BarSS}` (`Dec_SS.tex:10-13`, `43-59`):
  `Papers.arxiv_2307_03962.exists_baranyai_resolution_optimalSS`,
  `Papers.arxiv_2307_03962.commCost_blockResMech_ge_of_unbiasedOptimalPUT`,
  `Papers.arxiv_2307_03962.commCost_blockResMech_ge_of_asymptoticOptimalPUT`.
- `\label{rmk:min_cost}` (`Dec_SS.tex:14-19`):
  `Papers.arxiv_2307_03962.baranyaiSS_one_bit_of_even`,
  `Papers.arxiv_2307_03962.baranyaiSS_one_bit_two`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_03962

open InformationTheory ProbabilityTheory Configuration

/-! ### Baranyai's theorem and minimal resolution factor (`thm:Baranyai`, `cor:min_fac`) -/

section BaranyaiResolution

/-- **Baranyai's theorem** in the indexed partition form on the
complete `(v, k)`-design `(V, HammingWeightVec V k)`: for any `c : Fin t → ℕ` summing to
`(Fintype.card V).choose k`, `HammingWeightVec V k` partitions into `t` families `C 0, ..., C (t-1)`
of sizes `c i` such that every `x : V` lies in `⌊c_i k / v⌋` or `⌈c_i k / v⌉` blocks of `C i`. -/
theorem baranyai_partition_hammingWeightVec {V : Type*} [Fintype V] {k t : ℕ}
    (hk : k ≤ Fintype.card V) (c : Fin t → ℕ) (hc : ∑ i, c i = (Fintype.card V).choose k) :
    ∃ C : Fin t → Finset (HammingWeightVec V k),
      (∀ i, (C i).card = c i) ∧
      (∀ z : HammingWeightVec V k, ∃! i, z ∈ C i) ∧
      (∀ i : Fin t, ∀ x : V,
        (((C i).filter (fun z ↦ x ∈ z)).card : ℤ) =
          Int.floor (((c i : ℝ) * (k : ℝ)) / (Fintype.card V : ℝ)) ∨
        (((C i).filter (fun z ↦ x ∈ z)).card : ℤ) =
          Int.ceil (((c i : ℝ) * (k : ℝ)) / (Fintype.card V : ℝ))) := by
  classical
  let e := hammingWeightVecEquivPowersetCard V k
  obtain ⟨P, hcard, hpart, huniq, hdeg⟩ :=
    Finset.exists_partition_powersetCard_of_sum_eq_floor_ceil ℝ hk c hc
  let lift : Finset (Finset V) → Finset (HammingWeightVec V k) := fun F ↦
    Finset.univ.filter fun z ↦ (e z).1 ∈ F
  have hmem : ∀ F z, z ∈ lift F ↔ (e z).1 ∈ F := fun F z ↦ by simp [lift]
  have hcard_filt : ∀ (F : Finset (Finset V)), (∀ s ∈ F, s.card = k) →
      ∀ (q : Finset V → Prop) [DecidablePred q],
      ((lift F).filter fun z ↦ q (e z).1).card = (F.filter q).card := fun F hFk q _ ↦
    Finset.card_bij (fun z _ ↦ (e z).1)
      (fun z hz ↦ by rw [Finset.mem_filter] at hz ⊢; exact ⟨(hmem F z).mp hz.1, hz.2⟩)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
      (fun s hs ↦ by
        rw [Finset.mem_filter] at hs
        let sSub : ↥((Finset.univ : Finset V).powersetCard k) :=
          ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hFk s hs.1⟩⟩
        have hback : (e (e.symm sSub)).1 = s := congrArg Subtype.val (e.apply_symm_apply sSub)
        exact ⟨e.symm sSub, Finset.mem_filter.mpr
          ⟨(hmem F _).mpr (hback ▸ hs.1), hback.symm ▸ hs.2⟩, hback⟩)
  refine ⟨fun i ↦ lift (P i), fun i ↦ ?_, fun z ↦ ?_, fun i x ↦ ?_⟩
  · simpa [Finset.filter_true] using (hcard_filt (P i) (hcard i) (fun _ ↦ True)).trans
      (by simpa [Finset.filter_true] using hpart i)
  · obtain ⟨i, hi, hi_uniq⟩ := huniq (e z).1 (Finset.mem_powersetCard.mp (e z).2).2
    exact ⟨i, (hmem (P i) z).mpr hi, fun j hj ↦ hi_uniq j ((hmem (P j) z).mp hj)⟩
  · have hcong :
        (lift (P i)).filter (fun z ↦ x ∈ z) = (lift (P i)).filter (fun z ↦ x ∈ (e z).1) :=
      Finset.filter_congr fun z _ ↦ by
        simp [e, mem_hammingWeightVec_iff]
    rw [hcong, hcard_filt (P i) (hcard i) (fun s ↦ x ∈ s)]
    simpa [Nat.cast_mul] using hdeg i x

/-- **Baranyai's theorem** (`\label{thm:Baranyai}`, `Finpartition` form) on the complete
`(v, k)`-design `(V, HammingWeightVec V k)` when every prescribed part size `c i` is positive. -/
theorem baranyai_finpartition_hammingWeightVec {V : Type*} [Fintype V] [DecidableEq V] {k t : ℕ}
    (hk : k ≤ Fintype.card V) (c : Fin t → ℕ) (hc_pos : ∀ i, 0 < c i)
    (hc : ∑ i, c i = (Fintype.card V).choose k) :
    ∃ (R : Finpartition (Finset.univ : Finset (HammingWeightVec V k))) (e : R.parts ≃ Fin t),
      (∀ C : R.parts, C.1.card = c (e C)) ∧
      (∀ C : R.parts, ∀ x : V,
        ((C.1.filter (fun z ↦ x ∈ z)).card : ℤ) =
          Int.floor (((c (e C) : ℝ) * (k : ℝ)) / (Fintype.card V : ℝ)) ∨
        ((C.1.filter (fun z ↦ x ∈ z)).card : ℤ) =
          Int.ceil (((c (e C) : ℝ) * (k : ℝ)) / (Fintype.card V : ℝ))) := by
  obtain ⟨C, hcard, huniq, hdeg⟩ := baranyai_partition_hammingWeightVec (V := V) hk c hc
  have hC_ne : ∀ i, (C i).Nonempty := fun i ↦ Finset.card_pos.mp ((hcard i).symm ▸ hc_pos i)
  have hC_inj : Function.Injective C := fun i j hij ↦ by
    obtain ⟨z, hz⟩ := hC_ne i; exact (huniq z).unique hz (hij ▸ hz)
  let R : Finpartition (Finset.univ : Finset (HammingWeightVec V k)) :=
    Finpartition.ofExistsUnique (Finset.univ.image C) (fun _ _ ↦ Finset.subset_univ _)
      (fun z _ ↦ by
        obtain ⟨i, hi, hi_uniq⟩ := huniq z
        refine ⟨C i, ⟨Finset.mem_image_of_mem C (Finset.mem_univ i), hi⟩, fun D ⟨hD, hzD⟩ ↦ ?_⟩
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hD; rw [hi_uniq j hzD])
      (fun hmem ↦ by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
        obtain ⟨z, hz⟩ := hC_ne i; exact Finset.notMem_empty z (hi ▸ hz))
  let toPart : Fin t → R.parts := fun i ↦ ⟨C i, by
    simp only [R, Finpartition.ofExistsUnique_parts]
    exact Finset.mem_image_of_mem C (Finset.mem_univ i)⟩
  have hbij : Function.Bijective toPart := ⟨fun i j h ↦ hC_inj (congrArg Subtype.val h), fun D ↦ by
    have hD := D.2; simp only [R, Finpartition.ofExistsUnique_parts, Finset.mem_image,
      Finset.mem_univ, true_and] at hD; obtain ⟨i, hi⟩ := hD; exact ⟨i, Subtype.ext hi⟩⟩
  let e : R.parts ≃ Fin t := (Equiv.ofBijective toPart hbij).symm
  have hC_eq : ∀ D : R.parts, D.1 = C (e D) := fun D ↦
    (congrArg Subtype.val ((Equiv.ofBijective toPart hbij).apply_symm_apply D)).symm
  exact ⟨R, e, fun D ↦ hC_eq D ▸ hcard (e D), fun D x ↦ hC_eq D ▸ hdeg (e D) x⟩

/-- Existence of a minimal `(k / gcd(v, k))`-resolution of the complete `(v, k)`-design
`(V, HammingWeightVec V k)` (`\label{cor:min_fac}`, part 1), with `v.choose k / (v / g)` parts
of uniform size `v / g`. -/
theorem exists_minAlphaResolution_hammingWeightVec {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk₁ : 1 ≤ k) (hkv : k ≤ Fintype.card V) :
    let v := Fintype.card V
    let g := Nat.gcd v k
    ∃ R : Finpartition (Finset.univ : Finset (HammingWeightVec V k)),
      IsAlphaResolution V R (k / g) ∧
      R.parts.card = v.choose k / (v / g) ∧
      ∀ C ∈ R.parts, C.card = v / g := by
  intro v g
  obtain ⟨R₀, hR₀, hparts₀, hcard₀⟩ := Finset.exists_alphaResolution_powersetCard (V := V) hk₁ hkv
  let e := hammingWeightVecIso V k
  refine ⟨e.mapFinpartition R₀, (e.isAlphaResolution_iff R₀ _).mp hR₀,
    by rw [e.parts_mapFinpartition, Finset.card_map]; exact hparts₀, fun C hC ↦ ?_⟩
  rw [e.parts_mapFinpartition, Finset.mem_map] at hC
  obtain ⟨C₀, hC₀, rfl⟩ := hC
  change (e.lineFinsetOrderIso C₀).card = v / g
  rw [e.lineFinsetOrderIso_apply, Finset.card_map]; exact hcard₀ C₀ hC₀

/-- Divisibility and size lower bounds (`\label{cor:min_fac}`, part 2): for any resolution class
`C` with index `α` of a `(v, k)`-block design `(P, L)` (`|P| = v`, `0 < k`),
`k / gcd(v, k) ∣ α`, `k / gcd(v, k) ≤ α`, `v / gcd(v, k) ∣ |C|`, and `v / gcd(v, k) ≤ |C|`. -/
theorem resolutionClass_alpha_dvd_and_le {P L : Type*} [Fintype P] [Membership P L] {k α : ℕ}
    [IsLineRegular P L k] (hk : 0 < k) {C : Finset L} (hC : IsResolutionClass P C α) :
    k / Nat.gcd (Fintype.card P) k ∣ α ∧
      k / Nat.gcd (Fintype.card P) k ≤ α ∧
      Fintype.card P / Nat.gcd (Fintype.card P) k ∣ C.card ∧
      Fintype.card P / Nat.gcd (Fintype.card P) k ≤ C.card :=
  ⟨hC.div_gcd_dvd_alpha hk, hC.div_gcd_le_alpha hk,
    hC.card_div_gcd_dvd_card hk, hC.card_div_gcd_le_card hk⟩

end BaranyaiResolution

/-! ### Baranyai's resolution of optimal SS and cost optimality (`thm:BarSS`, `rmk:min_cost`) -/

section BaranyaiOptimalSS

private lemma cast_div_gcd_eq (v k : ℕ) :
    ((v / Nat.gcd v k : ℕ) : ℝ) = (v : ℝ) / (Nat.gcd v k : ℝ) := by
  rcases eq_or_ne (Nat.gcd v k) 0 with hg | hg
  · simp [Nat.eq_zero_of_gcd_eq_zero_left hg]
  · rw [Nat.cast_div (Nat.gcd_dvd_left v k) (Nat.cast_ne_zero.mpr hg)]

private lemma real_mul_div_gcd_div_eq (v : ℕ) {k : ℕ} (hk : 0 < k) :
    (v : ℝ) * ((k / Nat.gcd v k : ℕ) : ℝ) / (k : ℝ) = (v : ℝ) / (Nat.gcd v k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hg_ne : (Nat.gcd v k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_right v hk).ne'
  rw [Nat.cast_div (Nat.gcd_dvd_right v k) hg_ne]; field_simp [hk_ne, hg_ne]

/-- **Baranyai's resolution of optimal SS** (`\label{thm:BarSS}`, achievability): for all `v ≥ 2`
and `ε > 0`, there exists a `(k* / gcd(v, k*))`-resolution `R` of `(Fin v, HammingWeightVec (Fin v)
(kStar v ε))` decomposing `optimalSSMech v ε`, achieving `unbiasedOptimalPUT n v ε` for every
`n ≥ 1`, achieving asymptotic PUT optimality, and having communication cost
`Real.logb 2 (v / Nat.gcd v (kStar v ε))` bits (at most `Real.logb 2 v` bits). -/
theorem exists_baranyai_resolution_optimalSS {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    let k := kStar v ε
    let α := k / Nat.gcd v k
    ∃ R : Finpartition (Finset.univ : Finset (HammingWeightVec (Fin v) k)),
      IsAlphaResolution (Fin v) R α ∧
      IsMechanismDecomposition (blockResPrior R)
        (blockResMech (Fin v) (HammingWeightVec (Fin v) k) R (fun _ ↦ α) ε)
        (optimalSSMech v ε) ε ∧
      (∀ n : ℕ, 0 < n →
        IsUnbiasedShared (blockResPrior R)
          (blockResMech (Fin v) (HammingWeightVec (Fin v) k) R (fun _ ↦ α) ε)
          (blockResEstimator n v k (HammingWeightVec (Fin v) k) R ε) ∧
        schemeLoss (blockResPrior R)
          (blockResMech (Fin v) (HammingWeightVec (Fin v) k) R (fun _ ↦ α) ε)
          (blockResEstimator n v k (HammingWeightVec (Fin v) k) R ε) =
            unbiasedOptimalPUT n v ε) ∧
      Filter.Tendsto (fun n : ℕ ↦
        (n : ℝ) * schemeLoss (blockResPrior R)
            (blockResMech (Fin v) (HammingWeightVec (Fin v) k) R (fun _ ↦ α) ε)
            (blockResEstimator n v k (HammingWeightVec (Fin v) k) R ε) -
          (n : ℝ) * optimalPUT n v ε) Filter.atTop (nhds 0) ∧
      commCost (blockResPrior R)
          (blockResMech (Fin v) (HammingWeightVec (Fin v) k) R (fun _ ↦ α) ε) =
        Real.logb 2 ((v : ℝ) / (Nat.gcd v k : ℝ)) ∧
      commCost (blockResPrior R)
          (blockResMech (Fin v) (HammingWeightVec (Fin v) k) R (fun _ ↦ α) ε) ≤
        Real.logb 2 (v : ℝ) := by
  intro k α
  have hk₁ : 1 ≤ k := kStar_pos hv hε
  have hkv : k < v := kStar_lt hv hε
  have : Nonempty (Fin v) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (HammingWeightVec (Fin v) k) := hammingWeightVec_nonempty hkv.le
  have : IsTactical (Fin v) (HammingWeightVec (Fin v) k) ((v - 1).choose (k - 1)) k :=
    hammingWeightVec_isTactical v hk₁
  have : IsPairwiseBalanced (Fin v) (HammingWeightVec (Fin v) k)
      (if 2 ≤ k then (v - 2).choose (k - 2) else 0) :=
    (hammingWeightVec_isBlockDesign hk₁ hkv.le).toIsPairwiseBalanced
  have : IsLineRegular (Fin v) (HammingWeightVec (Fin v) k) k :=
    isLineRegular_hammingWeightVec (Fin v) k
  obtain ⟨R, hR, -, -⟩ :=
    exists_minAlphaResolution_hammingWeightVec (V := Fin v) hk₁ (by simpa using hkv.le)
  rw [Fintype.card_fin] at hR
  have hR_cls : ∀ C ∈ R.parts, IsResolutionClass (Fin v) C α := fun _ hC ↦ hR.isResolutionClass hC
  have hloss : ∀ n : ℕ, 0 < n → schemeLoss (blockResPrior R)
      (blockResMech (Fin v) (HammingWeightVec (Fin v) k) R (fun _ ↦ α) ε)
      (blockResEstimator n v k (HammingWeightVec (Fin v) k) R ε) = blockDesignRisk n v k ε :=
    fun n hn ↦ schemeLoss_blockResMech (r := (v - 1).choose (k - 1)) (k := k)
      (m := if 2 ≤ k then (v - 2).choose (k - 2) else 0) hn hk₁ hkv hR_cls hε
  have hcomm : commCost (blockResPrior R)
      (blockResMech (Fin v) (HammingWeightVec (Fin v) k) R (fun _ ↦ α) ε) =
      Real.logb 2 ((v : ℝ) / (Nat.gcd v k : ℝ)) := by
    rw [commCost_blockResMech_fin_of_isAlphaResolution (k := k) hR hε.le,
      real_mul_div_gcd_div_eq v hk₁]
  refine ⟨R, hR, ?_, fun n hn ↦ ⟨isUnbiasedShared_blockResMech (r := (v - 1).choose (k - 1))
      (k := k) (m := if 2 ≤ k then (v - 2).choose (k - 2) else 0) hn hk₁ hkv hR_cls hε,
      (hloss n hn).trans (unbiasedOptimalPUT_eq_blockDesignRisk_kStar hn hv hε).symm⟩,
    ?_, hcomm, hcomm ▸ ?_⟩
  · simpa [optimalSSMech_def, subsetSelectionMech_def] using
      isMechanismDecomposition_blockResMech (P := Fin v) (L := HammingWeightVec (Fin v) k)
        (r := (v - 1).choose (k - 1)) (k := k) hR_cls hε
  · have ht1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * schemeLoss (blockResPrior R)
          (blockResMech (Fin v) (HammingWeightVec (Fin v) k) R (fun _ ↦ α) ε)
          (blockResEstimator n v k (HammingWeightVec (Fin v) k) R ε))
        Filter.atTop (nhds (blockDesignRisk 1 v k ε)) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        dsimp only; rw [hloss n hn, mul_blockDesignRisk_eq_one hn v k ε]⟩)
    have hsub := ht1.sub (tendsto_mul_optimalPUT hv hε)
    dsimp only [k] at hsub
    simpa only [sub_self] using hsub
  · have hv_pos : (0 : ℝ) < v := by positivity
    have hg_pos : (0 : ℝ) < Nat.gcd v k := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right v hk₁)
    have hg_ge : (1 : ℝ) ≤ Nat.gcd v k := by exact_mod_cast Nat.gcd_pos_of_pos_right v hk₁
    exact Real.logb_le_logb_of_le (by norm_num) (div_pos hv_pos hg_pos)
      (div_le_self hv_pos.le hg_ge)

/-- General communication-cost lower bound for ANY resolution of a `(v, k)`-block design scheme:
`Real.logb 2 (v / Nat.gcd v k) ≤ commCost (blockResPrior R) (blockResMech (Fin v) L R αFn ε)`. -/
theorem commCost_blockResMech_ge_logb_div_gcd {v k : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    [Membership (Fin v) L] [Nonempty L] [IsLineRegular (Fin v) L k] (hk : 0 < k) (hkv : k ≤ v)
    {R : Finpartition (Finset.univ : Finset L)} {αFn : Finset L → ℕ}
    (hR : ∀ C ∈ R.parts, IsResolutionClass (Fin v) C (αFn C)) {ε : ℝ} (hε : 0 ≤ ε) :
    Real.logb 2 ((v : ℝ) / (Nat.gcd v k : ℝ)) ≤
      commCost (blockResPrior R) (blockResMech (Fin v) L R αFn ε) := by
  have : Nonempty (Fin v) := ⟨⟨0, lt_of_lt_of_le hk hkv⟩⟩
  have hPU := isProbDist_blockResPrior R
  have hdiv_pos : (0 : ℝ) < (v : ℝ) / (Nat.gcd v k : ℝ) := div_pos
    (Nat.cast_pos.mpr (lt_of_lt_of_le hk hkv)) (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right v hk))
  rw [commCost_blockResMech_eq_sum R αFn hε]
  calc Real.logb 2 ((v : ℝ) / (Nat.gcd v k : ℝ))
      = ∑ C ∈ R.parts, ((C.card : ℝ) / (Fintype.card L : ℝ)) *
          Real.logb 2 ((v : ℝ) / (Nat.gcd v k : ℝ)) := by
        rw [← Finset.sum_mul]
        have hsum1 : ∑ C ∈ R.parts, (C.card : ℝ) / (Fintype.card L : ℝ) = 1 := by
          rw [← Finset.sum_coe_sort R.parts (fun C ↦ (C.card : ℝ) / (Fintype.card L : ℝ))]
          simpa [blockResPrior_apply] using hPU.sum_eq_one
        rw [hsum1, one_mul]
    _ ≤ ∑ C ∈ R.parts, ((C.card : ℝ) / (Fintype.card L : ℝ)) * Real.logb 2 (C.card : ℝ) := by
        refine Finset.sum_le_sum fun C hC ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcard_ge := (hR C hC).card_div_gcd_le_card (k := k) hk
        rw [Fintype.card_fin] at hcard_ge
        refine Real.logb_le_logb_of_le (by norm_num) hdiv_pos ?_
        rw [← cast_div_gcd_eq]; exact_mod_cast hcard_ge

private lemma logb_div_gcd_kStar_le_of_mem_optKSets {v k : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε)
    (hk_opt : k ∈ optKSets v ε) :
    Real.logb 2 ((v : ℝ) / (Nat.gcd v (kStar v ε) : ℝ)) ≤
      Real.logb 2 ((v : ℝ) / (Nat.gcd v k : ℝ)) := by
  refine Real.logb_le_logb_of_le (by norm_num)
    (div_pos (by positivity) (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right v (kStar_pos hv hε)))) ?_
  rw [← cast_div_gcd_eq, ← cast_div_gcd_eq]; exact_mod_cast div_gcd_kStar_le hv hε hk_opt

/-- Lower bound (`\label{thm:BarSS}`, optimality): for ANY resolution `R` of a `(v, b, r, k, m)`
block design scheme achieving `unbiasedOptimalPUT n v ε`, its communication cost is at least
`Real.logb 2 (v / Nat.gcd v (kStar v ε))` bits. -/
theorem commCost_blockResMech_ge_of_unbiasedOptimalPUT {n v k r m : ℕ} {L : Type*} [Fintype L]
    [DecidableEq L] [Membership (Fin v) L] [Nonempty L] [IsTactical (Fin v) L r k]
    [IsPairwiseBalanced (Fin v) L m] (hn : 0 < n) (hk : 0 < k) (hkv : k < v)
    {R : Finpartition (Finset.univ : Finset L)} {αFn : Finset L → ℕ}
    (hR : ∀ C ∈ R.parts, IsResolutionClass (Fin v) C (αFn C)) {ε : ℝ} (hε : 0 < ε)
    (hopt : schemeLoss (blockResPrior R) (blockResMech (Fin v) L R αFn ε)
      (blockResEstimator n v k L R ε) = unbiasedOptimalPUT n v ε) :
    Real.logb 2 ((v : ℝ) / (Nat.gcd v (kStar v ε) : ℝ)) ≤
      commCost (blockResPrior R) (blockResMech (Fin v) L R αFn ε) := by
  have hloss : noSharedSchemeLoss (blockDesignMech (Fin v) L r ε)
      (blockDesignEstimator n v k L ε) = unbiasedOptimalPUT n v ε := by
    rw [noSharedSchemeLoss_blockDesign (m := m) hn hk hkv hε,
      ← schemeLoss_blockResMech (r := r) (m := m) hn hk hkv hR hε]; exact hopt
  exact (logb_div_gcd_kStar_le_of_mem_optKSets (by omega) hε
    ((blockDesignScheme_achieves_unbiasedOptimalPUT_iff (m := m) hn hk hkv hε).mp hloss)).trans
    (commCost_blockResMech_ge_logb_div_gcd hk hkv.le hR hε.le)

/-- Lower bound (`\label{thm:BarSS}`, asymptotic PUT optimality): for ANY resolution `R` of a
`(v, b, r, k, m)` block design scheme achieving asymptotic optimal PUT, its communication cost is
at least `Real.logb 2 (v / Nat.gcd v (kStar v ε))` bits. -/
theorem commCost_blockResMech_ge_of_asymptoticOptimalPUT {v k r m : ℕ} {L : Type*} [Fintype L]
    [DecidableEq L] [Membership (Fin v) L] [Nonempty L] [IsTactical (Fin v) L r k]
    [IsPairwiseBalanced (Fin v) L m] (hk : 0 < k) (hkv : k < v)
    {R : Finpartition (Finset.univ : Finset L)} {αFn : Finset L → ℕ}
    (hR : ∀ C ∈ R.parts, IsResolutionClass (Fin v) C (αFn C)) {ε : ℝ} (hε : 0 < ε)
    (hasym : Filter.Tendsto (fun n : ℕ ↦
      (n : ℝ) * schemeLoss (blockResPrior R) (blockResMech (Fin v) L R αFn ε)
          (blockResEstimator n v k L R ε) -
        (n : ℝ) * optimalPUT n v ε) Filter.atTop (nhds 0)) :
    Real.logb 2 ((v : ℝ) / (Nat.gcd v (kStar v ε) : ℝ)) ≤
      commCost (blockResPrior R) (blockResMech (Fin v) L R αFn ε) := by
  have hv : 2 ≤ v := by omega
  have ht1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * schemeLoss (blockResPrior R)
      (blockResMech (Fin v) L R αFn ε) (blockResEstimator n v k L R ε))
      Filter.atTop (nhds (blockDesignRisk 1 v k ε)) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only; rw [schemeLoss_blockResMech (r := r) (m := m) hn hk hkv hR hε,
        mul_blockDesignRisk_eq_one hn v k ε]⟩)
  have hlim_eq := tendsto_nhds_unique (ht1.sub (tendsto_mul_optimalPUT hv hε)) hasym
  have hk_opt : k ∈ optKSets v ε := by
    rw [mem_optKSets_iff_forall_blockDesignRisk_le one_pos hv hε (Finset.mem_Ico.mpr ⟨hk, hkv⟩)]
    intro k' hk'; rw [sub_eq_zero.mp hlim_eq]; exact blockDesignRisk_kStar_le one_pos hv hε hk'
  exact (logb_div_gcd_kStar_le_of_mem_optKSets hv hε hk_opt).trans
    (commCost_blockResMech_ge_logb_div_gcd hk hkv.le hR hε.le)

private lemma baranyaiSS_one_bit_of_params {v k : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε)
    (hkstar : kStar v ε = k) (halpha : k / Nat.gcd v k = 1)
    (hdiv2 : (v : ℝ) / (Nat.gcd v k : ℝ) = 2) :
    ∃ R : Finpartition (Finset.univ : Finset (HammingWeightVec (Fin v) k)),
      IsAlphaResolution (Fin v) R 1 ∧
      IsMechanismDecomposition (blockResPrior R)
        (blockResMech (Fin v) (HammingWeightVec (Fin v) k) R (fun _ ↦ 1) ε)
        (optimalSSMech v ε) ε ∧
      (∀ n : ℕ, 0 < n → IsUnbiasedShared (blockResPrior R)
          (blockResMech (Fin v) (HammingWeightVec (Fin v) k) R (fun _ ↦ 1) ε)
          (blockResEstimator n v k (HammingWeightVec (Fin v) k) R ε) ∧
        schemeLoss (blockResPrior R)
          (blockResMech (Fin v) (HammingWeightVec (Fin v) k) R (fun _ ↦ 1) ε)
          (blockResEstimator n v k (HammingWeightVec (Fin v) k) R ε) =
            unbiasedOptimalPUT n v ε) ∧
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * schemeLoss (blockResPrior R)
          (blockResMech (Fin v) (HammingWeightVec (Fin v) k) R (fun _ ↦ 1) ε)
          (blockResEstimator n v k (HammingWeightVec (Fin v) k) R ε) -
        (n : ℝ) * optimalPUT n v ε) Filter.atTop (nhds 0) ∧
      commCost (blockResPrior R)
        (blockResMech (Fin v) (HammingWeightVec (Fin v) k) R (fun _ ↦ 1) ε) = 1 := by
  rcases hkstar with rfl
  obtain ⟨R, hR, hdec, hopt, hasym, hcomm, -⟩ := exists_baranyai_resolution_optimalSS hv hε
  rw [halpha] at hR hdec hopt hasym hcomm
  rw [hdiv2, Real.logb_self_eq_one (by norm_num)] at hcomm
  exact ⟨R, hR, hdec, hopt, hasym, hcomm⟩

/-- **High-privacy 1-bit optimality**: for even `v ≥ 4` and
`0 < ε ≤ (1 / 2) * Real.log ((v + 2) / (v - 2))`, we have `kStar v ε = v / 2`, and Baranyai's
resolution yields a `1`-resolution of `(v, v / 2, ε)`-SS achieving `unbiasedOptimalPUT n v ε`,
asymptotic optimal PUT, and exact `1`-bit communication cost. -/
theorem baranyaiSS_one_bit_of_even {v : ℕ} (heven : Even v) (hv : 4 ≤ v) {ε : ℝ} (hε : 0 < ε)
    (hhi : ε ≤ (1 : ℝ) / 2 * Real.log (((v : ℝ) + 2) / ((v : ℝ) - 2))) :
    kStar v ε = v / 2 ∧
      ∃ R : Finpartition (Finset.univ : Finset (HammingWeightVec (Fin v) (v / 2))),
        IsAlphaResolution (Fin v) R 1 ∧
        IsMechanismDecomposition (blockResPrior R)
          (blockResMech (Fin v) (HammingWeightVec (Fin v) (v / 2)) R (fun _ ↦ 1) ε)
          (optimalSSMech v ε) ε ∧
        (∀ n : ℕ, 0 < n → IsUnbiasedShared (blockResPrior R)
            (blockResMech (Fin v) (HammingWeightVec (Fin v) (v / 2)) R (fun _ ↦ 1) ε)
            (blockResEstimator n v (v / 2) (HammingWeightVec (Fin v) (v / 2)) R ε) ∧
          schemeLoss (blockResPrior R)
            (blockResMech (Fin v) (HammingWeightVec (Fin v) (v / 2)) R (fun _ ↦ 1) ε)
            (blockResEstimator n v (v / 2) (HammingWeightVec (Fin v) (v / 2)) R ε) =
              unbiasedOptimalPUT n v ε) ∧
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * schemeLoss (blockResPrior R)
            (blockResMech (Fin v) (HammingWeightVec (Fin v) (v / 2)) R (fun _ ↦ 1) ε)
            (blockResEstimator n v (v / 2) (HammingWeightVec (Fin v) (v / 2)) R ε) -
          (n : ℝ) * optimalPUT n v ε) Filter.atTop (nhds 0) ∧
        commCost (blockResPrior R)
          (blockResMech (Fin v) (HammingWeightVec (Fin v) (v / 2)) R (fun _ ↦ 1) ε) = 1 := by
  have hkstar : kStar v ε = v / 2 := kStar_div_two_of_even heven hv hε hhi
  obtain ⟨m, rfl⟩ := heven
  have hdiv : (m + m) / 2 = m := by omega
  have hgcd : Nat.gcd (m + m) m = m := by
    rw [show m + m = 2 * m by omega]; exact Nat.gcd_eq_right ⟨2, by ring⟩
  have halpha : (m + m) / 2 / Nat.gcd (m + m) ((m + m) / 2) = 1 := by
    rw [hdiv, hgcd, Nat.div_self (by omega)]
  have hdiv2 : ((m + m : ℕ) : ℝ) / (Nat.gcd (m + m) ((m + m) / 2) : ℝ) = 2 := by
    rw [hdiv, hgcd]; have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hm_ne]; ring
  exact ⟨hkstar, baranyaiSS_one_bit_of_params (by omega) hε hkstar halpha hdiv2⟩

/-- Case `v = 2` of 1-bit optimal PUT: for every `ε > 0`, `kStar 2 ε = 1 = 2 / 2` and Baranyai's
resolution achieves `unbiasedOptimalPUT n 2 ε`, asymptotic optimal PUT, and `1`-bit communication
cost. -/
theorem baranyaiSS_one_bit_two {ε : ℝ} (hε : 0 < ε) :
    kStar 2 ε = 1 ∧
      ∃ R : Finpartition (Finset.univ : Finset (HammingWeightVec (Fin 2) 1)),
        IsAlphaResolution (Fin 2) R 1 ∧
        IsMechanismDecomposition (blockResPrior R)
          (blockResMech (Fin 2) (HammingWeightVec (Fin 2) 1) R (fun _ ↦ 1) ε)
          (optimalSSMech 2 ε) ε ∧
        (∀ n : ℕ, 0 < n → IsUnbiasedShared (blockResPrior R)
            (blockResMech (Fin 2) (HammingWeightVec (Fin 2) 1) R (fun _ ↦ 1) ε)
            (blockResEstimator n 2 1 (HammingWeightVec (Fin 2) 1) R ε) ∧
          schemeLoss (blockResPrior R)
            (blockResMech (Fin 2) (HammingWeightVec (Fin 2) 1) R (fun _ ↦ 1) ε)
            (blockResEstimator n 2 1 (HammingWeightVec (Fin 2) 1) R ε) =
              unbiasedOptimalPUT n 2 ε) ∧
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * schemeLoss (blockResPrior R)
            (blockResMech (Fin 2) (HammingWeightVec (Fin 2) 1) R (fun _ ↦ 1) ε)
            (blockResEstimator n 2 1 (HammingWeightVec (Fin 2) 1) R ε) -
          (n : ℝ) * optimalPUT n 2 ε) Filter.atTop (nhds 0) ∧
        commCost (blockResPrior R)
          (blockResMech (Fin 2) (HammingWeightVec (Fin 2) 1) R (fun _ ↦ 1) ε) = 1 :=
  ⟨kStar_two hε, baranyaiSS_one_bit_of_params le_rfl hε (kStar_two hε) (by decide) (by norm_num)⟩

end BaranyaiOptimalSS


end Papers.arxiv_2307_03962
