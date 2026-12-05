module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_13920.Defs
public import Papers.arxiv_2312_13920.GeneralOrthogonality
public import Papers.arxiv_2312_13920.Symmetry

/-!
# Orthogonality Criteria for Scalar Multiples and Weighted Backward Shifts

This module completes the formalization of Section 3 (`Sec3`) of Grivaux, Matheron, and Menet,
*Orthogonality of invariant measures for weighted shifts* (`arXiv:2312.13920v1`): the full
scalar-multiple dichotomy for continuous linear operators on Polish topological vector spaces,
scalar-multiple similarity of weighted backward shifts, orthogonality of non-similar weighted
shifts relative to measures not charging $\ker(e_0^*)$, invariance of coordinate-hyperplane mass,
and full orthogonality of weighted shifts under blockwise `liminf` / `limsup` conditions, lower
weight bounds, or arbitrarily long intervals.

## Main declarations

- `exists_shared_invariant_zero_eq_zero_of_norm_eq_smul`,
  `not_areOrthogonalOps_smul_of_norm_eq`, `areOrthogonalOps_smul_iff_norm_ne`: full dichotomy for
  scalar multiples $a T$ and $b T$ (`ab`).
- `weightProd_smul`, `IsWeightSeq.const_smul`, `weightedShiftCLM_smul`,
  `weightProd_smul_div_smul`, `areSimilarCLM_smul_weightedShift_iff`: scalar multiples of weight
  sequences and similarity iff $\|a\| = \|b\|$.
- `areOrthogonalWRT_coordZeroKer_of_not_areSimilarCLM`: orthogonality of non-similar weighted
  shifts with respect to measures not charging $\Lambda_{e_0^*}$ (`presque`).
- `coordKer`, `preimage_weightedShiftCLM_pow_coordZeroKer`, `measure_coordKer_eq_coordZeroKer`,
  `measure_coordZeroKer_eq_zero_iff_forall_ne_zero`: coordinate hyperplanes $\Lambda_{e_n^*}$ and
  full support on $\{x \in \ell_p \mid \forall n,\ x_n \neq 0\}$.
- `areOrthogonalOps_weightedShift_of_liminf_or_limsup`: full orthogonality of $B_{\pmb u}$ and
  $B_{\pmb v}$ under blockwise `liminf` or `limsup` conditions (`presquebis`).
- `areOrthogonalOps_of_bddBelow_of_not_areSimilarCLM`: non-similar weighted shifts with weights
  bounded away from zero are orthogonal (`bdedbelow`).
- `liminf_iSup_weightProd_eq_zero_iff_arbitrarily_long_intervals`,
  `limsup_iInf_weightProd_eq_top_iff_arbitrarily_long_intervals`,
  `areOrthogonalOps_of_arbitrarily_long_intervals`: reformulation via arbitrarily long intervals.

## Source correspondence

Corresponds to `Orthogonal-Shifts-Grivaux-Matheron-Menet.tex`
(`arXiv:2312.13920v1`), Section 3 (`Sec3`, lines 453–580):
- `ab` (lines 454–471): `exists_shared_invariant_zero_eq_zero_of_norm_eq_smul`,
  `not_areOrthogonalOps_smul_of_norm_eq`, `areOrthogonalOps_smul_iff_norm_ne`.
- Scalar-multiple similarity remark (line 500): `IsWeightSeq.const_smul`, `weightedShiftCLM_smul`,
  `areSimilarCLM_smul_weightedShift_iff`.
- `presque` (lines 505–528): `areOrthogonalWRT_coordZeroKer_of_not_areSimilarCLM`.
- Coordinate-hyperplane remark (lines 530–531): `coordKer`,
  `preimage_weightedShiftCLM_pow_coordZeroKer`, `measure_coordKer_eq_coordZeroKer`,
  `measure_coordZeroKer_eq_zero_iff_forall_ne_zero`.
- `presquebis` (lines 534–562): `areOrthogonalOps_weightedShift_of_liminf_or_limsup`.
- `bdedbelow` (lines 564–569): `areOrthogonalOps_of_bddBelow_of_not_areSimilarCLM`.
- Arbitrarily-long-intervals remark (lines 572–580):
  `liminf_iSup_weightProd_eq_zero_iff_arbitrarily_long_intervals`,
  `limsup_iInf_weightProd_eq_top_iff_arbitrarily_long_intervals`,
  `areOrthogonalOps_of_arbitrarily_long_intervals`.

## Formalization notes

None (in `bdedbelow`, line 564 writes `\inf_{n \ge 1} \vert u_n \vert > 0` twice in display after
stating in prose that both $\pmb u$ and $\pmb v$ are bounded below; both lower bounds are made
explicit).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13920

/-! ### 1. Full Scalar-Multiple Orthogonality Dichotomy (`ab`) -/

section ScalarMultipleDichotomy

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace X] [PolishSpace X] [ContinuousSMul 𝕜 X] [MeasurableSpace X] [BorelSpace X]

/-- If $\|a\| = \|b\|$ and $a T$ admits a non-trivial invariant probability measure on a Polish
topological vector space $X$, then removing the $\{0\}$-atom and averaging over the unit sphere of
$\mathbb{K}$ yields a Borel probability measure $m'$ with $m'(\{0\}) = 0$ that is simultaneously
invariant under $a T$, $b T$, and every $c T$ with $\|c\| = \|a\|$. -/
theorem exists_shared_invariant_zero_eq_zero_of_norm_eq_smul (T : X →L[𝕜] X) {a b : 𝕜}
    (hab : ‖a‖ = ‖b‖) {m₁ : Measure X}
    (hm₁ : IsNonTrivialInvariantProbMeasure (⇑(a • T)) m₁) :
    ∃ m' : Measure X,
      IsInvariantProbMeasure (⇑(a • T)) m' ∧
      IsInvariantProbMeasure (⇑(b • T)) m' ∧
      m' {0} = 0 ∧
      ∀ c : 𝕜, ‖c‖ = ‖a‖ → IsNonTrivialInvariantProbMeasure (⇑(c • T)) m' := by
  obtain ⟨hm₁_inv, hm₁_lt⟩ := isNonTrivialInvariantProbMeasure_iff_measure_zero_lt_one.mp hm₁
  let m₀ : Measure X := removeZeroAtom m₁
  have hm₀_inv : IsInvariantProbMeasure (⇑(a • T)) m₀ :=
    isInvariantProbMeasure_removeZeroAtom (map_zero (a • T)) hm₁_inv hm₁_lt
  have hm₀_zero : m₀ {0} = 0 := removeZeroAtom_zero m₁
  have hm₀_prob : IsProbabilityMeasure m₀ := hm₀_inv.isProbabilityMeasure
  have hm₀_ne : m₀ ≠ Measure.dirac 0 :=
    (isNonTrivialInvariantProbMeasure_iff_measure_zero_lt_one.mpr
      ⟨hm₀_inv, by simp [hm₀_zero]⟩).2
  obtain ⟨m', hm'_prob, hm'_zero_eq, hm'_ne, hm'_mp⟩ :=
    exists_invariant_of_norm_eq_smul T hm₀_inv.measurePreserving hm₀_ne
  have hm'_zero : m' {0} = 0 := hm'_zero_eq.trans hm₀_zero
  exact ⟨m', ⟨hm'_prob, hm'_mp a rfl⟩, ⟨hm'_prob, hm'_mp b hab.symm⟩, hm'_zero,
    fun c hc ↦ ⟨⟨hm'_prob, hm'_mp c hc⟩, hm'_ne⟩⟩

/-- If $\|a\| = \|b\|$ and $a T$ admits a non-trivial invariant probability measure on a Polish
topological vector space $X$, then $a T$ and $b T$ are not orthogonal. -/
theorem not_areOrthogonalOps_smul_of_norm_eq (T : X →L[𝕜] X) {a b : 𝕜} (hab : ‖a‖ = ‖b‖)
    {m₁ : Measure X} (hm₁ : IsNonTrivialInvariantProbMeasure (⇑(a • T)) m₁) :
    ¬ AreOrthogonalOps (⇑(a • T)) (⇑(b • T)) := by
  obtain ⟨m', hm'a, hm'b, hm'0, _⟩ :=
    exists_shared_invariant_zero_eq_zero_of_norm_eq_smul T hab hm₁
  intro hortho
  have hm'_prob : IsProbabilityMeasure m' := hm'a.isProbabilityMeasure
  exact NeZero.ne m' ((Measure.MutuallySingular.self_iff m').mp (hortho m' m' hm'a hm'b hm'0 hm'0))

/-- Full scalar-multiple orthogonality characterization (`ab`): on a Polish topological vector
space $X$, whenever $a T$ or $b T$ admits a non-trivial invariant probability measure (in
particular when both do), $a T$ and $b T$ are orthogonal if and only if $\|a\| \neq \|b\|$. -/
theorem areOrthogonalOps_smul_iff_norm_ne (T : X →L[𝕜] X) {a b : 𝕜}
    (h : (∃ m : Measure X, IsNonTrivialInvariantProbMeasure (⇑(a • T)) m) ∨
      (∃ m : Measure X, IsNonTrivialInvariantProbMeasure (⇑(b • T)) m)) :
    AreOrthogonalOps (⇑(a • T)) (⇑(b • T)) ↔ ‖a‖ ≠ ‖b‖ := by
  refine ⟨fun hortho hab ↦ ?_, fun hab ↦ areOrthogonalOps_smul_of_norm_ne T hab⟩
  rcases h with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact not_areOrthogonalOps_smul_of_norm_eq T hab hm hortho
  · exact not_areOrthogonalOps_smul_of_norm_eq T hab.symm hm hortho.symm

end ScalarMultipleDichotomy

/-! ### 2. Scalar Multiples of Weight Sequences and Similarity -/

section ScalarMultipleShift

/-- Prefix product of a scalar multiple $a \cdot \pmb w$ of a sequence. -/
theorem weightProd_smul {𝕜 : Type*} [CommMonoid 𝕜] (a : 𝕜) (w : ℕ → 𝕜) (n : ℕ) :
    weightProd (a • w) n = a ^ n * weightProd w n := by
  simp [weightProd_def, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- Multiplying a weight sequence by a non-zero scalar $a \neq 0$ yields a weight sequence. -/
theorem IsWeightSeq.const_smul {𝕜 : Type*} [NormedField 𝕜] {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    {a : 𝕜} (ha : a ≠ 0) : IsWeightSeq (a • w) := by
  obtain ⟨M, _, hM⟩ := hw.exists_norm_le
  refine ⟨fun n ↦ mul_ne_zero ha (hw.ne_zero n), ⟨‖a‖ * M, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  simpa only [Pi.smul_apply, smul_eq_mul, norm_mul] using
    mul_le_mul_of_nonneg_left (hM n) (norm_nonneg a)

/-- Quotient of prefix products for scalar multiples $a \cdot \pmb w$ and $b \cdot \pmb w$. -/
theorem weightProd_smul_div_smul {𝕜 : Type*} [NormedField 𝕜] {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    (a b : 𝕜) (n : ℕ) :
    weightProd (a • w) n / weightProd (b • w) n = (a / b) ^ n := by
  rw [weightProd_smul, weightProd_smul, mul_div_mul_right _ _ (hw.weightProd_ne_zero n), div_pow]

/-- The weighted backward shift associated with $a \cdot \pmb w$ ($a \neq 0$) equals
$a \cdot B_{\pmb w}$. -/
theorem weightedShiftCLM_smul {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℕ → 𝕜}
    (hw : IsWeightSeq w) {a : 𝕜} (ha : a ≠ 0) :
    weightedShiftCLM (p := p) (a • w) (hw.const_smul ha) =
      a • weightedShiftCLM (p := p) w hw := by
  ext x k
  simp [weightedShiftCLM_apply, mul_assoc]

/-- Two non-zero scalar multiples $B_{a \pmb w}$ and $B_{b \pmb w}$ on $\ell_p(\mathbb{N},
\mathbb{K})$ ($1 \le p$) are similar if and only if $\|a\| = \|b\|$. -/
theorem areSimilarCLM_smul_weightedShift_iff {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w : ℕ → 𝕜} (hw : IsWeightSeq w) {a b : 𝕜} (ha : a ≠ 0) (hb : b ≠ 0) :
    AreSimilarCLM (weightedShiftCLM (p := p) (a • w) (hw.const_smul ha))
        (weightedShiftCLM (p := p) (b • w) (hw.const_smul hb)) ↔ ‖a‖ = ‖b‖ := by
  rw [areSimilarCLM_weightedShift_iff]
  have hratio : ∀ n : ℕ, ‖weightProd (a • w) n / weightProd (b • w) n‖ = (‖a‖ / ‖b‖) ^ n :=
    fun n ↦ by rw [weightProd_smul_div_smul hw, norm_pow, norm_div]
  simp_rw [hratio]
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  constructor
  · rintro ⟨c, C, hc_pos, hbounds⟩
    let r : ℝ := ‖a‖ / ‖b‖
    have hr_nn : 0 ≤ r := div_nonneg (norm_nonneg a) hb_pos.le
    have hr_eq_one : r = 1 := by
      rcases lt_trichotomy r 1 with hlt | heq | hgt
      · obtain ⟨n, hn⟩ := (eventually_atTop.mp
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hlt).eventually
            (Iio_mem_nhds hc_pos)))
        exact absurd (hn n le_rfl) (not_lt.mpr (hbounds n).1)
      · exact heq
      · obtain ⟨n, hn⟩ := (eventually_atTop.mp
          ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop C))
        exact absurd (hn n le_rfl) (not_lt.mpr (hbounds n).2)
    exact (div_eq_one_iff_eq hb_pos.ne').mp hr_eq_one
  · intro hab
    have h1 : ‖a‖ / ‖b‖ = 1 := by rw [hab, div_self hb_pos.ne']
    exact ⟨1, 1, zero_lt_one, fun n ↦ by simp [h1]⟩

end ScalarMultipleShift

/-! ### 3. Orthogonality Relative to $\Lambda_{e_0^*}$ (`presque`) -/

section OrthogonalityCoordZeroKer

private lemma liminf_inv_eq_zero_of_limsup_eq_top {f : ℕ → ℝ≥0∞}
    (h : Filter.limsup f Filter.atTop = ∞) :
    Filter.liminf (fun n ↦ (f n)⁻¹) Filter.atTop = 0 := by
  by_contra hne
  have hpos : 0 < Filter.liminf (fun n ↦ (f n)⁻¹) Filter.atTop := pos_iff_ne_zero.mpr hne
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ≥0∞,
      0 < δ ∧ δ < Filter.liminf (fun n ↦ (f n)⁻¹) Filter.atTop := by
    rcases eq_or_ne (Filter.liminf (fun n ↦ (f n)⁻¹) Filter.atTop) ∞ with htop | hfin
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · exact ⟨Filter.liminf (fun n ↦ (f n)⁻¹) Filter.atTop / 2, ENNReal.half_pos hpos.ne',
        ENNReal.half_lt_self hpos.ne' hfin⟩
  have hle : ∀ᶠ n in Filter.atTop, f n ≤ δ⁻¹ :=
    (Filter.eventually_lt_of_lt_liminf hδ_lt).mono fun n hn ↦ by
      rw [← inv_inv (f n)]; exact ENNReal.inv_le_inv.mpr hn.le
  have hsup_le : Filter.limsup f Filter.atTop ≤ δ⁻¹ :=
    Filter.limsup_le_of_le (by isBoundedDefault) hle
  rw [h, top_le_iff, ENNReal.inv_eq_top] at hsup_le
  exact hδ_pos.ne' hsup_le

private lemma enorm_weightProd_swap {𝕜 : Type*} [NormedField 𝕜] {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) (n : ℕ) :
    ‖weightProd v n / weightProd u n‖ₑ = (‖weightProd u n / weightProd v n‖ₑ)⁻¹ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_div, norm_div, ← inv_div,
    ENNReal.ofReal_inv_of_pos (div_pos (norm_pos_iff.mpr (hu.weightProd_ne_zero n))
      (norm_pos_iff.mpr (hv.weightProd_ne_zero n)))]

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma areOrthogonalWRT_coordZeroKer_of_liminf_eq_zero (hp_top : p ≠ ∞)
    {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hlim : Filter.liminf (fun n ↦ ‖weightProd u n / weightProd v n‖ₑ) Filter.atTop = 0) :
    AreOrthogonalWRT (fun m ↦ m (coordZeroKer 𝕜 p) = 0)
      (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)) := by
  have := polishSpace_lp (𝕜 := 𝕜) hp_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  let Bu := weightedShiftCLM (p := p) u hu
  let Bv := weightedShiftCLM (p := p) v hv
  refine areOrthogonalWRT_of_limsup_preimage_inter_empty measurableSet_coordZeroKer
    Bu.continuous Bv.continuous fun K hK hK0 ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨Set.univ, Set.infinite_univ, fun x hx ↦ by simp at hx⟩
  · have hcont0 : Continuous (fun z : lp (fun _ : ℕ ↦ 𝕜) p ↦ ‖z 0‖) :=
      continuous_norm.comp (coordCLM (𝕜 := 𝕜) (p := p) 0).continuous
    obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK.exists_isMinOn hKne hcont0.continuousOn
    let γ : ℝ := ‖z₀ 0‖
    have hγ_pos : 0 < γ := norm_pos_iff.mpr (hK0 hz₀K)
    obtain ⟨M₀, hM₀⟩ := hK.isBounded.exists_pos_norm_le
    let M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
    have hM_le : ∀ z ∈ K, ‖z‖ ≤ M := fun z hz ↦ (hM₀.2 z hz).trans (le_max_left M₀ 1)
    have hc_pos : 0 < ENNReal.ofReal (γ / M) := ENNReal.ofReal_pos.mpr (div_pos hγ_pos hM_pos)
    have hc_lt : Filter.liminf (fun n ↦ ‖weightProd u n / weightProd v n‖ₑ) Filter.atTop <
        ENNReal.ofReal (γ / M) := by rw [hlim]; exact hc_pos
    let I : Set ℕ := {n : ℕ | ‖weightProd u n / weightProd v n‖ₑ < ENNReal.ofReal (γ / M)}
    have hI_inf : I.Infinite := Nat.frequently_atTop_iff_infinite.mp
      (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hc_lt)
    refine ⟨I, hI_inf, fun x hx ↦ ?_⟩
    obtain ⟨n, hnI, hxu, hxv⟩ := hx.exists
    rw [← Dynamics.clm_pow_apply_eq_iterate] at hxu hxv
    have hlow : γ ≤ ‖weightProd u n‖ * ‖x n‖ := by
      have h1 : γ ≤ ‖(Bu ^ n) x 0‖ := hz₀_min hxu
      rwa [weightedShiftCLM_pow_zero_apply, norm_mul] at h1
    have hxn_pos : 0 < ‖x n‖ := pos_of_mul_pos_right (hγ_pos.trans_le hlow) (norm_nonneg _)
    have hhigh : ‖weightProd v n‖ * ‖x n‖ ≤ M := by
      calc ‖weightProd v n‖ * ‖x n‖
          = ‖(Bv ^ n) x 0‖ := by rw [weightedShiftCLM_pow_zero_apply, norm_mul]
        _ ≤ ‖(Bv ^ n) x‖ := lp.norm_apply_le_norm hp0 ((Bv ^ n) x) 0
        _ ≤ M := hM_le _ hxv
    have hv_pos : 0 < ‖weightProd v n‖ := norm_pos_iff.mpr (hv.weightProd_ne_zero n)
    have hge : γ / M ≤ ‖weightProd u n / weightProd v n‖ := by
      rw [norm_div, div_le_div_iff₀ hM_pos hv_pos]
      have hmul1 : γ * ‖weightProd v n‖ ≤ (‖weightProd u n‖ * ‖x n‖) * ‖weightProd v n‖ :=
        mul_le_mul_of_nonneg_right hlow hv_pos.le
      have hmul2 : ‖weightProd u n‖ * (‖weightProd v n‖ * ‖x n‖) ≤ ‖weightProd u n‖ * M :=
        mul_le_mul_of_nonneg_left hhigh (norm_nonneg _)
      linarith
    have hge_e : ENNReal.ofReal (γ / M) ≤ ‖weightProd u n / weightProd v n‖ₑ := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hge
    exact not_lt_of_ge hge_e hnI

/-- Non-similar weighted backward shifts $B_{\pmb u}$ and $B_{\pmb v}$ on $\ell_p(\mathbb{N},
\mathbb{K})$ ($1 \le p < \infty$) are orthogonal with respect to invariant probability measures
not charging $\Lambda_{e_0^*} = \ker(e_0^*)$ (`presque`). -/
theorem areOrthogonalWRT_coordZeroKer_of_not_areSimilarCLM (hp_top : p ≠ ∞)
    {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hnsim : ¬ AreSimilarCLM (weightedShiftCLM (p := p) u hu) (weightedShiftCLM (p := p) v hv)) :
    AreOrthogonalWRT (fun m ↦ m (coordZeroKer 𝕜 p) = 0)
      (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)) := by
  rcases (not_areSimilarCLM_weightedShift_iff_enorm hu hv).mp hnsim with hliminf | hlimsup
  · exact areOrthogonalWRT_coordZeroKer_of_liminf_eq_zero hp_top hu hv hliminf
  · have hswap : Filter.liminf (fun n ↦ ‖weightProd v n / weightProd u n‖ₑ) Filter.atTop = 0 := by
      simp_rw [enorm_weightProd_swap hu hv]
      exact liminf_inv_eq_zero_of_limsup_eq_top hlimsup
    exact (areOrthogonalWRT_coordZeroKer_of_liminf_eq_zero hp_top hv hu hswap).symm

end OrthogonalityCoordZeroKer

/-! ### 4. Coordinate Hyperplanes $\Lambda_{e_n^*}$ and Full Coordinate Support -/

section CoordKer

/-- The $n$-th coordinate hyperplane $\Lambda_{e_n^*} = \ker(e_n^*) = \{x \in \ell_p(\mathbb{N},
\mathbb{K}) \mid x_n = 0\}$. -/
def coordKer (𝕜 : Type*) [NormedAddCommGroup 𝕜] (p : ℝ≥0∞) (n : ℕ) :
    Set (lp (fun _ : ℕ ↦ 𝕜) p) :=
  {x | x n = 0}

lemma coordKer_def (𝕜 : Type*) [NormedAddCommGroup 𝕜] (p : ℝ≥0∞) (n : ℕ) :
    coordKer 𝕜 p n = {x | x n = 0} := rfl

@[simp, grind =] lemma mem_coordKer_iff {𝕜 : Type*} [NormedAddCommGroup 𝕜] {p : ℝ≥0∞} {n : ℕ}
    {x : lp (fun _ : ℕ ↦ 𝕜) p} : x ∈ coordKer 𝕜 p n ↔ x n = 0 := Iff.rfl

@[simp] lemma coordKer_zero (𝕜 : Type*) [NormedAddCommGroup 𝕜] (p : ℝ≥0∞) :
    coordKer 𝕜 p 0 = coordZeroKer 𝕜 p := rfl

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Each coordinate hyperplane `coordKer 𝕜 p n` is a closed Borel subset of $\ell_p(\mathbb{N},
\mathbb{K})$. -/
theorem measurableSet_coordKer (n : ℕ) : MeasurableSet (coordKer 𝕜 p n) :=
  (isClosed_singleton.preimage (coordCLM (𝕜 := 𝕜) (p := p) n).continuous).measurableSet

/-- For any weight sequence $\pmb w$ and $n \in \mathbb{N}$,
$(B_{\pmb w}^n)^{-1}(\Lambda_{e_0^*}) = \Lambda_{e_n^*}$. -/
theorem preimage_weightedShiftCLM_pow_coordZeroKer {w : ℕ → 𝕜} (hw : IsWeightSeq w) (n : ℕ) :
    ((weightedShiftCLM (p := p) w hw) ^ n) ⁻¹' coordZeroKer 𝕜 p = coordKer 𝕜 p n := by
  ext x
  simp [weightedShiftCLM_pow_zero_apply, hw.weightProd_ne_zero n]

/-- Every $B_{\pmb w}$-invariant probability measure assigns the same mass to every coordinate
hyperplane $\Lambda_{e_n^*}$ as to $\Lambda_{e_0^*}$. -/
theorem measure_coordKer_eq_coordZeroKer {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) w hw)) m) (n : ℕ) :
    m (coordKer 𝕜 p n) = m (coordZeroKer 𝕜 p) := by
  rw [← preimage_weightedShiftCLM_pow_coordZeroKer hw n]
  have hpre : (((weightedShiftCLM (p := p) w hw) ^ n) ⁻¹' coordZeroKer 𝕜 p) =
      ((⇑(weightedShiftCLM (p := p) w hw))^[n] ⁻¹' coordZeroKer 𝕜 p) := by
    ext x; simp [Dynamics.clm_pow_apply_eq_iterate]
  rw [hpre]
  exact (hm.measurePreserving.iterate n).measure_preimage
    measurableSet_coordZeroKer.nullMeasurableSet

/-- A $B_{\pmb w}$-invariant probability measure $m$ on $\ell_p(\mathbb{N}, \mathbb{K})$ satisfies
$m(\Lambda_{e_0^*}) = 0$ if and only if $m(\{x \in \ell_p \mid \forall n,\ x_n \neq 0\}) = 1$. -/
theorem measure_coordZeroKer_eq_zero_iff_forall_ne_zero {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm : IsInvariantProbMeasure (⇑(weightedShiftCLM (p := p) w hw)) m) :
    m (coordZeroKer 𝕜 p) = 0 ↔ m {x : lp (fun _ : ℕ ↦ 𝕜) p | ∀ n : ℕ, x n ≠ 0} = 1 := by
  have := hm.isProbabilityMeasure
  let S : Set (lp (fun _ : ℕ ↦ 𝕜) p) := {x | ∀ n : ℕ, x n ≠ 0}
  have hSc : Sᶜ = ⋃ n : ℕ, coordKer 𝕜 p n := by
    ext x; simp [S]
  have hS_meas : MeasurableSet S := by
    rw [← compl_compl S, hSc]
    exact (MeasurableSet.iUnion measurableSet_coordKer).compl
  have hS_iff : m S = 1 ↔ m Sᶜ = 0 := by
    refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
    · rw [measure_compl hS_meas (measure_ne_top m _), measure_univ, h1, tsub_self]
    · have := measure_add_measure_compl (μ := m) hS_meas
      rwa [h0, add_zero, measure_univ] at this
  rw [hS_iff, hSc, measure_iUnion_null_iff]
  simp_rw [measure_coordKer_eq_coordZeroKer hw hm]
  exact ⟨fun h _ ↦ h, fun h ↦ h 0⟩

end CoordKer

/-! ### 5. Full Orthogonality under Blockwise `liminf` / `limsup` (`presquebis`) -/

section PresqueBis

private lemma nonempty_range_succ (N : ℕ) : (Finset.range (N + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩

private lemma continuous_sup_norm_range {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ N : ℕ, Continuous (fun z : lp (fun _ : ℕ ↦ 𝕜) p ↦
      (Finset.range (N + 1)).sup' (nonempty_range_succ N) (fun d ↦ ‖z d‖))
  | 0 => by
    have heq : (fun z : lp (fun _ : ℕ ↦ 𝕜) p ↦
        (Finset.range 1).sup' (nonempty_range_succ 0) (fun d ↦ ‖z d‖)) =
        fun z ↦ ‖coordCLM (𝕜 := 𝕜) (p := p) 0 z‖ := by
      ext z; simp
    rw [heq]; exact continuous_norm.comp (coordCLM 0).continuous
  | N + 1 => by
    have heq : (fun z : lp (fun _ : ℕ ↦ 𝕜) p ↦
        (Finset.range (N + 1 + 1)).sup' (nonempty_range_succ (N + 1)) (fun d ↦ ‖z d‖)) =
        fun z ↦ max ‖coordCLM (𝕜 := 𝕜) (p := p) (N + 1) z‖
          ((Finset.range (N + 1)).sup' (nonempty_range_succ N) (fun d ↦ ‖z d‖)) := by
      ext z
      refine le_antisymm (Finset.sup'_le _ _ fun d hd ↦ ?_) (max_le ?_ ?_)
      · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) with rfl | hlt
        · exact le_max_left _ _
        · exact (Finset.le_sup' (fun k ↦ ‖z k‖) (Finset.mem_range.mpr hlt)).trans (le_max_right _ _)
      · exact Finset.le_sup' (fun k ↦ ‖z k‖) (Finset.mem_range.mpr (Nat.lt_succ_self (N + 1)))
      · exact Finset.sup'_le _ _ fun d hd ↦ Finset.le_sup' (fun k ↦ ‖z k‖)
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hd)))
    rw [heq]
    exact (continuous_norm.comp (coordCLM (N + 1)).continuous).max (continuous_sup_norm_range N)

private lemma iSup_inv_range_eq_inv_iInf {a : ℕ → ℝ≥0∞} (N : ℕ) :
    (⨆ d ∈ Finset.range (N + 1), (a d)⁻¹) = (⨅ d ∈ Finset.range (N + 1), a d)⁻¹ := by
  refine le_antisymm
    (iSup₂_le fun d hd ↦ ENNReal.inv_le_inv.mpr (biInf_le a hd)) ?_
  obtain ⟨d₀, hd₀, hd₀_eq⟩ := Finset.exists_mem_eq_inf' (nonempty_range_succ N) a
  have hle_inf : a d₀ ≤ ⨅ d ∈ Finset.range (N + 1), a d :=
    le_iInf₂ fun d hd ↦ hd₀_eq ▸ Finset.inf'_le a hd
  exact (ENNReal.inv_le_inv.mpr hle_inf).trans
    (le_biSup (fun d ↦ (a d)⁻¹) hd₀)

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma areOrthogonalOps_weightedShift_of_liminf_iSup_eq_zero (hp_top : p ≠ ∞)
    {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hlim : ∀ N : ℕ, Filter.liminf
      (fun n : ℕ ↦ ⨆ d ∈ Finset.range (N + 1), ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ)
      Filter.atTop = 0) :
    AreOrthogonalOps (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)) := by
  have := polishSpace_lp (𝕜 := 𝕜) hp_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  let Bu := weightedShiftCLM (p := p) u hu
  let Bv := weightedShiftCLM (p := p) v hv
  rw [areOrthogonalOps_def]
  refine areOrthogonalWRT_of_limsup_preimage_inter_empty isClosed_singleton.measurableSet
    Bu.continuous Bv.continuous fun K hK hK0 ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨Set.univ, Set.infinite_univ, fun x hx ↦ by simp at hx⟩
  · let O : ℕ → Set (lp (fun _ : ℕ ↦ 𝕜) p) := fun d ↦ {z | z d ≠ 0}
    have hO_open : ∀ d, IsOpen (O d) := fun d ↦
      isOpen_compl_singleton.preimage (coordCLM (𝕜 := 𝕜) (p := p) d).continuous
    have hcover : K ⊆ ⋃ d : ℕ, O d := fun z hz ↦ by
      have hzne : z ≠ 0 := hK0 hz
      by_contra hall
      rw [Set.mem_iUnion, not_exists] at hall
      exact hzne (by ext d; exact not_not.mp (hall d))
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover O hO_open hcover
    let N : ℕ := t.sup id
    have hKN : ∀ z ∈ K, ∃ d ∈ Finset.range (N + 1), z d ≠ 0 := fun z hz ↦ by
      obtain ⟨d, hdt, hzd⟩ := Set.mem_iUnion₂.mp (ht hz)
      exact ⟨d, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hdt)), hzd⟩
    let Φ : lp (fun _ : ℕ ↦ 𝕜) p → ℝ :=
      fun z ↦ (Finset.range (N + 1)).sup' (nonempty_range_succ N) (fun d ↦ ‖z d‖)
    obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK.exists_isMinOn hKne (continuous_sup_norm_range N).continuousOn
    let γ : ℝ := Φ z₀
    have hγ_pos : 0 < γ := by
      obtain ⟨d₀, hd₀, hzd₀⟩ := hKN z₀ hz₀K
      exact (norm_pos_iff.mpr hzd₀).trans_le
        (Finset.le_sup' (fun d ↦ ‖z₀ d‖) hd₀)
    obtain ⟨M₀, hM₀⟩ := hK.isBounded.exists_pos_norm_le
    let M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
    have hM_le : ∀ z ∈ K, ‖z‖ ≤ M := fun z hz ↦ (hM₀.2 z hz).trans (le_max_left M₀ 1)
    let C_N : ℝ := (Finset.range (N + 1)).sup' (nonempty_range_succ N)
      (fun d ↦ ‖weightProd v d / weightProd u d‖)
    have hCN_pos : 0 < C_N := by
      have h0 : 0 < ‖weightProd v 0 / weightProd u 0‖ := by simp
      exact h0.trans_le (Finset.le_sup' (fun d ↦ ‖weightProd v d / weightProd u d‖)
        (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
    let δ : ℝ := γ / (M * C_N)
    have hδ_pos : 0 < δ := div_pos hγ_pos (mul_pos hM_pos hCN_pos)
    let F : ℕ → ℝ≥0∞ := fun n ↦
      ⨆ d ∈ Finset.range (N + 1), ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ
    have hF_lt : Filter.liminf F Filter.atTop < ENNReal.ofReal δ := by
      change Filter.liminf (fun n ↦ ⨆ d ∈ Finset.range (N + 1),
        ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ) Filter.atTop < ENNReal.ofReal δ
      rw [hlim N]
      exact ENNReal.ofReal_pos.mpr hδ_pos
    let I : Set ℕ := {n : ℕ | F n < ENNReal.ofReal δ}
    have hI_inf : I.Infinite := Nat.frequently_atTop_iff_infinite.mp
      (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hF_lt)
    refine ⟨I, hI_inf, fun x hx ↦ ?_⟩
    obtain ⟨n, hnI, hxu, hxv⟩ := hx.exists
    rw [← Dynamics.clm_pow_apply_eq_iterate] at hxu hxv
    have hγ_le_Bu : γ ≤ Φ ((Bu ^ n) x) := hz₀_min hxu
    obtain ⟨d, hd_mem, hd_ge⟩ : ∃ d ∈ Finset.range (N + 1), γ ≤ ‖((Bu ^ n) x) d‖ := by
      obtain ⟨d, hd_mem, hd_eq⟩ := Finset.exists_mem_eq_sup' (nonempty_range_succ N)
        (fun d ↦ ‖((Bu ^ n) x) d‖)
      exact ⟨d, hd_mem, hγ_le_Bu.trans_eq hd_eq⟩
    let pu : 𝕜 := ∏ j ∈ Finset.range n, u (d + j)
    let pv : 𝕜 := ∏ j ∈ Finset.range n, v (d + j)
    have hlow : γ ≤ ‖pu‖ * ‖x (d + n)‖ := by
      rwa [weightedShiftCLM_pow_apply, norm_mul] at hd_ge
    have hhigh : ‖pv‖ * ‖x (d + n)‖ ≤ M := by
      calc ‖pv‖ * ‖x (d + n)‖
          = ‖((Bv ^ n) x) d‖ := by rw [weightedShiftCLM_pow_apply, norm_mul]
        _ ≤ ‖(Bv ^ n) x‖ := lp.norm_apply_le_norm hp0 ((Bv ^ n) x) d
        _ ≤ M := hM_le _ hxv
    have hpv_ne : pv ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hv.ne_zero (d + j)
    have hpv_pos : 0 < ‖pv‖ := norm_pos_iff.mpr hpv_ne
    have hdiv_ge : γ / M ≤ ‖pu / pv‖ := by
      rw [norm_div, div_le_div_iff₀ hM_pos hpv_pos]
      have h1 : γ * ‖pv‖ ≤ (‖pu‖ * ‖x (d + n)‖) * ‖pv‖ :=
        mul_le_mul_of_nonneg_right hlow hpv_pos.le
      have h2 : ‖pu‖ * (‖pv‖ * ‖x (d + n)‖) ≤ ‖pu‖ * M :=
        mul_le_mul_of_nonneg_left hhigh (norm_nonneg _)
      linarith
    have hrel : pu / pv =
        (weightProd v d / weightProd u d) * (weightProd u (n + d) / weightProd v (n + d)) := by
      dsimp only [pu, pv]
      rw [hu.prod_range_add_eq_div, hv.prod_range_add_eq_div, Nat.add_comm d n]
      have := hu.weightProd_ne_zero d
      have := hv.weightProd_ne_zero d
      have := hu.weightProd_ne_zero (n + d)
      have := hv.weightProd_ne_zero (n + d)
      field_simp
    have hCN_ge : ‖weightProd v d / weightProd u d‖ ≤ C_N :=
      Finset.le_sup' (fun d' ↦ ‖weightProd v d' / weightProd u d'‖) hd_mem
    have hprod_le : ‖pu / pv‖ ≤ C_N * ‖weightProd u (n + d) / weightProd v (n + d)‖ := by
      rw [hrel, norm_mul]
      exact mul_le_mul_of_nonneg_right hCN_ge (norm_nonneg _)
    have hδ_le : δ ≤ ‖weightProd u (n + d) / weightProd v (n + d)‖ := by
      dsimp only [δ]
      rw [div_le_iff₀ (mul_pos hM_pos hCN_pos)]
      have hgm : γ ≤ M * ‖pu / pv‖ := by
        have := (div_le_iff₀ hM_pos).mp hdiv_ge; linarith
      have hm : M * ‖pu / pv‖ ≤ M * (C_N * ‖weightProd u (n + d) / weightProd v (n + d)‖) :=
        mul_le_mul_of_nonneg_left hprod_le hM_pos.le
      linarith
    have hδ_le_F : ENNReal.ofReal δ ≤ F n := by
      refine (ENNReal.ofReal_le_ofReal hδ_le).trans ?_
      rw [ofReal_norm]
      exact le_biSup (fun d' ↦ ‖weightProd u (n + d') / weightProd v (n + d')‖ₑ) hd_mem
    exact not_lt_of_ge hδ_le_F hnI

/-- Full orthogonality criterion for weighted backward shifts (`presquebis`): on
$\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$), if either
$\liminf_{n \to \infty} \max_{0 \le d \le N} \|u_1 \cdots u_{n+d} / (v_1 \cdots v_{n+d})\| = 0$
for all $N \ge 0$ or
$\limsup_{n \to \infty} \min_{0 \le d \le N} \|u_1 \cdots u_{n+d} / (v_1 \cdots v_{n+d})\| = \infty$
for all $N \ge 0$, then $B_{\pmb u}$ and $B_{\pmb v}$ are orthogonal. -/
theorem areOrthogonalOps_weightedShift_of_liminf_or_limsup (hp_top : p ≠ ∞)
    {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (h : (∀ N : ℕ, Filter.liminf
          (fun n : ℕ ↦ ⨆ d ∈ Finset.range (N + 1),
            ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ) Filter.atTop = 0) ∨
        (∀ N : ℕ, Filter.limsup
          (fun n : ℕ ↦ ⨅ d ∈ Finset.range (N + 1),
            ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ) Filter.atTop = ∞)) :
    AreOrthogonalOps (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)) := by
  rcases h with hliminf | hlimsup
  · exact areOrthogonalOps_weightedShift_of_liminf_iSup_eq_zero hp_top hu hv hliminf
  · refine (areOrthogonalOps_weightedShift_of_liminf_iSup_eq_zero hp_top hv hu fun N ↦ ?_).symm
    have hcongr : (fun n : ℕ ↦ ⨆ d ∈ Finset.range (N + 1),
        ‖weightProd v (n + d) / weightProd u (n + d)‖ₑ) =
        fun n : ℕ ↦ (⨅ d ∈ Finset.range (N + 1),
          ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ)⁻¹ := by
      ext n
      simp_rw [enorm_weightProd_swap hu hv]
      exact iSup_inv_range_eq_inv_iInf N
    rw [hcongr]
    exact liminf_inv_eq_zero_of_limsup_eq_top (hlimsup N)

end PresqueBis

/-! ### 6. Non-Similar Shifts with Weights Bounded Away from Zero (`bdedbelow`) -/

section BoundedBelow

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If two weight sequences $\pmb u$ and $\pmb v$ are bounded away from zero and the associated
weighted shifts $B_{\pmb u}$ and $B_{\pmb v}$ on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p <
\infty$) are not similar, then $B_{\pmb u}$ and $B_{\pmb v}$ are orthogonal (`bdedbelow`). -/
theorem areOrthogonalOps_of_bddBelow_of_not_areSimilarCLM (hp_top : p ≠ ∞)
    {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hu_lb : ∃ c_u : ℝ, 0 < c_u ∧ ∀ n, c_u ≤ ‖u n‖)
    (hv_lb : ∃ c_v : ℝ, 0 < c_v ∧ ∀ n, c_v ≤ ‖v n‖)
    (hnsim : ¬ AreSimilarCLM (weightedShiftCLM (p := p) u hu) (weightedShiftCLM (p := p) v hv)) :
    AreOrthogonalOps (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)) := by
  obtain ⟨c_u, hcu_pos, hcu⟩ := hu_lb
  obtain ⟨c_v, hcv_pos, hcv⟩ := hv_lb
  obtain ⟨M_u, hMu_nn, hMu⟩ := hu.exists_norm_le
  obtain ⟨M_v, _, hMv⟩ := hv.exists_norm_le
  have hMv_pos : 0 < M_v := hcv_pos.trans_le ((hcv 0).trans (hMv 0))
  let R : ℝ := max (M_u / c_v) 1
  have hR_ge : 1 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge
  let r : ℝ := min (c_u / M_v) 1
  have hr_pos : 0 < r := lt_min (div_pos hcu_pos hMv_pos) zero_lt_one
  have hr_le : r ≤ 1 := min_le_right _ _
  have hstep_ub : ∀ k : ℕ, ‖u k / v k‖ ≤ R := fun k ↦ by
    rw [norm_div]
    exact (div_le_div₀ hMu_nn (hMu k) hcv_pos (hcv k)).trans (le_max_left _ _)
  have hstep_lb : ∀ k : ℕ, r ≤ ‖u k / v k‖ := fun k ↦ by
    rw [norm_div]
    exact (min_le_left _ _).trans (div_le_div₀ (norm_nonneg _) (hcu k)
      (hcv_pos.trans_le (hcv k)) (hMv k))
  have hratio_split : ∀ n d : ℕ, ‖weightProd u (n + d) / weightProd v (n + d)‖ =
      ‖weightProd u n / weightProd v n‖ * ∏ j ∈ Finset.range d, ‖u (n + j) / v (n + j)‖ :=
    fun n d ↦ by
      rw [weightProd_add u n d, weightProd_add v n d, mul_div_mul_comm, norm_mul,
        ← Finset.prod_div_distrib]
      exact congrArg _ (map_prod normHom (fun j ↦ u (n + j) / v (n + j)) (Finset.range d))
  refine areOrthogonalOps_weightedShift_of_liminf_or_limsup hp_top hu hv ?_
  rcases (not_areSimilarCLM_weightedShift_iff_enorm hu hv).mp hnsim with hliminf | hlimsup
  · refine Or.inl fun N ↦ ?_
    have hbound : ∀ n : ℕ, (⨆ d ∈ Finset.range (N + 1),
        ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ) ≤
        ENNReal.ofReal (R ^ N) * ‖weightProd u n / weightProd v n‖ₑ := fun n ↦ by
      refine iSup₂_le fun d hd ↦ ?_
      have hd_le : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hprod_le : (∏ j ∈ Finset.range d, ‖u (n + j) / v (n + j)‖) ≤ R ^ N := by
        calc (∏ j ∈ Finset.range d, ‖u (n + j) / v (n + j)‖)
            ≤ ∏ _j ∈ Finset.range d, R := by
              gcongr with j
              exact hstep_ub (n + j)
          _ = R ^ d := by simp
          _ ≤ R ^ N := pow_le_pow_right₀ hR_ge hd_le
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (pow_nonneg hR_pos.le N),
        hratio_split, mul_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _))
    by_contra hne
    have hpos : 0 < Filter.liminf (fun n : ℕ ↦ ⨆ d ∈ Finset.range (N + 1),
        ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ) Filter.atTop := pos_iff_ne_zero.mpr hne
    obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < Filter.liminf
        (fun n : ℕ ↦ ⨆ d ∈ Finset.range (N + 1),
          ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ) Filter.atTop := by
      rcases eq_or_ne (Filter.liminf (fun n : ℕ ↦ ⨆ d ∈ Finset.range (N + 1),
          ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ) Filter.atTop) ∞ with htop | hfin
      · exact ⟨1, zero_lt_one, by rw [htop]; exact ENNReal.one_lt_top⟩
      · exact ⟨Filter.liminf (fun n : ℕ ↦ ⨆ d ∈ Finset.range (N + 1),
            ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ) Filter.atTop / 2,
          ENNReal.half_pos hpos.ne', ENNReal.half_lt_self hpos.ne' hfin⟩
    let cN : ℝ≥0∞ := ENNReal.ofReal (R ^ N)
    have hcN_top : cN ≠ ∞ := ENNReal.ofReal_ne_top
    have hcN_pos : cN ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hR_pos N)).ne'
    have hev : ∀ᶠ n in Filter.atTop, δ / cN ≤ ‖weightProd u n / weightProd v n‖ₑ :=
      (Filter.eventually_lt_of_lt_liminf hδ_lt).mono fun n hn ↦
        ENNReal.div_le_of_le_mul' (hn.le.trans (hbound n))
    have hle := Filter.le_liminf_of_le (by isBoundedDefault) hev
    rw [hliminf, nonpos_iff_eq_zero, ENNReal.div_eq_zero_iff] at hle
    exact hle.elim hδ_pos.ne' hcN_top
  · refine Or.inr fun N ↦ ?_
    have hbound : ∀ n : ℕ, ENNReal.ofReal (r ^ N) * ‖weightProd u n / weightProd v n‖ₑ ≤
        ⨅ d ∈ Finset.range (N + 1), ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ := fun n ↦ by
      refine le_iInf₂ fun d hd ↦ ?_
      have hd_le : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hprod_ge : r ^ N ≤ ∏ j ∈ Finset.range d, ‖u (n + j) / v (n + j)‖ := by
        calc r ^ N ≤ r ^ d := pow_le_pow_of_le_one hr_pos.le hr_le hd_le
          _ = ∏ _j ∈ Finset.range d, r := by simp
          _ ≤ ∏ j ∈ Finset.range d, ‖u (n + j) / v (n + j)‖ := by
              gcongr with j
              exact hstep_lb (n + j)
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le N),
        hratio_split, mul_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hprod_ge (norm_nonneg _))
    by_contra hne
    have hlt_top : Filter.limsup (fun n : ℕ ↦ ⨅ d ∈ Finset.range (N + 1),
        ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ) Filter.atTop < ∞ :=
      lt_top_iff_ne_top.mpr hne
    let B : ℝ≥0∞ := Filter.limsup (fun n : ℕ ↦ ⨅ d ∈ Finset.range (N + 1),
        ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ) Filter.atTop + 1
    have hB_top : B ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hlt_top.ne, ENNReal.one_ne_top⟩
    have hlt_B : Filter.limsup (fun n : ℕ ↦ ⨅ d ∈ Finset.range (N + 1),
        ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ) Filter.atTop < B :=
      ENNReal.lt_add_right hlt_top.ne one_ne_zero
    let cN : ℝ≥0∞ := ENNReal.ofReal (r ^ N)
    have hcN_pos : cN ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr_pos N)).ne'
    have hev : ∀ᶠ n in Filter.atTop, ‖weightProd u n / weightProd v n‖ₑ ≤ B / cN :=
      (Filter.eventually_lt_of_limsup_lt hlt_B).mono fun n hn ↦ by
        rw [ENNReal.le_div_iff_mul_le (.inl hcN_pos) (.inl ENNReal.ofReal_ne_top), mul_comm]
        exact (hbound n).trans hn.le
    have hsup_le := Filter.limsup_le_of_le (by isBoundedDefault) hev
    rw [hlimsup, top_le_iff, ENNReal.div_eq_top] at hsup_le
    rcases hsup_le with ⟨_, hc0⟩ | ⟨hB, _⟩
    · exact hcN_pos hc0
    · exact hB_top hB

end BoundedBelow

/-! ### 7. Reformulation via Arbitrarily Long Intervals -/

section ArbitrarilyLongIntervals

/-- For weight sequences $\pmb u$ and $\pmb v$, the blockwise `liminf` condition of `presquebis`
holds if and only if for every $\varepsilon > 0$ the set
$\{n \in \mathbb{N} \mid \|u_1 \cdots u_n / (v_1 \cdots v_n)\| < \varepsilon\}$ contains
arbitrarily long intervals. -/
theorem liminf_iSup_weightProd_eq_zero_iff_arbitrarily_long_intervals {𝕜 : Type*} [NormedField 𝕜]
    {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v) :
    (∀ N : ℕ, Filter.liminf
      (fun n : ℕ ↦ ⨆ d ∈ Finset.range (N + 1), ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ)
      Filter.atTop = 0) ↔
      ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ n : ℕ, ∀ d ≤ L,
        ‖weightProd u (n + d) / weightProd v (n + d)‖ < ε := by
  let r : ℕ → ℝ := fun k ↦ ‖weightProd u k / weightProd v k‖
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by
    dsimp only [r]; rw [norm_div]
    exact div_pos (norm_pos_iff.mpr (hu.weightProd_ne_zero k))
      (norm_pos_iff.mpr (hv.weightProd_ne_zero k))
  constructor
  · intro hlim ε hε L
    have hlt_lim : Filter.liminf
        (fun n : ℕ ↦ ⨆ d ∈ Finset.range (L + 1), ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ)
        Filter.atTop < ENNReal.ofReal ε := by
      rw [hlim L]; exact ENNReal.ofReal_pos.mpr hε
    obtain ⟨n, hn⟩ := (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_lim).exists
    refine ⟨n, fun d hd ↦ ?_⟩
    have hle : ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ ≤
        ⨆ d' ∈ Finset.range (L + 1), ‖weightProd u (n + d') / weightProd v (n + d')‖ₑ :=
      le_biSup (fun d' ↦ ‖weightProd u (n + d') / weightProd v (n + d')‖ₑ)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
    have hlt := hle.trans_lt hn
    rw [← ofReal_norm] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hlt
  · intro hint N
    rw [← nonpos_iff_eq_zero]
    refine le_of_forall_gt fun c hc ↦ ?_
    have hc_pos : 0 < c := bot_lt_iff_ne_bot.mpr hc.ne'
    obtain ⟨ε, hε_pos, hε_le⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ c := by
      rcases eq_or_ne c ∞ with rfl | hfin
      · exact ⟨1, zero_lt_one, le_top⟩
      · exact ⟨c.toReal, ENNReal.toReal_pos hc_pos.ne' hfin, (ENNReal.ofReal_toReal hfin).le⟩
    by_contra hnot
    push Not at hnot
    have hstrict : ENNReal.ofReal (ε / 2) < c :=
      ((ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr (half_lt_self hε_pos)).trans_le hε_le
    have hlt_lim : ENNReal.ofReal (ε / 2) < Filter.liminf
        (fun n : ℕ ↦ ⨆ d ∈ Finset.range (N + 1), ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ)
        Filter.atTop := hstrict.trans_le hnot
    obtain ⟨M_idx, hM_idx⟩ := Filter.eventually_atTop.mp
      (Filter.eventually_lt_of_lt_liminf hlt_lim (by isBoundedDefault))
    let ε' : ℝ := min (ε / 2)
      ((Finset.range (M_idx + 1)).inf' (nonempty_range_succ M_idx) r)
    have hε'_pos : 0 < ε' :=
      lt_min (half_pos hε_pos) ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hr_pos k)
    obtain ⟨n, hn⟩ := hint ε' hε'_pos N
    have hn_ge : M_idx ≤ n := by
      by_contra hlt
      have h0 : r n < ε' := by dsimp only [r]; simpa only [Nat.add_zero] using hn 0 (Nat.zero_le N)
      have hge : ε' ≤ r n := (min_le_right _ _).trans
        (Finset.inf'_le r (Finset.mem_range.mpr (by omega)))
      exact not_lt_of_ge hge h0
    have hsup_le : (⨆ d ∈ Finset.range (N + 1),
        ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ) ≤ ENNReal.ofReal (ε / 2) := by
      refine iSup₂_le fun d hd ↦ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        ((hn d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))).le.trans (min_le_left _ _))
    exact not_le_of_gt (hM_idx n hn_ge) hsup_le

/-- For sequences $\pmb u$ and $\pmb v$, the blockwise `limsup` condition of `presquebis` holds if
and only if for every $M \in \mathbb{R}$ the set
$\{n \in \mathbb{N} \mid M < \|u_1 \cdots u_n / (v_1 \cdots v_n)\|\}$ contains arbitrarily long
intervals. -/
theorem limsup_iInf_weightProd_eq_top_iff_arbitrarily_long_intervals {𝕜 : Type*} [NormedField 𝕜]
    (u v : ℕ → 𝕜) :
    (∀ N : ℕ, Filter.limsup
      (fun n : ℕ ↦ ⨅ d ∈ Finset.range (N + 1), ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ)
      Filter.atTop = ∞) ↔
      ∀ M : ℝ, ∀ L : ℕ, ∃ n : ℕ, ∀ d ≤ L,
        M < ‖weightProd u (n + d) / weightProd v (n + d)‖ := by
  let r : ℕ → ℝ := fun k ↦ ‖weightProd u k / weightProd v k‖
  constructor
  · intro hlim M L
    let M₁ : ℝ := max M 0
    have hlt_sup : ENNReal.ofReal M₁ < Filter.limsup
        (fun n : ℕ ↦ ⨅ d ∈ Finset.range (L + 1), ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ)
        Filter.atTop := by
      rw [hlim L]; exact ENNReal.ofReal_lt_top
    obtain ⟨n, hn⟩ := (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlt_sup).exists
    refine ⟨n, fun d hd ↦ ?_⟩
    have hge : (⨅ d' ∈ Finset.range (L + 1), ‖weightProd u (n + d') / weightProd v (n + d')‖ₑ) ≤
        ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ :=
      biInf_le (fun d' ↦ ‖weightProd u (n + d') / weightProd v (n + d')‖ₑ)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
    have hlt := hn.trans_le hge
    rw [← ofReal_norm] at hlt
    have hr_pos : 0 < ‖weightProd u (n + d) / weightProd v (n + d)‖ :=
      ENNReal.ofReal_pos.mp (( bot_le : 0 ≤ ENNReal.ofReal M₁ ).trans_lt hlt)
    exact (le_max_left M 0).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hlt)
  · intro hint N
    rw [← top_le_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    by_contra hnot
    push Not at hnot
    have hc_lt : c < ENNReal.ofReal (c.toReal + 1) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hc.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    have hlt_sup : Filter.limsup
        (fun n : ℕ ↦ ⨅ d ∈ Finset.range (N + 1), ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ)
        Filter.atTop < ENNReal.ofReal (c.toReal + 1) := hnot.trans_lt hc_lt
    obtain ⟨M_idx, hM_idx⟩ := Filter.eventually_atTop.mp
      (Filter.eventually_lt_of_limsup_lt hlt_sup (by isBoundedDefault))
    let M' : ℝ := max (c.toReal + 1)
      ((Finset.range (M_idx + 1)).sup' (nonempty_range_succ M_idx) r)
    obtain ⟨n, hn⟩ := hint M' N
    have hn_ge : M_idx ≤ n := by
      by_contra hlt
      have h0 : M' < r n := by dsimp only [r]; simpa only [Nat.add_zero] using hn 0 (Nat.zero_le N)
      have hle : r n ≤ M' :=
        (Finset.le_sup' r (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
      exact not_lt_of_ge hle h0
    have hinf_ge : ENNReal.ofReal (c.toReal + 1) ≤
        ⨅ d ∈ Finset.range (N + 1), ‖weightProd u (n + d) / weightProd v (n + d)‖ₑ := by
      refine le_iInf₂ fun d hd ↦ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        ((le_max_left _ _).trans (hn d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))).le)
    exact not_le_of_gt (hM_idx n hn_ge) hinf_ge

/-- Arbitrarily-long-intervals orthogonality criterion: if either for every $\varepsilon > 0$ the
set $\{n \mid \|u_1 \cdots u_n / (v_1 \cdots v_n)\| < \varepsilon\}$ contains arbitrarily long
intervals, or for every $M \in \mathbb{R}$ the set
$\{n \mid M < \|u_1 \cdots u_n / (v_1 \cdots v_n)\|\}$ contains arbitrarily long intervals, then
$B_{\pmb u}$ and $B_{\pmb v}$ on $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$) are
orthogonal. -/
theorem areOrthogonalOps_of_arbitrarily_long_intervals {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (h : (∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ n : ℕ, ∀ d ≤ L,
          ‖weightProd u (n + d) / weightProd v (n + d)‖ < ε) ∨
        (∀ M : ℝ, ∀ L : ℕ, ∃ n : ℕ, ∀ d ≤ L,
          M < ‖weightProd u (n + d) / weightProd v (n + d)‖)) :
    AreOrthogonalOps (⇑(weightedShiftCLM (p := p) u hu)) (⇑(weightedShiftCLM (p := p) v hv)) := by
  refine areOrthogonalOps_weightedShift_of_liminf_or_limsup hp_top hu hv ?_
  rcases h with h1 | h2
  · exact Or.inl ((liminf_iSup_weightProd_eq_zero_iff_arbitrarily_long_intervals hu hv).mpr h1)
  · exact Or.inr ((limsup_iInf_weightProd_eq_top_iff_arbitrarily_long_intervals u v).mpr h2)

end ArbitrarilyLongIntervals

end Papers.arxiv_2312_13920
