module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor McSpirit, Ken Ono, "Hypergeometry
   and the AGM over Finite Fields", arXiv:2302.10387, https://arxiv.org/abs/2302.10387v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10387.Defs
public import Papers.arxiv_2302_10387.LegendreCurves
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Square Legendre Parameter Multiplicities and Repaired Lemma 3.7

This module proves the exact $2$-to-$1$ map from square Legendre parameters
$\lambda \in \mathbb{F}_q^{\times 2} \setminus \{1\}$ to $\mathbb{F}_q$-isomorphism classes,
uniqueness of the cycle parameter with $1 - \lambda$ a square in each isomorphism class, and the
repaired Lemma 3.7 (`lem: lambdas`) evaluating $L_{\mathbb{F}_q}(t, j)$:

* `Papers.arxiv_2302_10387.legendreIsoClass_eq_iff_of_squareParams`: two square parameters give
  the same $\mathbb{F}_q$-isomorphism class iff $\lambda' \in \{\lambda, \lambda^{-1}\}$.
* `Papers.arxiv_2302_10387.card_squareParams_isoClass_eq_two`: each AGM isomorphism class is
  represented by exactly two square parameters $\{\lambda, \lambda^{-1}\}$.
* `Papers.arxiv_2302_10387.existsUnique_cycle_squareParam`: unique square parameter with
  $1 - \lambda$ a square in each AGM isomorphism class.
* `Papers.arxiv_2302_10387.lambdaCount_eq_two_of_ne_zero_or_1728`: repaired Lemma 3.7 when
  $t \neq 0$ or $j = 1728$ ($L_{\mathbb{F}_q}(t, j) = 2$).
* `Papers.arxiv_2302_10387.lambdaCount_zero_eq_four_of_ne_1728`: repaired Lemma 3.7 when
  $t = 0$ and $j \neq 1728$ ($L_{\mathbb{F}_q}(0, j) = 4$).

## Source correspondence

* Section 3 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex` lines 452–468, Lemma 3.7 `lem: lambdas`).

## Formalization Notes

See `README.md#formalization-notes` for Lemma 3.7 (`lem: lambdas`) at $t = 0, j \neq 1728$.
-/

public section

namespace Papers.arxiv_2302_10387

open TauCeti TauCeti.BurnsideMass WeierstrassCurve

private theorem legendreCurve_sub_one_div_frobeniusTrace {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {lam : F} (hlam : lam ∈ squareParams F) :
    (legendreCurve ((lam - 1) / lam)).frobeniusTrace = -(legendreCurve lam).frobeniusTrace := by
  have h0 : lam ≠ 0 := (mem_squareParams.mp hlam).2.1
  have hinv := inv_mem_squareParams hlam
  rw [sub_one_div_eq_one_sub_inv h0,
    legendreCurve_one_sub_frobeniusTrace hnsq (mem_squareParams.mp hinv).2.1
      (mem_squareParams.mp hinv).2.2,
    legendreCurve_inv_frobeniusTrace hlam]

private theorem legendreCurve_div_sub_one_frobeniusTrace {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {lam : F} (hlam : lam ∈ squareParams F)
    (hsq_div : IsSquare (lam / (lam - 1))) :
    (legendreCurve (lam / (lam - 1))).frobeniusTrace = -(legendreCurve lam).frobeniusTrace := by
  have h0 : lam ≠ 0 := (mem_squareParams.mp hlam).2.1
  have h1 : lam ≠ 1 := (mem_squareParams.mp hlam).2.2
  have hmem : lam / (lam - 1) ∈ squareParams F := by
    refine mem_squareParams.mpr ⟨hsq_div, div_ne_zero h0 (sub_ne_zero.mpr h1), fun h ↦ ?_⟩
    have : lam = lam - 1 := (div_eq_one_iff_eq (sub_ne_zero.mpr h1)).mp h
    exact one_ne_zero (by linear_combination this)
  have hinv_eq : (lam / (lam - 1))⁻¹ = (lam - 1) / lam := by rw [inv_div]
  rw [← legendreCurve_inv_frobeniusTrace hmem, hinv_eq,
    legendreCurve_sub_one_div_frobeniusTrace hnsq hlam]

private theorem legendreCurve_one_sub_inv_frobeniusTrace {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    (hsq_1sub : IsSquare (1 - lam)) :
    (legendreCurve (1 - lam)⁻¹).frobeniusTrace = -(legendreCurve lam).frobeniusTrace := by
  have hmem : 1 - lam ∈ squareParams F :=
    mem_squareParams.mpr ⟨hsq_1sub, sub_ne_zero.mpr h1.symm, fun h ↦ h0 (by linear_combination -h)⟩
  rw [legendreCurve_inv_frobeniusTrace hmem, legendreCurve_one_sub_frobeniusTrace hnsq h0 h1]

private theorem legendreCurve_sub_one_div_not_iso {F : Type*} [Field F]
    (hnsq : ¬ IsSquare (-1 : F)) {lam : F} (hlam : lam ∈ squareParams F)
    [(legendreCurve lam).IsElliptic]
    (hj0 : (legendreCurve lam).j ≠ 0) (hj1728 : (legendreCurve lam).j ≠ 1728) :
    ¬ ∃ C : VariableChange F, C • legendreCurve ((lam - 1) / lam) = legendreCurve lam := by
  have h0 : lam ≠ 0 := (mem_squareParams.mp hlam).2.1
  have hinv := inv_mem_squareParams hlam
  have hinv0 : lam⁻¹ ≠ 0 := (mem_squareParams.mp hinv).2.1
  have hinv1 : lam⁻¹ ≠ 1 := (mem_squareParams.mp hinv).2.2
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  let _ : (legendreCurve lam⁻¹).IsElliptic := isElliptic_legendreCurve h2 hinv0 hinv1
  obtain ⟨Cinv, hCinv⟩ := legendreCurve_inv_iso hlam
  have hj_inv : (legendreCurve lam⁻¹).j = (legendreCurve lam).j :=
    legendreCurve_inv_j hlam
  have hj0' : (legendreCurve lam⁻¹).j ≠ 0 := by rw [hj_inv]; exact hj0
  have hj1728' : (legendreCurve lam⁻¹).j ≠ 1728 := by rw [hj_inv]; exact hj1728
  rintro ⟨C, hC⟩
  rw [sub_one_div_eq_one_sub_inv h0] at hC
  apply legendreCurve_one_sub_not_iso hnsq hinv0 hinv1 hj0' hj1728'
  exact ⟨Cinv * C, by rw [mul_smul, hC, hCinv]⟩

private theorem legendreCurve_div_sub_one_not_iso {F : Type*} [Field F]
    (hnsq : ¬ IsSquare (-1 : F)) {lam : F} (hlam : lam ∈ squareParams F)
    (hsq_div : IsSquare (lam / (lam - 1)))
    [(legendreCurve lam).IsElliptic]
    (hj0 : (legendreCurve lam).j ≠ 0) (hj1728 : (legendreCurve lam).j ≠ 1728) :
    ¬ ∃ C : VariableChange F, C • legendreCurve (lam / (lam - 1)) = legendreCurve lam := by
  have h0 : lam ≠ 0 := (mem_squareParams.mp hlam).2.1
  have h1 : lam ≠ 1 := (mem_squareParams.mp hlam).2.2
  have hmem : lam / (lam - 1) ∈ squareParams F := by
    refine mem_squareParams.mpr ⟨hsq_div, div_ne_zero h0 (sub_ne_zero.mpr h1), fun h ↦ ?_⟩
    have : lam = lam - 1 := (div_eq_one_iff_eq (sub_ne_zero.mpr h1)).mp h
    exact one_ne_zero (by linear_combination this)
  obtain ⟨Cdiv, hCdiv⟩ := legendreCurve_inv_iso hmem
  rw [inv_div] at hCdiv
  rintro ⟨C, hC⟩
  apply legendreCurve_sub_one_div_not_iso hnsq hlam hj0 hj1728
  exact ⟨C * Cdiv⁻¹, by rw [mul_smul, ← hCdiv, inv_smul_smul, hC]⟩

private theorem legendreCurve_one_sub_inv_not_iso {F : Type*} [Field F]
    (hnsq : ¬ IsSquare (-1 : F)) {lam : F} (hlam : lam ∈ squareParams F)
    (hsq_1sub : IsSquare (1 - lam))
    [(legendreCurve lam).IsElliptic]
    (hj0 : (legendreCurve lam).j ≠ 0) (hj1728 : (legendreCurve lam).j ≠ 1728) :
    ¬ ∃ C : VariableChange F, C • legendreCurve ((1 - lam)⁻¹) = legendreCurve lam := by
  have h0 : lam ≠ 0 := (mem_squareParams.mp hlam).2.1
  have h1 : lam ≠ 1 := (mem_squareParams.mp hlam).2.2
  have hmem : 1 - lam ∈ squareParams F :=
    mem_squareParams.mpr ⟨hsq_1sub, sub_ne_zero.mpr h1.symm, fun h ↦ h0 (by linear_combination -h)⟩
  obtain ⟨C1, hC1⟩ := legendreCurve_inv_iso hmem
  rintro ⟨C, hC⟩
  apply legendreCurve_one_sub_not_iso hnsq h0 h1 hj0 hj1728
  exact ⟨C * C1, by rw [mul_smul, hC1, hC]⟩

/-- When `-1` is not a square and `3 ≠ 0`, two square parameters `lam, lam' ∈ squareParams F`
define the same `F`-isomorphism class if and only if `lam' = lam ∨ lam' = lam⁻¹`. -/
theorem legendreIsoClass_eq_iff_of_squareParams {F : Type*} [Field F]
    (hnsq : ¬ IsSquare (-1 : F)) (h3 : (3 : F) ≠ 0)
    {lam lam' : F} (hlam : lam ∈ squareParams F) (hlam' : lam' ∈ squareParams F) :
    let h2 := two_ne_zero_of_not_isSquare_neg_one hnsq
    legendreIsoClass h2 (mem_squareParams.mp hlam').2.1 (mem_squareParams.mp hlam').2.2 =
        legendreIsoClass h2 (mem_squareParams.mp hlam).2.1 (mem_squareParams.mp hlam).2.2 ↔
      lam' = lam ∨ lam' = lam⁻¹ := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  have h0 := (mem_squareParams.mp hlam).2.1
  have h1 := (mem_squareParams.mp hlam).2.2
  have h0' := (mem_squareParams.mp hlam').2.1
  have h1' := (mem_squareParams.mp hlam').2.2
  let _ : (legendreCurve lam).IsElliptic := isElliptic_legendreCurve h2 h0 h1
  let _ : (legendreCurve lam').IsElliptic := isElliptic_legendreCurve h2 h0' h1'
  constructor
  · intro heq
    have hj_eq : (legendreCurve lam).j = (legendreCurve lam').j := by
      have := congrArg IsoClass.j heq
      simpa only [legendreIsoClass_j] using this.symm
    by_cases hj1728 : (legendreCurve lam).j = 1728
    · have hj1728' : (legendreCurve lam').j = 1728 := hj_eq.symm.trans hj1728
      rcases (legendreCurve_j_eq_1728_iff_of_squareParam hnsq h3 hlam).mp hj1728 with rfl | rfl <;>
        rcases (legendreCurve_j_eq_1728_iff_of_squareParam hnsq h3 hlam').mp hj1728' with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · rw [h', inv_inv]; exact Or.inr rfl
      · exact Or.inl h'
    · have hj0 := legendreCurve_j_ne_zero_of_squareParam hnsq hlam
      have hmem := (legendreCurve_j_eq_iff h2 h0 h1 h0' h1').mp hj_eq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rw [legendreIsoClass_def, legendreIsoClass_def] at heq
      obtain ⟨C, hC⟩ := Quotient.exact heq
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (legendreCurve_one_sub_not_iso hnsq h0 h1 hj0 hj1728 ⟨C, hC⟩).elim
      · have hsq_1sub : IsSquare (1 - lam) := by
          have hinv := (mem_squareParams.mp (inv_mem_squareParams hlam')).1
          simpa only [inv_inv] using hinv
        exact (legendreCurve_one_sub_inv_not_iso hnsq hlam hsq_1sub hj0 hj1728 ⟨C, hC⟩).elim
      · exact (legendreCurve_div_sub_one_not_iso hnsq hlam
          (mem_squareParams.mp hlam').1 hj0 hj1728 ⟨C, hC⟩).elim
      · exact (legendreCurve_sub_one_div_not_iso hnsq hlam hj0 hj1728 ⟨C, hC⟩).elim
  · rintro (rfl | rfl)
    · rfl
    · exact legendreIsoClass_inv h2 hlam

/-- When `-1` is not a square in `F` and `lam ∈ squareParams F`, `lam ≠ lam⁻¹`. -/
theorem ne_inv_of_mem_squareParams {F : Type*} [Field F] (hnsq : ¬ IsSquare (-1 : F))
    {lam : F} (hlam : lam ∈ squareParams F) : lam ≠ lam⁻¹ := by
  intro heq
  have h0 := (mem_squareParams.mp hlam).2.1
  have h1 := (mem_squareParams.mp hlam).2.2
  have hsq : lam ^ 2 = 1 := by
    calc lam ^ 2 = lam * lam := sq lam
    _ = lam * lam⁻¹ := by conv_rhs => rw [← heq]
    _ = 1 := mul_inv_cancel₀ h0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (one_pow 2).symm) with h | h
  · exact h1 h
  · rw [h] at hlam
    exact hnsq (mem_squareParams.mp hlam).1

/-- Exact 2-to-1 correspondence: for any `lam ∈ squareParams F`, the set of square parameters
having the same `F`-isomorphism class as `E_lam` is `{lam, lam⁻¹}` and has cardinality `2`. -/
theorem card_squareParams_isoClass_eq_two {F : Type*} [Field F]
    (hnsq : ¬ IsSquare (-1 : F)) (h3 : (3 : F) ≠ 0)
    {lam : F} (hlam : lam ∈ squareParams F) :
    let h2 := two_ne_zero_of_not_isSquare_neg_one hnsq
    { lam' : F | ∃ h' : lam' ∈ squareParams F,
        legendreIsoClass h2 (mem_squareParams.mp h').2.1 (mem_squareParams.mp h').2.2 =
          legendreIsoClass h2 (mem_squareParams.mp hlam).2.1
            (mem_squareParams.mp hlam).2.2 } = {lam, lam⁻¹} ∧
      { lam' : F | ∃ h' : lam' ∈ squareParams F,
        legendreIsoClass h2 (mem_squareParams.mp h').2.1 (mem_squareParams.mp h').2.2 =
          legendreIsoClass h2 (mem_squareParams.mp hlam).2.1
            (mem_squareParams.mp hlam).2.2 }.ncard = 2 := by
  have h2 := two_ne_zero_of_not_isSquare_neg_one hnsq
  have hset :
      { lam' : F | ∃ h' : lam' ∈ squareParams F,
        legendreIsoClass h2 (mem_squareParams.mp h').2.1 (mem_squareParams.mp h').2.2 =
          legendreIsoClass h2 (mem_squareParams.mp hlam).2.1
            (mem_squareParams.mp hlam).2.2 } = {lam, lam⁻¹} := by
    ext lam'
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h', heq⟩
      exact (legendreIsoClass_eq_iff_of_squareParams hnsq h3 hlam h').mp heq
    · rintro (rfl | rfl)
      · exact ⟨hlam, rfl⟩
      · exact ⟨inv_mem_squareParams hlam, legendreIsoClass_inv h2 hlam⟩
  refine ⟨hset, ?_⟩
  rw [hset, Set.ncard_pair (ne_inv_of_mem_squareParams hnsq hlam)]

/-- For `lam ∈ squareParams F` over a finite field `F` with `¬ IsSquare (-1 : F)`, exactly one
of `1 - lam` and `1 - lam⁻¹` is a square. -/
theorem isSquare_one_sub_inv_iff_not {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {lam : F} (hlam : lam ∈ squareParams F) :
    IsSquare (1 - lam⁻¹) ↔ ¬ IsSquare (1 - lam) := by
  rcases mem_squareParams.mp hlam with ⟨⟨c, hc⟩, h0, h1⟩
  have h1sub_ne : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
  have hc0 : c ≠ 0 := by intro h; apply h0; rw [hc, h, mul_zero]
  have hid : 1 - lam⁻¹ = -(1 - lam) * (c⁻¹) ^ 2 := by
    have hlam_sq : lam = c ^ 2 := by rw [hc, sq]
    rw [hlam_sq]
    field_simp [hc0]
    ring
  rw [hid]
  have hmul_iff : IsSquare (-(1 - lam) * (c⁻¹) ^ 2) ↔ IsSquare (-(1 - lam)) := by
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w * c, ?_⟩
      have hcw : w * w = -(1 - lam) * (c⁻¹ * c⁻¹) := by
        linear_combination -hw
      calc -(1 - lam) = -(1 - lam) * (c⁻¹ * c⁻¹) * (c * c) := by field_simp [hc0]
      _ = (w * w) * (c * c) := by rw [hcw]
      _ = (w * c) * (w * c) := by ring
    · rintro ⟨w, hw⟩
      refine ⟨w * c⁻¹, ?_⟩
      calc -(1 - lam) * (c⁻¹) ^ 2 = (w * w) * (c⁻¹ * c⁻¹) := by rw [hw, sq]
      _ = (w * c⁻¹) * (w * c⁻¹) := by ring
  rw [hmul_iff, isSquare_neg_iff_not_isSquare hnsq h1sub_ne]

/-- **Unique cycle parameter per AGM isomorphism class**: every isomorphism class represented by a
square parameter contains a unique `lam₀ ∈ squareParams F` such that `1 - lam₀` is a square. -/
theorem existsUnique_cycle_squareParam {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (h3 : (3 : F) ≠ 0)
    {c : IsoClass F} (hc : ∃ (lam : F) (h : lam ∈ squareParams F),
      legendreIsoClass (two_ne_zero_of_not_isSquare_neg_one hnsq)
        (mem_squareParams.mp h).2.1 (mem_squareParams.mp h).2.2 = c) :
    ∃! lam₀ : F, ∃ h₀ : lam₀ ∈ squareParams F,
      legendreIsoClass (two_ne_zero_of_not_isSquare_neg_one hnsq)
        (mem_squareParams.mp h₀).2.1 (mem_squareParams.mp h₀).2.2 = c ∧
      IsSquare (1 - lam₀) := by
  have h2 := two_ne_zero_of_not_isSquare_neg_one hnsq
  obtain ⟨lam, hlam, rfl⟩ := hc
  by_cases h1lam : IsSquare (1 - lam)
  · refine ⟨lam, ⟨hlam, rfl, h1lam⟩, ?_⟩
    rintro lam' ⟨hlam', heq, h1lam'⟩
    rcases (legendreIsoClass_eq_iff_of_squareParams hnsq h3 hlam hlam').mp heq with rfl | rfl
    · rfl
    · exfalso
      exact ((isSquare_one_sub_inv_iff_not hnsq hlam).mp h1lam') h1lam
  · have h1inv : IsSquare (1 - lam⁻¹) := (isSquare_one_sub_inv_iff_not hnsq hlam).mpr h1lam
    refine ⟨lam⁻¹, ⟨inv_mem_squareParams hlam, legendreIsoClass_inv h2 hlam, h1inv⟩, ?_⟩
    rintro lam' ⟨hlam', heq, h1lam'⟩
    rcases (legendreIsoClass_eq_iff_of_squareParams hnsq h3 hlam hlam').mp heq with rfl | rfl
    · exact (h1lam h1lam').elim
    · rfl

private theorem agmLambdas_subset_orbit {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) {t : ℤ} {j lam lam' : F}
    (hlam : lam ∈ agmLambdas F (two_ne_zero_of_not_isSquare_neg_one hnsq) t j)
    (hlam' : lam' ∈ agmLambdas F (two_ne_zero_of_not_isSquare_neg_one hnsq) t j) :
    lam' ∈ ({lam, lam⁻¹, 1 - lam, (1 - lam)⁻¹, lam / (lam - 1),
      (lam - 1) / lam} : Set F) := by
  have h2 := two_ne_zero_of_not_isSquare_neg_one hnsq
  rw [mem_agmLambdas] at hlam hlam'
  rcases hlam with ⟨_, h0, h1, _, hj⟩
  rcases hlam' with ⟨_, h0', h1', _, hj'⟩
  have _ : (legendreCurve lam).IsElliptic := isElliptic_legendreCurve h2 h0 h1
  have _ : (legendreCurve lam').IsElliptic := isElliptic_legendreCurve h2 h0' h1'
  exact (legendreCurve_j_eq_iff h2 h0 h1 h0' h1').mp (hj.trans hj'.symm)

private theorem orbit_pair_distinct_of_ne_1728 {F : Type*} [Field F]
    (hnsq : ¬ IsSquare (-1 : F)) (h3 : (3 : F) ≠ 0) {lam : F} (hlam : lam ∈ squareParams F)
    [(legendreCurve lam).IsElliptic]
    (hj1728 : (legendreCurve lam).j ≠ 1728) :
    let a := lam
    let b := lam⁻¹
    let c := 1 - lam
    let d := (1 - lam)⁻¹
    let e := lam / (lam - 1)
    let f := (lam - 1) / lam
    (a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f) := by
  have h2 := two_ne_zero_of_not_isSquare_neg_one hnsq
  have hj0 := legendreCurve_j_ne_zero_of_squareParam hnsq hlam
  rcases mem_squareParams.mp hlam with ⟨_, h0, h1⟩
  have h1sub : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
  have hsub1 : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h2lam : lam ≠ 2 := fun h ↦
    hj1728 ((legendreCurve_j_eq_1728_iff_of_squareParam hnsq h3 hlam).mpr (Or.inl h))
  have h2inv : lam ≠ 2⁻¹ := fun h ↦
    hj1728 ((legendreCurve_j_eq_1728_iff_of_squareParam hnsq h3 hlam).mpr (Or.inr h))
  have hquad : lam ^ 2 - lam + 1 ≠ 0 := by
    intro hq
    apply hj0
    rw [legendreCurve_j, hq]
    simp
  have ha_c : lam ≠ 1 - lam := by
    intro h; apply h2inv
    apply mul_left_cancel₀ h2; rw [mul_inv_cancel₀ h2]; linear_combination h
  have ha_d : lam ≠ (1 - lam)⁻¹ := by
    intro h; apply hquad
    have hmul : lam * (1 - lam) = 1 := by
      calc lam * (1 - lam) = (1 - lam)⁻¹ * (1 - lam) := congrArg (· * (1 - lam)) h
      _ = 1 := inv_mul_cancel₀ h1sub
    linear_combination -hmul
  have ha_e : lam ≠ lam / (lam - 1) := by
    intro h; apply h2lam
    have hmul := congrArg (· * (lam - 1)) h
    rw [div_mul_cancel₀ _ hsub1] at hmul
    have hfac : lam * (lam - 2) = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hfac).resolve_left h0 |> fun x ↦ by linear_combination x
  have ha_f : lam ≠ (lam - 1) / lam := by
    intro h; apply hquad
    have hmul := congrArg (· * lam) h
    rw [div_mul_cancel₀ _ h0] at hmul
    linear_combination hmul
  have hb_c : lam⁻¹ ≠ 1 - lam := by
    intro h; apply hquad
    have hmul := congrArg (lam * ·) h
    rw [mul_inv_cancel₀ h0] at hmul
    linear_combination hmul
  have hb_d : lam⁻¹ ≠ (1 - lam)⁻¹ := by
    intro h; apply ha_c
    have hinv := congrArg (·⁻¹) h
    simpa only [inv_inv] using hinv
  have hb_e : lam⁻¹ ≠ lam / (lam - 1) := by
    intro h; apply hquad
    have hmul : lam * (lam / (lam - 1)) = 1 := by
      calc lam * (lam / (lam - 1)) = lam * lam⁻¹ := by conv_rhs => rw [h]
      _ = 1 := mul_inv_cancel₀ h0
    have hmul2 := congrArg (· * (lam - 1)) hmul
    rw [mul_assoc, div_mul_cancel₀ _ hsub1] at hmul2
    linear_combination hmul2
  have hb_f : lam⁻¹ ≠ (lam - 1) / lam := by
    intro h; apply h2lam
    have hmul := congrArg (lam * ·) h
    rw [mul_inv_cancel₀ h0, mul_div_cancel₀ _ h0] at hmul
    linear_combination -hmul
  exact ⟨ha_c, ha_d, ha_e, ha_f, hb_c, hb_d, hb_e, hb_f⟩

/-- **Lemma 3.7 (`lem: lambdas`), part 1 (repaired)**: when `|F| ≡ 3 (mod 4)`, `3 ≠ 0`, and
either `t ≠ 0` or `j = 1728`, if `lambdaCount F h2 t j ≠ 0`, then `lambdaCount F h2 t j = 2`. -/
theorem lambdaCount_eq_two_of_ne_zero_or_1728 {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 4 = 3) (h3 : (3 : F) ≠ 0) {t : ℤ} {j : F}
    (hne : lambdaCount F (two_ne_zero_of_card_mod_four hq) t j ≠ 0)
    (hcond : t ≠ 0 ∨ j = 1728) :
    lambdaCount F (two_ne_zero_of_card_mod_four hq) t j = 2 := by
  have h2 := two_ne_zero_of_card_mod_four hq
  have hnsq := not_isSquare_neg_one_of_card_mod_four hq
  rw [lambdaCount_def] at hne ⊢
  obtain ⟨lam, hlam_mem⟩ := Set.nonempty_of_ncard_ne_zero hne
  have hlam_mem' := hlam_mem
  rw [mem_agmLambdas] at hlam_mem'
  rcases hlam_mem' with ⟨hsq, h0, h1, ht, rfl⟩
  have hlam : lam ∈ squareParams F := mem_squareParams.mpr ⟨hsq, h0, h1⟩
  let _ : (legendreCurve lam).IsElliptic := isElliptic_legendreCurve h2 h0 h1
  have hset : agmLambdas F h2 t (legendreCurve lam).j = {lam, lam⁻¹} := by
    ext lam'
    constructor
    · intro hlam'
      have horb := agmLambdas_subset_orbit hnsq hlam_mem hlam'
      rw [mem_agmLambdas] at hlam'
      rcases hlam' with ⟨hsq', h0', h1', ht', hj'⟩
      have _ : (legendreCurve lam').IsElliptic := isElliptic_legendreCurve h2 h0' h1'
      by_cases hj1728 : (legendreCurve lam).j = 1728
      · have hj1728' : (legendreCurve lam').j = 1728 := hj'.trans hj1728
        have hlam'sq : lam' ∈ squareParams F := mem_squareParams.mpr ⟨hsq', h0', h1'⟩
        rcases (legendreCurve_j_eq_1728_iff_of_squareParam hnsq h3 hlam).mp hj1728 with
          rfl | rfl <;>
          rcases (legendreCurve_j_eq_1728_iff_of_squareParam hnsq h3 hlam'sq).mp hj1728' with
            h' | h'
        · exact Set.mem_insert_iff.mpr (Or.inl h')
        · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h'))
        · rw [h', inv_inv]; exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))
        · exact Set.mem_insert_iff.mpr (Or.inl h')
      · have ht0 : t ≠ 0 := hcond.resolve_right hj1728
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at horb ⊢
        rcases horb with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [legendreCurve_one_sub_frobeniusTrace hnsq h0 h1, ht] at ht'
          exact (ht0 (by omega)).elim
        · rw [legendreCurve_one_sub_inv_frobeniusTrace hnsq h0 h1
            (by
              have hmem' : 1 - lam ∈ squareParams F := by
                have := inv_mem_squareParams (mem_squareParams.mpr ⟨hsq', h0', h1'⟩)
                simpa only [inv_inv] using this
              exact (mem_squareParams.mp hmem').1), ht] at ht'
          exact (ht0 (by omega)).elim
        · rw [legendreCurve_div_sub_one_frobeniusTrace hnsq hlam hsq', ht] at ht'
          exact (ht0 (by omega)).elim
        · rw [legendreCurve_sub_one_div_frobeniusTrace hnsq hlam, ht] at ht'
          exact (ht0 (by omega)).elim
    · rintro (rfl | rfl)
      · exact hlam_mem
      · have hinv := inv_mem_squareParams hlam
        have _ : (legendreCurve lam⁻¹).IsElliptic :=
          isElliptic_legendreCurve h2 (mem_squareParams.mp hinv).2.1
            (mem_squareParams.mp hinv).2.2
        rw [mem_agmLambdas]
        refine ⟨(mem_squareParams.mp hinv).1, (mem_squareParams.mp hinv).2.1,
          (mem_squareParams.mp hinv).2.2, ?_, ?_⟩
        · rw [legendreCurve_inv_frobeniusTrace hlam, ht]
        · exact legendreCurve_inv_j hlam
  rw [hset, Set.ncard_pair (ne_inv_of_mem_squareParams hnsq hlam)]

private theorem legendreCurve_mem_agmLambdas_of_orbit_pair {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {lam lam' : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    (hlam' : lam' ∈ squareParams F)
    [(legendreCurve lam).IsElliptic]
    (ht' : (legendreCurve lam').frobeniusTrace = 0)
    (horb : lam' ∈ ({lam, lam⁻¹, 1 - lam, (1 - lam)⁻¹, lam / (lam - 1),
      (lam - 1) / lam} : Set F)) :
    lam' ∈ agmLambdas F h2 0 (legendreCurve lam).j := by
  have h0' := (mem_squareParams.mp hlam').2.1
  have h1' := (mem_squareParams.mp hlam').2.2
  have _ : (legendreCurve lam').IsElliptic := isElliptic_legendreCurve h2 h0' h1'
  rw [mem_agmLambdas]
  refine ⟨(mem_squareParams.mp hlam').1, h0', h1', ht', ?_⟩
  exact ((legendreCurve_j_eq_iff h2 h0 h1 h0' h1').mpr horb).symm

/-- **Lemma 3.7 (`lem: lambdas`), part 2 (repaired)**: when `|F| ≡ 3 (mod 4)`, `3 ≠ 0`, `t = 0`,
and `j ≠ 1728`, if `lambdaCount F h2 0 j ≠ 0`, then `lambdaCount F h2 0 j = 4`. -/
theorem lambdaCount_zero_eq_four_of_ne_1728 {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F % 4 = 3) (h3 : (3 : F) ≠ 0) {j : F}
    (hne : lambdaCount F (two_ne_zero_of_card_mod_four hq) 0 j ≠ 0)
    (hj1728 : j ≠ 1728) :
    lambdaCount F (two_ne_zero_of_card_mod_four hq) 0 j = 4 := by
  have h2 := two_ne_zero_of_card_mod_four hq
  have hnsq := not_isSquare_neg_one_of_card_mod_four hq
  rw [lambdaCount_def] at hne ⊢
  obtain ⟨lam, hlam_mem⟩ := Set.nonempty_of_ncard_ne_zero hne
  have hlam_mem' := hlam_mem
  rw [mem_agmLambdas] at hlam_mem'
  rcases hlam_mem' with ⟨hsq, h0, h1, ht, rfl⟩
  have hlam : lam ∈ squareParams F := mem_squareParams.mpr ⟨hsq, h0, h1⟩
  let _ : (legendreCurve lam).IsElliptic := isElliptic_legendreCurve h2 h0 h1
  have h1sub_ne : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
  have hsub1_ne : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
  have horb_ne := orbit_pair_distinct_of_ne_1728 hnsq h3 hlam hj1728
  rcases horb_ne with ⟨hac, had, hae, haf, hbc, hbd, hbe, hbf⟩
  have hsq_1sub_or : IsSquare (1 - lam) ∨ IsSquare ((lam - 1) / lam) := by
    by_cases hpos : IsSquare (1 - lam)
    · exact Or.inl hpos
    · right
      have hlam1_sq : IsSquare (lam - 1) := by
        rw [show lam - 1 = -(1 - lam) by ring]
        exact (isSquare_neg_iff_not_isSquare hnsq h1sub_ne).mpr hpos
      rcases hlam1_sq with ⟨u, hu⟩
      rcases hsq with ⟨c, hc⟩
      have hc0 : c ≠ 0 := fun h ↦ h0 (by rw [hc, h, mul_zero])
      refine ⟨u / c, ?_⟩
      calc (lam - 1) / lam = (u * u) / (c * c) := by rw [hu, hc]
      _ = (u / c) * (u / c) := by field_simp [hc0]
  have hnot_both : ¬ (IsSquare (1 - lam) ∧ IsSquare ((lam - 1) / lam)) := by
    rintro ⟨⟨w, hw⟩, ⟨u, hu⟩⟩
    rcases hsq with ⟨c, hc⟩
    have hlam1 : IsSquare (lam - 1) := by
      refine ⟨u * c, ?_⟩
      have hu' : u * u = (lam - 1) / lam := hu.symm
      calc lam - 1 = ((lam - 1) / lam) * lam := (div_mul_cancel₀ _ h0).symm
      _ = (u * u) * (c * c) := by rw [hu', hc]
      _ = (u * c) * (u * c) := by ring
    exact (isSquare_neg_iff_not_isSquare hnsq h1sub_ne).mp
      (by rw [show -(1 - lam) = lam - 1 by ring]; exact hlam1) ⟨w, hw⟩
  by_cases h1lam : IsSquare (1 - lam)
  · have hmem_c : 1 - lam ∈ squareParams F :=
      mem_squareParams.mpr ⟨h1lam, h1sub_ne, fun h ↦ h0 (by linear_combination -h)⟩
    have hmem_d : (1 - lam)⁻¹ ∈ squareParams F := inv_mem_squareParams hmem_c
    have hset : agmLambdas F h2 0 (legendreCurve lam).j = {lam, lam⁻¹, 1 - lam, (1 - lam)⁻¹} := by
      ext lam'
      constructor
      · intro hlam'
        have horb := agmLambdas_subset_orbit hnsq hlam_mem hlam'
        rw [mem_agmLambdas] at hlam'
        rcases hlam' with ⟨hsq', _, _, _, _⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at horb ⊢
        rcases horb with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exfalso; apply hnot_both; refine ⟨h1lam, ?_⟩
          rcases hsq' with ⟨u, hu⟩
          refine ⟨u⁻¹, ?_⟩
          have hu0 : u ≠ 0 := fun h ↦
            div_ne_zero h0 hsub1_ne (by rw [hu, h, mul_zero])
          calc (lam - 1) / lam = (lam / (lam - 1))⁻¹ := by rw [inv_div]
          _ = (u * u)⁻¹ := by rw [hu]
          _ = u⁻¹ * u⁻¹ := by field_simp [hu0]
        · exact (hnot_both ⟨h1lam, hsq'⟩).elim
      · rintro (rfl | rfl | rfl | rfl)
        · exact hlam_mem
        · exact legendreCurve_mem_agmLambdas_of_orbit_pair h2 h0 h1 (inv_mem_squareParams hlam)
            (by rw [legendreCurve_inv_frobeniusTrace hlam, ht]) (by simp)
        · exact legendreCurve_mem_agmLambdas_of_orbit_pair h2 h0 h1 hmem_c
            (by rw [legendreCurve_one_sub_frobeniusTrace hnsq h0 h1, ht, neg_zero]) (by simp)
        · exact legendreCurve_mem_agmLambdas_of_orbit_pair h2 h0 h1 hmem_d
            (by rw [legendreCurve_one_sub_inv_frobeniusTrace hnsq h0 h1 h1lam, ht, neg_zero])
            (by simp)
    rw [hset, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_pair (ne_inv_of_mem_squareParams hnsq hmem_c)]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hbc, hbd⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ne_inv_of_mem_squareParams hnsq hlam, hac, had⟩
  · have hsq_f : IsSquare ((lam - 1) / lam) := hsq_1sub_or.resolve_left h1lam
    have hmem_f : (lam - 1) / lam ∈ squareParams F :=
      mem_squareParams.mpr ⟨hsq_f, div_ne_zero hsub1_ne h0, fun h ↦ by
        have : lam - 1 = lam := (div_eq_one_iff_eq h0).mp h
        exact one_ne_zero (by linear_combination -this)⟩
    have hmem_e : lam / (lam - 1) ∈ squareParams F := by
      simpa only [inv_div] using inv_mem_squareParams hmem_f
    have hset : agmLambdas F h2 0 (legendreCurve lam).j =
        {lam, lam⁻¹, lam / (lam - 1), (lam - 1) / lam} := by
      ext lam'
      constructor
      · intro hlam'
        have horb := agmLambdas_subset_orbit hnsq hlam_mem hlam'
        rw [mem_agmLambdas] at hlam'
        rcases hlam' with ⟨hsq', _, _, _, _⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at horb ⊢
        rcases horb with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact (h1lam hsq').elim
        · exfalso; apply h1lam
          rcases hsq' with ⟨w, hw⟩
          have hw0 : w ≠ 0 := fun h ↦
            inv_ne_zero h1sub_ne (by rw [hw, h, mul_zero])
          refine ⟨w⁻¹, ?_⟩
          calc 1 - lam = ((1 - lam)⁻¹)⁻¹ := (inv_inv _).symm
          _ = (w * w)⁻¹ := by rw [hw]
          _ = w⁻¹ * w⁻¹ := by field_simp [hw0]
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact hlam_mem
        · exact legendreCurve_mem_agmLambdas_of_orbit_pair h2 h0 h1 (inv_mem_squareParams hlam)
            (by rw [legendreCurve_inv_frobeniusTrace hlam, ht]) (by simp)
        · exact legendreCurve_mem_agmLambdas_of_orbit_pair h2 h0 h1 hmem_e
            (by rw [legendreCurve_div_sub_one_frobeniusTrace hnsq hlam
              (mem_squareParams.mp hmem_e).1, ht, neg_zero]) (by simp)
        · exact legendreCurve_mem_agmLambdas_of_orbit_pair h2 h0 h1 hmem_f
            (by rw [legendreCurve_sub_one_div_frobeniusTrace hnsq hlam, ht, neg_zero]) (by simp)
    have hne_ef : lam / (lam - 1) ≠ (lam - 1) / lam := by
      simpa only [inv_div] using ne_inv_of_mem_squareParams hnsq hmem_e
    rw [hset, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair hne_ef]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hbe, hbf⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ne_inv_of_mem_squareParams hnsq hlam, hae, haf⟩

end Papers.arxiv_2302_10387
