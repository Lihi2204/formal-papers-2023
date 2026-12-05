module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Zargar, "The union-closed sets
   conjecture for non-uniform distributions", arXiv:2305.19338,
   https://arxiv.org/abs/2305.19338v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.UnionClosed
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.SupClosed
public import Papers.arxiv_2305_19338.EnlargedFamily
public import Papers.arxiv_2305_19338.Entropies
public import Papers.arxiv_2305_19338.Functionals

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_19338.EntropyDifference
import Papers.arxiv_2305_19338.MeasureTypes
import Papers.arxiv_2305_19338.SpecialCases
import Papers.arxiv_2305_19338.TypeI
import Papers.arxiv_2305_19338.TypeII
import Papers.arxiv_2305_19338.TypeIII

/-!
# Main Theorems for Non-Uniform Distributions on Union-Closed and Intersection-Closed Families

This module formalizes Section 1 of Masoud Zargar, *"The union-closed sets conjecture for
non-uniform distributions"* (`arXiv:2305.19338v1`), assembling the three-type minimization
theorems and entropy difference identity under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_19338.functionalthm`: positivity of `F_{k,m}` on `M_φ` for `k ≥ 5`,
  `1 ≤ m ≤ √k`, and `0 < φ < 1 / 2` (`\ref{functionalthm}`).
* `Papers.arxiv_2305_19338.mainprop`: single-coordinate conditional entropy gap
  `H(Xᵢ | X_{<i}) < H(Xᵢ Yᵢ | X_{<i}, Y_{<i})` whenever `0 < kᵢ P[Xᵢ = 0] < 1 / 2`
  (`\ref{mainprop}`).
* `Papers.arxiv_2305_19338.mainthm`, `mainthmA`: weighted avoidance and membership `1 / 2`
  lower bounds for non-uniform product distributions on intersection-closed and union-closed
  families (`\ref{mainthm}`, `\ref{mainthmA}`).
* `Papers.arxiv_2305_19338.maincor_fin`, `maincor`, `maincor_fin_unionClosed`,
  `maincor_unionClosed`, `maincor_maxwellBoltzmann`: uniform-ratio corollaries (`\ref{maincor}` /
  `\eqref{mainineqthm}`) and Maxwell–Boltzmann inverse-temperature reformulation.
* `Papers.arxiv_2305_19338.ucconj_iff_ne_singleton_empty`, `ucconj_iff_infClosed`,
  `ucconj_iff_infClosed_forall_type`, `ucconj_iff_weightedFreq_one`: exact equivalence between
  `Finset.FranklUnionClosedConjecture` (`\ref{ucconj}`) and the `t = 1` intersection-closed form.

## Source correspondence

* Section 1 (`arXiv:2305.19338v1`, lines 179–180): Conjecture `\ref{ucconj}` via
  `Finset.FranklUnionClosedConjecture` (`ucconj_iff_ne_singleton_empty`).
* Section 1 (`arXiv:2305.19338v1`, lines 194–208): `mainthmA`, `mainthm`, `maincor_fin`,
  `maincor`, `maincor_fin_unionClosed`, `maincor_unionClosed`.
* Section 1 (`arXiv:2305.19338v1`, lines 214–225): `maxwellBoltzmannFreq_eq`,
  `inverseTemp_ge_log_five_div_two`, `maincor_maxwellBoltzmann`, `ucconj_iff_infClosed`,
  `ucconj_iff_infClosed_forall_type`, `ucconj_iff_weightedFreq_one`.
* Section 1 (`arXiv:2305.19338v1`, lines 279–296): `functionalthm`, `mainprop`, and the entropy
  contradiction proving `mainthm`.

## Formalization Notes

See [`README.md#formalization-notes`](../../README.md#formalization-notes) and
[`Errata.lean`](Errata.lean) for two
verified analytic discrepancies in Sections 4 and 6; neither affects any theorem in this module.
-/

public section

namespace Papers.arxiv_2305_19338

open MeasureTheory InformationTheory PaperLib.Finset

section MainResults

/-- **Theorem `\ref{functionalthm}`**: for integers `k ≥ 5` and `1 ≤ m ≤ √k`, and for
`0 < φ < 1 / 2`, every probability measure `μ ∈ M_φ` satisfies `F_{k,m}(μ) > 0`
(`arXiv:2305.19338v1`, Section 1, lines 279–280). -/
theorem functionalthm {k m : ℕ} (hk : 5 ≤ k) (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt k)
    {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2)
    {μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)} (hμ : μ ∈ M_phi φ) :
    0 < F_km k m μ :=
  forall_F_km_pos_of_three_types (by omega) hφ0 hφ1 (F_km_typeI_pos hk hm1 hm2 hφ0 hφ1)
    (fun _ hx ↦ F_km_typeII_pos hk hm1 hm2 hφ0 hφ1 ⟨hx.1.le, hx.2⟩)
    (fun _ hx ↦ F_km_typeIII_pos hk hm1 hm2 hφ0 hφ1 hx.1 hx.2.le) μ hμ

private lemma unifEnlarged_real_coord_zero {n : ℕ} (k m : Fin n → ℕ)
    (ℱ : Finset (Finset (Fin n))) (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l)
    (hne : ℱ.Nonempty) (i : Fin n) :
    (k i : ℝ) * (unifEnlarged k m ℱ hk hm hne).real {x | (x.1 i).1 = 0} =
      weightedFreq ℱ k m i := by
  classical
  let P := unifEnlarged k m ℱ hk hm hne
  have hcard_f :
      (Finset.univ.filter (· ∈ {x : EnlargedFamily k m ℱ | (x.1 i).1 = 0})).card =
        Nat.card {x : EnlargedFamily k m ℱ // (x.1 i).1 = 0} := by
    rw [Nat.card_eq_fintype_card]
    convert (Fintype.card_subtype (fun x : EnlargedFamily k m ℱ ↦ (x.1 i).1 = 0)).symm
  have hreal_eq : P.real {x : EnlargedFamily k m ℱ | (x.1 i).1 = 0} =
      (Nat.card {x : EnlargedFamily k m ℱ // (x.1 i).1 = 0} : ℝ) /
        (Fintype.card (EnlargedFamily k m ℱ) : ℝ) := by
    rw [measureReal_set_eq_card_div P (Fintype.card (EnlargedFamily k m ℱ) : ℝ)⁻¹
      (unifEnlarged_real_singleton k m ℱ hk hm hne), div_eq_mul_inv, hcard_f]
  rw [hreal_eq]
  exact prob_coord_zero_mul_eq_weightedFreq k m ℱ hk hm hne i

/-- **Corollary `\ref{mainprop}`**: if `kᵢ ≥ 5`, `1 ≤ mᵢ ≤ √kᵢ`, and
`0 < kᵢ P[Xᵢ = 0] < 1 / 2` under the uniform distribution on `EnlargedFamily k m ℱ`, then
`H(Xᵢ | X_{<i}) < H(Xᵢ Yᵢ | X_{<i}, Y_{<i})`
(`arXiv:2305.19338v1`, Section 1, lines 282–287). -/
theorem mainprop {n : ℕ} {k m : Fin n → ℕ} (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l)
    {ℱ : Finset (Finset (Fin n))} (hne : ℱ.Nonempty) (i : Fin n)
    (hki : 5 ≤ k i) (hmi2 : (m i : ℝ) ≤ Real.sqrt (k i))
    (hcond0 : 0 < (k i : ℝ) * (unifEnlarged k m ℱ hk hm hne).real {x | (x.1 i).1 = 0})
    (hcond1 : (k i : ℝ) * (unifEnlarged k m ℱ hk hm hne).real {x | (x.1 i).1 = 0} < 1 / 2) :
    condEntropyRVReal (fun x ↦ x.1 i) (prefixTuple k m ℱ i) (unifEnlarged k m ℱ hk hm hne) <
      condEntropyRVReal (mulCoord k m ℱ hk hm i) (pairPrefix k m ℱ i)
        ((unifEnlarged k m ℱ hk hm hne).prod (unifEnlarged k m ℱ hk hm hne)) := by
  have hfreq_eq := unifEnlarged_real_coord_zero k m ℱ hk hm hne i
  rw [hfreq_eq] at hcond0 hcond1
  have hF_pos := functionalthm hki (hm i) hmi2 hcond0 hcond1 (mu_km_mem_M_phi k m ℱ hk hm hne i)
  have hdiff := differenceprop k m ℱ hk hm hne i
  linarith

/-- **Theorem `\ref{mainthm}`**: if `kᵢ ≥ 5` and `1 ≤ mᵢ ≤ √kᵢ` for all `i : Fin n`, and
`ℱ ⊆ 2^{[n]}` is intersection-closed with `|ℱ| ≥ 2`, then there exists `i ∈ ⋃_{A ∈ ℱ} A` with
`fᵢ(k, m) ≥ 1 / 2` (`arXiv:2305.19338v1`, Section 1, lines 198–200). -/
theorem mainthm {n : ℕ} {k m : Fin n → ℕ}
    (hk : ∀ i, 5 ≤ k i) (hm1 : ∀ i, 1 ≤ m i) (hm2 : ∀ i, (m i : ℝ) ≤ Real.sqrt (k i))
    {ℱ : Finset (Finset (Fin n))} (hinf : InfClosed (ℱ : Set (Finset (Fin n))))
    (hcard : 2 ≤ ℱ.card) :
    ∃ i ∈ ℱ.biUnion id, 1 / 2 ≤ weightedFreq ℱ k m i :=
  exists_weightedFreq_ge_of_F_km_pos (fun l ↦ by have := hk l; omega) hm1 hinf hcard
    (θ := 1 / 2) fun i _ _ hφ0 hφ1 _ hμ ↦ functionalthm (hk i) (hm1 i) (hm2 i) hφ0 hφ1 hμ

/-- **Corollary `\ref{maincor}` on `Fin n`** (`\eqref{mainineqthm}`): uniform `(k, m)`
specialization of `mainthm` (`arXiv:2305.19338v1`, Section 1, lines 202–206). -/
theorem maincor_fin {n k m : ℕ} (hk : 5 ≤ k) (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt k)
    {ℱ : Finset (Finset (Fin n))} (hinf : InfClosed (ℱ : Set (Finset (Fin n))))
    (hcard : 2 ≤ ℱ.card) :
    ∃ i ∈ ℱ.biUnion id,
      (1 / 2 : ℝ) ≤
        (∑ A ∈ ℱ with i ∉ A, ((m : ℝ) / k) ^ A.card) / ∑ A ∈ ℱ, ((m : ℝ) / k) ^ A.card := by
  obtain ⟨i, hi, hfreq⟩ := mainthm (fun _ ↦ hk) (fun _ ↦ hm1) (fun _ ↦ hm2) hinf hcard
  rw [weightedFreq_def] at hfreq
  exact ⟨i, hi, by simpa only [Finset.prod_const] using hfreq⟩

/-- **Corollary `\ref{maincor}`** (`\eqref{mainineqthm}`): for integers `k ≥ 5` and `1 ≤ m ≤ √k`
and any finite intersection-closed family `ℱ` of finite sets with `|ℱ| ≥ 2`, there exists
`i ∈ ⋃_{A ∈ ℱ} A` with `fᵢ(m / k) ≥ 1 / 2`
(`arXiv:2305.19338v1`, Section 1, lines 202–206). -/
theorem maincor {α : Type*} [DecidableEq α] {k m : ℕ}
    (hk : 5 ≤ k) (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt k)
    {ℱ : Finset (Finset α)} (hinf : InfClosed (ℱ : Set (Finset α))) (hcard : 2 ≤ ℱ.card) :
    ∃ i ∈ ℱ.biUnion id,
      (1 / 2 : ℝ) ≤
        (∑ A ∈ ℱ with i ∉ A, ((m : ℝ) / k) ^ A.card) / ∑ A ∈ ℱ, ((m : ℝ) / k) ^ A.card := by
  obtain ⟨_, e, ℱ', hinf', hcard', hratio⟩ :=
    groundEquiv_pow_ratio ℱ hinf hcard ((m : ℝ) / k)
  obtain ⟨j, _, hj_ineq⟩ := maincor_fin hk hm1 hm2 hinf' hcard'
  exact ⟨(e j).1, (e j).2, (hratio j) ▸ hj_ineq⟩

/-- **Theorem `\ref{mainthmA}`**: for `kᵢ ≥ 5` and `1 ≤ mᵢ ≤ √kᵢ` for all `i : Fin n`, and any
nonempty finite union-closed family `ℱ ⊆ 2^{[n]}` with `ℱ ≠ {∅}`, there exists
`i ∈ ⋃_{A ∈ ℱ} A` such that `(∑_{A ∈ ℱ : i ∈ A} ∏_{j ∈ A} k_j / m_j) /
(∑_{A ∈ ℱ} ∏_{j ∈ A} k_j / m_j) ≥ 1 / 2` (`arXiv:2305.19338v1`, Section 1, lines 194–196). -/
theorem mainthmA {n : ℕ} {k m : Fin n → ℕ}
    (hk : ∀ i, 5 ≤ k i) (hm1 : ∀ i, 1 ≤ m i) (hm2 : ∀ i, (m i : ℝ) ≤ Real.sqrt (k i))
    {ℱ : Finset (Finset (Fin n))} (huc : IsUnionClosed ℱ)
    (hne : ℱ.Nonempty) (hne_empty : ℱ ≠ {∅}) :
    ∃ i ∈ ℱ.biUnion id,
      (1 / 2 : ℝ) ≤
        (∑ A ∈ ℱ with i ∈ A, ∏ j ∈ A, (k j : ℝ) / m j) /
          ∑ A ∈ ℱ, ∏ j ∈ A, (k j : ℝ) / m j := by
  classical
  have hkm_pos : ∀ j : Fin n, (0 : ℝ) < (k j : ℝ) / m j := fun j ↦
    div_pos (Nat.cast_pos.mpr (by have := hk j; omega)) (Nat.cast_pos.mpr (hm1 j))
  rcases Nat.lt_trichotomy ℱ.card 1 with h0 | h1 | h2
  · exfalso; exact hne.ne_empty (Finset.card_eq_zero.mp (by omega))
  · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp h1
    have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hA ↦
      hne_empty (by rw [hA])
    obtain ⟨i, hiA⟩ := hAne
    have hiU : i ∈ ({A} : Finset (Finset (Fin n))).biUnion id :=
      Finset.mem_biUnion.mpr ⟨A, Finset.mem_singleton_self A, hiA⟩
    have hprod_pos : 0 < ∏ j ∈ A, (k j : ℝ) / m j := Finset.prod_pos fun j _ ↦ hkm_pos j
    refine ⟨i, hiU, ?_⟩
    rw [Finset.filter_singleton, ite_eq_left hiA, Finset.sum_singleton, div_self hprod_pos.ne']
    norm_num
  · let ℱ' : Finset (Finset (Fin n)) := ℱ.image compl
    have hcompl_inj : Function.Injective (compl : Finset (Fin n) → Finset (Fin n)) :=
      compl_injective
    have hcard' : 2 ≤ ℱ'.card := by
      rw [Finset.card_image_of_injective ℱ hcompl_inj]; exact h2
    have hinf' : InfClosed (ℱ' : Set (Finset (Fin n))) := by
      intro X hX Y hY
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hX) with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hY) with ⟨B, hB, rfl⟩
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨A ∪ B, huc.union_mem hA hB, ?_⟩)
      rw [Finset.compl_union]
    obtain ⟨i, _, hfreq⟩ := mainthm hk hm1 hm2 hinf' hcard'
    have hmk_pos : ∀ j : Fin n, (0 : ℝ) < (m j : ℝ) / k j := fun j ↦
      div_pos (Nat.cast_pos.mpr (hm1 j)) (Nat.cast_pos.mpr (by have := hk j; omega))
    let C : ℝ := ∏ j : Fin n, (m j : ℝ) / k j
    have hC_pos : 0 < C := Finset.prod_pos fun j _ ↦ hmk_pos j
    have hprod_compl : ∀ A : Finset (Fin n),
        (∏ j ∈ Aᶜ, (m j : ℝ) / k j) = C * ∏ j ∈ A, (k j : ℝ) / m j := fun A ↦ by
      have hsplit : (∏ j ∈ Aᶜ, (m j : ℝ) / k j) * (∏ j ∈ A, (m j : ℝ) / k j) = C :=
        Finset.prod_compl_mul_prod A (fun j ↦ (m j : ℝ) / k j)
      have hinv : (∏ j ∈ A, (m j : ℝ) / k j) * (∏ j ∈ A, (k j : ℝ) / m j) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun j _ ↦ ?_
        have hkj : (k j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hk j; omega)
        have hmj : (m j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm1 j; omega)
        field_simp
      calc ∏ j ∈ Aᶜ, (m j : ℝ) / k j
          = ((∏ j ∈ Aᶜ, (m j : ℝ) / k j) * (∏ j ∈ A, (m j : ℝ) / k j)) *
              (∏ j ∈ A, (k j : ℝ) / m j) := by
            rw [mul_assoc, hinv, mul_one]
        _ = C * ∏ j ∈ A, (k j : ℝ) / m j := by rw [hsplit]
    have hfilt : ℱ'.filter (i ∉ ·) = (ℱ.filter (i ∈ ·)).image compl := by
      ext B
      simp only [ℱ', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨A, hA, rfl⟩, hi⟩
        refine ⟨A, ⟨hA, by simpa only [Finset.mem_compl, not_not] using hi⟩, rfl⟩
      · rintro ⟨A, ⟨hA, hi⟩, rfl⟩
        exact ⟨⟨A, hA, rfl⟩, by simpa only [Finset.mem_compl, not_not] using hi⟩
    have hnum : (∑ B ∈ ℱ' with i ∉ B, ∏ j ∈ B, (m j : ℝ) / k j) =
        C * ∑ A ∈ ℱ with i ∈ A, ∏ j ∈ A, (k j : ℝ) / m j := by
      rw [hfilt, Finset.sum_image (hcompl_inj.injOn), Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ ↦ hprod_compl A
    have hden : (∑ B ∈ ℱ', ∏ j ∈ B, (m j : ℝ) / k j) =
        C * ∑ A ∈ ℱ, ∏ j ∈ A, (k j : ℝ) / m j := by
      rw [Finset.sum_image (hcompl_inj.injOn), Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ ↦ hprod_compl A
    rw [weightedFreq_def, hnum, hden, mul_div_mul_left _ _ hC_pos.ne'] at hfreq
    have hden_pos : 0 < ∑ A ∈ ℱ, ∏ j ∈ A, (k j : ℝ) / m j :=
      Finset.sum_pos (fun A _ ↦ Finset.prod_pos fun j _ ↦ hkm_pos j) hne
    have hnum_pos : 0 < ∑ A ∈ ℱ with i ∈ A, ∏ j ∈ A, (k j : ℝ) / m j := by
      have hpos : 0 < (∑ A ∈ ℱ with i ∈ A, ∏ j ∈ A, (k j : ℝ) / m j) /
          ∑ A ∈ ℱ, ∏ j ∈ A, (k j : ℝ) / m j := lt_of_lt_of_le (by norm_num) hfreq
      exact (div_pos_iff_of_pos_right hden_pos).mp hpos
    have hfilt_ne : (ℱ.filter (i ∈ ·)).Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty.mp h_empty, Finset.sum_empty] at hnum_pos
      exact lt_irrefl 0 hnum_pos
    obtain ⟨A, hA⟩ := hfilt_ne
    rw [Finset.mem_filter] at hA
    exact ⟨i, Finset.mem_biUnion.mpr ⟨A, hA.1, hA.2⟩, hfreq⟩

/-- Uniform `(k, m)` union-closed corollary on `Fin n`
(`arXiv:2305.19338v1`, Section 1, lines 207–208). -/
theorem maincor_fin_unionClosed {n k m : ℕ} (hk : 5 ≤ k) (hm1 : 1 ≤ m)
    (hm2 : (m : ℝ) ≤ Real.sqrt k) {ℱ : Finset (Finset (Fin n))} (huc : IsUnionClosed ℱ)
    (hne : ℱ.Nonempty) (hne_empty : ℱ ≠ {∅}) :
    ∃ i ∈ ℱ.biUnion id,
      (1 / 2 : ℝ) ≤
        (∑ A ∈ ℱ with i ∈ A, ((k : ℝ) / m) ^ A.card) / ∑ A ∈ ℱ, ((k : ℝ) / m) ^ A.card := by
  obtain ⟨i, hi, hineq⟩ :=
    mainthmA (fun _ ↦ hk) (fun _ ↦ hm1) (fun _ ↦ hm2) huc hne hne_empty
  exact ⟨i, hi, by simpa only [Finset.prod_const] using hineq⟩

/-- Uniform `(k, m)` union-closed corollary for arbitrary finite set families: for integers
`k ≥ 5` and `1 ≤ m ≤ √k` and any nonempty finite union-closed family `ℱ ≠ {∅}` of finite sets,
there exists `i ∈ ⋃_{A ∈ ℱ} A` with
`(∑_{A ∈ ℱ : i ∈ A} (k / m)^{|A|}) / (∑_{A ∈ ℱ} (k / m)^{|A|}) ≥ 1 / 2`
(`arXiv:2305.19338v1`, Section 1, lines 207–208). -/
theorem maincor_unionClosed {α : Type*} [DecidableEq α] {k m : ℕ}
    (hk : 5 ≤ k) (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt k)
    {ℱ : Finset (Finset α)} (huc : IsUnionClosed ℱ)
    (hne : ℱ.Nonempty) (hne_empty : ℱ ≠ {∅}) :
    ∃ i ∈ ℱ.biUnion id,
      (1 / 2 : ℝ) ≤
        (∑ A ∈ ℱ with i ∈ A, ((k : ℝ) / m) ^ A.card) / ∑ A ∈ ℱ, ((k : ℝ) / m) ^ A.card := by
  classical
  have hkm_pos : (0 : ℝ) < (k : ℝ) / m :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hm1)
  rcases Nat.lt_trichotomy ℱ.card 1 with h0 | h1 | h2
  · exfalso; exact hne.ne_empty (Finset.card_eq_zero.mp (by omega))
  · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp h1
    have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hA ↦
      hne_empty (by rw [hA])
    obtain ⟨i, hiA⟩ := hAne
    refine ⟨i, Finset.mem_biUnion.mpr ⟨A, Finset.mem_singleton_self A, hiA⟩, ?_⟩
    rw [Finset.filter_singleton, ite_eq_left hiA, Finset.sum_singleton,
      div_self (pow_pos hkm_pos A.card).ne']
    norm_num
  · let U : Finset α := ℱ.biUnion id
    let sdiff : Finset α → Finset α := fun A ↦ U \ A
    let ℱ' : Finset (Finset α) := ℱ.image sdiff
    have hsdiff_inj : Set.InjOn sdiff (ℱ : Set (Finset α)) := fun A hA B hB hEq ↦ by
      have hAU : A ⊆ U := fun x hx ↦ Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
      have hBU : B ⊆ U := fun x hx ↦ Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
      have h1 : U \ (U \ A) = A := Finset.sdiff_sdiff_eq_self hAU
      have h2 : U \ (U \ B) = B := Finset.sdiff_sdiff_eq_self hBU
      rw [← h1, ← h2]
      exact congrArg (U \ ·) hEq
    have hcard' : 2 ≤ ℱ'.card := by rw [Finset.card_image_of_injOn hsdiff_inj]; exact h2
    have hinf' : InfClosed (ℱ' : Set (Finset α)) := by
      intro X hX Y hY
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hX) with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hY) with ⟨B, hB, rfl⟩
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨A ∪ B, huc.union_mem hA hB, ?_⟩)
      ext x
      simp only [sdiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      tauto
    obtain ⟨i, hiU', hfreq⟩ := maincor hk hm1 hm2 hinf' hcard'
    have hiU : i ∈ U := by
      rcases Finset.mem_biUnion.mp hiU' with ⟨B, hB, hiB⟩
      rcases Finset.mem_image.mp hB with ⟨A, _, rfl⟩
      exact (Finset.mem_sdiff.mp hiB).1
    have hmk_pos : (0 : ℝ) < (m : ℝ) / k :=
      div_pos (Nat.cast_pos.mpr hm1) (Nat.cast_pos.mpr (by omega))
    have hinv_km : ((m : ℝ) / k)⁻¹ = (k : ℝ) / m := by field_simp
    have hcard_sdiff : ∀ A ∈ ℱ, (((m : ℝ) / k) ^ (U \ A).card) =
        ((m : ℝ) / k) ^ U.card * ((k : ℝ) / m) ^ A.card := fun A hA ↦ by
      have hAU : A ⊆ U := fun x hx ↦ Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
      rw [Finset.card_sdiff_of_subset hAU, pow_sub₀ _ hmk_pos.ne' (Finset.card_le_card hAU),
        ← inv_pow, hinv_km]
    have hfilt : ℱ'.filter (i ∉ ·) = (ℱ.filter (i ∈ ·)).image sdiff := by
      ext B
      simp only [ℱ', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨A, hA, rfl⟩, hi⟩
        refine ⟨A, ⟨hA, ?_⟩, rfl⟩
        by_contra hiA
        exact hi (Finset.mem_sdiff.mpr ⟨hiU, hiA⟩)
      · rintro ⟨A, ⟨hA, hi⟩, rfl⟩
        exact ⟨⟨A, hA, rfl⟩, fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 hi⟩
    have hnum : (∑ B ∈ ℱ' with i ∉ B, ((m : ℝ) / k) ^ B.card) =
        ((m : ℝ) / k) ^ U.card * ∑ A ∈ ℱ with i ∈ A, ((k : ℝ) / m) ^ A.card := by
      rw [hfilt, Finset.sum_image (hsdiff_inj.mono (Finset.filter_subset _ _)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun A hA ↦ hcard_sdiff A (Finset.mem_filter.mp hA).1
    have hden : (∑ B ∈ ℱ', ((m : ℝ) / k) ^ B.card) =
        ((m : ℝ) / k) ^ U.card * ∑ A ∈ ℱ, ((k : ℝ) / m) ^ A.card := by
      rw [Finset.sum_image hsdiff_inj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A hA ↦ hcard_sdiff A hA
    rw [hnum, hden, mul_div_mul_left _ _ (pow_pos hmk_pos U.card).ne'] at hfreq
    exact ⟨i, hiU, hfreq⟩

end MainResults

section MaxwellBoltzmannAndEquivalence

/-- Maxwell–Boltzmann weight identity `t^|A| = exp(-|A| log(1 / t))` for `t > 0`, identifying the
non-uniform intersection-closed distribution with inverse temperature `β = log(1 / t)`
(`arXiv:2305.19338v1`, Section 1, lines 214–220). -/
theorem maxwellBoltzmannFreq_eq {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α))
    (i : α) {t : ℝ} (ht : 0 < t) :
    (∑ A ∈ ℱ with i ∉ A, t ^ A.card) / ∑ A ∈ ℱ, t ^ A.card =
      (∑ A ∈ ℱ with i ∉ A, Real.exp (-(A.card : ℝ) * Real.log (1 / t))) /
        ∑ A ∈ ℱ, Real.exp (-(A.card : ℝ) * Real.log (1 / t)) := by
  have hterm : ∀ A : Finset α,
      t ^ A.card = Real.exp (-(A.card : ℝ) * Real.log (1 / t)) := fun A ↦ by
    rw [one_div, Real.log_inv, neg_mul_neg, Real.exp_nat_mul, Real.exp_log ht]
  simp_rw [hterm]

/-- Universal lower bound `log(5 / 2) ≤ log(k / ⌊√k⌋) ≤ log(k / m)` on the inverse temperature
for integers `k ≥ 5` and `1 ≤ m ≤ √k` (`arXiv:2305.19338v1`, Section 1, line 224). -/
theorem inverseTemp_ge_log_five_div_two {k m : ℕ} (hk : 5 ≤ k) (hm1 : 1 ≤ m)
    (hm2 : (m : ℝ) ≤ Real.sqrt k) :
    Real.log (5 / 2 : ℝ) ≤ Real.log ((k : ℝ) / Nat.floor (Real.sqrt k)) ∧
      Real.log ((k : ℝ) / Nat.floor (Real.sqrt k)) ≤ Real.log ((k : ℝ) / m) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_le_fl : m ≤ Nat.floor (Real.sqrt k) := Nat.le_floor hm2
  have hfl_pos_nat : 1 ≤ Nat.floor (Real.sqrt k) := hm1.trans hm_le_fl
  have hfl_pos : (0 : ℝ) < Nat.floor (Real.sqrt k) := Nat.cast_pos.mpr hfl_pos_nat
  have hfl_le_sqrt : (Nat.floor (Real.sqrt k) : ℝ) ≤ Real.sqrt k :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hright_rat : (k : ℝ) / Nat.floor (Real.sqrt k) ≤ (k : ℝ) / m :=
    div_le_div_of_nonneg_left hk_pos.le hm_pos (by exact_mod_cast hm_le_fl)
  have hleft_rat : (5 / 2 : ℝ) ≤ (k : ℝ) / Nat.floor (Real.sqrt k) := by
    by_cases hk7 : k ≤ 6
    · have hk56 : k = 5 ∨ k = 6 := by omega
      have hfl2 : Nat.floor (Real.sqrt k) = 2 := by
        apply (Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr
        constructor
        · rw [Nat.cast_ofNat]
          exact Real.le_sqrt_of_sq_le (by rcases hk56 with rfl | rfl <;> norm_num)
        · rw [Nat.cast_ofNat]
          norm_num
          exact Real.sqrt_lt' (by norm_num) |>.mpr (by rcases hk56 with rfl | rfl <;> norm_num)
      rw [hfl2, Nat.cast_ofNat]
      rcases hk56 with rfl | rfl <;> norm_num
    · have hk7' : (7 : ℝ) ≤ k := by exact_mod_cast (by omega : 7 ≤ k)
      have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
      have h52_le_sqrt : (5 / 2 : ℝ) ≤ Real.sqrt k :=
        Real.le_sqrt_of_sq_le (by linarith)
      have hdiv_sqrt : Real.sqrt k = (k : ℝ) / Real.sqrt k := by
        rw [eq_div_iff hsqrt_pos.ne', Real.mul_self_sqrt hk_pos.le]
      have hdiv_le : (k : ℝ) / Real.sqrt k ≤ (k : ℝ) / Nat.floor (Real.sqrt k) :=
        div_le_div_of_nonneg_left hk_pos.le hfl_pos hfl_le_sqrt
      linarith
  exact ⟨Real.log_le_log (by norm_num) hleft_rat,
    Real.log_le_log (lt_of_lt_of_le (by norm_num) hleft_rat) hright_rat⟩

/-- Maxwell–Boltzmann form of Corollary `\ref{maincor}`: for inverse temperature
`β = log(k / m) ≥ log(5 / 2)` (`k ≥ 5`, `1 ≤ m ≤ √k`), every finite intersection-closed family `ℱ`
with `|ℱ| ≥ 2` has an element `i ∈ ⋃_{A ∈ ℱ} A` with Boltzmann-weighted avoidance frequency at
least `1 / 2` (`arXiv:2305.19338v1`, Section 1, lines 214–225). -/
theorem maincor_maxwellBoltzmann {α : Type*} [DecidableEq α] {k m : ℕ}
    (hk : 5 ≤ k) (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt k)
    {ℱ : Finset (Finset α)} (hinf : InfClosed (ℱ : Set (Finset α))) (hcard : 2 ≤ ℱ.card) :
    let β : ℝ := Real.log ((k : ℝ) / m)
    Real.log (5 / 2 : ℝ) ≤ β ∧
      ∃ i ∈ ℱ.biUnion id,
        (1 / 2 : ℝ) ≤
          (∑ A ∈ ℱ with i ∉ A, Real.exp (-(A.card : ℝ) * β)) /
            ∑ A ∈ ℱ, Real.exp (-(A.card : ℝ) * β) := by
  intro β
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have ht_pos : 0 < (m : ℝ) / k := div_pos hm_pos hk_pos
  have htemp := inverseTemp_ge_log_five_div_two hk hm1 hm2
  refine ⟨htemp.1.trans htemp.2, ?_⟩
  obtain ⟨i, hi, hineq⟩ := maincor hk hm1 hm2 hinf hcard
  have hmb := maxwellBoltzmannFreq_eq ℱ i ht_pos
  have hlog : Real.log (1 / ((m : ℝ) / k)) = β := by
    simp only [β, one_div, inv_div]
  rw [hmb, hlog] at hineq
  exact ⟨i, hi, hineq⟩

/-- **Conjecture `\ref{ucconj}`** (Frankl's union-closed sets conjecture) phrased with `ℱ ≠ {∅}`
for all nonempty finite union-closed families of finite sets
(`arXiv:2305.19338v1`, Section 1, lines 179–180). -/
theorem ucconj_iff_ne_singleton_empty.{u} :
    FranklUnionClosedConjecture ↔
      ∀ {α : Type u} [DecidableEq α] (ℱ : Finset (Finset α)),
        IsUnionClosed ℱ → ℱ.Nonempty → ℱ ≠ {∅} → HasAbundantElement ℱ := by
  rw [franklUnionClosedConjecture_iff_forall_type.{u}]
  constructor
  · intro h α _ ℱ huc hne hne_empty
    apply h ℱ huc
    by_contra hno
    push Not at hno
    exact hne_empty (Finset.eq_singleton_iff_unique_mem.mpr
      ⟨by obtain ⟨A, hA⟩ := hne; simpa [hno A hA] using hA, fun B hB ↦ hno B hB⟩)
  · intro h α _ ℱ huc ⟨A, hA, hAne⟩
    exact h ℱ huc ⟨A, hA⟩ fun heq ↦ by
      rw [heq, Finset.mem_singleton] at hA
      exact hAne.ne_empty hA

/-- Equivalence between Frankl's union-closed sets conjecture (`\ref{ucconj}`) and the `t = 1`
intersection-closed formulation on `Fin n` (`arXiv:2305.19338v1`, Section 1, lines 220–223). -/
theorem ucconj_iff_infClosed :
    FranklUnionClosedConjecture ↔
      ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
        InfClosed (ℱ : Set (Finset (Fin n))) → 2 ≤ ℱ.card →
        ∃ i ∈ ℱ.biUnion id,
          (1 / 2 : ℝ) ≤
            (∑ A ∈ ℱ with i ∉ A, (1 : ℝ) ^ A.card) / ∑ A ∈ ℱ, (1 : ℝ) ^ A.card := by
  rw [franklUnionClosedConjecture_iff]
  constructor
  · intro h n ℱ hinf hcard
    let U := ℱ.biUnion id
    let sdiff : Finset (Fin n) → Finset (Fin n) := fun A ↦ U \ A
    let 𝒢 := ℱ.image sdiff
    have hsdiff_inj : Set.InjOn sdiff (ℱ : Set (Finset (Fin n))) := fun A hA B hB hEq ↦ by
      have hAU : A ⊆ U := fun x hx ↦ Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
      have hBU : B ⊆ U := fun x hx ↦ Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
      rw [← Finset.sdiff_sdiff_eq_self hAU, ← Finset.sdiff_sdiff_eq_self hBU]
      exact congrArg (U \ ·) hEq
    have hcard𝒢 : 2 ≤ 𝒢.card := by rw [Finset.card_image_of_injOn hsdiff_inj]; exact hcard
    have huc𝒢 : IsUnionClosed 𝒢 := isUnionClosed_iff.mpr fun X hX Y hY ↦ by
      rcases Finset.mem_image.mp hX with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hY with ⟨B, hB, rfl⟩
      refine Finset.mem_image.mpr ⟨A ∩ B, hinf hA hB, ?_⟩
      ext x
      simp only [sdiff, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
      tauto
    have hne_𝒢 : ∃ B ∈ 𝒢, B.Nonempty := by
      by_contra hno
      push Not at hno
      have hsub : 𝒢 ⊆ {∅} := fun B hB ↦ Finset.mem_singleton.mpr (hno B hB)
      have hle := Finset.card_le_card hsub
      simp at hle
      omega
    obtain ⟨i, hi𝒢, hfreq⟩ := (hasAbundantElement_iff).mp (h n 𝒢 huc𝒢 hne_𝒢)
    have hiU : i ∈ U := by
      rcases Finset.mem_biUnion.mp hi𝒢 with ⟨B, hB, hiB⟩
      rcases Finset.mem_image.mp hB with ⟨A, _, rfl⟩
      exact (Finset.mem_sdiff.mp hiB).1
    have hmem_eq : memberFreq 𝒢 i = (ℱ.filter (i ∉ ·)).card := by
      rw [memberFreq_def]
      have hfilt : 𝒢.filter (i ∈ ·) = (ℱ.filter (i ∉ ·)).image sdiff := by
        ext B
        simp only [𝒢, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨A, hA, rfl⟩, hi⟩
          exact ⟨A, ⟨hA, (Finset.mem_sdiff.mp hi).2⟩, rfl⟩
        · rintro ⟨A, ⟨hA, hi⟩, rfl⟩
          exact ⟨⟨A, hA, rfl⟩, Finset.mem_sdiff.mpr ⟨hiU, hi⟩⟩
      rw [hfilt, Finset.card_image_of_injOn (hsdiff_inj.mono (Finset.filter_subset _ _))]
    rw [hmem_eq, Finset.card_image_of_injOn hsdiff_inj] at hfreq
    refine ⟨i, hiU, ?_⟩
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_pos : (0 : ℝ) < ℱ.card := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hcard_pos]
    have hfreq_real : (ℱ.card : ℝ) ≤ 2 * ((ℱ.filter (i ∉ ·)).card : ℝ) := by exact_mod_cast hfreq
    linarith
  · intro h n ℱ huc ⟨A₀, hA₀, hA₀ne⟩
    rcases Nat.lt_trichotomy ℱ.card 1 with h0 | h1 | h2
    · exfalso; exact Finset.card_ne_zero_of_mem hA₀ (by omega)
    · obtain ⟨B, hB⟩ := Finset.card_eq_one.mp h1
      rw [hB, Finset.mem_singleton] at hA₀
      subst hA₀
      obtain ⟨i, hiA⟩ := hA₀ne
      refine (hasAbundantElement_iff).mpr
        ⟨i, Finset.mem_biUnion.mpr ⟨A₀, by simp [hB], hiA⟩, ?_⟩
      rw [hB, memberFreq_def, Finset.filter_singleton, ite_eq_left hiA]
      norm_num
    · let U := ℱ.biUnion id
      let sdiff : Finset (Fin n) → Finset (Fin n) := fun A ↦ U \ A
      let 𝒢 := ℱ.image sdiff
      have hsdiff_inj : Set.InjOn sdiff (ℱ : Set (Finset (Fin n))) := fun A hA B hB hEq ↦ by
        have hAU : A ⊆ U := fun x hx ↦ Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
        have hBU : B ⊆ U := fun x hx ↦ Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
        rw [← Finset.sdiff_sdiff_eq_self hAU, ← Finset.sdiff_sdiff_eq_self hBU]
        exact congrArg (U \ ·) hEq
      have hcard𝒢 : 2 ≤ 𝒢.card := by rw [Finset.card_image_of_injOn hsdiff_inj]; exact h2
      have hinf𝒢 : InfClosed (𝒢 : Set (Finset (Fin n))) := by
        intro X hX Y hY
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hX) with ⟨A, hA, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hY) with ⟨B, hB, rfl⟩
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨A ∪ B, huc.union_mem hA hB, ?_⟩)
        ext x
        simp only [sdiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
        tauto
      obtain ⟨i, hi𝒢, hfreq⟩ := h n 𝒢 hinf𝒢 hcard𝒢
      have hiU : i ∈ U := by
        rcases Finset.mem_biUnion.mp hi𝒢 with ⟨B, hB, hiB⟩
        rcases Finset.mem_image.mp hB with ⟨A, _, rfl⟩
        exact (Finset.mem_sdiff.mp hiB).1
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hfreq
      have hcard_pos : (0 : ℝ) < 𝒢.card := Nat.cast_pos.mpr (by omega)
      rw [le_div_iff₀ hcard_pos] at hfreq
      have hfilt : 𝒢.filter (i ∉ ·) = (ℱ.filter (i ∈ ·)).image sdiff := by
        ext B
        simp only [𝒢, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨A, hA, rfl⟩, hi⟩
          refine ⟨A, ⟨hA, ?_⟩, rfl⟩
          by_contra hiA
          exact hi (Finset.mem_sdiff.mpr ⟨hiU, hiA⟩)
        · rintro ⟨A, ⟨hA, hi⟩, rfl⟩
          exact ⟨⟨A, hA, rfl⟩, fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 hi⟩
      rw [hfilt, Finset.card_image_of_injOn (hsdiff_inj.mono (Finset.filter_subset _ _)),
        Finset.card_image_of_injOn hsdiff_inj] at hfreq
      refine (hasAbundantElement_iff).mpr ⟨i, hiU, ?_⟩
      rw [memberFreq_def]
      have hle_real : (ℱ.card : ℝ) ≤ 2 * ((ℱ.filter (i ∈ ·)).card : ℝ) := by linarith
      exact_mod_cast hle_real

/-- Universe-polymorphic equivalence between Frankl's union-closed sets conjecture (`\ref{ucconj}`)
and the `t = 1` intersection-closed formulation over arbitrary finite families of finite sets
(`arXiv:2305.19338v1`, Section 1, lines 220–223). -/
theorem ucconj_iff_infClosed_forall_type.{u} :
    FranklUnionClosedConjecture ↔
      ∀ {α : Type u} [DecidableEq α] (ℱ : Finset (Finset α)),
        InfClosed (ℱ : Set (Finset α)) → 2 ≤ ℱ.card →
        ∃ i ∈ ℱ.biUnion id,
          (1 / 2 : ℝ) ≤
            (∑ A ∈ ℱ with i ∉ A, (1 : ℝ) ^ A.card) / ∑ A ∈ ℱ, (1 : ℝ) ^ A.card := by
  rw [ucconj_iff_infClosed]
  constructor
  · intro h α _ ℱ hinf hcard
    obtain ⟨m₀, e, ℱ', hinf', hcard', hratio⟩ := groundEquiv_pow_ratio ℱ hinf hcard 1
    obtain ⟨j, _, hj_ineq⟩ := h m₀ ℱ' hinf' hcard'
    exact ⟨(e j).1, (e j).2, (hratio j) ▸ hj_ineq⟩
  · intro h n ℱ hinf hcard
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let ℱ' : Finset (Finset (ULift.{u} (Fin n))) := ℱ.image (Finset.map e.toEmbedding)
    have hmap_inj : Function.Injective (Finset.map e.toEmbedding) :=
      Finset.map_injective e.toEmbedding
    have hcard' : 2 ≤ ℱ'.card := by rw [Finset.card_image_of_injective ℱ hmap_inj]; exact hcard
    have hinf' : InfClosed (ℱ' : Set (Finset (ULift.{u} (Fin n)))) := by
      intro X hX Y hY
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hX) with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hY) with ⟨B, hB, rfl⟩
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨A ∩ B, hinf hA hB, ?_⟩)
      rw [Finset.map_inter]
    obtain ⟨u, hu, hineq⟩ := h ℱ' hinf' hcard'
    have hu_mem : e.symm u ∈ ℱ.biUnion id := by
      rcases Finset.mem_biUnion.mp hu with ⟨B, hB, huB⟩
      rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
      dsimp only [id] at huB
      rw [Finset.mem_map] at huB
      obtain ⟨i, hiA, hi_eq⟩ := huB
      have hie : i = e.symm u := by
        calc i = e.symm (e i) := (e.symm_apply_apply i).symm
          _ = e.symm u := congrArg e.symm hi_eq
      subst hie
      exact Finset.mem_biUnion.mpr ⟨A, hA, hiA⟩
    have hfilt : ℱ'.filter (u ∉ ·) =
        (ℱ.filter (e.symm u ∉ ·)).image (Finset.map e.toEmbedding) := by
      ext B
      simp only [ℱ', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨A, hA, rfl⟩, huB⟩
        refine ⟨A, ⟨hA, fun hmem ↦ huB (Finset.mem_map.mpr
          ⟨e.symm u, hmem, e.apply_symm_apply u⟩)⟩, rfl⟩
      · rintro ⟨A, ⟨hA, hmem⟩, rfl⟩
        refine ⟨⟨A, hA, rfl⟩, fun huB ↦ ?_⟩
        obtain ⟨i, hiA, rfl⟩ := Finset.mem_map.mp huB
        exact hmem (by simpa using hiA)
    have hnum : (∑ B ∈ ℱ' with u ∉ B, (1 : ℝ) ^ B.card) =
        ∑ A ∈ ℱ with e.symm u ∉ A, (1 : ℝ) ^ A.card := by
      rw [hfilt, Finset.sum_image (hmap_inj.injOn)]
      simp
    have hden : (∑ B ∈ ℱ', (1 : ℝ) ^ B.card) = ∑ A ∈ ℱ, (1 : ℝ) ^ A.card := by
      rw [Finset.sum_image hmap_inj.injOn]
      simp
    rw [hnum, hden] at hineq
    exact ⟨e.symm u, hu_mem, hineq⟩

/-- Equivalence between `Finset.FranklUnionClosedConjecture` and `weightedFreq ℱ 1 1 i ≥ 1 / 2`
for intersection-closed families on `Fin n`. -/
theorem ucconj_iff_weightedFreq_one :
    FranklUnionClosedConjecture ↔
      ∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))),
        InfClosed (ℱ : Set (Finset (Fin n))) → 2 ≤ ℱ.card →
        ∃ i ∈ ℱ.biUnion id, 1 / 2 ≤ weightedFreq ℱ (fun _ ↦ 1) (fun _ ↦ 1) i := by
  rw [ucconj_iff_infClosed]
  refine forall_congr' fun n ↦ forall_congr' fun ℱ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ ?_
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  simp only [weightedFreq_def, Nat.cast_one, div_one, Finset.prod_const_one, one_pow]

end MaxwellBoltzmannAndEquivalence

section NonVacuity

private lemma sum_pow_card_powerset {α : Type*} (s : Finset α) (x : ℝ) :
    (∑ t ∈ s.powerset, x ^ t.card) = (1 + x) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, ih,
      Finset.card_insert_of_notMem ha, pow_succ]
    · have hterm : ∀ t ∈ s.powerset, x ^ (insert a t).card = x * x ^ t.card := fun t ht ↦ by
        rw [Finset.card_insert_of_notMem (fun hat ↦ ha (Finset.mem_powerset.mp ht hat)), pow_succ']
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih]
      ring
    · intro t₁ ht₁ t₂ ht₂ hEq
      have h1 : a ∉ t₁ := fun h ↦ ha (Finset.mem_powerset.mp ht₁ h)
      have h2 : a ∉ t₂ := fun h ↦ ha (Finset.mem_powerset.mp ht₂ h)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (Finset.erase · a) hEq
    · rw [Finset.disjoint_left]
      intro t ht him
      rcases Finset.mem_image.mp him with ⟨u, _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a u))

private lemma joint_nonvacuity_witness :
    let k : Fin 4 → ℕ := fun _ ↦ 5
    let m : Fin 4 → ℕ := fun _ ↦ 2
    let ℱ : Finset (Finset (Fin 4)) :=
      insert ∅ (Finset.univ.filter fun A : Finset (Fin 4) ↦ (0 : Fin 4) ∈ A)
    let hk : ∀ l, 1 ≤ k l := fun _ ↦ by decide
    let hm : ∀ l, 1 ≤ m l := fun _ ↦ by decide
    let hne : ℱ.Nonempty := ⟨∅, Finset.mem_insert_self _ _⟩
    (∀ l, 5 ≤ k l) ∧ (∀ l, 1 ≤ m l) ∧ (∀ l, (m l : ℝ) ≤ Real.sqrt (k l)) ∧
      InfClosed (ℱ : Set (Finset (Fin 4))) ∧ 2 ≤ ℱ.card ∧
      0 < (k 0 : ℝ) * (unifEnlarged k m ℱ hk hm hne).real {x | (x.1 0).1 = 0} ∧
      (k 0 : ℝ) * (unifEnlarged k m ℱ hk hm hne).real {x | (x.1 0).1 = 0} < 1 / 2 := by
  classical
  intro k m ℱ hk hm hne
  have h5 : ∀ l : Fin 4, 5 ≤ k l := fun _ ↦ by decide
  have h1 : ∀ l : Fin 4, 1 ≤ m l := fun _ ↦ by decide
  have hsqrt : ∀ l : Fin 4, (m l : ℝ) ≤ Real.sqrt (k l) := fun _ ↦
    Real.le_sqrt_of_sq_le (by norm_num)
  have hinf : InfClosed (ℱ : Set (Finset (Fin 4))) := by
    intro A hA B hB
    simp only [Finset.mem_coe, ℱ, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and] at hA hB ⊢
    rcases hA with rfl | hA0
    · left; exact Finset.empty_inter B
    · rcases hB with rfl | hB0
      · left; exact Finset.inter_empty A
      · right; exact Finset.mem_inter.mpr ⟨hA0, hB0⟩
  have hcard : 2 ≤ ℱ.card := by
    refine Finset.one_lt_card.mpr ⟨∅, Finset.mem_insert_self _ _, {0},
      Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self 0⟩), by decide⟩
  have hfreq_eq : (k 0 : ℝ) * (unifEnlarged k m ℱ hk hm hne).real {x | (x.1 0).1 = 0} =
      weightedFreq ℱ k m 0 := unifEnlarged_real_coord_zero k m ℱ hk hm hne 0
  have hfreq_val : weightedFreq ℱ k m 0 = 625 / 1311 := by
    rw [weightedFreq_def]
    have hfilt0 : ℱ.filter ((0 : Fin 4) ∉ ·) = {∅} := by
      ext A
      simp only [ℱ, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hA0, hnot⟩
        · rfl
        · exact absurd hA0 hnot
      · rintro rfl
        exact ⟨Or.inl rfl, Finset.notMem_empty 0⟩
    have hnot0 : (∅ : Finset (Fin 4)) ∉ Finset.univ.filter (fun A : Finset (Fin 4) ↦
        (0 : Fin 4) ∈ A) := by
      simp
    let S0 : Finset (Finset (Fin 4)) := Finset.univ.filter fun S : Finset (Fin 4) ↦ (0 : Fin 4) ∉ S
    have hsub_eq : (Finset.univ.filter fun A : Finset (Fin 4) ↦ (0 : Fin 4) ∈ A) =
        S0.image (insert 0) := by
      ext A
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hA0
        refine ⟨A.erase 0, Finset.notMem_erase _ _, Finset.insert_erase hA0⟩
      · rintro ⟨S, _, rfl⟩
        exact Finset.mem_insert_self _ _
    have hsum0 : (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin 4) ↦ (0 : Fin 4) ∈ A),
        (2 / 5 : ℝ) ^ A.card) = 686 / 625 := by
      have hinj : Set.InjOn (insert (0 : Fin 4)) (S0 : Set (Finset (Fin 4))) :=
        fun S hS T hT hEq ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at hS hT
          have := congrArg (fun X ↦ Finset.erase X 0) hEq
          simpa [Finset.erase_insert hS.2, Finset.erase_insert hT.2] using this
      rw [hsub_eq, Finset.sum_image hinj]
      have hterm : ∀ S ∈ S0, (2 / 5 : ℝ) ^ (insert 0 S).card = (2 / 5 : ℝ) * (2 / 5 : ℝ) ^ S.card :=
        fun S hS ↦ by rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hS).2, pow_succ']
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hpow_sub : S0 = ({1, 2, 3} : Finset (Fin 4)).powerset := by
        ext S
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
          Finset.subset_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h0 x hx
          fin_cases x <;> simp_all
        · intro hsub h0
          rcases hsub h0 with h | h | h <;> exact absurd h (by decide)
      rw [hpow_sub, sum_pow_card_powerset,
        show ({1, 2, 3} : Finset (Fin 4)).card = 3 by decide]
      norm_num
    have hnum : (∑ A ∈ ℱ with 0 ∉ A, ∏ j ∈ A, (m j : ℝ) / k j) = 1 := by
      rw [hfilt0]; simp [m, k]
    have hden : (∑ A ∈ ℱ, ∏ j ∈ A, (m j : ℝ) / k j) = 1311 / 625 := by
      simp only [ℱ, Finset.prod_const, m, k, Nat.cast_ofNat, Finset.sum_insert hnot0,
        Finset.card_empty, pow_zero]
      rw [hsum0]
      norm_num
    rw [hnum, hden]
    norm_num
  refine ⟨h5, h1, hsqrt, hinf, hcard, ?_, ?_⟩ <;> rw [hfreq_eq, hfreq_val] <;> norm_num

end NonVacuity

end Papers.arxiv_2305_19338
