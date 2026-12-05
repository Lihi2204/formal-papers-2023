module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews, Ken
   Ono, Ajit Singh, "Hook lengths in self-conjugate partitions", arXiv:2312.02933,
   https://arxiv.org/abs/2312.02933, DOI: https://doi.org/10.1090/bproc/220. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02933.HanAndCoreGenerating
public import Papers.arxiv_2312_02933.OneHookGenerating
public import Papers.arxiv_2312_02933.FormalDerivative
public import Mathlib.Data.Nat.ModEq

/-!
# Main Generating-Series Theorems, Exact Hook-Count Formulas, and the BBCFW Conjecture

This module proves the main results of Amdeberhan–Andrews–Ono–Singh, *Hook lengths in
self-conjugate partitions* (`arXiv:2312.02933`), under standard Lean axioms:

1. **Theorem 1.1**: over any commutative ring `R`,
   - for even $t \ge 1$,
     $$
       \sum_{\lambda \in \mathcal{SC}} x^{n_t(\lambda)} q^{|\lambda|}
       = (-q; q^2)_\infty \cdot ((1 - x^2) q^{2t}; q^{2t})_\infty^{t / 2};
     $$
   - for odd $t$,
     $$
       \sum_{\lambda \in \mathcal{SC}} x^{n_t(\lambda)} q^{|\lambda|}
       = (-q; q^2)_\infty \cdot H^\star(x; q^t) \cdot
         ((1 - x^2) q^{2t}; q^{2t})_\infty^{(t - 1) / 2}.
     $$
2. **Formal differentiation at $x = 1$**: defines the hook-count generating series
   `aStarSeries R t` ($\sum_{n \ge 1} a_t^\star(n) q^n$) and computes
   $\partial_x|_{x = 1} \mathrm{scHookSeries}_t = \mathrm{aStarSeries}_t$,
   $H^\star(1; q) = 1$, and
   $\partial_x|_{x = 1} H^\star(x; q) = q / (1 + q)^2 + q^2 / (1 - q^2)$.
3. **Theorem 1.2**: generating series and exact formulas for
   $a_t^\star(n)$ in terms of $sc(m)$ and $q^\star(m)$ for both even $t \ge 1$ and odd $t$.
4. **BBCFW Conjecture and Corollary 1.4**:
   $a_{2m}^\star(n) \equiv 0 \pmod{2m}$ for all $n \ge 0$ and $m \ge 1$.

## Main declarations

- `Papers.arxiv_2312_02933.scHookSeries_eq_ascSeries_mul_even`,
  `Papers.arxiv_2312_02933.scHookSeries_even`,
  `Papers.arxiv_2312_02933.scHookSeries_even_qPochInf`,
  `Papers.arxiv_2312_02933.scHookSeriesEval_even`,
  `Papers.arxiv_2312_02933.scHookSeries_eq_ascSeries_mul_odd`,
  `Papers.arxiv_2312_02933.scHookSeries_odd`,
  `Papers.arxiv_2312_02933.scHookSeries_odd_qPochInf`,
  `Papers.arxiv_2312_02933.scHookSeriesEval_odd`: Theorem 1.1.
- `Papers.arxiv_2312_02933.aStarSeries`,
  `Papers.arxiv_2312_02933.evalDerivOne_scHookSeries`,
  `Papers.arxiv_2312_02933.evalOne_hStarSeries`,
  `Papers.arxiv_2312_02933.evalDerivOne_hStarSeries`: formal differentiation at $x = 1$.
- `Papers.arxiv_2312_02933.aStarSeries_even_mul`,
  `Papers.arxiv_2312_02933.aStarSeries_even`,
  `Papers.arxiv_2312_02933.aStar_even_eq_sum_sc`,
  `Papers.arxiv_2312_02933.aStar_even_eq_sum_qStar`,
  `Papers.arxiv_2312_02933.aStarSeries_odd_split`,
  `Papers.arxiv_2312_02933.aStarSeries_odd_mul`,
  `Papers.arxiv_2312_02933.aStarSeries_odd`,
  `Papers.arxiv_2312_02933.aStar_odd_eq_sum_sc`,
  `Papers.arxiv_2312_02933.aStar_odd_eq_sum_qStar`,
  `Papers.arxiv_2312_02933.aStar_odd_eq_single_sum_sc`,
  `Papers.arxiv_2312_02933.aStar_odd_eq_single_sum_qStar`: Theorem 1.2.
- `Papers.arxiv_2312_02933.BBCFWConjecture`,
  `Papers.arxiv_2312_02933.bbcfwConjecture_iff`,
  `Papers.arxiv_2312_02933.bbcfw_conjecture`,
  `Papers.arxiv_2312_02933.bbcfw_conjecture_modEq`,
  `Papers.arxiv_2312_02933.bbcfwConjecture_holds`: BBCFW Conjecture and Corollary 1.4.

## Source correspondence

Source file: `Self-ConjugatePartitions_revision.tex`
(`arXiv:2312.02933`):

- Theorem 1.1 (`\label{vital}`, Section 1 and Section 3.2): `scHookSeries_even`,
  `scHookSeries_even_qPochInf`, `scHookSeriesEval_even`, `scHookSeries_odd`,
  `scHookSeries_odd_qPochInf`, `scHookSeriesEval_odd`.
- Theorem 1.2 (`\label{ExactFormula}`, Section 1 and Section 3.3): `aStarSeries`,
  `aStarSeries_even`, `aStarSeries_even_mul`, `aStar_even_eq_sum_sc`, `aStar_even_eq_sum_qStar`,
  `aStarSeries_odd_split`, `aStarSeries_odd_mul`, `aStarSeries_odd`, `aStar_odd_eq_sum_sc`,
  `aStar_odd_eq_sum_qStar`, `aStar_odd_eq_single_sum_sc`, `aStar_odd_eq_single_sum_qStar`.
- BBCFW Conjecture and Corollary 1.4 (`\label{conj}`, Section 1): `BBCFWConjecture`,
  `bbcfw_conjecture`, `bbcfw_conjecture_modEq`, `bbcfwConjecture_holds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02933

open PowerSeries
open scoped BigOperators Finset PowerSeries

/-! ### Private auxiliary lemmas -/

section PrivateAux

private theorem finite_selfConjCore_fiber' (t n : ℕ) :
    Finite {ω : {ω : YoungDiagram // IsSelfConjugateDiagram ω ∧ ω.IsCore t} // ω.1.card = n} := by
  let e1 : {ω : {ω : YoungDiagram // IsSelfConjugateDiagram ω ∧ ω.IsCore t} // ω.1.card = n} ≃
      {ω : YoungDiagram // IsSelfConjugateDiagram ω ∧ ω.IsCore t ∧ ω.card = n} :=
    { toFun := fun ω ↦ ⟨ω.1.1, ω.1.2.1, ω.1.2.2, ω.2⟩
      invFun := fun ω ↦ ⟨⟨ω.1, ω.2.1, ω.2.2.1⟩, ω.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Finite.of_equiv _ (e1.trans (selfConjCoreCardEquivPartition t n)).symm

private theorem finite_selfConj_fiber' (n : ℕ) :
    Finite {μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ} // μ.1.card = n} := by
  let e1 : {μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ} // μ.1.card = n} ≃
      {μ : YoungDiagram // IsSelfConjugateDiagram μ ∧ μ.card = n} :=
    { toFun := fun μ ↦ ⟨μ.1.1, μ.1.2, μ.2⟩
      invFun := fun μ ↦ ⟨⟨μ.1, μ.2.1⟩, μ.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Finite.of_equiv _ (e1.trans (selfConjCardEquivPartition n)).symm

private theorem map_expand' {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (hm : m ≠ 0) (f : R⟦X⟧) :
    PowerSeries.map φ (PowerSeries.expand m hm f) =
      PowerSeries.expand m hm (PowerSeries.map φ f) := by
  ext n
  by_cases h : m ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_map, coeff_expand_mul, coeff_expand_mul, coeff_map]
  · rw [coeff_map, coeff_expand_of_not_dvd m hm f h, map_zero,
      coeff_expand_of_not_dvd m hm (PowerSeries.map φ f) h]

private theorem expand_invOfUnit' {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) {f : R⟦X⟧}
    (hf : constantCoeff f = 1) :
    PowerSeries.expand m hm (PowerSeries.invOfUnit f 1) =
      PowerSeries.invOfUnit (PowerSeries.expand m hm f) 1 := by
  have hexp : constantCoeff (PowerSeries.expand m hm f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← Nat.mul_zero m, coeff_expand_mul,
      coeff_zero_eq_constantCoeff_apply, hf]
  refine (isUnit_iff_constantCoeff.mpr (hexp ▸ isUnit_one)).mul_left_cancel ?_
  rw [← map_mul, mul_invOfUnit _ 1 hf, map_one, mul_invOfUnit _ 1 hexp]

end PrivateAux

/-! ### Bivariate hook-length generating series for self-conjugate partitions -/

section VitalTheorem

/-- Bijective factorization of `scHookSeries R t` for even `t ≥ 1` via the restricted Littlewood
decomposition. -/
theorem scHookSeries_eq_ascSeries_mul_even (R : Type*) [CommRing R] {t : ℕ}
    (ht : 1 ≤ t) (heven : Even t) :
    scHookSeries R t =
      PowerSeries.map Polynomial.C (ascSeries R t) *
        PowerSeries.expand (2 * t) (by omega)
          (PowerSeries.map (Polynomial.compRingHom ((Polynomial.X : Polynomial R) ^ 2))
            (partitionHookSeries R 1)) ^ (t / 2) := by
  have h2t : 2 * t ≠ 0 := by omega
  have hfinYD : ∀ n, Finite {μ : YoungDiagram // μ.card = n} :=
    fun n ↦ Finite.of_equiv n.Partition YoungDiagram.equivPartition.symm
  refine powerSeries_eq_mul_of_equiv
    (e := selfConjLittlewoodEquivEven t ht heven)
    (wA := fun μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ} ↦ μ.1.card)
    (wB := fun ω : {ω : YoungDiagram // IsSelfConjugateDiagram ω ∧ ω.IsCore t} ↦ ω.1.card)
    (wC := fun ν : Fin (t / 2) → YoungDiagram ↦ 2 * t * ∑ i : Fin (t / 2), (ν i).card)
    (vA := fun μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ} ↦
      (Polynomial.X : Polynomial R) ^ (μ.1.hookCount t))
    (vB := fun _ ↦ (1 : Polynomial R))
    (vC := fun ν : Fin (t / 2) → YoungDiagram ↦
      ∏ i : Fin (t / 2), (Polynomial.X : Polynomial R) ^ (2 * (ν i).hookCount 1))
    (finite_selfConjCore_fiber' t)
    (finite_mul_weight_fiber (by omega) (finite_fin_tuple_weight hfinYD (t / 2)))
    (fun μ ↦ card_selfConjLittlewoodEquivEven t ht heven μ)
    (fun μ ↦ by
      rw [one_mul, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
      have h := hookCount_selfConjLittlewoodEquivEven t ht heven μ 1
      rw [mul_one] at h
      rw [h])
    (scHookSeries R t)
    (PowerSeries.map Polynomial.C (ascSeries R t))
    (PowerSeries.expand (2 * t) h2t
      (PowerSeries.map (Polynomial.compRingHom ((Polynomial.X : Polynomial R) ^ 2))
        (partitionHookSeries R 1)) ^ (t / 2))
    (fun n ↦ by
      rw [coeff_scHookSeries,
        finsum_selfConjDiagram_eq_sum
          (fun μ : YoungDiagram ↦ (Polynomial.X : Polynomial R) ^ (μ.hookCount t)) n]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Nat.Partition.hookCount_def])
    (fun n ↦ by rw [coeff_map, coeff_ascSeries, finsum_selfConjCore_one, map_natCast])
    (fun n ↦ by
      rw [← map_pow]
      refine coeff_expand_eq_finsum_mul_weight h2t
        (fun ν : Fin (t / 2) → YoungDiagram ↦ ∑ i : Fin (t / 2), (ν i).card)
        (fun ν ↦ ∏ i : Fin (t / 2), (Polynomial.X : Polynomial R) ^ (2 * (ν i).hookCount 1))
        ((PowerSeries.map (Polynomial.compRingHom ((Polynomial.X : Polynomial R) ^ 2))
          (partitionHookSeries R 1)) ^ (t / 2)) (fun m ↦ ?_) n
      exact coeff_pow_eq_finsum_fin_tuple YoungDiagram.card
        (fun μ : YoungDiagram ↦ (Polynomial.X : Polynomial R) ^ (2 * μ.hookCount 1)) hfinYD
        (PowerSeries.map (Polynomial.compRingHom ((Polynomial.X : Polynomial R) ^ 2))
          (partitionHookSeries R 1)) (fun k ↦ by
          rw [coeff_map_compRingHom_sq_partitionHookSeries_one,
            finsum_youngDiagram_eq_sum_partition
              (fun μ : YoungDiagram ↦ (Polynomial.X : Polynomial R) ^ (2 * μ.hookCount 1)) k]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Nat.Partition.hookCount_def]) (t / 2) m)

/-- Bivariate $t$-hook generating series for self-conjugate partitions when $t \ge 1$ is even
(`scSeries` form). -/
theorem scHookSeries_even (R : Type*) [CommRing R] {t : ℕ} (ht : 1 ≤ t) (heven : Even t) :
    scHookSeries R t =
      PowerSeries.map Polynomial.C (scSeries R) *
        qPochInf (PowerSeries.C (1 - (Polynomial.X : Polynomial R) ^ 2) *
          PowerSeries.X ^ (2 * t)) (PowerSeries.X ^ (2 * t)) ^ (t / 2) := by
  rw [scHookSeries_eq_ascSeries_mul_even R ht heven, ascSeries_even R ht heven, map_mul, map_pow,
    map_qPochInf, map_pow, map_X, mul_assoc, ← mul_pow, mul_comm (qPochInf _ _),
    expand_map_sq_partitionHookSeries_one_mul_qPochInf R ht]

/-- Bivariate $t$-hook generating series for self-conjugate partitions when $t \ge 1$ is even
($q$-Pochhammer form). -/
theorem scHookSeries_even_qPochInf (R : Type*) [CommRing R] {t : ℕ} (ht : 1 ≤ t) (heven : Even t) :
    scHookSeries R t =
      qPochInf (-PowerSeries.X : (Polynomial R)⟦X⟧) (PowerSeries.X ^ 2) *
        qPochInf (PowerSeries.C (1 - (Polynomial.X : Polynomial R) ^ 2) *
          PowerSeries.X ^ (2 * t)) (PowerSeries.X ^ (2 * t)) ^ (t / 2) := by
  rw [scHookSeries_even R ht heven, map_scSeries, scSeries_eq_qPochInf]

/-- Evaluated $t$-hook generating series for self-conjugate partitions at any scalar `x : R` when
$t \ge 1$ is even. -/
theorem scHookSeriesEval_even (R : Type*) [CommRing R] {t : ℕ} (ht : 1 ≤ t) (heven : Even t)
    (x : R) :
    scHookSeriesEval R t x =
      qPochInf (-PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2) *
        qPochInf (PowerSeries.C (1 - x ^ 2) * PowerSeries.X ^ (2 * t))
          (PowerSeries.X ^ (2 * t)) ^ (t / 2) := by
  have h := congrArg (PowerSeries.map (Polynomial.evalRingHom x))
    (scHookSeries_even_qPochInf R ht heven)
  simpa only [← scHookSeriesEval_def, map_mul, map_pow, map_qPochInf, map_neg, map_X, map_C,
    Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X] using h

/-- Bijective factorization of `scHookSeries R t` for odd `t` via the restricted Littlewood
decomposition. -/
theorem scHookSeries_eq_ascSeries_mul_odd (R : Type*) [CommRing R] {t : ℕ} (hodd : Odd t) :
    scHookSeries R t =
      PowerSeries.map Polynomial.C (ascSeries R t) *
        PowerSeries.expand (2 * t) (by obtain ⟨k, rfl⟩ := hodd; omega)
          (PowerSeries.map (Polynomial.compRingHom ((Polynomial.X : Polynomial R) ^ 2))
            (partitionHookSeries R 1)) ^ ((t - 1) / 2) *
        PowerSeries.expand t (by obtain ⟨k, rfl⟩ := hodd; omega) (scHookSeries R 1) := by
  have ht : 1 ≤ t := by obtain ⟨k, rfl⟩ := hodd; omega
  have ht0 : t ≠ 0 := by omega
  have h2t : 2 * t ≠ 0 := by omega
  have hfinYD : ∀ n, Finite {μ : YoungDiagram // μ.card = n} :=
    fun n ↦ Finite.of_equiv n.Partition YoungDiagram.equivPartition.symm
  let wTuple : (Fin ((t - 1) / 2) → YoungDiagram) → ℕ :=
    fun ν ↦ 2 * t * ∑ i : Fin ((t - 1) / 2), (ν i).card
  let wMid : {μ : YoungDiagram // IsSelfConjugateDiagram μ} → ℕ := fun τ ↦ t * τ.1.card
  let vTuple : (Fin ((t - 1) / 2) → YoungDiagram) → Polynomial R :=
    fun ν ↦ ∏ i : Fin ((t - 1) / 2), (Polynomial.X : Polynomial R) ^ (2 * (ν i).hookCount 1)
  let vMid : {μ : YoungDiagram // IsSelfConjugateDiagram μ} → Polynomial R :=
    fun τ ↦ (Polynomial.X : Polynomial R) ^ (τ.1.hookCount 1)
  have hfinTuple : ∀ n, Finite {ν : Fin ((t - 1) / 2) → YoungDiagram // wTuple ν = n} :=
    finite_mul_weight_fiber (by omega) (finite_fin_tuple_weight hfinYD ((t - 1) / 2))
  have hfinMid : ∀ n,
      Finite {τ : {μ : YoungDiagram // IsSelfConjugateDiagram μ} // wMid τ = n} :=
    finite_mul_weight_fiber ht finite_selfConj_fiber'
  let wRight : (Fin ((t - 1) / 2) → YoungDiagram) ×
      {μ : YoungDiagram // IsSelfConjugateDiagram μ} → ℕ :=
    fun p ↦ wTuple p.1 + wMid p.2
  let vRight : (Fin ((t - 1) / 2) → YoungDiagram) ×
      {μ : YoungDiagram // IsSelfConjugateDiagram μ} → Polynomial R :=
    fun p ↦ vTuple p.1 * vMid p.2
  have hfinRight : ∀ n, Finite {p : (Fin ((t - 1) / 2) → YoungDiagram) ×
      {μ : YoungDiagram // IsSelfConjugateDiagram μ} // wRight p = n} :=
    finite_prod_add_weight hfinTuple hfinMid
  let tupleSeries : (Polynomial R)⟦X⟧ :=
    PowerSeries.expand (2 * t) h2t
      (PowerSeries.map (Polynomial.compRingHom ((Polynomial.X : Polynomial R) ^ 2))
        (partitionHookSeries R 1)) ^ ((t - 1) / 2)
  let rightSeries : (Polynomial R)⟦X⟧ :=
    tupleSeries * PowerSeries.expand t ht0 (scHookSeries R 1)
  have hright : rightSeries = PowerSeries.mk fun n ↦
      ∑ᶠ p : {p : (Fin ((t - 1) / 2) → YoungDiagram) ×
          {μ : YoungDiagram // IsSelfConjugateDiagram μ} // wRight p = n}, vRight p.1 := by
    symm
    refine powerSeries_eq_mul_of_equiv
      (e := Equiv.refl _)
      (wA := wRight) (wB := wTuple) (wC := wMid)
      (vA := vRight) (vB := vTuple) (vC := vMid)
      hfinTuple hfinMid (fun _ ↦ rfl) (fun _ ↦ rfl)
      _ tupleSeries (PowerSeries.expand t ht0 (scHookSeries R 1))
      (fun n ↦ PowerSeries.coeff_mk n _)
      (fun n ↦ by
        dsimp only [tupleSeries]
        rw [← map_pow]
        refine coeff_expand_eq_finsum_mul_weight h2t
          (fun ν : Fin ((t - 1) / 2) → YoungDiagram ↦ ∑ i : Fin ((t - 1) / 2), (ν i).card)
          vTuple
          ((PowerSeries.map (Polynomial.compRingHom ((Polynomial.X : Polynomial R) ^ 2))
            (partitionHookSeries R 1)) ^ ((t - 1) / 2)) (fun m ↦ ?_) n
        exact coeff_pow_eq_finsum_fin_tuple YoungDiagram.card
          (fun μ : YoungDiagram ↦ (Polynomial.X : Polynomial R) ^ (2 * μ.hookCount 1)) hfinYD
          (PowerSeries.map (Polynomial.compRingHom ((Polynomial.X : Polynomial R) ^ 2))
            (partitionHookSeries R 1)) (fun k ↦ by
            rw [coeff_map_compRingHom_sq_partitionHookSeries_one,
              finsum_youngDiagram_eq_sum_partition
                (fun μ : YoungDiagram ↦ (Polynomial.X : Polynomial R) ^ (2 * μ.hookCount 1)) k]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Nat.Partition.hookCount_def]) ((t - 1) / 2) m)
      (fun n ↦ coeff_expand_eq_finsum_mul_weight ht0
        (fun τ : {μ : YoungDiagram // IsSelfConjugateDiagram μ} ↦ τ.1.card)
        vMid (scHookSeries R 1) (fun m ↦ by
          rw [coeff_scHookSeries,
            finsum_selfConjDiagram_eq_sum
              (fun μ : YoungDiagram ↦ (Polynomial.X : Polynomial R) ^ (μ.hookCount 1)) m]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Nat.Partition.hookCount_def]) n)
  rw [mul_assoc]
  refine powerSeries_eq_mul_of_equiv
    (e := selfConjLittlewoodEquivOdd t hodd)
    (wA := fun μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ} ↦ μ.1.card)
    (wB := fun ω : {ω : YoungDiagram // IsSelfConjugateDiagram ω ∧ ω.IsCore t} ↦ ω.1.card)
    (wC := wRight)
    (vA := fun μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ} ↦
      (Polynomial.X : Polynomial R) ^ (μ.1.hookCount t))
    (vB := fun _ ↦ (1 : Polynomial R))
    (vC := vRight)
    (finite_selfConjCore_fiber' t) hfinRight
    (fun μ ↦ by
      have h := card_selfConjLittlewoodEquivOdd t hodd μ
      dsimp only [wRight, wTuple, wMid]
      omega)
    (fun μ ↦ by
      dsimp only [vRight, vTuple, vMid]
      rw [one_mul, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← pow_add]
      have h := hookCount_selfConjLittlewoodEquivOdd t hodd μ 1
      rw [mul_one] at h
      rw [h])
    (scHookSeries R t) (PowerSeries.map Polynomial.C (ascSeries R t)) rightSeries
    (fun n ↦ by
      rw [coeff_scHookSeries,
        finsum_selfConjDiagram_eq_sum
          (fun μ : YoungDiagram ↦ (Polynomial.X : Polynomial R) ^ (μ.hookCount t)) n]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Nat.Partition.hookCount_def])
    (fun n ↦ by rw [coeff_map, coeff_ascSeries, finsum_selfConjCore_one, map_natCast])
    (fun n ↦ by rw [hright, PowerSeries.coeff_mk])

/-- Bivariate $t$-hook generating series for self-conjugate partitions when $t$ is odd
(`scSeries` form). -/
theorem scHookSeries_odd (R : Type*) [CommRing R] {t : ℕ} (hodd : Odd t) :
    scHookSeries R t =
      PowerSeries.map Polynomial.C (scSeries R) *
        PowerSeries.expand t (by obtain ⟨k, rfl⟩ := hodd; omega) (hStarSeries R) *
        qPochInf (PowerSeries.C (1 - (Polynomial.X : Polynomial R) ^ 2) *
          PowerSeries.X ^ (2 * t)) (PowerSeries.X ^ (2 * t)) ^ ((t - 1) / 2) := by
  have ht : 1 ≤ t := by obtain ⟨k, rfl⟩ := hodd; omega
  have ht0 : t ≠ 0 := by omega
  have h2t : 2 * t ≠ 0 := by omega
  rw [scHookSeries_eq_ascSeries_mul_odd R hodd, scHookSeries_one_eq_scSeries_mul_hStarSeries R,
    map_mul, ← map_expand' Polynomial.C ht0 (scSeries R)]
  have hcore :
      PowerSeries.map Polynomial.C (ascSeries R t) *
        PowerSeries.map Polynomial.C (PowerSeries.expand t ht0 (scSeries R)) =
      PowerSeries.map Polynomial.C (scSeries R) *
        qPochInf ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ (2 * t))
          ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ (2 * t)) ^ ((t - 1) / 2) := by
    rw [← map_mul, ascSeries_odd_mul_scSeries R hodd, map_mul, map_pow, map_qPochInf, map_pow,
      map_X]
  calc PowerSeries.map Polynomial.C (ascSeries R t) *
        PowerSeries.expand (2 * t) h2t
          (PowerSeries.map (Polynomial.compRingHom ((Polynomial.X : Polynomial R) ^ 2))
            (partitionHookSeries R 1)) ^ ((t - 1) / 2) *
        (PowerSeries.map Polynomial.C (PowerSeries.expand t ht0 (scSeries R)) *
          PowerSeries.expand t ht0 (hStarSeries R))
      = (PowerSeries.map Polynomial.C (ascSeries R t) *
          PowerSeries.map Polynomial.C (PowerSeries.expand t ht0 (scSeries R))) *
        PowerSeries.expand t ht0 (hStarSeries R) *
        PowerSeries.expand (2 * t) h2t
          (PowerSeries.map (Polynomial.compRingHom ((Polynomial.X : Polynomial R) ^ 2))
            (partitionHookSeries R 1)) ^ ((t - 1) / 2) := by ring
    _ = PowerSeries.map Polynomial.C (scSeries R) *
        PowerSeries.expand t ht0 (hStarSeries R) *
        (PowerSeries.expand (2 * t) h2t
          (PowerSeries.map (Polynomial.compRingHom ((Polynomial.X : Polynomial R) ^ 2))
            (partitionHookSeries R 1)) *
          qPochInf ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ (2 * t))
            ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ (2 * t))) ^ ((t - 1) / 2) := by
        rw [hcore, mul_pow]; ring
    _ = PowerSeries.map Polynomial.C (scSeries R) *
        PowerSeries.expand t ht0 (hStarSeries R) *
        qPochInf (PowerSeries.C (1 - (Polynomial.X : Polynomial R) ^ 2) *
          PowerSeries.X ^ (2 * t)) (PowerSeries.X ^ (2 * t)) ^ ((t - 1) / 2) := by
        rw [expand_map_sq_partitionHookSeries_one_mul_qPochInf R ht]

/-- Bivariate $t$-hook generating series for self-conjugate partitions when $t$ is odd
($q$-Pochhammer form). -/
theorem scHookSeries_odd_qPochInf (R : Type*) [CommRing R] {t : ℕ} (hodd : Odd t) :
    scHookSeries R t =
      qPochInf (-PowerSeries.X : (Polynomial R)⟦X⟧) (PowerSeries.X ^ 2) *
        PowerSeries.expand t (by obtain ⟨k, rfl⟩ := hodd; omega) (hStarSeries R) *
        qPochInf (PowerSeries.C (1 - (Polynomial.X : Polynomial R) ^ 2) *
          PowerSeries.X ^ (2 * t)) (PowerSeries.X ^ (2 * t)) ^ ((t - 1) / 2) := by
  rw [scHookSeries_odd R hodd, map_scSeries, scSeries_eq_qPochInf]

/-- Evaluated $t$-hook generating series for self-conjugate partitions at any scalar `x : R` when
$t$ is odd. -/
theorem scHookSeriesEval_odd (R : Type*) [CommRing R] {t : ℕ} (hodd : Odd t) (x : R) :
    scHookSeriesEval R t x =
      qPochInf (-PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2) *
        PowerSeries.expand t (by obtain ⟨k, rfl⟩ := hodd; omega) (hStarSeriesEval R x) *
        qPochInf (PowerSeries.C (1 - x ^ 2) * PowerSeries.X ^ (2 * t))
          (PowerSeries.X ^ (2 * t)) ^ ((t - 1) / 2) := by
  have ht0 : t ≠ 0 := by obtain ⟨k, rfl⟩ := hodd; omega
  have h := congrArg (PowerSeries.map (Polynomial.evalRingHom x))
    (scHookSeries_odd_qPochInf R hodd)
  simpa only [← scHookSeriesEval_def, map_mul, map_pow, map_qPochInf, map_neg, map_X, map_C,
    map_expand' (Polynomial.evalRingHom x) ht0 (hStarSeries R), ← hStarSeriesEval_def,
    Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X] using h

end VitalTheorem

/-! ### Formal differentiation of `scHookSeries` and `hStarSeries` at $x = 1$ -/

section FormalDifferentiation

/-- Ordinary generating series $\sum_{n \ge 1} a_t^\star(n) q^n$ in `R⟦X⟧` counting total
size-$t$ hooks across self-conjugate partitions. -/
noncomputable def aStarSeries (R : Type*) [Semiring R] (t : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (aStar t n : R)

/-- Definitional formula for `aStarSeries`. -/
theorem aStarSeries_def (R : Type*) [Semiring R] (t : ℕ) :
    aStarSeries R t = PowerSeries.mk fun n ↦ (aStar t n : R) := by rfl

@[simp, grind =]
theorem coeff_aStarSeries (R : Type*) [Semiring R] (t n : ℕ) :
    (aStarSeries R t).coeff n = (aStar t n : R) := by
  rw [aStarSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_aStarSeries (R : Type*) [Semiring R] (t : ℕ) :
    (aStarSeries R t).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_aStarSeries, aStar_zero_right, Nat.cast_zero]

@[simp]
theorem map_aStarSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (t : ℕ) :
    PowerSeries.map φ (aStarSeries R t) = aStarSeries S t :=
  PowerSeries.ext fun _ ↦ by simp

/-- Formal $\partial_x|_{x = 1}$ derivative of `scHookSeries R t` equals `aStarSeries R t`. -/
theorem evalDerivOne_scHookSeries (R : Type*) [CommRing R] (t : ℕ) :
    evalDerivOne R (scHookSeries R t) = aStarSeries R t := by
  ext n
  rw [coeff_evalDerivOne, coeff_scHookSeries, coeff_aStarSeries, aStar_def, map_sum,
    ← Polynomial.coe_evalRingHom, map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Polynomial.derivative_pow]

/-- Evaluation of $H^\star(x; q)$ at $x = 1$ equals `1`. -/
theorem evalOne_hStarSeries (R : Type*) [CommRing R] :
    evalOne R (hStarSeries R) = 1 := by
  have h := congrArg (evalOne R) (scHookSeries_one_eq_scSeries_mul_hStarSeries R)
  have h1 : evalOne R (scHookSeries R 1) = scSeries R := by
    rw [evalOne_def, ← scHookSeriesEval_def, scHookSeriesEval_one_right]
  rw [h1, map_mul, evalOne_map_C] at h
  refine (isUnit_scSeries R).mul_left_cancel ?_
  rw [mul_one, ← h]

/-- Formal $\partial_x|_{x = 1}$ derivative of $H^\star(x; q)$:
`X / (1 + X)^2 + X^2 / (1 - X^2)`. -/
theorem evalDerivOne_hStarSeries (R : Type*) [CommRing R] :
    evalDerivOne R (hStarSeries R) =
      PowerSeries.X * PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1 +
        PowerSeries.X ^ 2 * PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2) 1 := by
  have hdiff := congrArg (evalDerivOne R) (C_polyX_mul_hStarSeries R)
  rw [evalDerivOne_mul, evalDerivOne_C_polyX, evalOne_hStarSeries, evalOne_C_polyX, mul_one,
    one_mul, map_add, evalDerivOne_mul, evalDerivOne_C, evalOne_C, evalOne_hStarSum1_one_sub_sq,
    evalDerivOne_hStarSum2_one_sub_sq] at hdiff
  have hd1 : (Polynomial.derivative ((Polynomial.X : Polynomial R) - 1)).eval 1 = 1 := by simp
  have he1 : ((Polynomial.X : Polynomial R) - 1).eval 1 = 0 := by simp
  rw [hd1, he1, map_one, map_zero, one_mul, zero_mul, add_zero] at hdiff
  have hcc1 : constantCoeff (1 + (PowerSeries.X : R⟦X⟧)) = 1 := by simp
  have hcc2 : constantCoeff ((1 + (PowerSeries.X : R⟦X⟧)) ^ 2) = 1 := by simp
  have hcc3 : constantCoeff (1 - (PowerSeries.X : R⟦X⟧) ^ 2) = 1 := by simp
  have hcc4 : constantCoeff ((1 - (PowerSeries.X : R⟦X⟧) ^ 2) * (1 + PowerSeries.X)) = 1 := by
    simp
  have hu : IsUnit ((1 - (PowerSeries.X : R⟦X⟧) ^ 2) * (1 + PowerSeries.X)) :=
    isUnit_iff_constantCoeff.mpr (hcc4 ▸ isUnit_one)
  refine hu.mul_left_cancel ?_
  have hmul : (1 - (PowerSeries.X : R⟦X⟧) ^ 2) * (1 + PowerSeries.X) *
      (1 + evalDerivOne R (hStarSeries R)) =
      (1 - PowerSeries.X ^ 2) + 2 * PowerSeries.X := by
    rw [hdiff, mul_add ((1 - (PowerSeries.X : R⟦X⟧) ^ 2) * (1 + PowerSeries.X))]
    have h1 : (1 - (PowerSeries.X : R⟦X⟧) ^ 2) * (1 + PowerSeries.X) *
        PowerSeries.invOfUnit (1 + PowerSeries.X) 1 = 1 - PowerSeries.X ^ 2 := by
      rw [mul_assoc, mul_invOfUnit _ 1 hcc1, mul_one]
    have h2 : (1 - (PowerSeries.X : R⟦X⟧) ^ 2) * (1 + PowerSeries.X) *
        (2 * PowerSeries.X *
          PowerSeries.invOfUnit ((1 - PowerSeries.X ^ 2) * (1 + PowerSeries.X)) 1) =
        2 * PowerSeries.X := by
      rw [mul_left_comm _ (2 * PowerSeries.X), mul_invOfUnit _ 1 hcc4, mul_one]
    rw [h1, h2]
  have hfac : (1 - (PowerSeries.X : R⟦X⟧) ^ 2) * (1 + PowerSeries.X) =
      (1 - PowerSeries.X) * (1 + PowerSeries.X) ^ 2 := by ring
  have h3 : (1 - (PowerSeries.X : R⟦X⟧) ^ 2) * (1 + PowerSeries.X) *
      (PowerSeries.X * PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1) =
      PowerSeries.X * (1 - PowerSeries.X) := by
    rw [hfac, mul_left_comm _ PowerSeries.X, mul_assoc (1 - PowerSeries.X),
      mul_invOfUnit _ 1 hcc2, mul_one, mul_comm]
  have h4 : (1 - (PowerSeries.X : R⟦X⟧) ^ 2) * (1 + PowerSeries.X) *
      (PowerSeries.X ^ 2 * PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2) 1) =
      PowerSeries.X ^ 2 * (1 + PowerSeries.X) := by
    rw [mul_comm (1 - (PowerSeries.X : R⟦X⟧) ^ 2), mul_left_comm _ (PowerSeries.X ^ 2),
      mul_assoc (1 + PowerSeries.X), mul_invOfUnit _ 1 hcc3, mul_one, mul_comm]
  rw [mul_add ((1 - (PowerSeries.X : R⟦X⟧) ^ 2) * (1 + PowerSeries.X)), h3, h4]
  linear_combination hmul

end FormalDifferentiation

/-! ### Exact generating series and explicit formulas for $a_t^\star(n)$ -/

section ExactFormula

/-- Generating series for $a_t^\star(n)$ when $t \ge 1$ is even (explicit quotient form). -/
theorem aStarSeries_even (R : Type*) [CommRing R] {t : ℕ} (ht : 1 ≤ t) (heven : Even t) :
    aStarSeries R t =
      PowerSeries.C (t : R) *
        (PowerSeries.X ^ (2 * t) * qPochInf (-PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2) *
          PowerSeries.invOfUnit (1 - PowerSeries.X ^ (2 * t)) 1) := by
  have h2t : 1 ≤ 2 * t := by omega
  have ht_eq : t / 2 * 2 = t := by obtain ⟨k, rfl⟩ := heven; omega
  have h := congrArg (evalDerivOne R) (scHookSeries_even R ht heven)
  rw [evalDerivOne_scHookSeries, evalDerivOne_mul, evalDerivOne_map_C, zero_mul, zero_add,
    evalOne_map_C, evalDerivOne_pow, evalOne_qPochInf_one_sub_sq, one_pow, mul_one,
    evalDerivOne_qPochInf_one_sub_sq h2t, scSeries_eq_qPochInf] at h
  have hcast : ((t / 2 : ℕ) : R⟦X⟧) * 2 = PowerSeries.C (t : R) := by
    rw [← map_natCast PowerSeries.C (t / 2), ← map_ofNat PowerSeries.C 2, ← map_mul]
    exact congrArg PowerSeries.C (by simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) ht_eq)
  calc aStarSeries R t
      = ((t / 2 : ℕ) : R⟦X⟧) * 2 *
          (PowerSeries.X ^ (2 * t) * qPochInf (-PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2) *
            PowerSeries.invOfUnit (1 - PowerSeries.X ^ (2 * t)) 1) := by
        rw [h]; ring
    _ = PowerSeries.C (t : R) *
          (PowerSeries.X ^ (2 * t) * qPochInf (-PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2) *
            PowerSeries.invOfUnit (1 - PowerSeries.X ^ (2 * t)) 1) := by
        rw [hcast]

/-- Generating series for $a_t^\star(n)$ when $t \ge 1$ is even (denominator-free form). -/
theorem aStarSeries_even_mul (R : Type*) [CommRing R] {t : ℕ} (ht : 1 ≤ t) (heven : Even t) :
    aStarSeries R t * (1 - PowerSeries.X ^ (2 * t)) =
      PowerSeries.C (t : R) *
        (PowerSeries.X ^ (2 * t) * qPochInf (-PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2)) := by
  have h2t : 2 * t ≠ 0 := by omega
  have hcc : constantCoeff (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) = 1 := by simp [h2t]
  rw [aStarSeries_even R ht heven, mul_assoc, mul_assoc, mul_comm (invOfUnit _ 1),
    mul_invOfUnit _ 1 hcc, mul_one]

/-- Exact formula for $a_t^\star(n)$ in terms of $sc$ when $t \ge 1$ is even. -/
theorem aStar_even_eq_sum_sc {t : ℕ} (ht : 1 ≤ t) (heven : Even t) (n : ℕ) :
    aStar t n = t * ∑ j ∈ Finset.Icc 1 (n / (2 * t)), sc (n - 2 * t * j) := by
  have h := congrArg (PowerSeries.coeff n) (aStarSeries_even ℤ ht heven)
  rw [coeff_aStarSeries, coeff_C_mul, qPochInf_neg_X_sq_eq_scSeries,
    mul_right_comm (PowerSeries.X ^ (2 * t)),
    coeff_X_pow_mul_invOfUnit_one_sub_X_pow (scSeries ℤ) (by omega) n] at h
  simp only [coeff_scSeries] at h
  exact Int.ofNat.inj (by simpa [Nat.cast_mul, Nat.cast_sum] using h)

/-- Exact formula for $a_t^\star(n)$ in terms of $q^\star$ when $t \ge 1$ is even. -/
theorem aStar_even_eq_sum_qStar {t : ℕ} (ht : 1 ≤ t) (heven : Even t) (n : ℕ) :
    aStar t n = t * ∑ j ∈ Finset.Icc 1 (n / (2 * t)), qStar (n - 2 * t * j) := by
  rw [aStar_even_eq_sum_sc ht heven n]
  simp_rw [sc_eq_qStar]

/-- Generating series for $a_t^\star(n)$ when $t$ is odd (split partial-fraction form). -/
theorem aStarSeries_odd_split (R : Type*) [CommRing R] {t : ℕ} (hodd : Odd t) :
    aStarSeries R t =
      (PowerSeries.X ^ t * PowerSeries.invOfUnit ((1 + PowerSeries.X ^ t) ^ 2) 1 +
        PowerSeries.C (t : R) *
          (PowerSeries.X ^ (2 * t) * PowerSeries.invOfUnit (1 - PowerSeries.X ^ (2 * t)) 1)) *
        scSeries R := by
  have ht : 1 ≤ t := by obtain ⟨k, rfl⟩ := hodd; omega
  have ht0 : t ≠ 0 := by omega
  have h2t : 1 ≤ 2 * t := by omega
  have htm1 : 1 + (t - 1) / 2 * 2 = t := by obtain ⟨k, rfl⟩ := hodd; omega
  have h := congrArg (evalDerivOne R) (scHookSeries_odd R hodd)
  rw [evalDerivOne_scHookSeries, evalDerivOne_mul, evalDerivOne_mul, evalDerivOne_map_C, zero_mul,
    zero_add, evalOne_map_C, map_mul, evalOne_map_C, evalOne_expand ht0, evalOne_hStarSeries,
    map_one, mul_one, map_pow, evalOne_qPochInf_one_sub_sq, one_pow, mul_one, evalDerivOne_expand,
    evalDerivOne_hStarSeries, evalDerivOne_pow, evalOne_qPochInf_one_sub_sq, one_pow, mul_one,
    evalDerivOne_qPochInf_one_sub_sq h2t] at h
  have hexp : PowerSeries.expand t ht0
      ((PowerSeries.X : R⟦X⟧) * PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1 +
        PowerSeries.X ^ 2 * PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2) 1) =
      PowerSeries.X ^ t * PowerSeries.invOfUnit ((1 + PowerSeries.X ^ t) ^ 2) 1 +
        PowerSeries.X ^ (2 * t) * PowerSeries.invOfUnit (1 - PowerSeries.X ^ (2 * t)) 1 := by
    rw [map_add, map_mul, map_mul, map_pow, expand_X,
      expand_invOfUnit' ht0 (f := (1 + (PowerSeries.X : R⟦X⟧)) ^ 2) (by simp),
      expand_invOfUnit' ht0 (f := 1 - (PowerSeries.X : R⟦X⟧) ^ 2) (by simp),
      map_pow, map_add, map_sub, map_one, map_pow, expand_X, ← pow_mul, mul_comm t 2]
  rw [hexp] at h
  have hcast : (1 : R⟦X⟧) + (((t - 1) / 2 : ℕ) : R⟦X⟧) * 2 = PowerSeries.C (t : R) := by
    rw [← map_one PowerSeries.C, ← map_natCast PowerSeries.C ((t - 1) / 2),
      ← map_ofNat PowerSeries.C 2, ← map_mul, ← map_add]
    exact congrArg PowerSeries.C
      (by simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) htm1)
  rw [h]
  calc scSeries R *
        (PowerSeries.X ^ t * PowerSeries.invOfUnit ((1 + PowerSeries.X ^ t) ^ 2) 1 +
          PowerSeries.X ^ (2 * t) * PowerSeries.invOfUnit (1 - PowerSeries.X ^ (2 * t)) 1) +
      scSeries R *
        ((((t - 1) / 2 : ℕ) : R⟦X⟧) *
          (2 * PowerSeries.X ^ (2 * t) * PowerSeries.invOfUnit (1 - PowerSeries.X ^ (2 * t)) 1))
      = (PowerSeries.X ^ t * PowerSeries.invOfUnit ((1 + PowerSeries.X ^ t) ^ 2) 1 +
          (1 + (((t - 1) / 2 : ℕ) : R⟦X⟧) * 2) *
            (PowerSeries.X ^ (2 * t) *
              PowerSeries.invOfUnit (1 - PowerSeries.X ^ (2 * t)) 1)) * scSeries R := by ring
    _ = (PowerSeries.X ^ t * PowerSeries.invOfUnit ((1 + PowerSeries.X ^ t) ^ 2) 1 +
          PowerSeries.C (t : R) *
            (PowerSeries.X ^ (2 * t) *
              PowerSeries.invOfUnit (1 - PowerSeries.X ^ (2 * t)) 1)) * scSeries R := by
        rw [hcast]

/-- Generating series for $a_t^\star(n)$ when $t$ is odd (denominator-free form). -/
theorem aStarSeries_odd_mul (R : Type*) [CommRing R] {t : ℕ} (hodd : Odd t) :
    aStarSeries R t * ((1 - PowerSeries.X ^ (2 * t)) * (1 + PowerSeries.X ^ t)) =
      PowerSeries.X ^ t *
        (1 + PowerSeries.C ((t - 1 : ℕ) : R) * PowerSeries.X ^ t +
          PowerSeries.C (t : R) * PowerSeries.X ^ (2 * t)) *
        qPochInf (-PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2) := by
  have ht : 1 ≤ t := by obtain ⟨k, rfl⟩ := hodd; omega
  have ht0 : t ≠ 0 := by omega
  have h2t : 2 * t ≠ 0 := by omega
  have hcc1 : constantCoeff ((1 + (PowerSeries.X : R⟦X⟧) ^ t) ^ 2) = 1 := by simp [ht0]
  have hcc2 : constantCoeff (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) = 1 := by simp [h2t]
  have hsq : (PowerSeries.X : R⟦X⟧) ^ (2 * t) = PowerSeries.X ^ t * PowerSeries.X ^ t := by
    rw [← pow_add, two_mul]
  have hfac : (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * (1 + PowerSeries.X ^ t) =
      (1 - PowerSeries.X ^ t) * (1 + PowerSeries.X ^ t) ^ 2 := by
    rw [hsq]; ring
  have h1 : (PowerSeries.X : R⟦X⟧) ^ t *
      PowerSeries.invOfUnit ((1 + PowerSeries.X ^ t) ^ 2) 1 *
      ((1 - PowerSeries.X ^ (2 * t)) * (1 + PowerSeries.X ^ t)) =
      PowerSeries.X ^ t * (1 - PowerSeries.X ^ t) := by
    rw [hfac, show (PowerSeries.X : R⟦X⟧) ^ t *
        PowerSeries.invOfUnit ((1 + PowerSeries.X ^ t) ^ 2) 1 *
        ((1 - PowerSeries.X ^ t) * (1 + PowerSeries.X ^ t) ^ 2) =
      PowerSeries.X ^ t * (1 - PowerSeries.X ^ t) *
        ((1 + PowerSeries.X ^ t) ^ 2 *
          PowerSeries.invOfUnit ((1 + PowerSeries.X ^ t) ^ 2) 1) by ring,
      mul_invOfUnit _ 1 hcc1, mul_one]
  have h2 : PowerSeries.C (t : R) *
      (PowerSeries.X ^ (2 * t) * PowerSeries.invOfUnit (1 - PowerSeries.X ^ (2 * t)) 1) *
      ((1 - PowerSeries.X ^ (2 * t)) * (1 + PowerSeries.X ^ t)) =
      PowerSeries.C (t : R) * PowerSeries.X ^ (2 * t) * (1 + PowerSeries.X ^ t) := by
    rw [show PowerSeries.C (t : R) *
        (PowerSeries.X ^ (2 * t) * PowerSeries.invOfUnit (1 - PowerSeries.X ^ (2 * t)) 1) *
        ((1 - PowerSeries.X ^ (2 * t)) * (1 + PowerSeries.X ^ t)) =
      PowerSeries.C (t : R) * PowerSeries.X ^ (2 * t) * (1 + PowerSeries.X ^ t) *
        ((1 - PowerSeries.X ^ (2 * t)) *
          PowerSeries.invOfUnit (1 - PowerSeries.X ^ (2 * t)) 1) by ring,
      mul_invOfUnit _ 1 hcc2, mul_one]
  have htm1 : PowerSeries.C ((t - 1 : ℕ) : R) = PowerSeries.C (t : R) - 1 := by
    rw [← map_one PowerSeries.C, ← map_sub]
    congr 1
    have hadd : ((t - 1 : ℕ) : R) + 1 = (t : R) := by
      simpa [Nat.cast_add] using congrArg (Nat.cast : ℕ → R) (Nat.sub_add_cancel ht)
    linear_combination hadd
  rw [aStarSeries_odd_split R hodd, scSeries_eq_qPochInf, mul_right_comm, add_mul, h1, h2, htm1,
    hsq]
  ring

/-- Generating series for $a_t^\star(n)$ when $t$ is odd (explicit quotient form). -/
theorem aStarSeries_odd (R : Type*) [CommRing R] {t : ℕ} (hodd : Odd t) :
    aStarSeries R t =
      PowerSeries.X ^ t *
        (1 + PowerSeries.C ((t - 1 : ℕ) : R) * PowerSeries.X ^ t +
          PowerSeries.C (t : R) * PowerSeries.X ^ (2 * t)) *
        PowerSeries.invOfUnit ((1 - PowerSeries.X ^ (2 * t)) * (1 + PowerSeries.X ^ t)) 1 *
        qPochInf (-PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2) := by
  have ht0 : t ≠ 0 := by obtain ⟨k, rfl⟩ := hodd; omega
  have h2t : 2 * t ≠ 0 := by omega
  have hcc : constantCoeff ((1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * (1 + PowerSeries.X ^ t)) =
      1 := by simp [ht0, h2t]
  have h := congrArg
    (· * PowerSeries.invOfUnit ((1 - PowerSeries.X ^ (2 * t)) * (1 + PowerSeries.X ^ t)) 1)
    (aStarSeries_odd_mul R hodd)
  rw [mul_assoc (aStarSeries R t), mul_invOfUnit _ 1 hcc, mul_one] at h
  rw [h]
  ring

/-- Exact formula for $a_t^\star(n)$ in terms of $sc$ when $t$ is odd (split-sum form). -/
theorem aStar_odd_eq_sum_sc {t : ℕ} (hodd : Odd t) (n : ℕ) :
    (aStar t n : ℤ) =
      ∑ j ∈ Finset.Icc 1 (n / t), (-1 : ℤ) ^ (j - 1) * (j : ℤ) * (sc (n - t * j) : ℤ) +
        ∑ j ∈ Finset.Icc 1 (n / (2 * t)), (t : ℤ) * (sc (n - 2 * t * j) : ℤ) := by
  have ht : 1 ≤ t := by obtain ⟨k, rfl⟩ := hodd; omega
  have h := congrArg (PowerSeries.coeff n) (aStarSeries_odd_split ℤ hodd)
  rw [coeff_aStarSeries, add_mul, map_add,
    coeff_X_pow_mul_invOfUnit_one_add_X_pow_sq (scSeries ℤ) ht n, mul_assoc (PowerSeries.C (t : ℤ)),
    coeff_C_mul, coeff_X_pow_mul_invOfUnit_one_sub_X_pow (scSeries ℤ) (by omega) n,
    Finset.mul_sum] at h
  simpa only [coeff_scSeries] using h

/-- Exact formula for $a_t^\star(n)$ in terms of $q^\star$ when $t$ is odd (split-sum form). -/
theorem aStar_odd_eq_sum_qStar {t : ℕ} (hodd : Odd t) (n : ℕ) :
    (aStar t n : ℤ) =
      ∑ j ∈ Finset.Icc 1 (n / t), (-1 : ℤ) ^ (j - 1) * (j : ℤ) * (qStar (n - t * j) : ℤ) +
        ∑ j ∈ Finset.Icc 1 (n / (2 * t)), (t : ℤ) * (qStar (n - 2 * t * j) : ℤ) := by
  rw [aStar_odd_eq_sum_sc hodd n]
  simp_rw [sc_eq_qStar]

/-- Exact formula for $a_t^\star(n)$ in terms of $sc$ when $t$ is odd (single-sum form). -/
theorem aStar_odd_eq_single_sum_sc {t : ℕ} (hodd : Odd t) (n : ℕ) :
    (aStar t n : ℤ) =
      ∑ j ∈ Finset.Icc 1 (n / t),
        ((-1 : ℤ) ^ (j - 1) * (j : ℤ) * (sc (n - t * j) : ℤ) +
          if 2 * t * j ≤ n then (t : ℤ) * (sc (n - 2 * t * j) : ℤ) else 0) := by
  have ht : 0 < t := by obtain ⟨k, rfl⟩ := hodd; omega
  have h2t : 0 < 2 * t := by omega
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, aStar_odd_eq_sum_sc hodd n]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro ⟨h1, h2⟩
    have hmul : 2 * t * j ≤ n := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le h2t).mp h2
    have hmul' : t * j ≤ n := by nlinarith
    exact ⟨⟨h1, (Nat.le_div_iff_mul_le ht).mpr (by rw [mul_comm]; exact hmul')⟩, hmul⟩
  · intro ⟨⟨h1, _⟩, hmul⟩
    exact ⟨h1, (Nat.le_div_iff_mul_le h2t).mpr (by rw [mul_comm]; exact hmul)⟩

/-- Exact formula for $a_t^\star(n)$ in terms of $q^\star$ when $t$ is odd (single-sum form). -/
theorem aStar_odd_eq_single_sum_qStar {t : ℕ} (hodd : Odd t) (n : ℕ) :
    (aStar t n : ℤ) =
      ∑ j ∈ Finset.Icc 1 (n / t),
        ((-1 : ℤ) ^ (j - 1) * (j : ℤ) * (qStar (n - t * j) : ℤ) +
          if 2 * t * j ≤ n then (t : ℤ) * (qStar (n - 2 * t * j) : ℤ) else 0) := by
  rw [aStar_odd_eq_single_sum_sc hodd n]
  simp_rw [sc_eq_qStar]

end ExactFormula

/-! ### BBCFW Conjecture and divisibility corollary -/

section BBCFW

/-- The Ballantine–Burson–Craig–Folsom–Wen (BBCFW) divisibility conjecture:
$a_{2m}^\star(n) \equiv 0 \pmod{2m}$ for all $n \ge 0$ and $m \ge 1$. -/
def BBCFWConjecture : Prop :=
  ∀ (n : ℕ) {m : ℕ}, 1 ≤ m → aStar (2 * m) n ≡ 0 [MOD 2 * m]

@[simp]
theorem bbcfwConjecture_iff :
    BBCFWConjecture ↔ ∀ (n : ℕ) {m : ℕ}, 1 ≤ m → aStar (2 * m) n ≡ 0 [MOD 2 * m] :=
  Iff.rfl

/-- Divisibility form of the BBCFW conjecture: `2 * m ∣ aStar (2 * m) n` for all `m ≥ 1`. -/
theorem bbcfw_conjecture (n : ℕ) {m : ℕ} (hm : 1 ≤ m) : 2 * m ∣ aStar (2 * m) n := by
  rw [aStar_even_eq_sum_sc (t := 2 * m) (by omega) ⟨m, by omega⟩ n]
  exact dvd_mul_right _ _

/-- Congruence form of the BBCFW conjecture: `aStar (2 * m) n ≡ 0 [MOD 2 * m]` for all `m ≥ 1`. -/
theorem bbcfw_conjecture_modEq (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    aStar (2 * m) n ≡ 0 [MOD 2 * m] :=
  Nat.modEq_zero_iff_dvd.mpr (bbcfw_conjecture n hm)

/-- The BBCFW conjecture holds. -/
theorem bbcfwConjecture_holds : BBCFWConjecture :=
  fun n _ hm ↦ bbcfw_conjecture_modEq n hm

end BBCFW

end Papers.arxiv_2312_02933

end
