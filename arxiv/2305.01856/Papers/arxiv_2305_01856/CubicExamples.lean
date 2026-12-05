module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Prime Power Residue and
   Linear Coverings of Vector Space over $\mathbb{F}_{q}$", arXiv:2305.01856,
   https://arxiv.org/abs/2305.01856, DOI: https://doi.org/10.1016/j.ffa.2023.102199. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01856.MainTheorem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cubic Power-Residue Set Families via Hyperplane Coverings

This module formalizes the concrete cubic (`q = 3`) family of finite integer sets constructed from
a linear hyperplane covering of `Fin 2 → ZMod 3`, together with its multiplicative scaling family of
cardinality `15` and the concrete instantiation at `(p₁, p₂) = (2, 5)`. It also provides the
shared prime-power factorization helpers used by both cubic and quintic families.

## Main declarations

* `Papers.arxiv_2305_01856.cubicBaseTuple`, `Papers.arxiv_2305_01856.cubicBaseSet`,
  `Papers.arxiv_2305_01856.cubicExponentMatrix`,
  `Papers.arxiv_2305_01856.isLinearCovering_cubicExponentMatrix`,
  `Papers.arxiv_2305_01856.card_cubicBaseSet`,
  `Papers.arxiv_2305_01856.ne_zero_of_mem_cubicBaseSet`,
  `Papers.arxiv_2305_01856.exactPrimePowDvd_cubicBaseTuple`,
  `Papers.arxiv_2305_01856.not_isPower_of_mem_cubicBaseSet`,
  `Papers.arxiv_2305_01856.powFreePrimeFactors_cubicBaseSet`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_cubicBaseSet`,
  `Papers.arxiv_2305_01856.almostEveryPrime_cubicBaseSet`,
  `Papers.arxiv_2305_01856.containsPowModPrime_cubicBaseSet_of_ne`,
  `Papers.arxiv_2305_01856.containsPowModPrime_cubicBaseSet`: for distinct primes `p₁` and `p₂`,
  `{p₁, p₂, p₁ * p₂, p₁ * p₂ ^ 2}` has associated hyperplane family
  `{x₁ = 0, x₂ = 0, x₁ + x₂ = 0, x₁ + 2 x₂ = 0}` covering `Fin 2 → ZMod 3` and contains a cubic
  residue modulo every prime not dividing `3 * p₁ * p₂` (hence modulo almost every prime).
* `Papers.arxiv_2305_01856.cubicScaledTuple`, `Papers.arxiv_2305_01856.cubicScaledSet`,
  `Papers.arxiv_2305_01856.cubicAdditionalSets`,
  `Papers.arxiv_2305_01856.injOn_cubicScaledSet`,
  `Papers.arxiv_2305_01856.card_cubicAdditionalSets`,
  `Papers.arxiv_2305_01856.cubicBaseSet_notMem_cubicAdditionalSets`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_cubicScaledSet`,
  `Papers.arxiv_2305_01856.almostEveryPrime_cubicScaledSet`,
  `Papers.arxiv_2305_01856.biUnion_primeFactors_cubicScaledSet`,
  `Papers.arxiv_2305_01856.powFreePrimeFactors_cubicScaledSet`,
  `Papers.arxiv_2305_01856.associatedHyperplaneSet_cubicScaledTuple`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_of_mem_cubicAdditionalSets`,
  `Papers.arxiv_2305_01856.almostEveryPrime_of_mem_cubicAdditionalSets`,
  `Papers.arxiv_2305_01856.biUnion_primeFactors_of_mem_cubicAdditionalSets`,
  `Papers.arxiv_2305_01856.powFreePrimeFactors_of_mem_cubicAdditionalSets`,
  `Papers.arxiv_2305_01856.associatedHyperplaneSet_of_mem_cubicAdditionalSets`: the `15`
  additional four-element cubic residue sets obtained from `cubicBaseTuple p₁ p₂` by nowhere-zero
  exponent tuples `a ≠ fun _ ↦ 1` in `Fin 4 → ZMod 3`.
* `Papers.arxiv_2305_01856.cubic_example_two_five`: concrete witness at `(p₁, p₂) = (2, 5)`.

## Source correspondence

* `elsarticle-template-num.tex`:
  - Section 1.1 (`\label{introexample}`, lines 188–192) and Section 3.2, item 1 (lines 307–310):
    `cubicBaseTuple`, `cubicBaseSet`, `cubicExponentMatrix`, `isLinearCovering_cubicExponentMatrix`,
    `containsPowModAlmostAllPrimes_cubicBaseSet`, `containsPowModPrime_cubicBaseSet_of_ne`,
    `containsPowModPrime_cubicBaseSet`, `cubic_example_two_five`.
  - Section 3.2, item 2 (lines 311–319): `cubicScaledTuple`, `cubicScaledSet`,
    `cubicAdditionalSets`, `injOn_cubicScaledSet`, `card_cubicAdditionalSets`,
    `containsPowModAlmostAllPrimes_cubicScaledSet`, `biUnion_primeFactors_cubicScaledSet`,
    `associatedHyperplaneSet_cubicScaledTuple`,
    `containsPowModAlmostAllPrimes_of_mem_cubicAdditionalSets`,
    `biUnion_primeFactors_of_mem_cubicAdditionalSets`,
    `associatedHyperplaneSet_of_mem_cubicAdditionalSets`.

## Formalization Notes

* Formalization notes:
  - In Section 1.1 (`\label{introexample}`, line 191) and Section 3.2 (item 1, line 307), the text
    assumes $p_1, p_2 \neq 3$. All conclusions in items 1–2 hold for arbitrary distinct primes
    $p_1, p_2$ without assuming $p_i \neq 3$; the general theorems omit the unneeded $p_i \neq 3$
    hypotheses, while `cubic_example_two_five` instantiates primes satisfying $p_i \neq 3$.
  - In Section 3.2 (item 2, line 311), nonzero elements $a_j \in \mathbb{F}_3 \setminus \{0\}$ act
    as exponents via `ZMod.val` in $\{1, 2\}$, and restricting to $(a_j) \neq (1, \dots, 1)$
    excludes the base set itself, yielding $2^4 - 1 = 15$ distinct additional sets by injectivity
    of $a \mapsto \{b_j^{a_j}\}$ on $(\mathbb{F}_3 \setminus \{0\})^4$.
-/

public section

open PaperLib

namespace Papers.arxiv_2305_01856

/-! ### Shared arithmetic and combinatorial helpers -/

/-- A nonzero element `u : ZMod q` has canonical representative `1 ≤ u.val`. -/
theorem val_pos_of_ne_zero {q : ℕ} [NeZero q] {u : ZMod q} (hu : u ≠ 0) :
    1 ≤ u.val := by
  by_contra! h0
  have hv : u.val = 0 := by omega
  exact hu (by rw [← ZMod.natCast_zmod_val u, hv, Nat.cast_zero])

private lemma eq_of_val_eq {q : ℕ} [NeZero q] {u v : ZMod q} (h : u.val = v.val) : u = v := by
  rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val v, h]

private lemma mem_primeFactors_pow_self {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    p ∈ (p ^ m).primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, dvd_pow_self p hm, pow_ne_zero m hp.ne_zero⟩

/-- If a prime `p` divides `∏ j, b j`, then `p` divides `(b j).natAbs` for some `j`. -/
theorem exists_dvd_natAbs_of_dvd_prod {ι : Type*} [Fintype ι] {p : ℕ} (hp : p.Prime)
    {b : ι → ℤ} (hdvd : (p : ℤ) ∣ ∏ j : ι, b j) :
    ∃ j : ι, p ∣ (b j).natAbs := by
  classical
  have h : ∀ s : Finset ι, p ∣ (∏ j ∈ s, b j).natAbs → ∃ j ∈ s, p ∣ (b j).natAbs := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact fun h1 ↦ absurd h1 hp.not_dvd_one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Int.natAbs_mul]
      intro hmul
      rcases hp.dvd_mul.mp hmul with hpa | hps
      · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
      · rcases ih hps with ⟨j, hj, hpj⟩
        exact ⟨j, Finset.mem_insert_of_mem hj, hpj⟩
  rcases h Finset.univ (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd)) with ⟨j, _, hj⟩
  exact ⟨j, hj⟩

private lemma prod_prime_pow_ne_zero {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (μ : Fin k → ℕ) :
    (∏ i : Fin k, p i ^ μ i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp i).ne_zero

private lemma factorization_prod_prime_pow {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (μ : Fin k → ℕ) (r : ℕ) :
    (∏ i' : Fin k, p i' ^ μ i').factorization r =
      ∑ i' : Fin k, if p i' = r then μ i' else 0 := by
  have hsum_apply : (∑ i' : Fin k, (p i' ^ μ i').factorization) r =
      ∑ i' : Fin k, (p i' ^ μ i').factorization r := by
    classical
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  rw [Nat.factorization_prod fun i' _ ↦ pow_ne_zero _ (hp i').ne_zero, hsum_apply]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [(hp i').factorization_pow, Finsupp.single_apply]

/-- For an injective tuple of primes `p : Fin k → ℕ`, the `p i`-adic valuation of
`∏ i', p i' ^ μ i'` equals `μ i`. -/
theorem factorization_prod_prime_pow_apply {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) (μ : Fin k → ℕ) (i : Fin k) :
    (∏ i' : Fin k, p i' ^ μ i').factorization (p i) = μ i := by
  rw [factorization_prod_prime_pow hp μ (p i)]
  simp [hp_inj.eq_iff]

private lemma factorization_prod_prime_pow_of_notMem {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (μ : Fin k → ℕ) {r : ℕ} (hr : r ∉ Finset.univ.image p) :
    (∏ i' : Fin k, p i' ^ μ i').factorization r = 0 := by
  rw [factorization_prod_prime_pow hp μ r]
  refine Finset.sum_eq_zero fun i' _ ↦ ?_
  split_ifs with hpr
  · exact absurd (hpr ▸ Finset.mem_image_of_mem p (Finset.mem_univ i')) hr
  · rfl

private lemma powerFreePart_prod_prime_pow {q k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hp_inj : Function.Injective p) {μ : Fin k → ℕ} (hlt : ∀ i, μ i < q) :
    Nat.powerFreePart q (∏ i' : Fin k, p i' ^ μ i') = ∏ i' : Fin k, p i' ^ μ i' := by
  have hn : (∏ i' : Fin k, p i' ^ μ i') ≠ 0 := prod_prime_pow_ne_zero hp μ
  refine Nat.eq_of_factorization_eq (Nat.powerFreePart_ne_zero hn) hn fun r ↦ ?_
  rw [Nat.factorization_powerFreePart hn]
  by_cases hr : r ∈ Finset.univ.image p
  · rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    rw [factorization_prod_prime_pow_apply hp hp_inj μ i, Nat.mod_eq_of_lt (hlt i)]
  · rw [factorization_prod_prime_pow_of_notMem hp μ hr, Nat.zero_mod]

/-- If `p : Fin k → ℕ` is an injective prime tuple and `μ i < q` for all `i`, then
`Int.ExactPrimePowDvd (p i) (μ i) (Nat.powerFreePart q (∏ i', p i' ^ μ i') : ℤ)` holds for
all `i`. -/
theorem exactPrimePowDvd_powerFreePart_prod_prime_pow {q k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) {μ : Fin k → ℕ}
    (hlt : ∀ i, μ i < q) (i : Fin k) :
    Int.ExactPrimePowDvd (p i) (μ i)
      (Nat.powerFreePart q (∏ i' : Fin k, p i' ^ μ i') : ℤ) := by
  have hne := prod_prime_pow_ne_zero hp μ
  rw [powerFreePart_prod_prime_pow hp hp_inj hlt,
    Int.exactPrimePowDvd_iff_factorization_eq (hp i) (Int.natCast_ne_zero.mpr hne),
    Int.natAbs_natCast, factorization_prod_prime_pow_apply hp hp_inj μ i]

/-- If a prime `r` divides `Nat.powerFreePart q b.natAbs` to a nonzero exact power `ν ≠ 0`, then
`b` is not a perfect `q`-th power in `ℤ`. -/
theorem not_isPower_of_exactPrimePowDvd {q r ν : ℕ} {b : ℤ}
    (hq_odd : Odd q) (hb : b ≠ 0) (hr : r.Prime)
    (hν : Int.ExactPrimePowDvd r ν (Nat.powerFreePart q b.natAbs : ℤ)) (hν_ne : ν ≠ 0) :
    ¬ Monoid.IsPower q b := by
  intro hpow
  have h1 := (isPower_iff_powerFreePart_natAbs_eq_one hq_odd hb).mp hpow
  rw [h1, Nat.cast_one, Int.exactPrimePowDvd_iff_factorization_eq hr one_ne_zero,
    Int.natAbs_one, Nat.factorization_one, Finsupp.zero_apply] at hν
  exact hν_ne hν.symm

/-- A natural number `r` belongs to `(∏ i', p i' ^ μ i').primeFactors` if and only if `p i = r`
and `μ i ≠ 0` for some `i`. -/
theorem mem_primeFactors_prod_prime_pow_iff {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (μ : Fin k → ℕ) (r : ℕ) :
    r ∈ (∏ i' : Fin k, p i' ^ μ i').primeFactors ↔ ∃ i : Fin k, p i = r ∧ μ i ≠ 0 := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_prod_prime_pow hp μ r]
  constructor
  · intro hne
    by_contra! hall
    refine hne (Finset.sum_eq_zero fun i _ ↦ ?_)
    split_ifs with hpi
    · exact hall i hpi
    · rfl
  · rintro ⟨i, rfl, hμ⟩ hsum
    let g : Fin k → ℕ := fun i' ↦ if p i' = p i then μ i' else 0
    have hle : g i ≤ ∑ i' : Fin k, g i' :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hle' : μ i ≤ 0 := by simpa [g, hsum] using hle
    exact hμ (Nat.eq_zero_of_le_zero hle')

/-- Cardinality of the set of nowhere-zero tuples `a : Fin l → ZMod q` distinct from `fun _ ↦ 1`.
-/
theorem card_filter_ne_zero_and_ne_const_one {q : ℕ} [NeZero q] (hq : 1 < q) (l : ℕ) :
    ((Finset.univ : Finset (Fin l → ZMod q)).filter
      fun a ↦ (∀ j, a j ≠ 0) ∧ a ≠ fun _ ↦ 1).card = (q - 1) ^ l - 1 := by
  classical
  let _ : Fact (1 < q) := ⟨hq⟩
  let U : Finset (Fin l → ZMod q) := Finset.univ.filter fun a ↦ ∀ j, a j ≠ 0
  have hU_eq : U = Fintype.piFinset fun _ : Fin l ↦ (Finset.univ : Finset (ZMod q)).erase 0 := by
    ext a; simp [U, Fintype.mem_piFinset]
  have hU_card : U.card = (q - 1) ^ l := by
    rw [hU_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod q)), Finset.card_univ, ZMod.card]
  have herase :
      ((Finset.univ : Finset (Fin l → ZMod q)).filter
        fun a ↦ (∀ j, a j ≠ 0) ∧ a ≠ fun _ ↦ 1) = U.erase (fun _ ↦ 1) := by
    ext a; simp [U, and_comm]
  have hone_mem : (fun _ : Fin l ↦ (1 : ZMod q)) ∈ U := by simp [U, one_ne_zero]
  rw [herase, Finset.card_erase_of_mem hone_mem, hU_card]

/-- Replacing an indexed tuple `b` by `canonicalElemTuple (Finset.univ.image b)` preserves the
associated hyperplane set. -/
theorem associatedHyperplaneSet_canonicalElemTuple_eq {q k l : ℕ} {b : Fin l → ℤ}
    {B : Finset ℤ} (hB : B = Finset.univ.image b) (p : Fin k → ℕ) :
    associatedHyperplaneSet q
        (fun i (j : Fin B.card) ↦
          (Nat.powerFreePart q (canonicalElemTuple B j).natAbs).factorization (p i)) =
      associatedHyperplaneSet q
        (fun i j ↦ (Nat.powerFreePart q (b j).natAbs).factorization (p i)) := by
  ext H
  simp only [mem_associatedHyperplaneSet_iff]
  constructor
  · rintro ⟨j, rfl⟩
    have hmem : canonicalElemTuple B j ∈ Finset.univ.image b := by
      rw [← hB]; exact canonicalElemTuple_mem B j
    rcases Finset.mem_image.mp hmem with ⟨j', _, hj'⟩
    refine ⟨j', ?_⟩
    ext x
    simp only [ZMod.mem_coordHyperplane_iff, hj']
  · rintro ⟨j', rfl⟩
    have hmem : b j' ∈ Finset.univ.image (canonicalElemTuple B) := by
      rw [image_univ_canonicalElemTuple, hB]
      exact Finset.mem_image_of_mem b (Finset.mem_univ j')
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    refine ⟨j, ?_⟩
    ext x
    simp only [ZMod.mem_coordHyperplane_iff, hj]

private lemma prime_pair {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (i : Fin 2) :
    (![p₁, p₂] i).Prime := by
  fin_cases i
  · exact hp₁
  · exact hp₂

private lemma injective_pair {p₁ p₂ : ℕ} (hp₁₂ : p₁ ≠ p₂) : Function.Injective ![p₁, p₂] := by
  intro i₁ i₂ h
  fin_cases i₁ <;> fin_cases i₂
  · rfl
  · exact absurd h hp₁₂
  · exact absurd h.symm hp₁₂
  · rfl

/-! ### Cubic (`q = 3`) base family -/

/-- The four-tuple `![p₁, p₂, p₁ * p₂, p₁ * p₂ ^ 2]` of integers attached to `p₁, p₂ : ℕ`. -/
def cubicBaseTuple (p₁ p₂ : ℕ) : Fin 4 → ℤ :=
  ![(p₁ : ℤ), (p₂ : ℤ), (p₁ : ℤ) * p₂, (p₁ : ℤ) * (p₂ : ℤ) ^ 2]

/-- Explicit vector formula for `cubicBaseTuple`. -/
theorem cubicBaseTuple_def (p₁ p₂ : ℕ) :
    cubicBaseTuple p₁ p₂ = ![(p₁ : ℤ), (p₂ : ℤ), (p₁ : ℤ) * p₂, (p₁ : ℤ) * (p₂ : ℤ) ^ 2] := by rfl

@[simp, grind =]
theorem cubicBaseTuple_apply (p₁ p₂ : ℕ) (j : Fin 4) :
    cubicBaseTuple p₁ p₂ j =
      (![(p₁ : ℤ), (p₂ : ℤ), (p₁ : ℤ) * p₂, (p₁ : ℤ) * (p₂ : ℤ) ^ 2] : Fin 4 → ℤ) j := by rfl

/-- The finite set `{p₁, p₂, p₁ * p₂, p₁ * p₂ ^ 2}` as the image of `cubicBaseTuple p₁ p₂`. -/
def cubicBaseSet (p₁ p₂ : ℕ) : Finset ℤ :=
  Finset.univ.image (cubicBaseTuple p₁ p₂)

/-- Explicit `Finset.image` formula for `cubicBaseSet`. -/
theorem cubicBaseSet_def (p₁ p₂ : ℕ) :
    cubicBaseSet p₁ p₂ = Finset.univ.image (cubicBaseTuple p₁ p₂) := by rfl

@[simp, grind =]
theorem mem_cubicBaseSet_iff {p₁ p₂ : ℕ} {b : ℤ} :
    b ∈ cubicBaseSet p₁ p₂ ↔ ∃ j : Fin 4, cubicBaseTuple p₁ p₂ j = b := by
  simp [cubicBaseSet_def]

/-- Explicit four-element literal representation of `cubicBaseSet p₁ p₂`. -/
theorem cubicBaseSet_eq (p₁ p₂ : ℕ) :
    cubicBaseSet p₁ p₂ = {(p₁ : ℤ), (p₂ : ℤ), (p₁ : ℤ) * p₂, (p₁ : ℤ) * (p₂ : ℤ) ^ 2} := by
  ext b
  rw [mem_cubicBaseSet_iff]
  simp only [Fin.exists_fin_succ, Fin.isValue, Fin.exists_fin_zero, or_false, cubicBaseTuple_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The `2 × 4` exponent matrix `![![1, 0, 1, 1], ![0, 1, 1, 2]]` of `cubicBaseTuple`. -/
def cubicExponentMatrix : Fin 2 → Fin 4 → ℕ :=
  ![![1, 0, 1, 1], ![0, 1, 1, 2]]

/-- Explicit nested-tuple formula for `cubicExponentMatrix`. -/
theorem cubicExponentMatrix_def : cubicExponentMatrix = ![![1, 0, 1, 1], ![0, 1, 1, 2]] := by rfl

@[simp, grind =]
theorem cubicExponentMatrix_apply (i : Fin 2) (j : Fin 4) :
    cubicExponentMatrix i j = (![![1, 0, 1, 1], ![0, 1, 1, 2]] : Fin 2 → Fin 4 → ℕ) i j := by rfl

private lemma natAbs_cubicBaseTuple_eq_prod (p₁ p₂ : ℕ) (j : Fin 4) :
    (cubicBaseTuple p₁ p₂ j).natAbs = ∏ i : Fin 2, (![p₁, p₂] i) ^ cubicExponentMatrix i j := by
  fin_cases j <;> simp [Fin.prod_univ_two, Int.natAbs_mul, Int.natAbs_pow]

/-- The four lines `x₁ = 0`, `x₂ = 0`, `x₁ + x₂ = 0`, `x₁ + 2 x₂ = 0` associated with
`cubicExponentMatrix` form a linear covering of `Fin 2 → ZMod 3`. -/
theorem isLinearCovering_cubicExponentMatrix :
    Submodule.IsLinearCovering (associatedHyperplaneSet 3 cubicExponentMatrix) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Submodule.isLinearCovering_iff]
  refine ⟨fun H hH ↦ ?_, fun x ↦ ?_⟩
  · rcases mem_associatedHyperplaneSet_iff.mp hH with ⟨j, rfl⟩
    refine ZMod.coordHyperplane_ne_top_iff.mpr (Function.ne_iff.mpr ?_)
    fin_cases j
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  · have hex : ∃ j : Fin 4, ∑ i : Fin 2, (cubicExponentMatrix i j : ZMod 3) * x i = 0 := by
      by_cases hx0 : x 0 = 0
      · exact ⟨0, by simp [Fin.sum_univ_two, hx0]⟩
      by_cases hx1 : x 1 = 0
      · exact ⟨1, by simp [Fin.sum_univ_two, hx1]⟩
      by_cases hsum : x 0 + x 1 = 0
      · exact ⟨2, by simpa [Fin.sum_univ_two] using hsum⟩
      · refine ⟨3, ?_⟩
        have hsq : ∀ y : ZMod 3, y ≠ 0 → y ^ 2 = 1 := fun y hy ↦
          mul_left_cancel₀ hy (calc
            y * y ^ 2 = y ^ 3 := by ring
            _ = y * 1 := by rw [ZMod.pow_card, mul_one])
        have hprod : (x 0 + 2 * x 1) * (x 0 + x 1) = 0 := by
          have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
          calc
            (x 0 + 2 * x 1) * (x 0 + x 1) =
                x 0 ^ 2 - x 1 ^ 2 + 3 * (x 0 * x 1 + x 1 ^ 2) := by ring
            _ = 0 := by rw [hsq (x 0) hx0, hsq (x 1) hx1, h3]; ring
        have hzero : x 0 + 2 * x 1 = 0 := (mul_eq_zero.mp hprod).resolve_right hsum
        simpa [Fin.sum_univ_two] using hzero
    rcases hex with ⟨j, hj⟩
    exact ⟨ZMod.coordHyperplane (fun i ↦ (cubicExponentMatrix i j : ZMod 3)),
      mem_associatedHyperplaneSet_iff.mpr ⟨j, rfl⟩,
      ZMod.mem_coordHyperplane_iff.mpr hj⟩

/-- For distinct primes `p₁` and `p₂`, the tuple `cubicBaseTuple p₁ p₂` is injective. -/
theorem cubicBaseTuple_injective {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁₂ : p₁ ≠ p₂) : Function.Injective (cubicBaseTuple p₁ p₂) := by
  have hp := prime_pair hp₁ hp₂
  have hp_inj := injective_pair hp₁₂
  intro j₁ j₂ h
  have habs := congrArg Int.natAbs h
  have h₀ : cubicExponentMatrix 0 j₁ = cubicExponentMatrix 0 j₂ := by
    simpa only [natAbs_cubicBaseTuple_eq_prod,
      factorization_prod_prime_pow_apply hp hp_inj] using
      congrArg (fun n : ℕ ↦ n.factorization (![p₁, p₂] 0)) habs
  have h₁ : cubicExponentMatrix 1 j₁ = cubicExponentMatrix 1 j₂ := by
    simpa only [natAbs_cubicBaseTuple_eq_prod,
      factorization_prod_prime_pow_apply hp hp_inj] using
      congrArg (fun n : ℕ ↦ n.factorization (![p₁, p₂] 1)) habs
  revert h₀ h₁
  fin_cases j₁ <;> fin_cases j₂ <;> decide

/-- For distinct primes `p₁` and `p₂`, `cubicBaseSet p₁ p₂` has cardinality `4`. -/
theorem card_cubicBaseSet {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁₂ : p₁ ≠ p₂) :
    (cubicBaseSet p₁ p₂).card = 4 := by
  rw [cubicBaseSet_def, Finset.card_image_of_injective _ (cubicBaseTuple_injective hp₁ hp₂ hp₁₂),
    Finset.card_univ, Fintype.card_fin]

private lemma cubicBaseTuple_ne_zero {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (j : Fin 4) :
    cubicBaseTuple p₁ p₂ j ≠ 0 := by
  rw [← Int.natAbs_ne_zero, natAbs_cubicBaseTuple_eq_prod]
  exact prod_prime_pow_ne_zero (prime_pair hp₁ hp₂) _

/-- For primes `p₁` and `p₂`, every element of `cubicBaseSet p₁ p₂` is nonzero. -/
theorem ne_zero_of_mem_cubicBaseSet {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) {b : ℤ}
    (hb : b ∈ cubicBaseSet p₁ p₂) : b ≠ 0 := by
  rcases mem_cubicBaseSet_iff.mp hb with ⟨j, rfl⟩
  exact cubicBaseTuple_ne_zero hp₁ hp₂ j

/-- For distinct primes `p₁` and `p₂`, `cubicExponentMatrix i j` is the exact power of
`![p₁, p₂] i` dividing the `3`-free part of `|cubicBaseTuple p₁ p₂ j|`. -/
theorem exactPrimePowDvd_cubicBaseTuple {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁₂ : p₁ ≠ p₂) (i : Fin 2) (j : Fin 4) :
    Int.ExactPrimePowDvd (![p₁, p₂] i) (cubicExponentMatrix i j)
      (Nat.powerFreePart 3 (cubicBaseTuple p₁ p₂ j).natAbs : ℤ) := by
  rw [natAbs_cubicBaseTuple_eq_prod]
  refine exactPrimePowDvd_powerFreePart_prod_prime_pow (q := 3)
    (μ := fun i' ↦ cubicExponentMatrix i' j) (prime_pair hp₁ hp₂) (injective_pair hp₁₂)
    (fun i' ↦ ?_) i
  fin_cases i' <;> fin_cases j <;> decide

private lemma not_isPower_cubicBaseTuple {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁₂ : p₁ ≠ p₂) (j : Fin 4) : ¬ Monoid.IsPower 3 (cubicBaseTuple p₁ p₂ j) := by
  have hodd : Odd 3 := ⟨1, rfl⟩
  have hb := cubicBaseTuple_ne_zero hp₁ hp₂ j
  fin_cases j
  · exact not_isPower_of_exactPrimePowDvd hodd hb hp₁
      (exactPrimePowDvd_cubicBaseTuple hp₁ hp₂ hp₁₂ 0 0) (by decide)
  · exact not_isPower_of_exactPrimePowDvd hodd hb hp₂
      (exactPrimePowDvd_cubicBaseTuple hp₁ hp₂ hp₁₂ 1 1) (by decide)
  · exact not_isPower_of_exactPrimePowDvd hodd hb hp₁
      (exactPrimePowDvd_cubicBaseTuple hp₁ hp₂ hp₁₂ 0 2) (by decide)
  · exact not_isPower_of_exactPrimePowDvd hodd hb hp₁
      (exactPrimePowDvd_cubicBaseTuple hp₁ hp₂ hp₁₂ 0 3) (by decide)

/-- For distinct primes `p₁` and `p₂`, no element of `cubicBaseSet p₁ p₂` is a perfect cube in
`ℤ`. -/
theorem not_isPower_of_mem_cubicBaseSet {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁₂ : p₁ ≠ p₂) {b : ℤ} (hb : b ∈ cubicBaseSet p₁ p₂) : ¬ Monoid.IsPower 3 b := by
  rcases mem_cubicBaseSet_iff.mp hb with ⟨j, rfl⟩
  exact not_isPower_cubicBaseTuple hp₁ hp₂ hp₁₂ j

/-- For primes `p₁` and `p₂`, the primes dividing the `3`-free parts of elements of
`cubicBaseSet p₁ p₂` are precisely `{p₁, p₂}`. -/
theorem powFreePrimeFactors_cubicBaseSet {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) :
    powFreePrimeFactors 3 (cubicBaseSet p₁ p₂) = {p₁, p₂} := by
  ext r
  rw [mem_powFreePrimeFactors_iff]
  constructor
  · rintro ⟨b, hb, hr⟩
    have hr' : r ∈ b.natAbs.primeFactors := primeFactors_powerFreePart_subset hr
    rcases mem_cubicBaseSet_iff.mp hb with ⟨j, rfl⟩
    rw [natAbs_cubicBaseTuple_eq_prod,
      mem_primeFactors_prod_prime_pow_iff (prime_pair hp₁ hp₂)] at hr'
    rcases hr' with ⟨i, rfl, -⟩
    fin_cases i <;> simp
  · intro hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr <;> rw [hr]
    · refine ⟨(p₁ : ℤ), mem_cubicBaseSet_iff.mpr ⟨0, rfl⟩, ?_⟩
      rw [Int.natAbs_natCast, powerFreePart_eq_self_of_prime hp₁ (by decide), Nat.mem_primeFactors]
      exact ⟨hp₁, dvd_rfl, hp₁.ne_zero⟩
    · refine ⟨(p₂ : ℤ), mem_cubicBaseSet_iff.mpr ⟨1, rfl⟩, ?_⟩
      rw [Int.natAbs_natCast, powerFreePart_eq_self_of_prime hp₂ (by decide), Nat.mem_primeFactors]
      exact ⟨hp₂, dvd_rfl, hp₂.ne_zero⟩

/-- For distinct primes `p₁` and `p₂`, `{p₁, p₂, p₁ * p₂, p₁ * p₂ ^ 2}` contains a cubic residue
modulo almost every prime. -/
theorem containsPowModAlmostAllPrimes_cubicBaseSet {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁₂ : p₁ ≠ p₂) : ContainsPowModAlmostAllPrimes 3 (cubicBaseSet p₁ p₂) := by
  have hp_set : Finset.univ.image ![p₁, p₂] =
      powFreePrimeFactors 3 (Finset.univ.image (cubicBaseTuple p₁ p₂)) := by
    rw [← cubicBaseSet_def, powFreePrimeFactors_cubicBaseSet hp₁ hp₂]
    ext r; simp [Fin.exists_fin_two, eq_comm]
  rw [cubicBaseSet_def,
    containsPowModAlmostAllPrimes_image_iff_isLinearCovering Nat.prime_three ⟨1, rfl⟩
      (cubicBaseTuple_ne_zero hp₁ hp₂) (not_isPower_cubicBaseTuple hp₁ hp₂ hp₁₂)
      (injective_pair hp₁₂) hp_set (exactPrimePowDvd_cubicBaseTuple hp₁ hp₂ hp₁₂)]
  exact isLinearCovering_cubicExponentMatrix

/-- For distinct primes `p₁` and `p₂`, `{p₁, p₂, p₁ * p₂, p₁ * p₂ ^ 2}` satisfies
`Nat.ContainsPowerResidueAlmostEveryPrime 3`. -/
theorem almostEveryPrime_cubicBaseSet {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁₂ : p₁ ≠ p₂) :
    Nat.ContainsPowerResidueAlmostEveryPrime 3 (cubicBaseSet p₁ p₂ : Set ℤ) :=
  (containsPowModAlmostAllPrimes_cubicBaseSet hp₁ hp₂ hp₁₂).containsPowerResidueAlmostEveryPrime

/-- For distinct primes `p₁` and `p₂` and any prime `p` with `p ≠ 3`, `p ≠ p₁`, and `p ≠ p₂`, the
set `{p₁, p₂, p₁ * p₂, p₁ * p₂ ^ 2}` contains a cubic residue modulo `p`. -/
theorem containsPowModPrime_cubicBaseSet_of_ne {p₁ p₂ p : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁₂ : p₁ ≠ p₂) (hp : p.Prime) (hp3 : p ≠ 3) (hpp₁ : p ≠ p₁) (hpp₂ : p ≠ p₂) :
    ContainsPowModPrime 3 (cubicBaseSet p₁ p₂) p := by
  have hp_set : Finset.univ.image ![p₁, p₂] =
      powFreePrimeFactors 3 (Finset.univ.image (cubicBaseTuple p₁ p₂)) := by
    rw [← cubicBaseSet_def, powFreePrimeFactors_cubicBaseSet hp₁ hp₂]
    ext r; simp [Fin.exists_fin_two, eq_comm]
  have hunram := (forall_unramified_image_iff_isLinearCovering Nat.prime_three ⟨1, rfl⟩
    (cubicBaseTuple_ne_zero hp₁ hp₂) (not_isPower_cubicBaseTuple hp₁ hp₂ hp₁₂)
    (injective_pair hp₁₂) hp_set (exactPrimePowDvd_cubicBaseTuple hp₁ hp₂ hp₁₂)).mpr
    isLinearCovering_cubicExponentMatrix
  rw [cubicBaseSet_def]
  refine hunram p hp hp3 fun hdvd ↦ ?_
  rcases exists_dvd_natAbs_of_dvd_prod hp hdvd with ⟨j, hj⟩
  have hmem : p ∈ (cubicBaseTuple p₁ p₂ j).natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hj, Int.natAbs_ne_zero.mpr (cubicBaseTuple_ne_zero hp₁ hp₂ j)⟩
  rw [natAbs_cubicBaseTuple_eq_prod,
    mem_primeFactors_prod_prime_pow_iff (prime_pair hp₁ hp₂)] at hmem
  rcases hmem with ⟨i, hi, -⟩
  fin_cases i
  · exact hpp₁ hi.symm
  · exact hpp₂ hi.symm

/-- For distinct primes `p₁` and `p₂` and any prime `p` not dividing `3 * p₁ * p₂`, the set
`{p₁, p₂, p₁ * p₂, p₁ * p₂ ^ 2}` contains a cubic residue modulo `p`. -/
theorem containsPowModPrime_cubicBaseSet {p₁ p₂ p : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁₂ : p₁ ≠ p₂) (hp : p.Prime) (hndvd : ¬ p ∣ 3 * p₁ * p₂) :
    ContainsPowModPrime 3 (cubicBaseSet p₁ p₂) p := by
  refine containsPowModPrime_cubicBaseSet_of_ne hp₁ hp₂ hp₁₂ hp ?_ ?_ ?_
  · rintro rfl; exact hndvd ⟨p₁ * p₂, by ring⟩
  · rintro rfl; exact hndvd ⟨3 * p₂, by ring⟩
  · rintro rfl; exact hndvd ⟨3 * p₁, by ring⟩

/-! ### Cubic (`q = 3`) scaled sets and the `15` additional families -/

/-- Elementwise exponentiation `j ↦ (cubicBaseTuple p₁ p₂ j) ^ (a j).val` of
`cubicBaseTuple p₁ p₂` by a tuple `a : Fin 4 → ZMod 3`. -/
def cubicScaledTuple (p₁ p₂ : ℕ) (a : Fin 4 → ZMod 3) : Fin 4 → ℤ :=
  fun j ↦ (cubicBaseTuple p₁ p₂ j) ^ (a j).val

/-- Explicit function formula for `cubicScaledTuple`. -/
theorem cubicScaledTuple_def (p₁ p₂ : ℕ) (a : Fin 4 → ZMod 3) :
    cubicScaledTuple p₁ p₂ a = fun j ↦ (cubicBaseTuple p₁ p₂ j) ^ (a j).val := by rfl

@[simp, grind =]
theorem cubicScaledTuple_apply (p₁ p₂ : ℕ) (a : Fin 4 → ZMod 3) (j : Fin 4) :
    cubicScaledTuple p₁ p₂ a j = (cubicBaseTuple p₁ p₂ j) ^ (a j).val := by rfl

/-- Explicit entrywise formula `![p₁ ^ a₀, p₂ ^ a₁, p₁ ^ a₂ * p₂ ^ a₂, p₁ ^ a₃ * p₂ ^ (2 * a₃)]`
for `cubicScaledTuple p₁ p₂ a`. -/
theorem cubicScaledTuple_eq (p₁ p₂ : ℕ) (a : Fin 4 → ZMod 3) :
    cubicScaledTuple p₁ p₂ a =
      ![(p₁ : ℤ) ^ (a 0).val, (p₂ : ℤ) ^ (a 1).val,
        (p₁ : ℤ) ^ (a 2).val * (p₂ : ℤ) ^ (a 2).val,
        (p₁ : ℤ) ^ (a 3).val * (p₂ : ℤ) ^ (2 * (a 3).val)] := by
  ext j
  fin_cases j
  · simp
  · simp
  · simp [mul_pow]
  · simp [mul_pow, ← pow_mul]

/-- The finite set `{b_j ^ (a j).val | j : Fin 4}` obtained from `cubicScaledTuple p₁ p₂ a`. -/
def cubicScaledSet (p₁ p₂ : ℕ) (a : Fin 4 → ZMod 3) : Finset ℤ :=
  Finset.univ.image (cubicScaledTuple p₁ p₂ a)

/-- Explicit `Finset.image` formula for `cubicScaledSet`. -/
theorem cubicScaledSet_def (p₁ p₂ : ℕ) (a : Fin 4 → ZMod 3) :
    cubicScaledSet p₁ p₂ a = Finset.univ.image (cubicScaledTuple p₁ p₂ a) := by rfl

@[simp, grind =]
theorem mem_cubicScaledSet_iff {p₁ p₂ : ℕ} {a : Fin 4 → ZMod 3} {b : ℤ} :
    b ∈ cubicScaledSet p₁ p₂ a ↔ ∃ j : Fin 4, cubicScaledTuple p₁ p₂ a j = b := by
  simp [cubicScaledSet_def]

/-- Explicit four-element literal representation of `cubicScaledSet p₁ p₂ a`. -/
theorem cubicScaledSet_eq (p₁ p₂ : ℕ) (a : Fin 4 → ZMod 3) :
    cubicScaledSet p₁ p₂ a =
      {(p₁ : ℤ) ^ (a 0).val, (p₂ : ℤ) ^ (a 1).val,
        (p₁ : ℤ) ^ (a 2).val * (p₂ : ℤ) ^ (a 2).val,
        (p₁ : ℤ) ^ (a 3).val * (p₂ : ℤ) ^ (2 * (a 3).val)} := by
  ext b
  rw [mem_cubicScaledSet_iff, cubicScaledTuple_eq]
  simp only [Fin.exists_fin_succ, Fin.isValue, Fin.exists_fin_zero, or_false, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- At the all-ones exponent tuple `fun _ ↦ 1`, `cubicScaledSet p₁ p₂` recovers
`cubicBaseSet p₁ p₂`. -/
theorem cubicScaledSet_const_one (p₁ p₂ : ℕ) :
    cubicScaledSet p₁ p₂ (fun _ ↦ 1) = cubicBaseSet p₁ p₂ := by
  have h1 : (1 : ZMod 3).val = 1 := rfl
  ext b; simp [h1]

/-- The finite collection of `15` additional cubic residue sets obtained by scaling
`cubicBaseTuple p₁ p₂` by nowhere-zero exponent tuples `a : Fin 4 → ZMod 3` with
`a ≠ fun _ ↦ 1`. -/
def cubicAdditionalSets (p₁ p₂ : ℕ) : Finset (Finset ℤ) :=
  ((Finset.univ : Finset (Fin 4 → ZMod 3)).filter
    fun a ↦ (∀ j, a j ≠ 0) ∧ a ≠ fun _ ↦ 1).image (cubicScaledSet p₁ p₂)

/-- Explicit `Finset.image` formula for `cubicAdditionalSets`. -/
theorem cubicAdditionalSets_def (p₁ p₂ : ℕ) :
    cubicAdditionalSets p₁ p₂ =
      ((Finset.univ : Finset (Fin 4 → ZMod 3)).filter
        fun a ↦ (∀ j, a j ≠ 0) ∧ a ≠ fun _ ↦ 1).image (cubicScaledSet p₁ p₂) := by rfl

@[simp, grind =]
theorem mem_cubicAdditionalSets_iff {p₁ p₂ : ℕ} {B : Finset ℤ} :
    B ∈ cubicAdditionalSets p₁ p₂ ↔
      ∃ a : Fin 4 → ZMod 3, ((∀ j, a j ≠ 0) ∧ a ≠ fun _ ↦ 1) ∧ cubicScaledSet p₁ p₂ a = B := by
  simp [cubicAdditionalSets_def]

private lemma natAbs_cubicScaledTuple_eq_prod (p₁ p₂ : ℕ) (a : Fin 4 → ZMod 3) (j : Fin 4) :
    (cubicScaledTuple p₁ p₂ a j).natAbs =
      ∏ i : Fin 2, (![p₁, p₂] i) ^ (cubicExponentMatrix i j * (a j).val) := by
  rw [cubicScaledTuple_apply, Int.natAbs_pow, natAbs_cubicBaseTuple_eq_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ (pow_mul _ _ _).symm

/-- For distinct primes `p₁` and `p₂` and a nowhere-zero exponent tuple `a : Fin 4 → ZMod 3`,
`cubicScaledTuple p₁ p₂ a` is injective. -/
theorem cubicScaledTuple_injective {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁₂ : p₁ ≠ p₂) {a : Fin 4 → ZMod 3} (ha : ∀ j, a j ≠ 0) :
    Function.Injective (cubicScaledTuple p₁ p₂ a) := by
  have hp := prime_pair hp₁ hp₂
  have hp_inj := injective_pair hp₁₂
  intro j₁ j₂ h
  have habs := congrArg Int.natAbs h
  have h₀ : cubicExponentMatrix 0 j₁ * (a j₁).val = cubicExponentMatrix 0 j₂ * (a j₂).val := by
    simpa only [natAbs_cubicScaledTuple_eq_prod,
      factorization_prod_prime_pow_apply hp hp_inj] using
      congrArg (fun n : ℕ ↦ n.factorization (![p₁, p₂] 0)) habs
  have h₁ : cubicExponentMatrix 1 j₁ * (a j₁).val = cubicExponentMatrix 1 j₂ * (a j₂).val := by
    simpa only [natAbs_cubicScaledTuple_eq_prod,
      factorization_prod_prime_pow_apply hp hp_inj] using
      congrArg (fun n : ℕ ↦ n.factorization (![p₁, p₂] 1)) habs
  have hv₁ : 1 ≤ (a j₁).val := val_pos_of_ne_zero (ha j₁)
  have hv₂ : 1 ≤ (a j₂).val := val_pos_of_ne_zero (ha j₂)
  clear h habs
  fin_cases j₁ <;> fin_cases j₂ <;> simp_all <;> omega

/-- For distinct primes `p₁` and `p₂` and a nowhere-zero exponent tuple `a : Fin 4 → ZMod 3`,
`cubicScaledSet p₁ p₂ a` has cardinality `4`. -/
theorem card_cubicScaledSet {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁₂ : p₁ ≠ p₂)
    {a : Fin 4 → ZMod 3} (ha : ∀ j, a j ≠ 0) :
    (cubicScaledSet p₁ p₂ a).card = 4 := by
  rw [cubicScaledSet_def,
    Finset.card_image_of_injective _ (cubicScaledTuple_injective hp₁ hp₂ hp₁₂ ha),
    Finset.card_univ, Fintype.card_fin]

/-- For distinct primes `p₁` and `p₂`, the map `a ↦ cubicScaledSet p₁ p₂ a` is injective on the
set `{a : Fin 4 → ZMod 3 | ∀ j, a j ≠ 0}` of nowhere-zero exponent tuples. -/
theorem injOn_cubicScaledSet {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁₂ : p₁ ≠ p₂) :
    Set.InjOn (cubicScaledSet p₁ p₂) {a : Fin 4 → ZMod 3 | ∀ j, a j ≠ 0} := by
  have hp := prime_pair hp₁ hp₂
  have hp_inj := injective_pair hp₁₂
  intro a₁ ha₁ a₂ ha₂ hset
  ext j
  rcases mem_cubicScaledSet_iff.mp (hset ▸ mem_cubicScaledSet_iff.mpr ⟨j, rfl⟩) with ⟨j', hj'⟩
  have habs := congrArg Int.natAbs hj'
  have h₀ : cubicExponentMatrix 0 j' * (a₂ j').val = cubicExponentMatrix 0 j * (a₁ j).val := by
    simpa only [natAbs_cubicScaledTuple_eq_prod,
      factorization_prod_prime_pow_apply hp hp_inj] using
      congrArg (fun n : ℕ ↦ n.factorization (![p₁, p₂] 0)) habs
  have h₁ : cubicExponentMatrix 1 j' * (a₂ j').val = cubicExponentMatrix 1 j * (a₁ j).val := by
    simpa only [natAbs_cubicScaledTuple_eq_prod,
      factorization_prod_prime_pow_apply hp hp_inj] using
      congrArg (fun n : ℕ ↦ n.factorization (![p₁, p₂] 1)) habs
  have hv₁ : 1 ≤ (a₁ j).val := val_pos_of_ne_zero (ha₁ j)
  have hv₂ : 1 ≤ (a₂ j').val := val_pos_of_ne_zero (ha₂ j')
  clear hset hj' habs
  apply eq_of_val_eq
  fin_cases j <;> fin_cases j' <;> simp_all <;> omega

/-- For distinct primes `p₁` and `p₂`, there are exactly `15` additional cubic residue sets in
`cubicAdditionalSets p₁ p₂`. -/
theorem card_cubicAdditionalSets {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁₂ : p₁ ≠ p₂) : (cubicAdditionalSets p₁ p₂).card = 15 := by
  rw [cubicAdditionalSets_def, Finset.card_image_of_injOn]
  · rw [card_filter_ne_zero_and_ne_const_one (by decide : 1 < 3) 4]; norm_num
  · refine (injOn_cubicScaledSet hp₁ hp₂ hp₁₂).mono fun a ha ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ha.1

/-- For distinct primes `p₁` and `p₂`, the base set `cubicBaseSet p₁ p₂` does not belong to
`cubicAdditionalSets p₁ p₂`. -/
theorem cubicBaseSet_notMem_cubicAdditionalSets {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁₂ : p₁ ≠ p₂) : cubicBaseSet p₁ p₂ ∉ cubicAdditionalSets p₁ p₂ := by
  rw [mem_cubicAdditionalSets_iff]
  rintro ⟨a, ⟨ha_nz, ha_ne⟩, hset⟩
  rw [← cubicScaledSet_const_one p₁ p₂] at hset
  exact ha_ne (injOn_cubicScaledSet hp₁ hp₂ hp₁₂ ha_nz (fun _ ↦ by decide) hset)

/-- For distinct primes `p₁` and `p₂` and any nowhere-zero tuple `a : Fin 4 → ZMod 3`,
`cubicScaledSet p₁ p₂ a` contains a cubic residue modulo almost every prime. -/
theorem containsPowModAlmostAllPrimes_cubicScaledSet {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁₂ : p₁ ≠ p₂) {a : Fin 4 → ZMod 3} (ha : ∀ j, a j ≠ 0) :
    ContainsPowModAlmostAllPrimes 3 (cubicScaledSet p₁ p₂ a) := by
  rw [cubicScaledSet_def, cubicScaledTuple_def,
    containsPowModAlmostAllPrimes_image_pow_val_iff Nat.prime_three ⟨1, rfl⟩
      (cubicBaseTuple p₁ p₂) ha,
    ← cubicBaseSet_def]
  exact containsPowModAlmostAllPrimes_cubicBaseSet hp₁ hp₂ hp₁₂

/-- For distinct primes `p₁` and `p₂` and any nowhere-zero tuple `a : Fin 4 → ZMod 3`,
`cubicScaledSet p₁ p₂ a` satisfies `Nat.ContainsPowerResidueAlmostEveryPrime 3`. -/
theorem almostEveryPrime_cubicScaledSet {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁₂ : p₁ ≠ p₂) {a : Fin 4 → ZMod 3} (ha : ∀ j, a j ≠ 0) :
    Nat.ContainsPowerResidueAlmostEveryPrime 3 (cubicScaledSet p₁ p₂ a : Set ℤ) :=
  (containsPowModAlmostAllPrimes_cubicScaledSet hp₁ hp₂ hp₁₂
    ha).containsPowerResidueAlmostEveryPrime

/-- For primes `p₁` and `p₂` and any nowhere-zero tuple `a : Fin 4 → ZMod 3`, the prime divisors of
elements of `cubicScaledSet p₁ p₂ a` are precisely `{p₁, p₂}`. -/
theorem biUnion_primeFactors_cubicScaledSet {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    {a : Fin 4 → ZMod 3} (ha : ∀ j, a j ≠ 0) :
    (cubicScaledSet p₁ p₂ a).biUnion (fun b ↦ b.natAbs.primeFactors) = {p₁, p₂} := by
  ext r
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨b, hb, hr⟩
    rcases mem_cubicScaledSet_iff.mp hb with ⟨j, rfl⟩
    rw [natAbs_cubicScaledTuple_eq_prod,
      mem_primeFactors_prod_prime_pow_iff (prime_pair hp₁ hp₂)] at hr
    rcases hr with ⟨i, rfl, -⟩
    fin_cases i <;> simp
  · intro hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr <;> rw [hr]
    · refine ⟨cubicScaledTuple p₁ p₂ a 0, mem_cubicScaledSet_iff.mpr ⟨0, rfl⟩, ?_⟩
      have hv : (a 0).val ≠ 0 := by have := val_pos_of_ne_zero (ha 0); omega
      simpa [Int.natAbs_pow] using mem_primeFactors_pow_self hp₁ hv
    · refine ⟨cubicScaledTuple p₁ p₂ a 1, mem_cubicScaledSet_iff.mpr ⟨1, rfl⟩, ?_⟩
      have hv : (a 1).val ≠ 0 := by have := val_pos_of_ne_zero (ha 1); omega
      simpa [Int.natAbs_pow] using mem_primeFactors_pow_self hp₂ hv

/-- For primes `p₁` and `p₂` and any nowhere-zero tuple `a : Fin 4 → ZMod 3`, the primes dividing
the `3`-free parts of elements of `cubicScaledSet p₁ p₂ a` are precisely `{p₁, p₂}`. -/
theorem powFreePrimeFactors_cubicScaledSet {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    {a : Fin 4 → ZMod 3} (ha : ∀ j, a j ≠ 0) :
    powFreePrimeFactors 3 (cubicScaledSet p₁ p₂ a) = {p₁, p₂} := by
  rw [cubicScaledSet_def, cubicScaledTuple_def,
    powFreePrimeFactors_image_pow_val Nat.prime_three (cubicBaseTuple p₁ p₂) ha,
    ← cubicBaseSet_def, powFreePrimeFactors_cubicBaseSet hp₁ hp₂]

/-- For distinct primes `p₁` and `p₂` and any nowhere-zero tuple `a : Fin 4 → ZMod 3`, the
associated hyperplane set of `cubicScaledTuple p₁ p₂ a` over `ZMod 3` coincides with
`associatedHyperplaneSet 3 cubicExponentMatrix`. -/
theorem associatedHyperplaneSet_cubicScaledTuple {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁₂ : p₁ ≠ p₂) {a : Fin 4 → ZMod 3} (ha : ∀ j, a j ≠ 0) :
    associatedHyperplaneSet 3
        (fun i j ↦
          (Nat.powerFreePart 3 (cubicScaledTuple p₁ p₂ a j).natAbs).factorization (![p₁, p₂] i)) =
      associatedHyperplaneSet 3 cubicExponentMatrix := by
  have hp := prime_pair hp₁ hp₂
  refine associatedHyperplaneSet_pow_val_eq Nat.prime_three (cubicBaseTuple_ne_zero hp₁ hp₂) ha hp
    (exactPrimePowDvd_cubicBaseTuple hp₁ hp₂ hp₁₂) fun i j ↦ ?_
  have hne : Nat.powerFreePart 3 (cubicBaseTuple p₁ p₂ j ^ (a j).val).natAbs ≠ 0 :=
    Nat.powerFreePart_ne_zero
      (Int.natAbs_ne_zero.mpr (pow_ne_zero _ (cubicBaseTuple_ne_zero hp₁ hp₂ j)))
  rw [Int.exactPrimePowDvd_iff_factorization_eq (hp i) (Int.natCast_ne_zero.mpr hne),
    Int.natAbs_natCast, cubicScaledTuple_apply]

/-- Every set `B' ∈ cubicAdditionalSets p₁ p₂` (for distinct primes `p₁` and `p₂`) contains a
cubic residue modulo almost every prime. -/
theorem containsPowModAlmostAllPrimes_of_mem_cubicAdditionalSets {p₁ p₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₁₂ : p₁ ≠ p₂) {B' : Finset ℤ} (hB' : B' ∈ cubicAdditionalSets p₁ p₂) :
    ContainsPowModAlmostAllPrimes 3 B' := by
  rcases mem_cubicAdditionalSets_iff.mp hB' with ⟨a, ⟨ha, -⟩, rfl⟩
  exact containsPowModAlmostAllPrimes_cubicScaledSet hp₁ hp₂ hp₁₂ ha

/-- Every set `B' ∈ cubicAdditionalSets p₁ p₂` (for distinct primes `p₁` and `p₂`) satisfies
`Nat.ContainsPowerResidueAlmostEveryPrime 3`. -/
theorem almostEveryPrime_of_mem_cubicAdditionalSets {p₁ p₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₁₂ : p₁ ≠ p₂) {B' : Finset ℤ} (hB' : B' ∈ cubicAdditionalSets p₁ p₂) :
    Nat.ContainsPowerResidueAlmostEveryPrime 3 (B' : Set ℤ) :=
  (containsPowModAlmostAllPrimes_of_mem_cubicAdditionalSets hp₁ hp₂ hp₁₂
    hB').containsPowerResidueAlmostEveryPrime

/-- For primes `p₁` and `p₂`, the prime divisors of elements of any set
`B' ∈ cubicAdditionalSets p₁ p₂` are precisely `{p₁, p₂}`. -/
theorem biUnion_primeFactors_of_mem_cubicAdditionalSets {p₁ p₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) {B' : Finset ℤ} (hB' : B' ∈ cubicAdditionalSets p₁ p₂) :
    B'.biUnion (fun b ↦ b.natAbs.primeFactors) = {p₁, p₂} := by
  rcases mem_cubicAdditionalSets_iff.mp hB' with ⟨a, ⟨ha, -⟩, rfl⟩
  exact biUnion_primeFactors_cubicScaledSet hp₁ hp₂ ha

/-- For primes `p₁` and `p₂`, the primes dividing the `3`-free parts of elements of any set
`B' ∈ cubicAdditionalSets p₁ p₂` are precisely `{p₁, p₂}`. -/
theorem powFreePrimeFactors_of_mem_cubicAdditionalSets {p₁ p₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) {B' : Finset ℤ} (hB' : B' ∈ cubicAdditionalSets p₁ p₂) :
    powFreePrimeFactors 3 B' = {p₁, p₂} := by
  rcases mem_cubicAdditionalSets_iff.mp hB' with ⟨a, ⟨ha, -⟩, rfl⟩
  exact powFreePrimeFactors_cubicScaledSet hp₁ hp₂ ha

/-- Every set `B' ∈ cubicAdditionalSets p₁ p₂` (for distinct primes `p₁` and `p₂`) has the same
associated hyperplane covering `associatedHyperplaneSet 3 cubicExponentMatrix` of
`Fin 2 → ZMod 3` relative to `![p₁, p₂]`. -/
theorem associatedHyperplaneSet_of_mem_cubicAdditionalSets {p₁ p₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₁₂ : p₁ ≠ p₂) {B' : Finset ℤ} (hB' : B' ∈ cubicAdditionalSets p₁ p₂) :
    associatedHyperplaneSet 3
        (fun i (j : Fin B'.card) ↦
          (Nat.powerFreePart 3 (canonicalElemTuple B' j).natAbs).factorization (![p₁, p₂] i)) =
      associatedHyperplaneSet 3 cubicExponentMatrix := by
  rcases mem_cubicAdditionalSets_iff.mp hB' with ⟨a, ⟨ha, -⟩, rfl⟩
  rw [associatedHyperplaneSet_canonicalElemTuple_eq (cubicScaledSet_def p₁ p₂ a) ![p₁, p₂],
    associatedHyperplaneSet_cubicScaledTuple hp₁ hp₂ hp₁₂ ha]

/-! ### Concrete cubic instantiation on primes different from `3` -/

/-- Concrete instantiation of the cubic (`q = 3`) construction at `(p₁, p₂) = (2, 5)`:
`cubicBaseSet 2 5 = {2, 5, 10, 50}` satisfies all hypotheses of the hyperplane-covering
characterization (including `2 ≠ 3`, `5 ≠ 3`, and `k = 2 ≥ 2`), contains a cubic residue modulo
almost every prime (and modulo every prime not dividing `30`), and yields `15` additional cubic
residue sets in `cubicAdditionalSets 2 5`. -/
theorem cubic_example_two_five :
    cubicBaseSet 2 5 = ({2, 5, 10, 50} : Finset ℤ) ∧
      (Nat.Prime 2 ∧ Nat.Prime 5 ∧ 2 ≠ 5 ∧ 2 ≠ 3 ∧ 5 ≠ 3) ∧
      (∀ b ∈ ({2, 5, 10, 50} : Finset ℤ), b ≠ 0 ∧ ¬ Monoid.IsPower 3 b) ∧
      powFreePrimeFactors 3 ({2, 5, 10, 50} : Finset ℤ) = {2, 5} ∧
      2 ≤ (powFreePrimeFactors 3 ({2, 5, 10, 50} : Finset ℤ)).card ∧
      ContainsPowModAlmostAllPrimes 3 ({2, 5, 10, 50} : Finset ℤ) ∧
      Nat.ContainsPowerResidueAlmostEveryPrime 3 (({2, 5, 10, 50} : Finset ℤ) : Set ℤ) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ 30 → ContainsPowModPrime 3 ({2, 5, 10, 50} : Finset ℤ) p) ∧
      (cubicAdditionalSets 2 5).card = 15 := by
  have hp₂ : Nat.Prime 2 := Nat.prime_two
  have hp₅ : Nat.Prime 5 := by decide
  have h25 : 2 ≠ 5 := by decide
  have hset : cubicBaseSet 2 5 = ({2, 5, 10, 50} : Finset ℤ) := by rw [cubicBaseSet_eq]; norm_num
  have hpf : powFreePrimeFactors 3 ({2, 5, 10, 50} : Finset ℤ) = {2, 5} := by
    rw [← hset]; exact powFreePrimeFactors_cubicBaseSet hp₂ hp₅
  have hcov : ContainsPowModAlmostAllPrimes 3 ({2, 5, 10, 50} : Finset ℤ) := by
    rw [← hset]; exact containsPowModAlmostAllPrimes_cubicBaseSet hp₂ hp₅ h25
  refine ⟨hset, ⟨hp₂, hp₅, h25, by decide, by decide⟩, ?_, hpf, ?_, hcov,
    hcov.containsPowerResidueAlmostEveryPrime, ?_, card_cubicAdditionalSets hp₂ hp₅ h25⟩
  · intro b hb
    rw [← hset] at hb
    exact ⟨ne_zero_of_mem_cubicBaseSet hp₂ hp₅ hb,
      not_isPower_of_mem_cubicBaseSet hp₂ hp₅ h25 hb⟩
  · rw [hpf]; decide
  · intro p hp hndvd
    rw [← hset]
    exact containsPowModPrime_cubicBaseSet hp₂ hp₅ h25 hp (by simpa using hndvd)

end Papers.arxiv_2305_01856
