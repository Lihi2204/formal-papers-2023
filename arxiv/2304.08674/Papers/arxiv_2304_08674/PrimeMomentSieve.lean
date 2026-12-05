module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2304_08674.PrimeChebyshevLocalSums

import Papers.arxiv_2304_08674.NonArchimedean

/-!
# Selberg-CRT Moment Bound for Local Exponential Sums

Selberg-sieve and Chinese Remainder Theorem average bound for products of normalized cubic
exponential sums, supporting the restricted prime moments in Section 3.2 of Victor Y. Wang, *Prime
Hasse principles via Diophantine second moments* (`arXiv:2304.08674v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2304_08674.sum_selberg_prod_normedLocalExpSum_le`:
  Selberg-weighted bilinear CRT moment bound for products of normalized local exponential sums.

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`, Section 3.2):
  Selberg-CRT moment machinery used in the proof of Lemma 3.8 over primes (`main.tex:1639`).

## Formalization Notes

None.
-/

public section

open Complex Diophantine Filter Finset Function
open scoped ArithmeticFunction.Moebius Topology

namespace Papers.arxiv_2304_08674

/-! ### 1. Selberg-CRT Moment Bound -/

private lemma prod_primes_coprime_of_notMem {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ}
    (hp : p.Prime) (hpS : p ∉ S) : Nat.Coprime p (∏ q ∈ S, q) :=
  Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes hp (hS q hq)).mpr fun h ↦ hpS (h ▸ hq)

private lemma mem_of_prime_dvd_prod {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ q ∈ S, q) : p ∈ S := by
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
  dsimp only [id] at hpq
  rwa [((hS q hq).eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one]

private lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S' hpS' ih =>
    have hS' : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    rw [prod_insert hpS', Nat.squarefree_mul_iff]
    exact ⟨prod_primes_coprime_of_notMem hS' (hS p (mem_insert_self p S')) hpS',
      (hS p (mem_insert_self p S')).squarefree, ih hS'⟩

private lemma prod_primes_dvd_of_mem {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {M : ℕ}
    (hM : ∀ q ∈ S, q ∣ M) : (∏ q ∈ S, q) ∣ M := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S' hpS' ih =>
    have hS' : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    rw [prod_insert hpS']
    exact (prod_primes_coprime_of_notMem hS' (hS p (mem_insert_self p S'))
      hpS').mul_dvd_of_dvd_of_dvd (hM p (mem_insert_self p S'))
      (ih hS' fun q hq ↦ hM q (mem_insert_of_mem hq))

private lemma prod_primeFactors_subset_eq {S : Finset ℕ} {x : ℕ} (hx : x ≠ 0)
    (hxS : x.primeFactors ⊆ S) : ∏ q ∈ S, q ^ x.factorization q = x := by
  rw [← Finset.prod_subset hxS fun q _ hqx ↦ by
    rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization x ▸ hqx), pow_zero],
    ← Nat.prod_factorization_eq_prod_primeFactors (fun p k ↦ p ^ k)]
  exact Nat.prod_factorization_pow_eq_self hx

private lemma mult_prod_prime_pow {R : Type*} [CommMonoid R] (g : ℕ → R) (hg1 : g 1 = 1)
    (hgmul : ∀ {a b : ℕ}, Nat.Coprime a b → g (a * b) = g a * g b) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime) (e : ℕ → ℕ) : g (∏ q ∈ S, q ^ e q) = ∏ q ∈ S, g (q ^ e q) := by
  induction S using Finset.induction_on with
  | empty => simp [hg1]
  | insert p S' hpS' ih =>
    have hS' : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ S', q ^ e q) := Nat.Coprime.prod_right fun q hq ↦
      ((Nat.coprime_primes (hS p (mem_insert_self p S')) (hS' q hq)).mpr
        fun h ↦ hpS' (h ▸ hq)).pow _ _
    rw [prod_insert hpS', prod_insert hpS', hgmul hcop, ih hS']

private lemma sum_divisors_mul_of_coprime {A B : ℕ} (hcop : Nat.Coprime A B) (hA : A ≠ 0)
    (hB : B ≠ 0) {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ d ∈ (A * B).divisors, g d = ∑ k ∈ A.divisors, ∑ l ∈ B.divisors, g (k * l) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ p.1 * p.2)
    (fun ⟨k, l⟩ hkl ↦ Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors
      (mem_product.mp hkl).1) (Nat.dvd_of_mem_divisors (mem_product.mp hkl).2),
      mul_ne_zero hA hB⟩)
    (fun ⟨k₁, l₁⟩ h₁ ⟨k₂, l₂⟩ h₂ heq ↦ by
      obtain ⟨hk₁, hl₁⟩ := mem_product.mp h₁; obtain ⟨hk₂, hl₂⟩ := mem_product.mp h₂
      have hk := Nat.dvd_antisymm
        (((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hk₁)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hl₂)).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right k₁ l₁))
        (((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hk₂)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hl₁)).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right k₂ l₂))
      exact Prod.ext hk (mul_left_cancel₀ (Nat.pos_of_mem_divisors hk₁).ne' (hk ▸ heq)))
    (fun d hd ↦ ⟨(d.gcd A, d.gcd B), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right
      _ _, hA⟩, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hB⟩⟩,
      by rw [← Nat.Coprime.gcd_mul d hcop, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hd)]⟩)
    fun _ _ ↦ rfl).symm

private lemma lcm_mul_of_dvd_coprime {A B k₁ k₂ l₁ l₂ : ℕ} (hcop : Nat.Coprime A B)
    (hk₁ : k₁ ∣ A) (hk₂ : k₂ ∣ A) (hl₁ : l₁ ∣ B) (hl₂ : l₂ ∣ B) :
    (k₁ * l₁).lcm (k₂ * l₂) = k₁.lcm k₂ * l₁.lcm l₂ :=
  Nat.dvd_antisymm
    (Nat.lcm_dvd (mul_dvd_mul (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _))
      (mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)))
    (((hcop.coprime_dvd_left (Nat.lcm_dvd hk₁ hk₂)).coprime_dvd_right
      (Nat.lcm_dvd hl₁ hl₂)).mul_dvd_of_dvd_of_dvd
      (Nat.lcm_dvd ((dvd_mul_right _ _).trans (Nat.dvd_lcm_left _ _))
        ((dvd_mul_right _ _).trans (Nat.dvd_lcm_right _ _)))
      (Nat.lcm_dvd ((dvd_mul_left _ _).trans (Nat.dvd_lcm_left _ _))
        ((dvd_mul_left _ _).trans (Nat.dvd_lcm_right _ _))))

private lemma crt_sum_range_filter_dvd (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (e c : ℕ → ℕ)
    (hc : ∀ q ∈ S, c q ∣ q ^ e q) (f : ℕ → ℤ → ℝ)
    (hf : ∀ q ∈ S, ∀ x₁ x₂ : ℤ, x₁ ≡ x₂ [ZMOD (q ^ e q : ℕ)] → f q x₁ = f q x₂) :
    ∑ x ∈ (Finset.range (∏ q ∈ S, q ^ e q)).filter ((∏ q ∈ S, c q) ∣ ·), ∏ q ∈ S, f q (x : ℤ) =
      ∏ q ∈ S, ∑ x ∈ (Finset.range (q ^ e q)).filter (c q ∣ ·), f q (x : ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S' hpS' ih =>
    have hp := hS p (mem_insert_self p S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    set N₁ := p ^ e p; set N₂ := ∏ q ∈ S', q ^ e q; set K₁ := c p; set K₂ := ∏ q ∈ S', c q
    have hN₁ : 0 < N₁ := pow_pos hp.pos _
    have hN₂ : 0 < N₂ := Finset.prod_pos fun q hq ↦ pow_pos (hS' q hq).pos _
    have hcopN : Nat.Coprime N₁ N₂ := Nat.Coprime.prod_right fun q hq ↦
      ((Nat.coprime_primes hp (hS' q hq)).mpr fun h ↦ hpS' (h ▸ hq)).pow _ _
    have hK₁N₁ : K₁ ∣ N₁ := hc p (mem_insert_self p S')
    have hK₂N₂ : K₂ ∣ N₂ :=
      Finset.prod_dvd_prod_of_dvd c (fun q ↦ q ^ e q) fun q hq ↦ hc q (mem_insert_of_mem hq)
    have hcopK : Nat.Coprime K₁ K₂ := (hcopN.coprime_dvd_left hK₁N₁).coprime_dvd_right hK₂N₂
    have hstep : ∑ x ∈ (range (N₁ * N₂)).filter (K₁ * K₂ ∣ ·), f p (x : ℤ) * ∏ q ∈ S', f q (x : ℤ) =
        (∑ u ∈ (range N₁).filter (K₁ ∣ ·), f p (u : ℤ)) *
          (∑ v ∈ (range N₂).filter (K₂ ∣ ·), ∏ q ∈ S', f q (v : ℤ)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_bij (fun x _ ↦ (x % N₁, x % N₂))
        (fun x hx ↦ mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hN₁),
          (Nat.dvd_mod_iff hK₁N₁).mpr ((dvd_mul_right K₁ K₂).trans (mem_filter.mp hx).2)⟩,
          mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hN₂),
            (Nat.dvd_mod_iff hK₂N₂).mpr ((dvd_mul_left K₂ K₁).trans (mem_filter.mp hx).2)⟩⟩)
        (fun x₁ hx₁ x₂ hx₂ heq ↦ by
          have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcopN).mp
            ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
          rwa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx₁).1),
            Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx₂).1)] at hm)
        (fun ⟨u, v⟩ huv ↦ by
          obtain ⟨hu, hv⟩ := mem_product.mp huv
          obtain ⟨k, hk₁, hk₂⟩ := Nat.chineseRemainder hcopN u v
          have hw1 : k % (N₁ * N₂) % N₁ = u := by
            rw [Nat.mod_mod_of_dvd k (dvd_mul_right N₁ N₂), hk₁,
              Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hu).1)]
          have hw2 : k % (N₁ * N₂) % N₂ = v := by
            rw [Nat.mod_mod_of_dvd k (dvd_mul_left N₂ N₁), hk₂,
              Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hv).1)]
          exact ⟨k % (N₁ * N₂), mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (mul_pos hN₁ hN₂)),
            hcopK.mul_dvd_of_dvd_of_dvd ((Nat.dvd_mod_iff hK₁N₁).mp (hw1 ▸ (mem_filter.mp hu).2))
              ((Nat.dvd_mod_iff hK₂N₂).mp (hw2 ▸ (mem_filter.mp hv).2))⟩, Prod.ext hw1 hw2⟩)
        fun x _ ↦ by
          rw [hf p (mem_insert_self p S') _ _ (Int.natCast_modEq_iff.mpr (Nat.mod_modEq x N₁).symm)]
          exact congrArg _ (Finset.prod_congr rfl fun q hq ↦ hf q (mem_insert_of_mem hq) _ _
            ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq x N₂).symm).of_dvd
              (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun q ↦ q ^ e q) hq))))
    rw [prod_insert hpS', prod_insert hpS', prod_insert hpS']; simp_rw [prod_insert hpS']
    rw [hstep, ih hS' (fun q hq ↦ hc q (mem_insert_of_mem hq))
      (fun q hq ↦ hf q (mem_insert_of_mem hq))]

private lemma sum_divisors_prod_bool (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (F : ℕ → Bool → Bool → ℝ) :
    ∑ c₁ ∈ (∏ q ∈ S, q).divisors, ∑ c₂ ∈ (∏ q ∈ S, q).divisors,
        ∏ q ∈ S, F q (decide (q ∣ c₁)) (decide (q ∣ c₂)) =
      ∏ q ∈ S, (F q false false + F q true false + F q false true + F q true true) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S' hpS' ih =>
    have hp := hS p (mem_insert_self p S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    set P := ∏ q ∈ S', q
    have hP0 : P ≠ 0 := (Finset.prod_pos fun q hq ↦ (hS' q hq).pos).ne'
    have hcop : Nat.Coprime p P := prod_primes_coprime_of_notMem hS' hp hpS'
    have hP_eq : ∏ q ∈ insert p S', q = p * P := prod_insert hpS'
    rw [hP_eq, prod_insert hpS', sum_divisors_mul_of_coprime hcop hp.ne_zero hP0]
    simp_rw [sum_divisors_mul_of_coprime hcop hp.ne_zero hP0, hp.divisors, prod_insert hpS']
    have hdp (u c : ℕ) (hc : c ∈ P.divisors) : (p ∣ u * c) ↔ (p ∣ u) :=
      ⟨(hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hc)).dvd_of_dvd_mul_right,
        fun h ↦ dvd_mul_of_dvd_left h c⟩
    have hdq (u : ℕ) (hu : u ∈ ({1, p} : Finset ℕ)) (c q : ℕ) (hq : q ∈ S') :
        (q ∣ u * c) ↔ (q ∣ c) := by
      have hqu : Nat.Coprime q u := by
        rcases mem_insert.mp hu with rfl | hu'; · simp
        rw [mem_singleton.mp hu']
        exact (Nat.coprime_primes (hS' q hq) hp).mpr fun h ↦ hpS' (h ▸ hq)
      exact ⟨hqu.dvd_of_dvd_mul_left, fun hc ↦ dvd_mul_of_dvd_right hc u⟩
    trans ∑ u₁ ∈ ({1, p} : Finset ℕ), ∑ c₁ ∈ P.divisors, ∑ u₂ ∈ ({1, p} : Finset ℕ),
        ∑ c₂ ∈ P.divisors, F p (decide (p ∣ u₁)) (decide (p ∣ u₂)) *
          ∏ q ∈ S', F q (decide (q ∣ c₁)) (decide (q ∣ c₂))
    · refine sum_congr rfl fun u₁ hu₁ ↦ sum_congr rfl fun c₁ hc₁ ↦
        sum_congr rfl fun u₂ hu₂ ↦ sum_congr rfl fun c₂ hc₂ ↦ ?_
      rw [decide_eq_decide.mpr (hdp u₁ c₁ hc₁), decide_eq_decide.mpr (hdp u₂ c₂ hc₂)]
      exact congrArg _ (Finset.prod_congr rfl fun q hq ↦ by
        rw [decide_eq_decide.mpr (hdq u₁ hu₁ c₁ q hq),
          decide_eq_decide.mpr (hdq u₂ hu₂ c₂ q hq)])
    simp_rw [sum_comm (s := P.divisors) (t := ({1, p} : Finset ℕ)), ← mul_sum, ← sum_mul]
    rw [ih hS']; congr 1; simp_rw [sum_pair hp.ne_one.symm]; simp [hp.not_dvd_one]; ring

private noncomputable def selbergLocalEval (β α : ℝ) (q : ℕ) (b₁ b₂ : Bool) : ℝ :=
  (if b₁ then (q : ℝ) else 1) * (if b₂ then (q : ℝ) else 1) *
    if b₁ || b₂ then ((q : ℝ)⁻¹ * α) else β

private noncomputable def selbergLocalCoeff (β α : ℝ) (q : ℕ) (d₁ d₂ : Bool) : ℝ :=
  match d₁, d₂ with
  | false, false => β | true, false => α - β | false, true => α - β
  | true, true => ((q : ℝ) - 2) * α + β

private lemma squarefree_dvd_prod_primes_eq {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {k : ℕ} (hk : k ∣ ∏ q ∈ Q, q) : k = ∏ q ∈ Q, if q ∣ k then q else 1 := by
  have hsq := (squarefree_prod_primes hQ).squarefree_of_dvd hk
  have hsub : k.primeFactors ⊆ Q := fun q hq ↦ mem_of_prime_dvd_prod hQ
    (Nat.prime_of_mem_primeFactors hq) ((Nat.dvd_of_mem_primeFactors hq).trans hk)
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq,
    ← Finset.inter_eq_right.mpr hsub, ← Finset.prod_ite_mem Q _ _]
  exact Finset.prod_congr rfl fun q hq ↦ by simp [Nat.mem_primeFactors, hQ q hq, hsq.ne_zero]

private lemma squarefree_dvd_iff_primes {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {c : ℕ} (hc : c ∣ ∏ q ∈ Q, q) (k : ℕ) : c ∣ k ↔ ∀ q ∈ Q, q ∣ c → q ∣ k := by
  refine ⟨fun hck q _ hqc ↦ hqc.trans hck, fun hqck ↦ ?_⟩
  rw [← Nat.prod_primeFactors_of_squarefree ((squarefree_prod_primes hQ).squarefree_of_dvd hc)]
  exact prod_primes_dvd_of_mem (fun q hq ↦ Nat.prime_of_mem_primeFactors hq) fun q hq ↦
    hqck q (mem_of_prime_dvd_prod hQ (Nat.prime_of_mem_primeFactors hq)
      ((Nat.dvd_of_mem_primeFactors hq).trans hc)) (Nat.dvd_of_mem_primeFactors hq)

private lemma selberg_eval_prod_eq_sum_coeff (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (β α : ℕ → ℝ) (k₁ k₂ : ℕ) :
    ∏ q ∈ Q, selbergLocalEval (β q) (α q) q (decide (q ∣ k₁)) (decide (q ∣ k₂)) =
      ∑ c₁ ∈ (∏ q ∈ Q, q).divisors, ∑ c₂ ∈ (∏ q ∈ Q, q).divisors,
        if c₁ ∣ k₁ ∧ c₂ ∣ k₂ then
          ∏ q ∈ Q, selbergLocalCoeff (β q) (α q) q (decide (q ∣ c₁)) (decide (q ∣ c₂))
        else 0 := by
  let F : ℕ → Bool → Bool → ℝ := fun q d₁ d₂ ↦
    if (!d₁ || decide (q ∣ k₁)) && (!d₂ || decide (q ∣ k₂)) then
      selbergLocalCoeff (β q) (α q) q d₁ d₂ else 0
  have hF : ∀ q ∈ Q, F q false false + F q true false + F q false true + F q true true =
      selbergLocalEval (β q) (α q) q (decide (q ∣ k₁)) (decide (q ∣ k₂)) := fun q hq ↦ by
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hQ q hq).ne_zero
    by_cases h1 : q ∣ k₁ <;> by_cases h2 : q ∣ k₂ <;>
      simp [F, h1, h2, selbergLocalEval, selbergLocalCoeff] <;> field_simp; ring
  rw [← Finset.prod_congr rfl hF, ← sum_divisors_prod_bool Q hQ F]
  refine sum_congr rfl fun c₁ hc₁ ↦ sum_congr rfl fun c₂ hc₂ ↦ ?_
  have hcond : (c₁ ∣ k₁ ∧ c₂ ∣ k₂) ↔ ∀ q ∈ Q,
      ((!decide (q ∣ c₁) || decide (q ∣ k₁)) && (!decide (q ∣ c₂) || decide (q ∣ k₂))) = true := by
    rw [squarefree_dvd_iff_primes hQ (Nat.dvd_of_mem_divisors hc₁) k₁,
      squarefree_dvd_iff_primes hQ (Nat.dvd_of_mem_divisors hc₂) k₂]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2⟩ q hq ↦ ⟨imp_iff_not_or.mp (h1 q hq), imp_iff_not_or.mp (h2 q hq)⟩,
      fun h ↦ ⟨fun q hq hc1 ↦ (h q hq).1.resolve_left (not_not.mpr hc1),
        fun q hq hc2 ↦ (h q hq).2.resolve_left (not_not.mpr hc2)⟩⟩
  split_ifs with h12
  · exact Finset.prod_congr rfl fun q hq ↦ by
      dsimp only [F]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hcond.mp h12) q hq) h]
  · obtain ⟨q₀, hq₀Q, hq₀n⟩ := by have := mt hcond.mpr h12; push Not at this; exact this
    exact Finset.prod_eq_zero hq₀Q (by dsimp only [F]; simp [hq₀n])

private lemma sum_comm_1_3 {α β₁ β₂ β₃ : Type*} (s : Finset α) (t₁ : Finset β₁)
    (t₂ : Finset β₂) (t₃ : Finset β₃) (f : α → β₁ → β₂ → β₃ → ℝ) :
    (∑ a ∈ s, ∑ b₁ ∈ t₁, ∑ b₂ ∈ t₂, ∑ b₃ ∈ t₃, f a b₁ b₂ b₃) =
      ∑ b₁ ∈ t₁, ∑ b₂ ∈ t₂, ∑ b₃ ∈ t₃, ∑ a ∈ s, f a b₁ b₂ b₃ := by
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma selberg_double_sum_abs_le {P_sieve z M : ℕ} (hP_sq : Squarefree P_sieve)
    (hz : 1 ≤ z) (hM1 : 1 ≤ M) {Q_M : Finset ℕ} (hQM_subP : Q_M ⊆ P_sieve.primeFactors)
    (hPM_dvd_M : (∏ q ∈ Q_M, q) ∣ M) (hcop_Pcop_M : (P_sieve / ∏ q ∈ Q_M, q).Coprime M)
    (T : ℤ → ℝ) (hT_per : ∀ a₁ a₂ : ℤ, a₁ ≡ a₂ [ZMOD (M : ℤ)] → T a₁ = T a₂)
    (β α : ℕ → ℝ) (B_nonQM : ℝ)
    (hG_fac : ∀ k₁ ∈ (∏ q ∈ Q_M, q).divisors, ∀ k₂ ∈ (∏ q ∈ Q_M, q).divisors,
      (k₁ : ℝ) * (k₂ : ℝ) * ((M : ℝ)⁻¹ * ∑ x ∈ (range M).filter (k₁.lcm k₂ ∣ ·), T (x : ℤ)) =
        B_nonQM *
          ∏ q ∈ Q_M, selbergLocalEval (β q) (α q) q (decide (q ∣ k₁)) (decide (q ∣ k₂))) :
    let s := reciprocalDivisorSieve P_sieve hP_sq
    |∑ d₁ ∈ P_sieve.divisors.filter (· ≤ z), ∑ d₂ ∈ P_sieve.divisors.filter (· ≤ z),
      s.selbergWeight z d₁ * s.selbergWeight z d₂ *
        (((d₁.lcm d₂ * M : ℕ) : ℝ)⁻¹ *
          ∑ b ∈ (Finset.range (d₁.lcm d₂ * M)).filter (d₁.lcm d₂ ∣ ·), T (b : ℤ))| ≤
      |B_nonQM| * (s.selbergSum z)⁻¹ *
        ∏ q ∈ Q_M, (|β q| + 2 * |α q - β q| / ((q : ℝ) - 1) +
          |((q : ℝ) - 2) * α q + β q| / ((q : ℝ) - 1) ^ 2) := by
  intro s; have hP0 := hP_sq.ne_zero
  have hs_prod : s.prodPrimes = P_sieve := reciprocalDivisorSieve_prodPrimes P_sieve hP_sq
  have hS_pos : 0 < s.selbergSum z := lt_of_lt_of_le zero_lt_one (s.one_le_selbergSum hz)
  set P_M := ∏ q ∈ Q_M, q; set P_cop := P_sieve / P_M
  set U := P_M.divisors; set V := P_cop.divisors; set w := s.selbergWeight z
  have hQM_pr : ∀ q ∈ Q_M, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors (hQM_subP hq)
  have hPM_dvd_P : P_M ∣ P_sieve :=
    (Nat.prod_primeFactors_of_squarefree hP_sq) ▸ Finset.prod_dvd_prod_of_subset _ _ _ hQM_subP
  have hPM_mul_Pcop : P_M * P_cop = P_sieve := Nat.mul_div_cancel' hPM_dvd_P
  have hP_cop_sq := Nat.squarefree_mul_iff.mp (hPM_mul_Pcop.symm ▸ hP_sq)
  have hcop := hP_cop_sq.1; have hPM0 := hP_cop_sq.2.1.ne_zero; have hPcop0 := hP_cop_sq.2.2.ne_zero
  let avg : ℕ → ℕ → ℝ := fun d₁ d₂ ↦ ((d₁.lcm d₂ * M : ℕ) : ℝ)⁻¹ *
    ∑ b ∈ (Finset.range (d₁.lcm d₂ * M)).filter (d₁.lcm d₂ ∣ ·), T (b : ℤ)
  let L_wt : ℕ → ℕ → ℝ := fun c₁ c₂ ↦ ∑ l' ∈ V,
    if c₁ * l' ≤ z ∧ c₂ * l' ≤ z then s.selbergTerms l' / (s.selbergSum z) ^ 2 else 0
  have hL_abs : ∀ c₁ ∈ U, ∀ c₂ ∈ U, |L_wt c₁ c₂| ≤ (s.selbergSum z)⁻¹ := fun c₁ hc₁ c₂ _ ↦ by
    have hL_nn : 0 ≤ L_wt c₁ c₂ := sum_nonneg fun l' hl' ↦ by
      split_ifs; · exact div_nonneg (s.selbergTerms_pos (hs_prod ▸ (Nat.dvd_of_mem_divisors
        hl').trans (hPM_mul_Pcop ▸ dvd_mul_left P_cop P_M))).le (sq_nonneg _)
      · exact le_rfl
    rw [abs_of_nonneg hL_nn]; dsimp only [L_wt]; rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun l' hl' ↦ mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors (mem_filter.mp hl').1).trans (hPM_mul_Pcop ▸ dvd_mul_left _ _),
        hP0⟩, (Nat.le_mul_of_pos_left l' (Nat.pos_of_mem_divisors hc₁)).trans
      (mem_filter.mp hl').2.1⟩) fun l' hl' _ ↦ div_nonneg
      (s.selbergTerms_pos (hs_prod ▸ Nat.dvd_of_mem_divisors (mem_filter.mp hl').1)).le
      (sq_nonneg _)).trans_eq ?_
    simp_rw [div_eq_mul_inv, ← sum_mul, ← hs_prod, ← BoundingSieve.selbergSum_def]
    have := hS_pos.ne'; field_simp
  have hgcd_tot : ∀ l₁ ∈ V, ∀ l₂ ∈ V, (l₁.gcd l₂ : ℝ) =
      ∑ l' ∈ V, if l' ∣ l₁ ∧ l' ∣ l₂ then (Nat.totient l' : ℝ) else 0 := fun l₁ hl₁ l₂ _ ↦ by
    rw [← Nat.sum_totient (l₁.gcd l₂), Nat.cast_sum, ← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext l'; simp only [V, mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hPcop0, ne_eq,
        not_false_eq_true, and_true]
      exact ⟨fun ⟨h1, _⟩ ↦ ⟨h1.1.trans (Nat.dvd_of_mem_divisors hl₁), h1⟩,
        fun ⟨_, h1⟩ ↦ ⟨h1, Nat.gcd_ne_zero_left (Nat.pos_of_mem_divisors hl₁).ne'⟩⟩)
      fun _ _ ↦ rfl
  have hc_dvd_kl (c l' k l : ℕ) (hc : c ∈ U) (hl' : l' ∈ V) (hk : k ∈ U) (hl : l ∈ V) :
      (c * l' ∣ k * l) ↔ (c ∣ k ∧ l' ∣ l) :=
    ⟨fun h ↦ ⟨((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hc)).coprime_dvd_right
        (Nat.dvd_of_mem_divisors hl)).dvd_of_dvd_mul_right ((dvd_mul_right c l').trans h),
      ((hcop.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors hl')).coprime_dvd_right
        (Nat.dvd_of_mem_divisors hk)).dvd_of_dvd_mul_left ((dvd_mul_left l' c).trans h)⟩,
      fun ⟨h1, h2⟩ ↦ mul_dvd_mul h1 h2⟩
  have hext : ∑ d₁ ∈ P_sieve.divisors.filter (· ≤ z), ∑ d₂ ∈ P_sieve.divisors.filter (· ≤ z),
        w d₁ * w d₂ * avg d₁ d₂ =
      ∑ d₁ ∈ P_sieve.divisors, ∑ d₂ ∈ P_sieve.divisors, w d₁ * w d₂ * avg d₁ d₂ := by
    simp_rw [Finset.sum_filter]; refine sum_congr rfl fun d₁ _ ↦ ?_
    split_ifs with hd₁
    · refine sum_congr rfl fun d₂ _ ↦ ?_
      split_ifs with hd₂; · rfl
      rw [show w d₂ = 0 from s.selbergWeight_eq_zero_of_lt (lt_of_not_ge hd₂)]; ring
    · rw [show w d₁ = 0 from s.selbergWeight_eq_zero_of_lt (lt_of_not_ge hd₁)]
      exact (sum_eq_zero fun _ _ ↦ by ring).symm
  have hsplit : ∑ d₁ ∈ P_sieve.divisors, ∑ d₂ ∈ P_sieve.divisors, w d₁ * w d₂ * avg d₁ d₂ =
      B_nonQM * ∑ k₁ ∈ U, ∑ l₁ ∈ V, ∑ k₂ ∈ U, ∑ l₂ ∈ V, ∑ c₁ ∈ U, ∑ c₂ ∈ U, ∑ l' ∈ V,
        (∏ q ∈ Q_M, selbergLocalCoeff (β q) (α q) q (decide (q ∣ c₁)) (decide (q ∣ c₂))) *
          ((Nat.totient l' : ℝ) *
            ((if c₁ * l' ∣ k₁ * l₁ then s.nu (k₁ * l₁) * w (k₁ * l₁) else 0) *
            (if c₂ * l' ∣ k₂ * l₂ then s.nu (k₂ * l₂) * w (k₂ * l₂) else 0))) := by
    rw [← hPM_mul_Pcop, sum_divisors_mul_of_coprime hcop hPM0 hPcop0]
    simp_rw [sum_divisors_mul_of_coprime hcop hPM0 hPcop0]
    rw [Finset.mul_sum]; refine sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [Finset.mul_sum]; refine sum_congr rfl fun l₁ hl₁ ↦ ?_
    rw [Finset.mul_sum]; refine sum_congr rfl fun k₂ hk₂ ↦ ?_
    rw [Finset.mul_sum]; refine sum_congr rfl fun l₂ hl₂ ↦ ?_
    have hk₁d := Nat.dvd_of_mem_divisors hk₁; have hk₂d := Nat.dvd_of_mem_divisors hk₂
    have hl₁d := Nat.dvd_of_mem_divisors hl₁; have hl₂d := Nat.dvd_of_mem_divisors hl₂
    have hk1 : 1 ≤ k₁.lcm k₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero
      (Nat.pos_of_mem_divisors hk₁).ne' (Nat.pos_of_mem_divisors hk₂).ne')
    have hl1 : 1 ≤ l₁.lcm l₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero
      (Nat.pos_of_mem_divisors hl₁).ne' (Nat.pos_of_mem_divisors hl₂).ne')
    dsimp only [avg]
    rw [lcm_mul_of_dvd_coprime hcop hk₁d hk₂d hl₁d hl₂d,
      sum_range_filter_dvd_coprime hk1 hl1 hM1 ((Nat.lcm_dvd hk₁d hk₂d).trans hPM_dvd_M)
        (hcop_Pcop_M.coprime_dvd_left (Nat.lcm_dvd hl₁d hl₂d)) T hT_per,
      reciprocalDivisorSieve_nu_apply hP_sq (hPM_mul_Pcop ▸ mul_dvd_mul hk₁d hl₁d),
      reciprocalDivisorSieve_nu_apply hP_sq (hPM_mul_Pcop ▸ mul_dvd_mul hk₂d hl₂d)]
    have hne0 (x : ℕ) (hx : x ≠ 0) : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx
    have hk₁0 := hne0 k₁ (Nat.pos_of_mem_divisors hk₁).ne'
    have hl₁0 := hne0 l₁ (Nat.pos_of_mem_divisors hl₁).ne'
    have hk₂0 := hne0 k₂ (Nat.pos_of_mem_divisors hk₂).ne'
    have hl₂0 := hne0 l₂ (Nat.pos_of_mem_divisors hl₂).ne'
    have hlcm0 := hne0 (l₁.lcm l₂) (by omega); have hM0' := hne0 M (by omega)
    have hgcd_lcm : (l₁ : ℝ) * (l₂ : ℝ) * (l₁.lcm l₂ : ℝ)⁻¹ = (l₁.gcd l₂ : ℝ) := by
      have hgr : (l₁.gcd l₂ : ℝ) * (l₁.lcm l₂ : ℝ) = (l₁ : ℝ) * (l₂ : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm l₁ l₂
      rw [← hgr]; field_simp
    push_cast
    have hstep : w (k₁ * l₁) * w (k₂ * l₂) *
          ((l₁.lcm l₂ : ℝ)⁻¹ * ((M : ℝ)⁻¹ * ∑ x ∈ (range M).filter (k₁.lcm k₂ ∣ ·), T (x : ℤ))) =
        (((k₁ : ℝ) * (l₁ : ℝ))⁻¹ * w (k₁ * l₁)) * (((k₂ : ℝ) * (l₂ : ℝ))⁻¹ * w (k₂ * l₂)) *
          (l₁.gcd l₂ : ℝ) * ((k₁ : ℝ) * (k₂ : ℝ) *
            ((M : ℝ)⁻¹ * ∑ x ∈ (range M).filter (k₁.lcm k₂ ∣ ·), T (x : ℤ))) := by
      rw [← hgcd_lcm]; field_simp
    rw [hstep, hG_fac k₁ hk₁ k₂ hk₂, selberg_eval_prod_eq_sum_coeff Q_M hQM_pr β α k₁ k₂,
      hgcd_tot l₁ hl₁ l₂ hl₂]
    simp_rw [mul_sum, sum_mul]
    refine sum_congr rfl fun c₁ hc₁ ↦ sum_congr rfl fun c₂ hc₂ ↦ sum_congr rfl fun l' hl' ↦ ?_
    simp_rw [hc_dvd_kl c₁ l' k₁ l₁ hc₁ hl' hk₁ hl₁, hc_dvd_kl c₂ l' k₂ l₂ hc₂ hl' hk₂ hl₂]
    by_cases h11 : c₁ ∣ k₁ <;> by_cases h12 : c₂ ∣ k₂ <;>
      by_cases h21 : l' ∣ l₁ <;> by_cases h22 : l' ∣ l₂ <;> simp [h11, h12, h21, h22]
    ring
  have hS_factor : ∑ d₁ ∈ P_sieve.divisors.filter (· ≤ z), ∑ d₂ ∈ P_sieve.divisors.filter (· ≤ z),
        w d₁ * w d₂ * avg d₁ d₂ =
      B_nonQM * ∑ c₁ ∈ U, ∑ c₂ ∈ U,
        (∏ q ∈ Q_M, selbergLocalCoeff (β q) (α q) q (decide (q ∣ c₁)) (decide (q ∣ c₂))) *
          ((μ c₁ : ℝ) * (μ c₂ : ℝ) * s.selbergTerms c₁ * s.selbergTerms c₂ * L_wt c₁ c₂) := by
    rw [hext, hsplit]; congr 1
    conv_lhs => enter [2, k₁, 2, l₁, 2, k₂]; rw [sum_comm_1_3]
    conv_lhs => enter [2, k₁, 2, l₁]; rw [sum_comm_1_3]
    conv_lhs => enter [2, k₁]; rw [sum_comm_1_3]
    rw [sum_comm_1_3]; simp_rw [← Finset.mul_sum]
    refine sum_congr rfl fun c₁ hc₁ ↦ sum_congr rfl fun c₂ hc₂ ↦ ?_
    congr 1; dsimp only [L_wt]; simp_rw [Finset.mul_sum]; refine sum_congr rfl fun l' hl' ↦ ?_
    have htot_fac (A B : ℕ → ℕ → ℝ) :
        (∑ k₁ ∈ U, ∑ l₁ ∈ V, ∑ k₂ ∈ U, ∑ l₂ ∈ V, (Nat.totient l' : ℝ) * (A k₁ l₁ * B k₂ l₂)) =
        (Nat.totient l' : ℝ) * ((∑ k₁ ∈ U, ∑ l₁ ∈ V, A k₁ l₁) *
          (∑ k₂ ∈ U, ∑ l₂ ∈ V, B k₂ l₂)) := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hsingle (c : ℕ) (hc : c ∈ U) :
        (∑ k ∈ U, ∑ l ∈ V, if c * l' ∣ k * l then s.nu (k * l) * w (k * l) else 0) =
        if c * l' ≤ z then (μ c : ℝ) * (μ l' : ℝ) * s.selbergTerms c * s.selbergTerms l' /
          s.selbergSum z else 0 := by
      rw [← sum_divisors_mul_of_coprime hcop hPM0 hPcop0
        (fun d ↦ if c * l' ∣ d then s.nu d * w d else 0), hPM_mul_Pcop, ← hs_prod]
      have hcP := Nat.dvd_of_mem_divisors hc; have hl'P := Nat.dvd_of_mem_divisors hl'
      rw [s.sum_divisors_ite_dvd_nu_mul_selbergWeight z (hs_prod ▸
        Nat.mem_divisors.mpr ⟨hPM_mul_Pcop ▸ mul_dvd_mul hcP hl'P, hP0⟩)]
      split_ifs; · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        ((hcop.coprime_dvd_left hcP).coprime_dvd_right hl'P),
        s.selbergTerms_isMultiplicative.map_mul_of_coprime
          ((hcop.coprime_dvd_left hcP).coprime_dvd_right hl'P)]; push_cast; ring
      · rfl
    rw [htot_fac, hsingle c₁ hc₁, hsingle c₂ hc₂]
    by_cases h1z : c₁ * l' ≤ z <;> by_cases h2z : c₂ * l' ≤ z
    · simp only [h1z, h2z, ↓reduceIte, and_self]
      have hmu_sq : (μ l' : ℝ) ^ 2 = 1 := by
        rw [← sq_abs, ← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree
          (hP_cop_sq.2.2.squarefree_of_dvd (Nat.dvd_of_mem_divisors hl')), Int.cast_one, one_pow]
      have htot : (Nat.totient l' : ℝ) * s.selbergTerms l' = 1 := by
        rw [reciprocalDivisorSieve_selbergTerms_eq_inv_totient hP_sq
          ((Nat.dvd_of_mem_divisors hl').trans (hPM_mul_Pcop ▸ dvd_mul_left P_cop P_M))]
        exact mul_inv_cancel₀
          (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hl')).ne')
      linear_combination (μ c₁ : ℝ) * (μ c₂ : ℝ) * s.selbergTerms c₁ * s.selbergTerms c₂ *
        s.selbergTerms l' / s.selbergSum z ^ 2 *
        (hmu_sq * (Nat.totient l' : ℝ) * s.selbergTerms l' + htot)
    · simp [h1z, h2z]
    · simp [h1z, h2z]
    · simp [h1z, h2z]
  change |∑ d₁ ∈ P_sieve.divisors.filter (· ≤ z), ∑ d₂ ∈ P_sieve.divisors.filter (· ≤ z),
    w d₁ * w d₂ * avg d₁ d₂| ≤ _
  rw [hS_factor, abs_mul, mul_assoc (|B_nonQM|)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg B_nonQM)
  have hst_eq : ∀ c ∈ U, s.selbergTerms c = ∏ q ∈ Q_M, if q ∣ c then ((q : ℝ) - 1)⁻¹ else 1 :=
    fun c hc ↦ by
      have hcP := Nat.dvd_of_mem_divisors hc
      rw [reciprocalDivisorSieve_selbergTerms_eq_inv_totient hP_sq (hcP.trans hPM_dvd_P)]
      have htot_eq : Nat.totient c = ∏ q ∈ Q_M, if q ∣ c then q - 1 else 1 := by
        conv_lhs => rw [squarefree_dvd_prod_primes_eq hQM_pr hcP,
          show (∏ q ∈ Q_M, if q ∣ c then q else 1) = ∏ q ∈ Q_M, q ^ (if q ∣ c then 1 else 0) from
            Finset.prod_congr rfl fun q _ ↦ by split_ifs <;> simp,
          mult_prod_prime_pow Nat.totient Nat.totient_one
            (fun h ↦ Nat.totient_mul h) Q_M hQM_pr]
        exact Finset.prod_congr rfl fun q hq ↦ by
          split_ifs <;> simp [Nat.totient_prime (hQM_pr q hq)]
      rw [htot_eq, Nat.cast_prod, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun q hq ↦ by split_ifs <;> simp [Nat.cast_sub (hQM_pr q hq).pos]
  let Fabs : ℕ → Bool → Bool → ℝ := fun q d₁ d₂ ↦ |selbergLocalCoeff (β q) (α q) q d₁ d₂| *
    (if d₁ then ((q : ℝ) - 1)⁻¹ else 1) * (if d₂ then ((q : ℝ) - 1)⁻¹ else 1)
  have hpt_le : ∀ c₁ ∈ U, ∀ c₂ ∈ U,
      |(∏ q ∈ Q_M, selbergLocalCoeff (β q) (α q) q (decide (q ∣ c₁)) (decide (q ∣ c₂))) *
          ((μ c₁ : ℝ) * (μ c₂ : ℝ) * s.selbergTerms c₁ * s.selbergTerms c₂ * L_wt c₁ c₂)| ≤
        (s.selbergSum z)⁻¹ * ∏ q ∈ Q_M, Fabs q (decide (q ∣ c₁)) (decide (q ∣ c₂)) := by
    intro c₁ hc₁ c₂ hc₂
    have hmu (c : ℕ) (hc : c ∈ U) : |(μ c : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree
        (hP_cop_sq.2.1.squarefree_of_dvd (Nat.dvd_of_mem_divisors hc)), Int.cast_one]
    have hst1 := (s.selbergTerms_pos (hs_prod ▸ (Nat.dvd_of_mem_divisors hc₁).trans hPM_dvd_P)).le
    have hst2 := (s.selbergTerms_pos (hs_prod ▸ (Nat.dvd_of_mem_divisors hc₂).trans hPM_dvd_P)).le
    rw [abs_mul, Finset.abs_prod, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hst1,
      abs_of_nonneg hst2]
    calc _ ≤ (∏ q ∈ Q_M, |selbergLocalCoeff (β q) (α q) q (decide (q ∣ c₁)) (decide (q ∣ c₂))|) *
            (1 * 1 * s.selbergTerms c₁ * s.selbergTerms c₂ * (s.selbergSum z)⁻¹) := by
          gcongr; exacts [hmu c₁ hc₁, hmu c₂ hc₂, hL_abs c₁ hc₁ c₂ hc₂]
      _ = (s.selbergSum z)⁻¹ * ∏ q ∈ Q_M, Fabs q (decide (q ∣ c₁)) (decide (q ∣ c₂)) := by
          rw [hst_eq c₁ hc₁, hst_eq c₂ hc₂, show ∀ a b c d : ℝ, a * (1 * 1 * b * c * d) =
            d * (a * b * c) from fun _ _ _ _ ↦ by ring, ← Finset.prod_mul_distrib,
            ← Finset.prod_mul_distrib]
          exact congrArg _ (Finset.prod_congr rfl fun q _ ↦ by simp [Fabs])
  calc |∑ c₁ ∈ U, ∑ c₂ ∈ U,
          (∏ q ∈ Q_M, selbergLocalCoeff (β q) (α q) q (decide (q ∣ c₁)) (decide (q ∣ c₂))) *
            ((μ c₁ : ℝ) * (μ c₂ : ℝ) * s.selbergTerms c₁ * s.selbergTerms c₂ * L_wt c₁ c₂)|
      ≤ ∑ c₁ ∈ U, ∑ c₂ ∈ U,
          (s.selbergSum z)⁻¹ * ∏ q ∈ Q_M, Fabs q (decide (q ∣ c₁)) (decide (q ∣ c₂)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c₁ hc₁ ↦
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c₂ hc₂ ↦ hpt_le c₁ hc₁ c₂ hc₂))
    _ = (s.selbergSum z)⁻¹ *
          ∑ c₁ ∈ U, ∑ c₂ ∈ U, ∏ q ∈ Q_M, Fabs q (decide (q ∣ c₁)) (decide (q ∣ c₂)) := by
        simp_rw [← Finset.mul_sum]
    _ = (s.selbergSum z)⁻¹ * ∏ q ∈ Q_M,
          (|β q| + 2 * |α q - β q| / ((q : ℝ) - 1) +
            |((q : ℝ) - 2) * α q + β q| / ((q : ℝ) - 1) ^ 2) := by
        rw [sum_divisors_prod_bool Q_M hQM_pr Fabs]
        congr 1; refine Finset.prod_congr rfl fun q hq ↦ ?_
        have hq1 : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (hQM_pr q hq).ne_one)
        simp only [Fabs, selbergLocalCoeff, Bool.false_eq_true, ite_true, ite_false]
        field_simp; ring

/-- Selberg-CRT average bound for $2r$-fold products of normalized local exponential sums
over squarefree moduli $d_1, d_2 \mid P_{\mathrm{sieve}}$ below $z$. -/
theorem sum_selberg_prod_normedLocalExpSum_le {r : ℕ} (_hr : 1 ≤ r) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ C_avg : ℝ, 0 < C_avg ∧ ∀ (m n : Fin r → ℕ), (∀ i, 1 ≤ m i) → (∀ i, 1 ≤ n i) →
      ∀ (P_sieve z : ℕ) (hP_sq : Squarefree P_sieve), ¬ 2 ∣ P_sieve → 2 ≤ z →
        let s := reciprocalDivisorSieve P_sieve hP_sq
        let M := ∏ i : Fin r, m i * n i
        let T : ℤ → ℝ := fun a ↦
          ∏ i : Fin r, normedLocalExpSum a (m i) * normedLocalExpSum a (n i)
        let M₁ := ∏ q ∈ M.primeFactors.filter (M.factorization · = 1), q
        let R := ∏ q ∈ M.primeFactors.filter (2 ≤ M.factorization ·), q
        |∑ d₁ ∈ P_sieve.divisors.filter (· ≤ z), ∑ d₂ ∈ P_sieve.divisors.filter (· ≤ z),
          s.selbergWeight z d₁ * s.selbergWeight z d₂ *
            (((d₁.lcm d₂ * M : ℕ) : ℝ)⁻¹ *
              ∑ b ∈ (Finset.range (d₁.lcm d₂ * M)).filter (d₁.lcm d₂ ∣ ·), T (b : ℤ))| ≤
          C_avg * (s.selbergSum z)⁻¹ *
            (∏ i : Fin r, ((cubefullPart (m i) * cubefullPart (n i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
              ((m i * n i : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε')) / ((M₁ * R : ℕ) : ℝ) := by
  set C_r : ℝ := 24 + 13 * 27 ^ (2 * r) + 3 * 8 ^ (2 * r)
  obtain ⟨C_avg, hCavg_pos, hCavg⟩ :=
    exists_pos_const_pow_primeFactors_le (by positivity : 0 < C_r) hε'
  refine ⟨C_avg, hCavg_pos, fun m n hm hn P_sieve z hP_sq hP2 hz ↦ ?_⟩
  intro s M T M₁ R; have hP0 := hP_sq.ne_zero
  have hm0 : ∀ i, m i ≠ 0 := fun i ↦ Nat.ne_of_gt (hm i)
  have hn0 : ∀ i, n i ≠ 0 := fun i ↦ Nat.ne_of_gt (hn i)
  have hM1 : 1 ≤ M := Nat.succ_le_of_lt (Finset.prod_pos fun i _ ↦ mul_pos (hm i) (hn i))
  have hM0 := Nat.ne_of_gt hM1
  have hS_pos : 0 < s.selbergSum z := lt_of_lt_of_le zero_lt_one (s.one_le_selbergSum (by omega))
  set Q_M := P_sieve.primeFactors.filter (· ∣ M)
  set P_M := ∏ q ∈ Q_M, q; set P_cop := P_sieve / P_M
  have hQM_pr : ∀ q ∈ Q_M, q.Prime := fun q hq ↦
    Nat.prime_of_mem_primeFactors (filter_subset _ _ hq)
  have hPM_dvd_P : P_M ∣ P_sieve := (Nat.prod_primeFactors_of_squarefree hP_sq) ▸
    Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  have hPM_mul_Pcop : P_M * P_cop = P_sieve := Nat.mul_div_cancel' hPM_dvd_P
  have hcop_PM := (Nat.squarefree_mul_iff.mp (hPM_mul_Pcop.symm ▸ hP_sq)).1
  have hPM_dvd_M : P_M ∣ M := prod_primes_dvd_of_mem hQM_pr fun q hq ↦ (mem_filter.mp hq).2
  have hcop_Pcop_M : P_cop.Coprime M := Nat.coprime_of_dvd fun q hq hqP hqM ↦
    hq.not_dvd_one (hcop_PM.gcd_eq_one ▸ Nat.dvd_gcd (Finset.dvd_prod_of_mem _ (mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hq, hqP.trans (hPM_mul_Pcop ▸ dvd_mul_left P_cop P_M), hP0⟩, hqM⟩))
      hqP)
  have hT_per : ∀ a₁ a₂ : ℤ, a₁ ≡ a₂ [ZMOD (M : ℤ)] → T a₁ = T a₂ := fun a₁ a₂ ha ↦
    Finset.prod_congr rfl fun i _ ↦ by
      have hi : m i * n i ∣ M := Finset.dvd_prod_of_mem _ (mem_univ i)
      rw [normedLocalExpSum_congr (ha.of_dvd (Int.natCast_dvd_natCast.mpr
            ((dvd_mul_right _ _).trans hi))),
        normedLocalExpSum_congr (ha.of_dvd (Int.natCast_dvd_natCast.mpr
            ((dvd_mul_left _ _).trans hi)))]
  have hMPF_pr : ∀ q ∈ M.primeFactors, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors hq
  have he_eq : ∀ q, M.factorization q =
      ∑ i : Fin r, ((m i).factorization q + (n i).factorization q) :=
    fun q ↦ by
      rw [Nat.factorization_prod_apply (fun i _ ↦ mul_ne_zero (hm0 i) (hn0 i))]
      exact sum_congr rfl fun i _ ↦ by
        rw [Nat.factorization_mul (hm0 i) (hn0 i), Finsupp.coe_add, Pi.add_apply]
  let e : ℕ → ℕ := fun q ↦ M.factorization q
  let Tq : ℕ → ℤ → ℝ := fun q x ↦
    ∏ i : Fin r, normedLocalExpSum x (q ^ (m i).factorization q) *
      normedLocalExpSum x (q ^ (n i).factorization q)
  have hsub : ∀ i : Fin r, (m i).primeFactors ⊆ M.primeFactors ∧
      (n i).primeFactors ⊆ M.primeFactors := fun i ↦
    ⟨Nat.primeFactors_mono ((dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem _ (mem_univ i))) hM0,
      Nat.primeFactors_mono ((dvd_mul_left _ _).trans (Finset.dvd_prod_of_mem _ (mem_univ i))) hM0⟩
  have hT_fac : ∀ x : ℤ, T x = ∏ q ∈ M.primeFactors, Tq q x := fun x ↦ by
    have hval (f : Fin r → ℕ) (hf0 : ∀ i, f i ≠ 0)
        (hfsub : ∀ i, (f i).primeFactors ⊆ M.primeFactors)
        (i : Fin r) : normedLocalExpSum x (f i) =
          ∏ q ∈ M.primeFactors, normedLocalExpSum x (q ^ (f i).factorization q) := by
      conv_lhs => rw [← prod_primeFactors_subset_eq (hf0 i) (hfsub i)]
      exact mult_prod_prime_pow (normedLocalExpSum x) (normedLocalExpSum_one x)
        (normedLocalExpSum_mul_of_coprime (a := x)) M.primeFactors hMPF_pr _
    dsimp only [T, Tq]
    simp_rw [hval m hm0 (fun i ↦ (hsub i).1), hval n hn0 (fun i ↦ (hsub i).2),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_comm
  have hM_eq : M = ∏ q ∈ M.primeFactors, q ^ e q :=
    (prod_primeFactors_subset_eq hM0 Subset.rfl).symm
  have hTq_per : ∀ q ∈ M.primeFactors, ∀ x₁ x₂ : ℤ,
      x₁ ≡ x₂ [ZMOD (q ^ e q : ℕ)] → Tq q x₁ = Tq q x₂ := fun q _ x₁ x₂ hx ↦
    Finset.prod_congr rfl fun i _ ↦ by
      have hi := Finset.single_le_sum (f := fun j ↦ (m j).factorization q + (n j).factorization q)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      rw [← he_eq q] at hi
      rw [normedLocalExpSum_congr (hx.of_dvd (Int.natCast_dvd_natCast.mpr
            (pow_dvd_pow q ((Nat.le_add_right _ _).trans hi)))),
        normedLocalExpSum_congr (hx.of_dvd (Int.natCast_dvd_natCast.mpr
            (pow_dvd_pow q ((Nat.le_add_left _ _).trans hi))))]
  let βq : ℕ → ℝ := fun q ↦ ((q ^ e q : ℕ) : ℝ)⁻¹ * ∑ x ∈ range (q ^ e q), Tq q (x : ℤ)
  let αq : ℕ → ℝ := fun q ↦
    (q : ℝ) * ((q ^ e q : ℕ) : ℝ)⁻¹ * ∑ x ∈ (range (q ^ e q)).filter (q ∣ ·), Tq q (x : ℤ)
  have hQM_sub : Q_M ⊆ M.primeFactors := fun q hq ↦
    Nat.mem_primeFactors.mpr ⟨hQM_pr q hq, (mem_filter.mp hq).2, hM0⟩
  have hG_fac : ∀ k₁ ∈ P_M.divisors, ∀ k₂ ∈ P_M.divisors,
      (k₁ : ℝ) * (k₂ : ℝ) * ((M : ℝ)⁻¹ * ∑ x ∈ (range M).filter (k₁.lcm k₂ ∣ ·), T (x : ℤ)) =
        (∏ q ∈ M.primeFactors \ Q_M, βq q) *
          ∏ q ∈ Q_M, selbergLocalEval (βq q) (αq q) q (decide (q ∣ k₁)) (decide (q ∣ k₂)) := by
    intro k₁ hk₁ k₂ hk₂
    have hk₁_dvd := Nat.dvd_of_mem_divisors hk₁; have hk₂_dvd := Nat.dvd_of_mem_divisors hk₂
    let c : ℕ → ℕ := fun q ↦ if q ∈ Q_M ∧ (q ∣ k₁ ∨ q ∣ k₂) then q else 1
    have hc_eq : ∏ q ∈ M.primeFactors, c q = k₁.lcm k₂ := by
      have hlcm : k₁.lcm k₂ = ∏ q ∈ Q_M, if q ∣ k₁ ∨ q ∣ k₂ then q else 1 := by
        conv_lhs => rw [squarefree_dvd_prod_primes_eq hQM_pr (Nat.lcm_dvd hk₁_dvd hk₂_dvd)]
        exact Finset.prod_congr rfl fun q hq ↦ by
          simp [show q ∣ k₁.lcm k₂ ↔ q ∣ k₁ ∨ q ∣ k₂ from
            ⟨fun hd ↦ (hQM_pr q hq).dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul k₁ k₂)),
              fun h ↦ h.elim (·.trans (Nat.dvd_lcm_left _ _)) (·.trans (Nat.dvd_lcm_right _ _))⟩]
      rw [← Finset.prod_sdiff hQM_sub, hlcm,
        Finset.prod_eq_one (fun q hq ↦ by simp [c, (mem_sdiff.mp hq).2]), one_mul]
      exact Finset.prod_congr rfl fun q hq ↦ by simp [c, hq]
    have hcrt := crt_sum_range_filter_dvd M.primeFactors hMPF_pr e c (fun q hq ↦ by
      have he1 : 1 ≤ e q := Nat.one_le_iff_ne_zero.mpr
        (Finsupp.mem_support_iff.mp (Nat.support_factorization M ▸ hq))
      dsimp only [c]; split_ifs; exacts [dvd_pow_self q (by omega), one_dvd _]) Tq hTq_per
    rw [← hM_eq, hc_eq] at hcrt
    have hM_inv : (M : ℝ)⁻¹ = ∏ q ∈ M.primeFactors, ((q ^ e q : ℕ) : ℝ)⁻¹ := by
      conv_lhs => rw [hM_eq, Nat.cast_prod, ← Finset.prod_inv_distrib]
    simp_rw [hT_fac, hcrt, hM_inv]; rw [← Finset.prod_sdiff hQM_sub, ← Finset.prod_sdiff hQM_sub]
    have h1 : (∏ q ∈ M.primeFactors \ Q_M, ((q ^ e q : ℕ) : ℝ)⁻¹) *
        (∏ q ∈ M.primeFactors \ Q_M, ∑ x ∈ (range (q ^ e q)).filter (c q ∣ ·), Tq q (x : ℤ)) =
        ∏ q ∈ M.primeFactors \ Q_M, βq q := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun q hq ↦ by simp [βq, c, (mem_sdiff.mp hq).2]
    have h2 : (k₁ : ℝ) * (k₂ : ℝ) * ((∏ q ∈ Q_M, ((q ^ e q : ℕ) : ℝ)⁻¹) *
          (∏ q ∈ Q_M, ∑ x ∈ (range (q ^ e q)).filter (c q ∣ ·), Tq q (x : ℤ))) =
        ∏ q ∈ Q_M, selbergLocalEval (βq q) (αq q) q (decide (q ∣ k₁)) (decide (q ∣ k₂)) := by
      conv_lhs => rw [squarefree_dvd_prod_primes_eq hQM_pr hk₁_dvd,
        squarefree_dvd_prod_primes_eq hQM_pr hk₂_dvd, Nat.cast_prod, Nat.cast_prod]
      simp_rw [apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_one]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hQM_pr q hq).ne_zero
      have hqe0 : ((q ^ e q : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (pow_ne_zero _ (hQM_pr q hq).ne_zero)
      by_cases h1q : q ∣ k₁ <;> by_cases h2q : q ∣ k₂
      · simp only [selbergLocalEval, αq, βq, c, hq, h1q, h2q, decide_true, Bool.or_true,
          ite_true, true_and, or_self]
        field_simp
      · simp only [selbergLocalEval, αq, βq, c, hq, h1q, h2q, decide_true, decide_false,
          Bool.or_false, Bool.false_eq_true, ite_true, ite_false, mul_one,
          true_and, or_false]
        field_simp
      · simp only [selbergLocalEval, αq, βq, c, hq, h1q, h2q, decide_true, decide_false,
          Bool.false_or, Bool.false_eq_true, ite_true, ite_false, one_mul,
          true_and, false_or]
        field_simp
      · simp only [selbergLocalEval, αq, βq, c, hq, h1q, h2q, decide_false, Bool.or_self,
          Bool.false_eq_true, ite_false, mul_one, one_mul, true_and, or_self]
        rw [Finset.filter_eq_self.mpr fun _ _ ↦ one_dvd _]
    rw [← h1, ← h2]; ring
  have htri := selberg_double_sum_abs_le (z := z) hP_sq (by omega) hM1 (filter_subset _ _) hPM_dvd_M
    hcop_Pcop_M T hT_per βq αq (∏ q ∈ M.primeFactors \ Q_M, βq q) hG_fac
  by_cases hM1_vanish : ∃ q ∈ M.primeFactors, M.factorization q = 1 ∧ ¬ q ∣ P_sieve
  · obtain ⟨q₀, hq₀M, hfacq₀, hnq₀P⟩ := hM1_vanish
    have hβq₀ : βq q₀ = 0 := by
      dsimp only [βq, Tq]
      rw [show e q₀ = 1 from hfacq₀, pow_one, sum_range_prime_pow_prod_normedLocalExpSum_eq_zero
        (hMPF_pr q₀ hq₀M) _ _ ((he_eq q₀).symm.trans hfacq₀), mul_zero]
    dsimp only at htri
    rw [Finset.prod_eq_zero (mem_sdiff.mpr ⟨hq₀M, fun h ↦ hnq₀P (Nat.dvd_of_mem_primeFactors
      (mem_filter.mp h).1)⟩) hβq₀, abs_zero, zero_mul, zero_mul] at htri
    have : 0 ≤ ∏ i : Fin r, ((cubefullPart (m i) * cubefullPart (n i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        ((m i * n i : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε') := Finset.prod_nonneg fun _ _ ↦ by positivity
    exact htri.trans (by positivity)
  · push Not at hM1_vanish
    let ProdQ : ℕ → ℝ := fun q ↦ ∏ i : Fin r,
      ((cubefullPart (q ^ (m i).factorization q) *
          cubefullPart (q ^ (n i).factorization q) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        ((q ^ (m i).factorization q * q ^ (n i).factorization q : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
    have hProdQ_eq : ∏ q ∈ M.primeFactors, ProdQ q =
        ∏ i : Fin r, ((cubefullPart (m i) * cubefullPart (n i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          ((m i * n i : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
      have hcub (f : Fin r → ℕ) (hf0 : ∀ i, f i ≠ 0)
          (hfsub : ∀ i, (f i).primeFactors ⊆ M.primeFactors)
          (i : Fin r) : (cubefullPart (f i) : ℝ) =
            ∏ q ∈ M.primeFactors, (cubefullPart (q ^ (f i).factorization q) : ℝ) := by
        conv_lhs => rw [← prod_primeFactors_subset_eq (hf0 i) (hfsub i)]
        exact_mod_cast mult_prod_prime_pow cubefullPart cubefullPart_one cubefullPart_mul
          M.primeFactors hMPF_pr _
      rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity),
        Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)]
      simp_rw [Nat.cast_mul, prod_mul_distrib]
      rw [← hcub m hm0 (fun k ↦ (hsub k).1) i, ← hcub n hn0 (fun k ↦ (hsub k).2) i,
        ← Nat.cast_prod, prod_primeFactors_subset_eq (hm0 i) (hsub i).1,
        ← Nat.cast_prod, prod_primeFactors_subset_eq (hn0 i) (hsub i).2]
    have hM1R_eq : (M₁ * R : ℕ) = ∏ q ∈ M.primeFactors, q := by
      have hfil : M.primeFactors.filter (2 ≤ M.factorization ·) =
          M.primeFactors.filter (fun q ↦ ¬ M.factorization q = 1) := by
        ext q; simp only [mem_filter]; refine and_congr_right fun hq ↦ ?_
        have := Nat.one_le_iff_ne_zero.mpr
          (Finsupp.mem_support_iff.mp (Nat.support_factorization M ▸ hq)); omega
      dsimp only [M₁, R]; rw [hfil, Finset.prod_filter_mul_prod_filter_not]
    have hq_non_QM : ∀ q ∈ M.primeFactors \ Q_M, |βq q| ≤ C_r * ProdQ q / (q : ℝ) := fun q hq ↦ by
      have hqM := (mem_sdiff.mp hq).1
      have hpos : 1 ≤ M.factorization q := Nat.one_le_iff_ne_zero.mpr
        (Finsupp.mem_support_iff.mp (Nat.support_factorization M ▸ hqM))
      have hne1 : M.factorization q ≠ 1 := fun h1 ↦ (mem_sdiff.mp hq).2 (mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hMPF_pr q hqM, hM1_vanish q hqM h1, hP0⟩,
          Nat.dvd_of_mem_primeFactors hqM⟩)
      have hb := abs_avg_prime_pow_prod_normedLocalExpSum_le (hMPF_pr q hqM)
        (fun i ↦ (m i).factorization q) (fun i ↦ (n i).factorization q)
        ((he_eq q).symm ▸ (by omega))
      rw [← he_eq q] at hb
      refine hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
        (Finset.prod_nonneg fun _ _ ↦ by positivity)) (Nat.cast_nonneg q))
      dsimp only [C_r]; linarith [pow_pos (by norm_num : (0 : ℝ) < 27) (2 * r),
        pow_pos (by norm_num : (0 : ℝ) < 8) (2 * r)]
    have hq_QM : ∀ q ∈ Q_M, |βq q| + 2 * |αq q - βq q| / ((q : ℝ) - 1) +
        |((q : ℝ) - 2) * αq q + βq q| / ((q : ℝ) - 1) ^ 2 ≤ C_r * ProdQ q / (q : ℝ) := fun q hq ↦ by
      have hq3 : 3 ≤ q := by
        have hq2 : q ≠ 2 := fun h ↦ hP2 (h ▸ Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1)
        have := (hQM_pr q hq).two_le; omega
      have he1 : 1 ≤ ∑ i : Fin r, ((m i).factorization q + (n i).factorization q) := by
        rw [← he_eq q]; exact Nat.one_le_iff_ne_zero.mpr
          (Finsupp.mem_support_iff.mp (Nat.support_factorization M ▸ hQM_sub hq))
      have hb := selbergLocalFactor_prime_pow_le (hQM_pr q hq) hq3
        (fun i ↦ (m i).factorization q) (fun i ↦ (n i).factorization q) he1
      rwa [← he_eq q] at hb
    have hprod_bd : (∏ q ∈ M.primeFactors \ Q_M, |βq q|) *
        (∏ q ∈ Q_M, (|βq q| + 2 * |αq q - βq q| / ((q : ℝ) - 1) +
          |((q : ℝ) - 2) * αq q + βq q| / ((q : ℝ) - 1) ^ 2)) ≤
        C_r ^ M.primeFactors.card * (∏ q ∈ M.primeFactors, ProdQ q) / ((M₁ * R : ℕ) : ℝ) := by
      have hq_nn : ∀ q ∈ Q_M, 0 ≤ |βq q| + 2 * |αq q - βq q| / ((q : ℝ) - 1) +
          |((q : ℝ) - 2) * αq q + βq q| / ((q : ℝ) - 1) ^ 2 := fun q hq ↦ by
        have : (0 : ℝ) < (q : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (hQM_pr q hq).one_lt)
        positivity
      refine (mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hq_non_QM)
        (Finset.prod_le_prod₀ hq_nn hq_QM) (Finset.prod_nonneg hq_nn)
        (Finset.prod_nonneg fun _ _ ↦ by positivity)).trans_eq ?_
      rw [Finset.prod_sdiff hQM_sub]
      simp_rw [div_eq_mul_inv, prod_mul_distrib, prod_const, Finset.prod_inv_distrib]
      rw [← Nat.cast_prod (fun q ↦ q) M.primeFactors, hM1R_eq]
    have hmerge : (M : ℝ) ^ ε' * (∏ q ∈ M.primeFactors, ProdQ q) =
        ∏ i : Fin r, ((cubefullPart (m i) * cubefullPart (n i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          ((m i * n i : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε') := by
      rw [hProdQ_eq, show (M : ℝ) ^ ε' = ∏ i : Fin r, ((m i * n i : ℕ) : ℝ) ^ ε' from by
          dsimp only [M]
          rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _)],
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Real.rpow_add (Nat.cast_pos.mpr (mul_pos (hm i) (hn i)))]; ring
    dsimp only at htri; rw [Finset.abs_prod] at htri
    calc _ ≤ (s.selbergSum z)⁻¹ * ((∏ q ∈ M.primeFactors \ Q_M, |βq q|) *
            ∏ q ∈ Q_M, (|βq q| + 2 * |αq q - βq q| / ((q : ℝ) - 1) +
              |((q : ℝ) - 2) * αq q + βq q| / ((q : ℝ) - 1) ^ 2)) := htri.trans_eq (by ring)
      _ ≤ (s.selbergSum z)⁻¹ *
            (C_r ^ M.primeFactors.card * (∏ q ∈ M.primeFactors, ProdQ q) / ((M₁ * R : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_bd (inv_nonneg.mpr hS_pos.le)
      _ ≤ (s.selbergSum z)⁻¹ *
            ((C_avg * (M : ℝ) ^ ε') * (∏ q ∈ M.primeFactors, ProdQ q) / ((M₁ * R : ℕ) : ℝ)) := by
          gcongr; exact hCavg M hM1
      _ = _ := by rw [mul_assoc C_avg, hmerge]; simp only [mul_div_assoc]; ring


end Papers.arxiv_2304_08674
