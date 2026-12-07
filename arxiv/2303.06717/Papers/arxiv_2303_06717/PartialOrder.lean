module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Stern, "On the Number of Distinct
   Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With Tiles of Fixed Size", arXiv:2303.06717,
   https://arxiv.org/abs/2303.06717v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06717.InclusionExclusion
public import PaperLib.NumberTheory.ArithmeticFunction.OrderedFactorization
public import Mathlib.Data.Nat.Factorization.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Order and Ordered-Factorization Enumeration

This module formalizes Section 4.1 of Jesse Stern, *On the Number of
Distinct Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With Tiles of Fixed Size*
(`arXiv:2303.06717`), together with the exact ordered-factorization enumeration of
$|\mathcal{T}(a, [ab])|$ and the universal quadratic upper bound $2 n^2$:

- Length-graded ordered factorizations `orderedFactorizationsOfLen`, `ordFactCount` ($f_r(n)$),
  and `ordFactSum` ($F_r(n) = f_r(n) + f_{r-1}(n)$ for $r \ge 1$), reusing
  `Nat.orderedFactorizations` and `ArithmeticFunction.orderedFactorization`.
- `card_tilings_eq_sum_ordFactSum` and `card_tilings_eq_sum_ordFactSum_of_le`: exact identity
  $|\mathcal{T}(a, [ab])| = \sum_{r=1}^{ab+1} F_r(a) F_r(b)$.
- `orderedFactorization_le_sq`, `sum_divisors_card_tilings`, and `card_tilings_le_two_mul_sq`:
  Kalmár's quadratic upper bound, the divisor sum
  $\sum_{\alpha \mid n} |\mathcal{T}(\alpha, [n])| = 2 H(n)$ ($n \ge 2$), and
  $|\mathcal{T}(\alpha, [n])| \le 2 n^2$ for all $\alpha, n \in \mathbb{N}$.
- `ordFactCount_mul_prime`, `ordFactSum_mul_prime`: prime-multiplication recurrences, implying
  log-concavity, total positivity ($\mathrm{TP}_2$) along divisibility, and log-submodularity
  for `ordFactSum`.
- `lemma_partialOrder`: formalization of Lemma .
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2303_06717

/-! ### 1. Length-Graded Ordered Factorizations -/

/-- The finite set of ordered factorizations of `n` of length `r` into factors `> 1`. -/
def orderedFactorizationsOfLen (r n : ℕ) : Finset (List ℕ) :=
  n.orderedFactorizations.filter fun l ↦ l.length = r

lemma orderedFactorizationsOfLen_def (r n : ℕ) :
    orderedFactorizationsOfLen r n = n.orderedFactorizations.filter fun l ↦ l.length = r := by
  unfold orderedFactorizationsOfLen; rfl

/-- The number $f_r(n)$ of ordered factorizations of `n` of length `r` into factors `> 1`. -/
def ordFactCount (r n : ℕ) : ℕ :=
  (orderedFactorizationsOfLen r n).card

lemma ordFactCount_def (r n : ℕ) :
    ordFactCount r n = (orderedFactorizationsOfLen r n).card := by
  unfold ordFactCount; rfl

/-- The shifted sum $F_r(n) = f_r(n) + f_{r-1}(n)$ for $r \ge 1$, with $F_0(n) = 0$. -/
def ordFactSum (r n : ℕ) : ℕ :=
  if r = 0 then 0 else ordFactCount r n + ordFactCount (r - 1) n

lemma ordFactSum_def (r n : ℕ) :
    ordFactSum r n = if r = 0 then 0 else ordFactCount r n + ordFactCount (r - 1) n := by
  unfold ordFactSum; rfl

/-- The total number $\Omega(n)$ of prime factors of `n`, counted with multiplicity. -/
def bigOmega (n : ℕ) : ℕ :=
  n.primeFactorsList.length

lemma bigOmega_def (n : ℕ) : bigOmega n = n.primeFactorsList.length := by
  unfold bigOmega; rfl

@[simp]
lemma bigOmega_one : bigOmega 1 = 0 := by simp [bigOmega]

lemma bigOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  simp only [bigOmega, (Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

lemma bigOmega_prime {p : ℕ} (hp : p.Prime) : bigOmega p = 1 := by
  simp [bigOmega, Nat.primeFactorsList_prime hp]

lemma bigOmega_pos_of_one_lt {n : ℕ} (hn : 1 < n) : 0 < bigOmega n :=
  List.length_pos_of_ne_nil ((Nat.primeFactorsList_ne_nil n).mpr hn)

lemma bigOmega_le_self {n : ℕ} : bigOmega n ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp [bigOmega]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1; · simp
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd hn1
    have hk : k ≠ 0 := fun h0 ↦ hn (by simp [h0])
    rw [bigOmega_mul hp.ne_zero hk, bigOmega_prime hp]
    have := ih k (by nlinarith [hp.one_lt, Nat.pos_of_ne_zero hk]) hk
    nlinarith [hp.two_le, Nat.pos_of_ne_zero hk]

lemma mem_orderedFactorizationsOfLen {r n : ℕ} (hn : n ≠ 0) {l : List ℕ} :
    l ∈ orderedFactorizationsOfLen r n ↔
      (∀ x ∈ l, 1 < x) ∧ l.prod = n ∧ l.length = r := by
  simp only [orderedFactorizationsOfLen, Finset.mem_filter, Nat.mem_orderedFactorizations hn,
    and_assoc]

@[simp]
lemma ordFactCount_zero_one : ordFactCount 0 1 = 1 := by
  simp [ordFactCount, orderedFactorizationsOfLen, Finset.filter_singleton]

@[simp]
lemma ordFactCount_succ_one (r : ℕ) : ordFactCount (r + 1) 1 = 0 := by
  simp [ordFactCount, orderedFactorizationsOfLen]

lemma ordFactCount_zero_of_one_lt {n : ℕ} (hn : 1 < n) : ordFactCount 0 n = 0 := by
  rw [ordFactCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro l hl
  obtain ⟨_, hprod, hlen⟩ := (mem_orderedFactorizationsOfLen (by omega)).mp hl
  rw [List.length_eq_zero_iff.mp hlen, List.prod_nil] at hprod; omega

@[simp]
lemma ordFactSum_zero (n : ℕ) : ordFactSum 0 n = 0 := by simp [ordFactSum]

lemma ordFactSum_succ (r n : ℕ) :
    ordFactSum (r + 1) n = ordFactCount (r + 1) n + ordFactCount r n := by
  simp [ordFactSum]

@[simp]
lemma ordFactSum_one_one : ordFactSum 1 1 = 1 := by simp [ordFactSum]

lemma ordFactSum_of_two_le_one {r : ℕ} (hr : 2 ≤ r) : ordFactSum r 1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; simp [ordFactSum]

lemma ordFactCount_succ_eq_sum_properDivisors {n : ℕ} (hn : 1 < n) (r : ℕ) :
    ordFactCount (r + 1) n = ∑ m ∈ n.properDivisors, ordFactCount r m := by
  have hfilt : orderedFactorizationsOfLen (r + 1) n =
      n.properDivisors.biUnion fun m ↦
        (orderedFactorizationsOfLen r m).image fun l ↦ (n / m) :: l := by
    rw [orderedFactorizationsOfLen, Nat.orderedFactorizations_of_one_lt hn, Finset.filter_biUnion]
    refine Finset.biUnion_congr rfl fun m _ ↦ ?_
    ext l; simp only [orderedFactorizationsOfLen, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨l', hl', h⟩, hlen⟩ ↦ ⟨l', ⟨hl', by simpa [← h] using hlen⟩, h⟩,
      fun ⟨l', ⟨hl', hlen⟩, h⟩ ↦ ⟨⟨l', hl', h⟩, by simp [← h, hlen]⟩⟩
  rw [ordFactCount, hfilt, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2, ordFactCount]
  · intro m₁ hm₁ m₂ hm₂ hne
    rw [Function.onFun, Finset.disjoint_left]; intro l hl₁ hl₂
    rcases Finset.mem_image.mp hl₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hl₂ with ⟨_, _, heq⟩
    have hq : n / m₁ = n / m₂ := (List.cons.inj heq).1.symm
    have h1 := Nat.mul_div_cancel' (Nat.mem_properDivisors.mp (Finset.mem_coe.mp hm₁)).1
    have h2 := Nat.mul_div_cancel' (Nat.mem_properDivisors.mp (Finset.mem_coe.mp hm₂)).1
    have hqp : 0 < n / m₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at h1; omega
    exact hne (Nat.eq_of_mul_eq_mul_right hqp (by rw [h1, hq, h2]))

private lemma length_le_bigOmega_prod :
    ∀ l : List ℕ, (∀ x ∈ l, 1 < x) → l.length ≤ bigOmega l.prod
  | [], _ => by simp
  | a :: t, h => by
    have ha := h a List.mem_cons_self
    have ht : ∀ x ∈ t, 1 < x := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    have ht0 : t.prod ≠ 0 := List.prod_ne_zero fun h0 ↦ by have := ht 0 h0; omega
    rw [List.length_cons, List.prod_cons, bigOmega_mul (by omega) ht0]
    have := bigOmega_pos_of_one_lt ha; have := length_le_bigOmega_prod t ht; omega

lemma ordFactCount_eq_zero_of_bigOmega_lt {n r : ℕ} (hn : 0 < n) (hr : bigOmega n < r) :
    ordFactCount r n = 0 := by
  rw [ordFactCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro l hl
  obtain ⟨hgt, hprod, hlen⟩ := (mem_orderedFactorizationsOfLen (Nat.ne_of_gt hn)).mp hl
  have := length_le_bigOmega_prod l hgt; rw [hprod, hlen] at this; omega

private lemma exists_orderedFactorization_of_len {n : ℕ} (hn : 1 < n) :
    ∀ {r : ℕ}, 1 ≤ r → r ≤ bigOmega n → (orderedFactorizationsOfLen r n).Nonempty := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr1 hro
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · exact ⟨[n], (mem_orderedFactorizationsOfLen (by omega)).mpr
        ⟨fun x hx ↦ (List.mem_singleton.mp hx) ▸ hn, by simp, rfl⟩⟩
    · obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hm_pos : 0 < m := by rcases Nat.eq_zero_or_pos m with rfl | h <;> [simp at hn; exact h]
      have hbo : bigOmega (p * m) = 1 + bigOmega m := by
        rw [bigOmega_mul hp.ne_zero (Nat.ne_of_gt hm_pos), bigOmega_prime hp]
      have hm1 : 1 < m := by
        rcases eq_or_lt_of_le (show 1 ≤ m by omega) with h | h
        · have hm_eq : m = 1 := h.symm
          subst hm_eq; rw [mul_one, bigOmega_prime hp] at hro; omega
        · exact h
      obtain ⟨l', hl'⟩ := ih m (by nlinarith [hp.one_lt]) hm1 (by omega : 1 ≤ r - 1) (by omega)
      obtain ⟨hgt', hprod', hlen'⟩ :=
        (mem_orderedFactorizationsOfLen (Nat.ne_of_gt hm_pos)).mp hl'
      refine ⟨p :: l', (mem_orderedFactorizationsOfLen (by positivity)).mpr
        ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hp.one_lt) (hgt' x),
          by simp [hprod'], by simp [hlen']; omega⟩⟩

lemma ordFactCount_pos_iff {n r : ℕ} (hn : 1 < n) :
    0 < ordFactCount r n ↔ 1 ≤ r ∧ r ≤ bigOmega n := by
  refine ⟨fun hpos ↦ ?_, fun ⟨hr1, hro⟩ ↦
    Finset.card_pos.mpr (exists_orderedFactorization_of_len hn hr1 hro)⟩
  obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
  obtain ⟨hgt, hprod, hlen⟩ := (mem_orderedFactorizationsOfLen (by omega)).mp hl
  have hle := length_le_bigOmega_prod l hgt; rw [hprod, hlen] at hle
  exact ⟨by by_contra h0; rw [show r = 0 by omega, ordFactCount_zero_of_one_lt hn] at hpos; omega,
    hle⟩

lemma ordFactSum_pos_iff {n r : ℕ} (hn : 0 < n) :
    0 < ordFactSum r n ↔ 1 ≤ r ∧ r ≤ bigOmega n + 1 := by
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with h1 | hn1
  · subst h1; simp only [bigOmega_one, Nat.zero_add]
    refine ⟨fun hpos ↦ ?_, fun hr ↦ by rw [show r = 1 by omega]; simp⟩
    rcases eq_or_ne r 0 with rfl | hr0; · simp at hpos
    rcases eq_or_ne r 1 with rfl | hr1; · omega
    rw [ordFactSum_of_two_le_one (by omega)] at hpos; omega
  · constructor
    · intro hpos
      rcases eq_or_ne r 0 with rfl | hr0; · simp at hpos
      refine ⟨by omega, ?_⟩; by_contra hgt; push Not at hgt
      rw [ordFactSum, ite_eq_right_of_eq_false _ _ (eq_false hr0),
        ordFactCount_eq_zero_of_bigOmega_lt hn (by omega),
        ordFactCount_eq_zero_of_bigOmega_lt hn (by omega)] at hpos; omega
    · rintro ⟨hr1, hro⟩
      rw [ordFactSum, ite_eq_right_of_eq_false _ _ (eq_false (by omega : r ≠ 0))]
      rcases eq_or_lt_of_le hro with rfl | hlt
      · have := (ordFactCount_pos_iff hn1).mpr ⟨bigOmega_pos_of_one_lt hn1, le_rfl⟩
        simp only [Nat.add_sub_cancel]; omega
      · have := (ordFactCount_pos_iff hn1).mpr ⟨hr1, by omega⟩; omega

lemma ordFactSum_eq_zero_of_bigOmega_add_one_lt {n r : ℕ} (hn : 0 < n)
    (hr : bigOmega n + 1 < r) : ordFactSum r n = 0 := by
  by_contra hne; have := (ordFactSum_pos_iff hn).mp (Nat.pos_of_ne_zero hne); omega

lemma sum_ordFactCount_eq_orderedFactorization {n N : ℕ} (hn : 0 < n) (hN : bigOmega n ≤ N) :
    ∑ r ∈ Finset.range (N + 1), ordFactCount r n = ArithmeticFunction.orderedFactorization n := by
  rw [ArithmeticFunction.orderedFactorization_apply]
  refine (Finset.card_eq_sum_card_fiberwise fun l hl ↦ ?_).symm
  obtain ⟨hgt, hprod⟩ := (Nat.mem_orderedFactorizations (Nat.ne_of_gt hn)).mp hl
  have := length_le_bigOmega_prod l hgt; rw [hprod] at this; exact Finset.mem_range.mpr (by omega)

/-! ### 2. Exact Ordered-Factorization Formula for $|\mathcal{T}(a, [ab])|$ and $2n^2$ Bound -/

private lemma tilings_one_one : tilings 1 (interval 1) = {canonicalContiguousTiling 1 1} := by
  rw [← tilingsWithSegRift_zero_eq_singleton Nat.one_pos Nat.one_pos (dvd_refl 1)]
  ext q; rw [mem_tilingsWithSegRift]
  refine ⟨fun hq ↦ ?_, fun h ↦ h.1⟩
  obtain ⟨_, _, _, hcard, hsub, h1, hks_pos⟩ := mem_tilings_interval_props hq
  have hle : firstSegSize q.1 1 ≤ 1 := by
    rw [firstSegSize_def, ← hcard]; exact Finset.card_le_card (firstSegment_subset _ _)
  exact ⟨hq, by omega, (firstRiftSize_eq_zero_iff hsub h1).mpr (by omega)⟩

private lemma card_filter_swap_one_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((tilings a (interval (a * b))).filter fun p ↦
      1 < firstSegSize (abSwapMap p).1 (a * b)).card =
    ((tilings b (interval (b * a))).filter fun q ↦ 1 < firstSegSize q.1 (b * a)).card := by
  have himg : ((tilings a (interval (a * b))).filter fun p ↦
      1 < firstSegSize (abSwapMap p).1 (a * b)).image abSwapMap =
      (tilings b (interval (b * a))).filter fun q ↦ 1 < firstSegSize q.1 (b * a) := by
    ext q; rw [Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨p, hp, hpe⟩ ↦ ?_, fun ⟨hqT, hgt⟩ ↦ ?_⟩
    · subst hpe; obtain ⟨hpT, hgt⟩ := Finset.mem_filter.mp hp
      have hqT := abSwapMap_mem_tilings ha hb hpT
      rw [mul_comm a b] at hqT hgt; exact ⟨hqT, hgt⟩
    · have hpT := abSwapMap_mem_tilings hb ha hqT; rw [mul_comm b a] at hpT hgt
      exact ⟨abSwapMap q, Finset.mem_filter.mpr ⟨hpT, by rwa [abSwapMap_involutive]⟩,
        abSwapMap_involutive q⟩
  rw [← himg,
    Finset.card_image_of_injective _ (Function.Involutive.injective abSwapMap_involutive)]

private lemma card_tilings_eq_add_filters {α n : ℕ} (hα : 0 < α) (hn : 2 ≤ n) :
    (tilings α (interval n)).card =
      ((tilings α (interval n)).filter fun p ↦ 1 < firstSegSize p.1 n).card +
      ((tilings α (interval n)).filter fun p ↦ 1 < firstSegSize (abSwapMap p).1 n).card := by
  have hpart : tilings α (interval n) =
      ((tilings α (interval n)).filter fun p ↦ 1 < firstSegSize p.1 n) ∪
      ((tilings α (interval n)).filter fun p ↦ 1 < firstSegSize (abSwapMap p).1 n) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp ↦ (one_lt_firstSegSize_or_swap hα hn hp).imp (⟨hp, ·⟩) (⟨hp, ·⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint
      ((tilings α (interval n)).filter fun p ↦ 1 < firstSegSize p.1 n)
      ((tilings α (interval n)).filter fun p ↦ 1 < firstSegSize (abSwapMap p).1 n) := by
    rw [Finset.disjoint_left]; intro p hp₁ hp₂
    have := firstSegSize_swap_eq_one_of_one_lt hα (by omega) (Finset.mem_filter.mp hp₁).1
      (Finset.mem_filter.mp hp₁).2
    have := (Finset.mem_filter.mp hp₂).2; omega
  conv_lhs => rw [hpart]
  exact Finset.card_union_of_disjoint hdisj

private lemma sum_shift_ordFactCount {a b N : ℕ} (ha : 0 < a) (h2 : 2 ≤ a * b)
    (hN : bigOmega a + 1 ≤ N) :
    ∑ r ∈ Finset.Icc 1 N, ordFactCount (r - 1) a * ordFactCount (r - 1) b =
    ∑ r ∈ Finset.Icc 1 N, ordFactCount r a * ordFactCount r b := by
  have h0 : ordFactCount 0 a * ordFactCount 0 b = 0 := by
    rcases eq_or_lt_of_le (show 1 ≤ a by omega) with h1 | ha1
    · rw [← h1, one_mul] at h2; rw [ordFactCount_zero_of_one_lt (by omega : 1 < b), mul_zero]
    · rw [ordFactCount_zero_of_one_lt ha1, zero_mul]
  have hN0 : ordFactCount N a * ordFactCount N b = 0 := by
    rw [ordFactCount_eq_zero_of_bigOmega_lt ha (by omega), zero_mul]
  have hs1 : ∑ r ∈ Finset.Icc 1 N, ordFactCount (r - 1) a * ordFactCount (r - 1) b =
      ∑ k ∈ Finset.range N, ordFactCount k a * ordFactCount k b :=
    Finset.sum_bij (fun r _ ↦ r - 1)
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun _ hr₁ _ hr₂ h ↦ by have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
        by omega⟩)
      (fun _ _ ↦ rfl)
  have hs2 : ∑ k ∈ Finset.range N, ordFactCount (k + 1) a * ordFactCount (k + 1) b =
      ∑ k ∈ Finset.Icc 1 N, ordFactCount k a * ordFactCount k b :=
    Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  have h1 := Finset.sum_range_succ (fun k ↦ ordFactCount k a * ordFactCount k b) N
  have h2' := Finset.sum_range_succ' (fun k ↦ ordFactCount k a * ordFactCount k b) N
  omega

private lemma card_filter_firstSegSize_eq_scaleA {d α' n' : ℕ} (hd : 1 < d) (hα' : 0 < α')
    (hn' : 0 < n') :
    (((tilings (d * α') (interval (d * n'))).filter fun p ↦ 1 < firstSegSize p.1 (d * n')).filter
      fun p ↦ firstSegSize p.1 (d * n') = d).card =
    ((tilings α' (interval n')).filter fun q ↦ firstSegSize q.1 n' = 1).card := by
  have hd_pos : 0 < d := by omega
  symm
  refine Finset.card_bij (fun q _ ↦ scaleA d q) ?_ (fun _ _ _ _ h ↦ scaleA_injective hd_pos h) ?_
  · intro q hq; obtain ⟨hqT, hq1⟩ := Finset.mem_filter.mp hq
    have hks := firstSegSize_scaleA hd_pos hα' hqT; rw [hq1, mul_one] at hks
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨scaleA_mem_tilings hd_pos hα' hqT, by omega⟩, hks⟩
  · intro p hp
    obtain ⟨hp1, hksd⟩ := Finset.mem_filter.mp hp; obtain ⟨hpT, _⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, _, q, hqT, hqeq⟩ := exists_preimage_scaleA hd_pos (Nat.mul_pos hd_pos hα')
      (Nat.mul_pos hd_pos hn') hpT (by rw [hksd])
    rw [Nat.mul_div_cancel_left α' hd_pos, Nat.mul_div_cancel_left n' hd_pos] at hqT
    have hksq : firstSegSize q.1 n' = 1 := by
      have h := firstSegSize_scaleA hd_pos hα' hqT
      rw [hqeq, hksd] at h; exact Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)
    exact ⟨q, Finset.mem_filter.mpr ⟨hqT, hksq⟩, hqeq⟩

private lemma filter_firstSegSize_eq_one_iff_swap {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h2 : 2 ≤ a * b) :
    ((tilings a (interval (a * b))).filter fun q ↦ firstSegSize q.1 (a * b) = 1) =
    ((tilings a (interval (a * b))).filter fun q ↦ 1 < firstSegSize (abSwapMap q).1 (a * b)) := by
  ext q; simp only [Finset.mem_filter, and_congr_right_iff]; intro hq
  refine ⟨fun h1 ↦ (one_lt_firstSegSize_or_swap ha h2 hq).resolve_left (by omega), fun hgt ↦ ?_⟩
  have h := firstSegSize_swap_eq_one_of_one_lt hb (Nat.mul_pos ha hb)
    (abSwapMap_mem_tilings ha hb hq) hgt
  rwa [abSwapMap_involutive] at h

private lemma card_tilings_split_seg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((tilings a (interval (a * b))).filter fun p ↦ 1 < firstSegSize p.1 (a * b)).card =
      ∑ r ∈ Finset.Icc 1 (bigOmega a + 1), ordFactCount r a * ordFactSum r b := by
  have hmain : ∀ n a b : ℕ, 0 < a → 0 < b → a * b = n →
      ((tilings a (interval (a * b))).filter fun p ↦ 1 < firstSegSize p.1 (a * b)).card =
        ∑ r ∈ Finset.Icc 1 (bigOmega a + 1), ordFactCount r a * ordFactSum r b := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b ha hb hn
      rcases eq_or_lt_of_le (show 1 ≤ a by omega) with ha1' | ha1
      · subst ha1'
        simp only [bigOmega_one, Nat.zero_add, Finset.Icc_self, Finset.sum_singleton,
          ordFactCount_succ_one, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp; obtain ⟨_, _, _, hcard, _, _, _⟩ := mem_tilings_interval_props hp
        have : firstSegSize p.1 (1 * b) ≤ p.1.card := by
          rw [firstSegSize_def]; exact Finset.card_le_card (firstSegment_subset _ _)
        omega
      · have hmaps : ∀ p ∈ (tilings a (interval (a * b))).filter
            (fun p ↦ 1 < firstSegSize p.1 (a * b)),
            a / firstSegSize p.1 (a * b) ∈ a.properDivisors := by
          intro p hp; obtain ⟨hpT, hks1⟩ := Finset.mem_filter.mp hp
          have hdvd := (exists_preimage_scaleA (by omega) ha (Nat.mul_pos ha hb) hpT
            (dvd_refl _)).1
          exact Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, Nat.div_lt_self ha hks1⟩
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        have hfib : ∀ m ∈ a.properDivisors,
            (((tilings a (interval (a * b))).filter fun p ↦ 1 < firstSegSize p.1 (a * b)).filter
              fun p ↦ a / firstSegSize p.1 (a * b) = m).card =
              ∑ r ∈ Finset.Icc 1 (bigOmega a + 1), ordFactCount (r - 1) m * ordFactSum r b := by
          intro m hm; obtain ⟨hma, hmlt⟩ := Nat.mem_properDivisors.mp hm
          have hm_pos := Nat.pos_of_dvd_of_pos hma ha
          set d := a / m; have hda : d * m = a := Nat.div_mul_cancel hma
          have hd1 : 1 < d := by
            by_contra hle; have := Nat.mul_le_mul_right m (Nat.le_of_not_lt hle); omega
          have hfilt_eq :
              (((tilings a (interval (a * b))).filter fun p ↦ 1 < firstSegSize p.1 (a * b)).filter
                fun p ↦ a / firstSegSize p.1 (a * b) = m) =
              (((tilings a (interval (a * b))).filter fun p ↦ 1 < firstSegSize p.1 (a * b)).filter
                fun p ↦ firstSegSize p.1 (a * b) = d) := by
            ext p; simp only [Finset.mem_filter, and_assoc, and_congr_right_iff]; intro hpT hks1
            have hdvd := (exists_preimage_scaleA (by omega) ha (Nat.mul_pos ha hb) hpT
              (dvd_refl _)).1
            exact ⟨fun hdiv ↦ Nat.eq_of_mul_eq_mul_right hm_pos
                (by rw [← hdiv, Nat.mul_div_cancel' hdvd, hdiv, hda]),
              fun hksd ↦ by rw [hksd, ← hda, Nat.mul_div_cancel_left m (by omega)]⟩
          have hcard_eq :
              (((tilings a (interval (a * b))).filter fun p ↦ 1 < firstSegSize p.1 (a * b)).filter
                fun p ↦ firstSegSize p.1 (a * b) = d).card =
              ((tilings m (interval (m * b))).filter fun q ↦
                firstSegSize q.1 (m * b) = 1).card := by
            have h := card_filter_firstSegSize_eq_scaleA hd1 hm_pos (Nat.mul_pos hm_pos hb)
            rwa [hda, ← mul_assoc, hda] at h
          rw [hfilt_eq, hcard_eq]
          rcases eq_or_lt_of_le (show 1 ≤ m * b by have := Nat.mul_pos hm_pos hb; omega) with
            hmb1 | hmb2
          · have hm1 : m = 1 := (mul_eq_one.mp hmb1.symm).1
            have hb1 : b = 1 := (mul_eq_one.mp hmb1.symm).2
            subst hm1; subst hb1
            have hks1 : firstSegSize (canonicalContiguousTiling 1 1).1 1 = 1 :=
              (mem_tilingsWithSegRift.mp (canonicalContiguousTiling_mem Nat.one_pos Nat.one_pos
                (dvd_refl 1))).2.1
            simp only [mul_one, tilings_one_one, Finset.filter_singleton, hks1, ↓reduceIte,
              Finset.card_singleton]
            rw [Finset.sum_eq_single 1]
            · simp
            · intro r hr hne
              rw [ordFactSum_of_two_le_one (by have := Finset.mem_Icc.mp hr; omega), mul_zero]
            · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).elim
          · rw [filter_firstSegSize_eq_one_iff_swap hm_pos hb hmb2,
              card_filter_swap_one_lt hm_pos hb,
              ih (b * m) (by rw [← hn, mul_comm b m]; exact Nat.mul_lt_mul_of_pos_right hmlt hb)
                b m hb hm_pos rfl]
            set M := bigOmega a + bigOmega b + 2
            have hbom : bigOmega m < bigOmega a := by
              rw [← hda, bigOmega_mul (by omega) (Nat.ne_of_gt hm_pos)]
              have := bigOmega_pos_of_one_lt hd1; omega
            have hext1 : ∑ r ∈ Finset.Icc 1 (bigOmega b + 1), ordFactCount r b * ordFactSum r m =
                ∑ r ∈ Finset.Icc 1 M, ordFactCount r b * ordFactSum r m :=
              Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun r hr hnot ↦ by
                rw [Finset.mem_Icc] at hr hnot
                rw [ordFactCount_eq_zero_of_bigOmega_lt hb (by omega), zero_mul]
            have hsw : ∑ r ∈ Finset.Icc 1 M, ordFactCount r b * ordFactSum r m =
                ∑ r ∈ Finset.Icc 1 M, ordFactCount (r - 1) m * ordFactSum r b := by
              have hexp1 : ∑ r ∈ Finset.Icc 1 M, ordFactCount r b * ordFactSum r m =
                  (∑ r ∈ Finset.Icc 1 M, ordFactCount r m * ordFactCount r b) +
                  ∑ r ∈ Finset.Icc 1 M, ordFactCount (r - 1) m * ordFactCount r b := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
                rw [ordFactSum, ite_eq_right_of_eq_false _ _ (eq_false hr0)]; ring
              have hexp2 : ∑ r ∈ Finset.Icc 1 M, ordFactCount (r - 1) m * ordFactSum r b =
                  (∑ r ∈ Finset.Icc 1 M, ordFactCount (r - 1) m * ordFactCount r b) +
                  ∑ r ∈ Finset.Icc 1 M, ordFactCount (r - 1) m * ordFactCount (r - 1) b := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
                rw [ordFactSum, ite_eq_right_of_eq_false _ _ (eq_false hr0), mul_add]
              have hsh := sum_shift_ordFactCount hm_pos hmb2 (N := M) (by omega)
              omega
            rw [hext1, hsw]; symm
            refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun r hr hnot ↦ ?_
            rw [Finset.mem_Icc] at hr hnot
            rw [ordFactCount_eq_zero_of_bigOmega_lt hm_pos (by omega), zero_mul]
        rw [Finset.sum_congr rfl hfib, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr1 := (Finset.mem_Icc.mp hr).1
        rw [← Finset.sum_mul]; congr 1
        have hstep := ordFactCount_succ_eq_sum_properDivisors ha1 (r - 1)
        rw [Nat.sub_add_cancel hr1] at hstep; exact hstep.symm
  exact hmain (a * b) a b ha hb rfl

/-- Exact ordered-factorization formula for $|\mathcal{T}(a, [ab])|$ with arbitrary cutoff
$N \ge \min(\Omega(a), \Omega(b)) + 1$ (in particular $N \ge \Omega(a) + 1$). -/
theorem card_tilings_eq_sum_ordFactSum_of_le {a b N : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hN : min (bigOmega a) (bigOmega b) + 1 ≤ N) :
    (tilings a (interval (a * b))).card =
      ∑ r ∈ Finset.Icc 1 N, ordFactSum r a * ordFactSum r b := by
  set M := bigOmega a + bigOmega b + 2
  have hcut : ∑ r ∈ Finset.Icc 1 N, ordFactSum r a * ordFactSum r b =
      ∑ r ∈ Finset.Icc 1 M, ordFactSum r a * ordFactSum r b := by
    rcases le_total N M with hle | hge
    · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun r hr hnot ↦ ?_
      rw [Finset.mem_Icc] at hr hnot
      rcases le_total (bigOmega a) (bigOmega b) with hab | hba
      · rw [min_eq_left hab] at hN
        rw [ordFactSum_eq_zero_of_bigOmega_add_one_lt ha (by omega), zero_mul]
      · rw [min_eq_right hba] at hN
        rw [ordFactSum_eq_zero_of_bigOmega_add_one_lt hb (by omega), mul_zero]
    · symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hge) fun r hr hnot ↦ ?_
      rw [Finset.mem_Icc] at hr hnot
      rw [ordFactSum_eq_zero_of_bigOmega_add_one_lt ha (by omega), zero_mul]
  rw [hcut]
  rcases eq_or_lt_of_le (show 1 ≤ a * b by have := Nat.mul_pos ha hb; omega) with h1 | h2
  · have ha1 : a = 1 := (mul_eq_one.mp h1.symm).1; have hb1 : b = 1 := (mul_eq_one.mp h1.symm).2
    subst ha1; subst hb1; rw [one_mul, tilings_one_one, Finset.card_singleton]; symm
    rw [Finset.sum_eq_single 1]
    · simp
    · intro r hr hne
      rw [ordFactSum_of_two_le_one (by have := Finset.mem_Icc.mp hr; omega), zero_mul]
    · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).elim
  · rw [card_tilings_eq_add_filters ha h2, card_tilings_split_seg ha hb,
      card_filter_swap_one_lt ha hb, card_tilings_split_seg hb ha]
    have hA' : ∑ r ∈ Finset.Icc 1 (bigOmega a + 1), ordFactCount r a * ordFactSum r b =
        ∑ r ∈ Finset.Icc 1 M, ordFactCount r a * ordFactSum r b :=
      Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun r hr hnot ↦ by
        rw [Finset.mem_Icc] at hr hnot
        rw [ordFactCount_eq_zero_of_bigOmega_lt ha (by omega), zero_mul]
    have hB' : ∑ r ∈ Finset.Icc 1 (bigOmega b + 1), ordFactCount r b * ordFactSum r a =
        ∑ r ∈ Finset.Icc 1 M, ordFactCount r b * ordFactSum r a :=
      Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun r hr hnot ↦ by
        rw [Finset.mem_Icc] at hr hnot
        rw [ordFactCount_eq_zero_of_bigOmega_lt hb (by omega), zero_mul]
    rw [hA', hB']
    have hsh := sum_shift_ordFactCount ha h2 (N := M) (by omega)
    have h1' : ∑ r ∈ Finset.Icc 1 M, ordFactCount r a * ordFactSum r b =
        (∑ r ∈ Finset.Icc 1 M, ordFactCount r a * ordFactCount r b) +
        ∑ r ∈ Finset.Icc 1 M, ordFactCount r a * ordFactCount (r - 1) b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ordFactSum,
        ite_eq_right_of_eq_false _ _ (eq_false (by have := (Finset.mem_Icc.mp hr).1; omega)),
        mul_add]
    have h2' : ∑ r ∈ Finset.Icc 1 M, ordFactCount r b * ordFactSum r a =
        (∑ r ∈ Finset.Icc 1 M, ordFactCount r a * ordFactCount r b) +
        ∑ r ∈ Finset.Icc 1 M, ordFactCount (r - 1) a * ordFactCount r b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ordFactSum,
        ite_eq_right_of_eq_false _ _ (eq_false (by have := (Finset.mem_Icc.mp hr).1; omega))]; ring
    have hR : ∑ r ∈ Finset.Icc 1 M, ordFactSum r a * ordFactSum r b =
        (∑ r ∈ Finset.Icc 1 M, ordFactCount r a * ordFactCount r b) +
        (∑ r ∈ Finset.Icc 1 M, ordFactCount r a * ordFactCount (r - 1) b) +
        (∑ r ∈ Finset.Icc 1 M, ordFactCount (r - 1) a * ordFactCount r b) +
        (∑ r ∈ Finset.Icc 1 M, ordFactCount (r - 1) a * ordFactCount (r - 1) b) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
      rw [ordFactSum, ordFactSum, ite_eq_right_of_eq_false _ _ (eq_false hr0),
        ite_eq_right_of_eq_false _ _ (eq_false hr0)]; ring
    omega

/-- Exact ordered-factorization formula: for all $a, b \ge 1$,
$|\mathcal{T}(a, [ab])| = \sum_{r=1}^{ab+1} F_r(a) F_r(b)$. -/
theorem card_tilings_eq_sum_ordFactSum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (tilings a (interval (a * b))).card =
      ∑ r ∈ Finset.Icc 1 (a * b + 1), ordFactSum r a * ordFactSum r b :=
  card_tilings_eq_sum_ordFactSum_of_le ha hb (by
    have := bigOmega_le_self (n := a); have := Nat.le_mul_of_pos_right a hb
    have := min_le_left (bigOmega a) (bigOmega b); omega)

/-- Kalmár's quadratic upper bound: for every $n \ge 1$,
`ArithmeticFunction.orderedFactorization n ≤ n ^ 2`. -/
theorem orderedFactorization_le_sq {n : ℕ} (hn : 0 < n) :
    ArithmeticFunction.orderedFactorization n ≤ n ^ 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le (show 1 ≤ n by omega) with h1 | hn1; · subst h1; simp
    have hq : (ArithmeticFunction.orderedFactorization n : ℚ) ≤ (n : ℚ) ^ 2 := by
      rw [ArithmeticFunction.orderedFactorization_eq_sum_properDivisors hn1]; push_cast
      have h1 : ∑ m ∈ n.properDivisors, (ArithmeticFunction.orderedFactorization m : ℚ) ≤
          ∑ m ∈ n.properDivisors, (m : ℚ) ^ 2 := Finset.sum_le_sum fun m hm ↦ by
        obtain ⟨hmn, hmlt⟩ := Nat.mem_properDivisors.mp hm
        exact_mod_cast ih m hmlt (Nat.pos_of_dvd_of_pos hmn hn)
      have h2 : ∑ m ∈ n.properDivisors, (m : ℚ) ^ 2 =
          (n : ℚ) ^ 2 * ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ ↦ n / m) ?_ ?_ ?_ ?_
        · intro m hm; obtain ⟨hmn, hmlt⟩ := Nat.mem_properDivisors.mp hm
          have hd1 : 1 < n / m := by
            have := Nat.div_mul_cancel hmn
            by_contra hle; have := Nat.mul_le_mul_right m (Nat.le_of_not_lt hle); omega
          exact Finset.mem_erase.mpr ⟨by omega,
            Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hmn, Nat.ne_of_gt hn⟩⟩
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1' := Nat.div_mul_cancel (Nat.mem_properDivisors.mp hm₁).1
          have h2' := Nat.div_mul_cancel (Nat.mem_properDivisors.mp hm₂).1
          have hd_pos := Nat.div_pos (Nat.le_of_lt (Nat.mem_properDivisors.mp hm₁).2)
            (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hm₁).1 hn)
          exact Nat.eq_of_mul_eq_mul_left hd_pos (by rw [h1', heq, h2'])
        · intro d hd; obtain ⟨hd1, hdd⟩ := Finset.mem_erase.mp hd
          obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hdd
          have := Nat.pos_of_dvd_of_pos hdn hn
          exact ⟨n / d, Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hdn,
            Nat.div_lt_self hn (by omega)⟩, Nat.div_div_self hdn (Nat.ne_of_gt hn)⟩
        · intro m hm; obtain ⟨hmn, hmlt⟩ := Nat.mem_properDivisors.mp hm
          have hd_pos := Nat.div_pos (Nat.le_of_lt hmlt) (Nat.pos_of_dvd_of_pos hmn hn)
          have hmul : ((n / m : ℕ) : ℚ) * (m : ℚ) = (n : ℚ) := by
            exact_mod_cast Nat.div_mul_cancel hmn
          have hd_ne : ((n / m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
          rw [← hmul]; field_simp
      have h3 : ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ 2 ≤ 1 := by
        have hsub : n.divisors.erase 1 ⊆ Finset.Icc 2 n := fun d hd ↦ by
          obtain ⟨hd1, hdd⟩ := Finset.mem_erase.mp hd
          obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hdd
          have := Nat.pos_of_dvd_of_pos hdn hn
          exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_dvd hn hdn⟩
        have htel : ∀ k : ℕ, 1 ≤ k →
            ∑ d ∈ Finset.Icc 2 (k + 1), ((1 : ℚ) / ((d : ℚ) - 1) - (1 : ℚ) / (d : ℚ)) =
              1 - (1 : ℚ) / ((k + 1 : ℕ) : ℚ) := by
          intro k hk; induction k with
          | zero => omega
          | succ m ihm =>
            rcases Nat.eq_zero_or_pos m with rfl | hm; · simp; norm_num
            rw [show Finset.Icc 2 (m + 1 + 1) = insert (m + 2) (Finset.Icc 2 (m + 1)) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ihm hm]
            push_cast; ring
        have hpos_inv : (0 : ℚ) ≤ 1 / (n : ℚ) := by positivity
        calc
          ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ 2
            ≤ ∑ d ∈ Finset.Icc 2 n, (1 : ℚ) / (d : ℚ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ ≤ ∑ d ∈ Finset.Icc 2 n, ((1 : ℚ) / ((d : ℚ) - 1) - (1 : ℚ) / (d : ℚ)) :=
              Finset.sum_le_sum fun d hd ↦ by
                have hdq : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
                rw [div_sub_div _ _ (by linarith) (by linarith),
                  show 1 * (d : ℚ) - ((d : ℚ) - 1) * 1 = 1 by ring]
                exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
          _ = 1 - (1 : ℚ) / (n : ℚ) := by
              have h := htel (n - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at h
          _ ≤ 1 := by linarith
      calc
        ∑ m ∈ n.properDivisors, (ArithmeticFunction.orderedFactorization m : ℚ)
          ≤ (n : ℚ) ^ 2 * ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ 2 := by rw [← h2]; exact h1
        _ ≤ (n : ℚ) ^ 2 * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (n : ℚ) ^ 2 := mul_one _
    exact_mod_cast hq

private lemma sum_divisors_filter_swap {n : ℕ} (hn : 0 < n) :
    ∑ α ∈ n.divisors, ((tilings α (interval n)).filter fun p ↦
        1 < firstSegSize (abSwapMap p).1 n).card =
    ∑ β ∈ n.divisors, ((tilings β (interval n)).filter fun q ↦ 1 < firstSegSize q.1 n).card :=
  Finset.sum_bij (fun α _ ↦ n / α)
    (fun α hα ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hα).1,
      Nat.ne_of_gt hn⟩)
    (fun α₁ hα₁ α₂ hα₂ heq ↦ by
      have h1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hα₁).1
      have h2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hα₂).1
      have hβ := Nat.div_pos (Nat.le_of_dvd hn (Nat.mem_divisors.mp hα₁).1)
        (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hα₁).1 hn)
      exact Nat.eq_of_mul_eq_mul_right hβ (by rw [h1, heq, h2]))
    (fun β hβ ↦ ⟨n / β, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hβ).1,
      Nat.ne_of_gt hn⟩, Nat.div_div_self (Nat.mem_divisors.mp hβ).1 (Nat.ne_of_gt hn)⟩)
    (fun α hα ↦ by
      have hαd := (Nat.mem_divisors.mp hα).1; have hαp := Nat.pos_of_dvd_of_pos hαd hn
      have h := card_filter_swap_one_lt hαp (Nat.div_pos (Nat.le_of_dvd hn hαd) hαp)
      rwa [Nat.mul_div_cancel' hαd, mul_comm (n / α) α, Nat.mul_div_cancel' hαd] at h)

/-- Sum of $|\mathcal{T}(\alpha, [n])|$ over all divisors $\alpha \mid n$ equals twice Kalmár's
ordered-factorization count $H(n)$ for every $n \ge 2$. -/
theorem sum_divisors_card_tilings {n : ℕ} (hn : 2 ≤ n) :
    ∑ α ∈ n.divisors, (tilings α (interval n)).card =
      2 * ArithmeticFunction.orderedFactorization n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn_pos : 0 < n := by omega
    have htwo : ∑ α ∈ n.divisors, (tilings α (interval n)).card =
        2 * ∑ α ∈ n.divisors,
          ((tilings α (interval n)).filter fun p ↦ 1 < firstSegSize p.1 n).card := by
      rw [Finset.sum_congr rfl fun α hα ↦
          card_tilings_eq_add_filters (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hα).1 hn_pos) hn,
        Finset.sum_add_distrib, sum_divisors_filter_swap hn_pos, two_mul]
    rw [htwo, ArithmeticFunction.orderedFactorization_eq_sum_properDivisors (by omega)]
    congr 1
    have hfib : ∀ α ∈ n.divisors,
        ((tilings α (interval n)).filter fun p ↦ 1 < firstSegSize p.1 n).card =
        ∑ m ∈ n.properDivisors,
          (((tilings α (interval n)).filter fun p ↦ 1 < firstSegSize p.1 n).filter
            fun p ↦ n / firstSegSize p.1 n = m).card := fun α hα ↦
      Finset.card_eq_sum_card_fiberwise fun p hp ↦ by
        obtain ⟨hpT, hks1⟩ := Finset.mem_filter.mp hp
        have hks_n := (exists_preimage_scaleA (by omega)
          (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hα).1 hn_pos) hn_pos hpT (dvd_refl _)).2.1
        exact Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hks_n, Nat.div_lt_self hn_pos hks1⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hmn, hmlt⟩ := Nat.mem_properDivisors.mp hm
    have hm_pos := Nat.pos_of_dvd_of_pos hmn hn_pos
    set d := n / m; have hdm : d * m = n := Nat.div_mul_cancel hmn
    have hd1 : 1 < d := by
      by_contra hle; have := Nat.mul_le_mul_right m (Nat.le_of_not_lt hle); omega
    have hd_pos : 0 < d := by omega
    have hstep : ∑ α ∈ n.divisors,
        (((tilings α (interval n)).filter fun p ↦ 1 < firstSegSize p.1 n).filter
          fun p ↦ n / firstSegSize p.1 n = m).card =
        ∑ α' ∈ m.divisors,
          ((tilings α' (interval m)).filter fun q ↦ firstSegSize q.1 m = 1).card := by
      have hfilt_d : ∑ α ∈ n.divisors,
          (((tilings α (interval n)).filter fun p ↦ 1 < firstSegSize p.1 n).filter
            fun p ↦ n / firstSegSize p.1 n = m).card =
          ∑ α ∈ n.divisors.filter (fun α ↦ d ∣ α),
          (((tilings α (interval n)).filter fun p ↦ 1 < firstSegSize p.1 n).filter
            fun p ↦ n / firstSegSize p.1 n = m).card := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun α hα hnot ↦ ?_
        have hndvd : ¬ d ∣ α := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hα, h⟩)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p hp hdivm
        obtain ⟨hpT, hks1⟩ := Finset.mem_filter.mp hp
        obtain ⟨hks_α, hks_n, _⟩ := exists_preimage_scaleA (by omega)
          (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hα).1 hn_pos) hn_pos hpT (dvd_refl _)
        have hks_eq : firstSegSize p.1 n = d := Nat.eq_of_mul_eq_mul_right hm_pos
          (by rw [← hdivm, Nat.mul_div_cancel' hks_n, hdivm, hdm])
        exact hndvd (hks_eq ▸ hks_α)
      rw [hfilt_d]; symm
      refine Finset.sum_bij (fun α' _ ↦ d * α')
        (fun α' hα' ↦ Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨hdm ▸ Nat.mul_dvd_mul_left d (Nat.mem_divisors.mp hα').1, Nat.ne_of_gt hn_pos⟩,
          dvd_mul_right d α'⟩)
        (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd_pos h)
        (fun α hα ↦ by
          obtain ⟨hαn, hdα⟩ := Finset.mem_filter.mp hα
          have hα'm : α / d ∣ m := by
            rw [← Nat.mul_div_cancel_left m hd_pos, hdm]
            exact Nat.div_dvd_div hdα (Nat.mem_divisors.mp hαn).1
          exact ⟨α / d, Nat.mem_divisors.mpr ⟨hα'm, Nat.ne_of_gt hm_pos⟩, Nat.mul_div_cancel' hdα⟩)
        (fun α' hα' ↦ by
          have hα'_pos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hα').1 hm_pos
          have hfeq : (((tilings (d * α') (interval n)).filter fun p ↦
                1 < firstSegSize p.1 n).filter fun p ↦ n / firstSegSize p.1 n = m) =
              (((tilings (d * α') (interval n)).filter fun p ↦
                1 < firstSegSize p.1 n).filter fun p ↦ firstSegSize p.1 n = d) := by
            ext p; simp only [Finset.mem_filter, and_assoc, and_congr_right_iff]; intro hpT hks1
            have hks_n := (exists_preimage_scaleA (by omega)
              (Nat.mul_pos hd_pos hα'_pos) hn_pos hpT (dvd_refl _)).2.1
            exact ⟨fun hdiv ↦ Nat.eq_of_mul_eq_mul_right hm_pos
                (by rw [← hdiv, Nat.mul_div_cancel' hks_n, hdiv, hdm]),
              fun hksd ↦ by rw [hksd, ← hdm, Nat.mul_div_cancel_left m hd_pos]⟩
          rw [hfeq, ← hdm]; exact (card_filter_firstSegSize_eq_scaleA hd1 hα'_pos hm_pos).symm)
    rw [hstep]
    rcases eq_or_lt_of_le (show 1 ≤ m by omega) with hm1' | hm2
    · subst hm1'
      have hks1 : firstSegSize (canonicalContiguousTiling 1 1).1 1 = 1 :=
        (mem_tilingsWithSegRift.mp (canonicalContiguousTiling_mem Nat.one_pos Nat.one_pos
          (dvd_refl 1))).2.1
      simp only [Nat.divisors_one, Finset.sum_singleton, tilings_one_one,
        Finset.filter_singleton, hks1, ↓reduceIte, Finset.card_singleton,
        ArithmeticFunction.orderedFactorization_one]
    · have hih := ih m hmlt hm2
      have hhalf : 2 * ∑ α' ∈ m.divisors,
          ((tilings α' (interval m)).filter fun q ↦ firstSegSize q.1 m = 1).card =
          ∑ α' ∈ m.divisors, (tilings α' (interval m)).card := by
        have h1 : ∀ α' ∈ m.divisors,
            ((tilings α' (interval m)).filter fun q ↦ firstSegSize q.1 m = 1).card =
            ((tilings α' (interval m)).filter fun q ↦
              1 < firstSegSize (abSwapMap q).1 m).card := fun α' hα' ↦ by
          have hα'd := (Nat.mem_divisors.mp hα').1; have hα'p := Nat.pos_of_dvd_of_pos hα'd hm_pos
          have h := filter_firstSegSize_eq_one_iff_swap hα'p
            (Nat.div_pos (Nat.le_of_dvd hm_pos hα'd) hα'p) (by rwa [Nat.mul_div_cancel' hα'd])
          rw [Nat.mul_div_cancel' hα'd] at h; rw [h]
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl fun α' hα' ↦
            card_tilings_eq_add_filters (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hα').1 hm_pos)
              hm2,
          Finset.sum_add_distrib, ← sum_divisors_filter_swap hm_pos, two_mul]
      omega

/-- Universal polynomial upper bound: $|\mathcal{T}(\alpha, [n])| \le 2 n^2$ for all
$\alpha, n \in \mathbb{N}$. -/
theorem card_tilings_le_two_mul_sq (α n : ℕ) :
    (tilings α (interval n)).card ≤ 2 * n ^ 2 := by
  rcases eq_or_ne α 0 with rfl | hα0; · simp
  by_cases hdvd : α ∣ n
  · rcases lt_or_ge n 2 with hn2 | hn2
    · rcases eq_or_ne n 0 with rfl | hn0
      · rw [interval_zero, tilings_empty (Nat.pos_of_ne_zero hα0)]; simp
      · have hn1 : n = 1 := by omega
        subst hn1; rw [Nat.eq_one_of_dvd_one hdvd, tilings_one_one, Finset.card_singleton]
        norm_num
    · calc
        (tilings α (interval n)).card
          ≤ ∑ d ∈ n.divisors, (tilings d (interval n)).card :=
            Finset.single_le_sum (f := fun d ↦ (tilings d (interval n)).card)
              (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors.mpr ⟨hdvd, by omega⟩)
        _ = 2 * ArithmeticFunction.orderedFactorization n := sum_divisors_card_tilings hn2
        _ ≤ 2 * n ^ 2 := Nat.mul_le_mul_left 2 (orderedFactorization_le_sq (by omega))
  · rw [tilings_eq_empty_of_not_dvd (by rwa [card_interval]), Finset.card_empty]
    exact Nat.zero_le _

/-! ### 3. Prime-Multiplication Recurrence, Log-Concavity, TP₂, and  -/

private lemma sum_factorization_list {p : ℕ} (hp : p.Prime) :
    ∀ {l : List ℕ}, (∀ x ∈ l, x ≠ 0) →
      (∑ i : Fin l.length, (l.get i).factorization p) = l.prod.factorization p
  | [], _ => by simp
  | a :: t, h => by
    have ha : a ≠ 0 := h a List.mem_cons_self
    have ht : ∀ x ∈ t, x ≠ 0 := fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    have ht0 : t.prod ≠ 0 := List.prod_ne_zero fun h0 ↦ ht 0 h0 rfl
    have hsplit : ∑ i : Fin (a :: t).length, ((a :: t).get i).factorization p =
        a.factorization p + ∑ i : Fin t.length, (t.get i).factorization p := by
      simpa [List.get_eq_getElem] using
        Fin.sum_univ_succ (f := fun i : Fin (t.length + 1) ↦ ((a :: t)[i.1]).factorization p)
    rw [hsplit, List.prod_cons, Nat.factorization_mul ha ht0, Finsupp.add_apply]
    exact congrArg _ (sum_factorization_list hp ht)

private lemma insertIdx_eq_take_cons_drop {α : Type*} (l : List α) (i : ℕ) (a : α)
    (hi : i ≤ l.length) : l.insertIdx i a = l.take i ++ a :: l.drop i := by
  induction l generalizing i with
  | nil =>
    have : i = 0 := by simp only [List.length_nil] at hi; exact Nat.le_zero.mp hi
    subst this; rfl
  | cons b t ih =>
    cases i with
    | zero => rfl
    | succ k => simp only [List.length_cons] at hi; simp [List.insertIdx_succ_cons, ih k (by omega)]

private lemma eraseIdx_insertIdx_eq_self {α : Type*} (l : List α) (i : ℕ) (a : α)
    (hi : i ≤ l.length) : (l.insertIdx i a).eraseIdx i = l := by
  rw [insertIdx_eq_take_cons_drop l i a hi,
    List.eraseIdx_append_of_length_le (by rw [List.length_take]; omega),
    List.length_take_of_le hi, Nat.sub_self, List.eraseIdx_zero, List.tail_cons,
    List.take_append_drop]

private lemma list_set_eq_take_drop {α : Type*} (l : List α) (i : ℕ) (a : α) (hi : i < l.length) :
    l.set i a = l.take i ++ a :: l.drop (i + 1) := by
  rw [List.set_eq_take_append_cons_drop, ite_eq_left_of_eq_true _ _ (eq_true hi)]

/-- Double-counting recurrence for length-graded ordered factorizations: for prime $p$, $n \ge 1$,
and $r \ge 1$,
$$(v_p(n) + 1) f_r(p n) = (v_p(n) + r) f_r(n) + r f_{r-1}(n).$$ -/
theorem ordFactCount_mul_prime {p n r : ℕ} (hp : p.Prime) (hn : 0 < n) (hr : 1 ≤ r) :
    (n.factorization p + 1) * ordFactCount r (p * n) =
      (n.factorization p + r) * ordFactCount r n + r * ordFactCount (r - 1) n := by
  have hpn_ne : p * n ≠ 0 := mul_ne_zero hp.ne_zero (Nat.ne_of_gt hn)
  have hfac_pn : (p * n).factorization p = n.factorization p + 1 := by
    rw [Nat.factorization_mul hp.ne_zero (Nat.ne_of_gt hn), Finsupp.add_apply,
      hp.factorization_self, add_comm]
  set S := orderedFactorizationsOfLen r (p * n)
  have hsum_L : ∀ {m : ℕ} (hm : m ≠ 0) (L : List ℕ), L ∈ orderedFactorizationsOfLen r m →
      ∑ j : Fin r, (L.getD j.1 1).factorization p = m.factorization p := by
    intro m hm L hL
    obtain ⟨hgt, hprod, hlen⟩ := (mem_orderedFactorizationsOfLen hm).mp hL
    have hs := sum_factorization_list hp (l := L) (fun x hx ↦ by have := hgt x hx; omega)
    rw [hprod] at hs; rw [← hs]
    refine Fintype.sum_equiv (finCongr hlen).symm _ _ fun j ↦ ?_
    have hjlt : j.1 < L.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]
  have hlhs : (n.factorization p + 1) * ordFactCount r (p * n) =
      ∑ L ∈ S, ∑ j : Fin r, (L.getD j.1 1).factorization p := by
    rw [ordFactCount, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun L hL ↦ by rw [← hfac_pn, hsum_L hpn_ne L hL]
  rw [hlhs]
  have hsplit : ∑ L ∈ S, ∑ j : Fin r, (L.getD j.1 1).factorization p =
      (∑ L ∈ S, ∑ j : Fin r, if L.getD j.1 1 = p then (L.getD j.1 1).factorization p else 0) +
      (∑ L ∈ S, ∑ j : Fin r, if L.getD j.1 1 ≠ p then (L.getD j.1 1).factorization p else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp_all
  rw [hsplit]
  have hterm1 :
      (∑ L ∈ S, ∑ j : Fin r, if L.getD j.1 1 = p then (L.getD j.1 1).factorization p else 0) =
      r * ordFactCount (r - 1) n := by
    have hcard : (∑ L ∈ S, ∑ j : Fin r,
        if L.getD j.1 1 = p then (L.getD j.1 1).factorization p else 0) =
        ((S ×ˢ (Finset.univ : Finset (Fin r))).filter fun x ↦ x.1.getD x.2.1 1 = p).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        split_ifs with h <;> [rw [h, hp.factorization_self]; rfl]
    rw [hcard]
    have hbij :
        ((S ×ˢ (Finset.univ : Finset (Fin r))).filter fun x ↦ x.1.getD x.2.1 1 = p).card =
        ((orderedFactorizationsOfLen (r - 1) n) ×ˢ (Finset.univ : Finset (Fin r))).card := by
      refine Finset.card_bij (fun x _ ↦ (x.1.eraseIdx x.2.1, x.2)) ?_ ?_ ?_
      · rintro ⟨L, j⟩ hx; obtain ⟨hxP, hgetp⟩ := Finset.mem_filter.mp hx; dsimp only at hgetp
        obtain ⟨hgt, hprod, hlen⟩ :=
          (mem_orderedFactorizationsOfLen hpn_ne).mp (Finset.mem_product.mp hxP).1
        dsimp only at hgt hprod hlen
        have hjlt : j.1 < L.length := by omega
        have hget : L[j.1] = p := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt] using hgetp
        refine Finset.mem_product.mpr ⟨(mem_orderedFactorizationsOfLen (Nat.ne_of_gt hn)).mpr
          ⟨fun x hx' ↦ hgt x (List.mem_of_mem_eraseIdx hx'), ?_,
            by rw [List.length_eraseIdx_of_lt hjlt, hlen]⟩, Finset.mem_univ j⟩
        have hpe : p * (L.eraseIdx j.1).prod = L.prod := by
          rw [List.eraseIdx_eq_take_drop_succ, List.prod_append,
            ← List.prod_take_mul_prod_drop L j.1, List.drop_eq_getElem_cons hjlt, hget,
            List.prod_cons]; ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos (hprod ▸ hpe)
      · rintro ⟨L₁, j₁⟩ hx₁ ⟨L₂, j₂⟩ hx₂ heq
        obtain rfl : j₁ = j₂ := congrArg Prod.snd heq
        have her : L₁.eraseIdx j₁.1 = L₂.eraseIdx j₁.1 := congrArg Prod.fst heq
        obtain ⟨hxP₁, hg₁⟩ := Finset.mem_filter.mp hx₁
        obtain ⟨hxP₂, hg₂⟩ := Finset.mem_filter.mp hx₂; dsimp only at hg₁ hg₂
        obtain ⟨_, _, hl₁⟩ :=
          (mem_orderedFactorizationsOfLen hpn_ne).mp (Finset.mem_product.mp hxP₁).1
        obtain ⟨_, _, hl₂⟩ :=
          (mem_orderedFactorizationsOfLen hpn_ne).mp (Finset.mem_product.mp hxP₂).1
        dsimp only at hl₁ hl₂
        have hjlt₁ : j₁.1 < L₁.length := by omega
        have hjlt₂ : j₁.1 < L₂.length := by omega
        have h1 : L₁[j₁.1] = p := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt₁] using hg₁
        have h2 : L₂[j₁.1] = p := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt₂] using hg₂
        exact Prod.ext (by
          rw [← List.insertIdx_eraseIdx_getElem hjlt₁, ← List.insertIdx_eraseIdx_getElem hjlt₂,
            h1, h2, her]) rfl
      · rintro ⟨L', j⟩ hy
        obtain ⟨hgt', hprod', hlen'⟩ :=
          (mem_orderedFactorizationsOfLen (Nat.ne_of_gt hn)).mp (Finset.mem_product.mp hy).1
        dsimp only at hgt' hprod' hlen'
        have hjle : j.1 ≤ L'.length := by omega
        set L := L'.insertIdx j.1 p
        have hL_len : L.length = r := by rw [List.length_insertIdx_of_le_length hjle, hlen']; omega
        have hL_prod : L.prod = p * n := by
          change (L'.insertIdx j.1 p).prod = p * n
          rw [insertIdx_eq_take_cons_drop L' j.1 p hjle, List.prod_append, List.prod_cons,
            ← hprod', ← List.prod_take_mul_prod_drop L' j.1]; ring
        have hLS : L ∈ S := (mem_orderedFactorizationsOfLen hpn_ne).mpr
          ⟨fun x hx ↦ (List.eq_or_mem_of_mem_insertIdx hx).elim (· ▸ hp.one_lt) (hgt' x),
            hL_prod, hL_len⟩
        have hjltL : j.1 < L.length := by omega
        have hgetp : L.getD j.1 1 = p := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjltL, Option.getD_some]
          exact List.getElem_insertIdx_self (hi := hjltL)
        exact ⟨(L, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hLS, Finset.mem_univ j⟩,
          hgetp⟩, Prod.ext (eraseIdx_insertIdx_eq_self L' j.1 p hjle) rfl⟩
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ordFactCount]
  have hterm2 :
      (∑ L ∈ S, ∑ j : Fin r, if L.getD j.1 1 ≠ p then (L.getD j.1 1).factorization p else 0) =
      (n.factorization p + r) * ordFactCount r n := by
    rw [← Finset.sum_product']
    have hfilt :
        ∑ x ∈ S ×ˢ (Finset.univ : Finset (Fin r)),
          (if x.1.getD x.2.1 1 ≠ p then (x.1.getD x.2.1 1).factorization p else 0) =
        ∑ x ∈ (S ×ˢ (Finset.univ : Finset (Fin r))).filter
            (fun x ↦ x.1.getD x.2.1 1 ≠ p ∧ p ∣ x.1.getD x.2.1 1),
          (x.1.getD x.2.1 1).factorization p := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h1 : x.1.getD x.2.1 1 ≠ p
      · by_cases h2 : p ∣ x.1.getD x.2.1 1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h2 h.2),
            Nat.factorization_eq_zero_of_not_dvd h2]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h1 h.1)]
    rw [hfilt]
    have hbij :
        ∑ x ∈ (S ×ˢ (Finset.univ : Finset (Fin r))).filter
            (fun x ↦ x.1.getD x.2.1 1 ≠ p ∧ p ∣ x.1.getD x.2.1 1),
          (x.1.getD x.2.1 1).factorization p =
        ∑ y ∈ (orderedFactorizationsOfLen r n) ×ˢ (Finset.univ : Finset (Fin r)),
          ((y.1.getD y.2.1 1).factorization p + 1) := by
      refine Finset.sum_bij (fun x _ ↦ (x.1.set x.2.1 (x.1.getD x.2.1 1 / p), x.2)) ?_ ?_ ?_ ?_
      · rintro ⟨L, j⟩ hx
        obtain ⟨hxP, hne, hdvd⟩ := Finset.mem_filter.mp hx; dsimp only at hne hdvd
        obtain ⟨hgt, hprod, hlen⟩ :=
          (mem_orderedFactorizationsOfLen hpn_ne).mp (Finset.mem_product.mp hxP).1
        dsimp only at hgt hprod hlen
        have hjlt : j.1 < L.length := by omega
        have hg : L.getD j.1 1 = L[j.1] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]
        have hq1 : 1 < L.getD j.1 1 / p := by
          rw [hg] at hne hdvd ⊢
          have hmul := Nat.mul_div_cancel' hdvd
          have hgtj : 1 < L[j.1] := hgt L[j.1] (List.getElem_mem hjlt)
          have := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
          by_contra hle; have hdiv1 : L[j.1] / p = 1 := by omega
          rw [hdiv1, mul_one] at hmul; exact hne hmul.symm
        refine Finset.mem_product.mpr ⟨(mem_orderedFactorizationsOfLen (Nat.ne_of_gt hn)).mpr
          ⟨fun x hx' ↦ ?_, ?_, by rw [List.length_set, hlen]⟩, Finset.mem_univ j⟩
        · rcases List.mem_iff_getElem.mp hx' with ⟨k, hk, rfl⟩
          have hk' : k < L.length := by rw [List.length_set] at hk; exact hk
          by_cases hkj : k = j.1
          · subst hkj; rw [List.getElem_set_self hk]; exact hq1
          · rw [List.getElem_set_ne (Ne.symm hkj)]; exact hgt L[k] (List.getElem_mem hk')
        · have hps : p * (L.set j.1 (L.getD j.1 1 / p)).prod = L.prod := by
            rw [list_set_eq_take_drop L j.1 _ hjlt, List.prod_append, List.prod_cons,
              ← List.prod_take_mul_prod_drop L j.1, List.drop_eq_getElem_cons hjlt, List.prod_cons]
            have hmul : p * (L.getD j.1 1 / p) = L[j.1] := by
              rw [hg] at hdvd ⊢; exact Nat.mul_div_cancel' hdvd
            calc
              p * ((L.take j.1).prod * (L.getD j.1 1 / p * (L.drop (j.1 + 1)).prod))
                = (L.take j.1).prod * ((p * (L.getD j.1 1 / p)) * (L.drop (j.1 + 1)).prod) := by
                  ring
              _ = (L.take j.1).prod * (L[j.1] * (L.drop (j.1 + 1)).prod) := by rw [hmul]
          exact Nat.eq_of_mul_eq_mul_left hp.pos (hprod ▸ hps)
      · rintro ⟨L₁, j₁⟩ hx₁ ⟨L₂, j₂⟩ hx₂ heq
        obtain rfl : j₁ = j₂ := congrArg Prod.snd heq
        have hset : L₁.set j₁.1 (L₁.getD j₁.1 1 / p) = L₂.set j₁.1 (L₂.getD j₁.1 1 / p) :=
          congrArg Prod.fst heq
        obtain ⟨hxP₁, _, hdvd₁⟩ := Finset.mem_filter.mp hx₁
        obtain ⟨hxP₂, _, hdvd₂⟩ := Finset.mem_filter.mp hx₂; dsimp only at hdvd₁ hdvd₂
        obtain ⟨_, _, hl₁⟩ :=
          (mem_orderedFactorizationsOfLen hpn_ne).mp (Finset.mem_product.mp hxP₁).1
        obtain ⟨_, _, hl₂⟩ :=
          (mem_orderedFactorizationsOfLen hpn_ne).mp (Finset.mem_product.mp hxP₂).1
        dsimp only at hl₁ hl₂
        refine Prod.ext (List.ext_getElem (hl₁.trans hl₂.symm) fun k hk₁ hk₂ ↦ ?_) rfl
        have hk_set := congrArg (fun l ↦ l[k]?) hset
        by_cases hkj : k = j₁.1
        · subst hkj
          simp only [List.getElem?_set_self hk₁, List.getElem?_set_self hk₂,
            Option.some.injEq] at hk_set
          have hg₁ : L₁.getD j₁.1 1 = L₁[j₁.1] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₁]
          have hg₂ : L₂.getD j₁.1 1 = L₂[j₁.1] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₂]
          rw [← hg₁, ← hg₂, ← Nat.mul_div_cancel' hdvd₁, ← Nat.mul_div_cancel' hdvd₂, hk_set]
        · simpa [List.getElem?_set_ne (Ne.symm hkj), List.getElem?_eq_getElem hk₁,
            List.getElem?_eq_getElem hk₂] using hk_set
      · rintro ⟨L', j⟩ hy
        obtain ⟨hgt', hprod', hlen'⟩ :=
          (mem_orderedFactorizationsOfLen (Nat.ne_of_gt hn)).mp (Finset.mem_product.mp hy).1
        dsimp only at hgt' hprod' hlen'
        have hjlt : j.1 < L'.length := by omega
        have ha'1 : 1 < L'[j.1] := hgt' L'[j.1] (List.getElem_mem hjlt)
        set L := L'.set j.1 (p * L'[j.1])
        have hL_prod : L.prod = p * n := by
          rw [show L = L'.take j.1 ++ (p * L'[j.1]) :: L'.drop (j.1 + 1) from
              list_set_eq_take_drop L' j.1 _ hjlt, List.prod_append, List.prod_cons, ← hprod',
            ← List.prod_take_mul_prod_drop L' j.1, List.drop_eq_getElem_cons hjlt, List.prod_cons]
          ring
        have hLS : L ∈ S := (mem_orderedFactorizationsOfLen hpn_ne).mpr ⟨fun x hx ↦ by
          rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
          have hk' : k < L'.length := by rw [List.length_set] at hk; exact hk
          by_cases hkj : k = j.1
          · subst hkj; rw [List.getElem_set_self hk]; nlinarith [hp.one_lt]
          · rw [List.getElem_set_ne (Ne.symm hkj)]; exact hgt' L'[k] (List.getElem_mem hk'),
          hL_prod, by rw [List.length_set, hlen']⟩
        have hjltL : j.1 < L.length := by rw [List.length_set]; exact hjlt
        have hgL : L.getD j.1 1 = p * L'[j.1] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjltL, Option.getD_some]
          exact List.getElem_set_self hjltL
        refine ⟨(L, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hLS, Finset.mem_univ j⟩,
          by rw [hgL]; nlinarith [hp.pos], by rw [hgL]; exact dvd_mul_right p _⟩, Prod.ext ?_ rfl⟩
        rw [hgL, Nat.mul_div_cancel_left _ hp.pos]; simp [L]
      · rintro ⟨L, j⟩ hx; obtain ⟨hxP, _, hdvd⟩ := Finset.mem_filter.mp hx; dsimp only at hdvd
        obtain ⟨hgt, _, hlen⟩ :=
          (mem_orderedFactorizationsOfLen hpn_ne).mp (Finset.mem_product.mp hxP).1
        dsimp only at hgt hlen
        have hjlt : j.1 < L.length := by omega
        have hjlt_s : j.1 < (L.set j.1 (L.getD j.1 1 / p)).length := by
          rw [List.length_set]; exact hjlt
        have hg_set : (L.set j.1 (L.getD j.1 1 / p)).getD j.1 1 = L.getD j.1 1 / p := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt_s, Option.getD_some]
          exact List.getElem_set_self hjlt_s
        have ha_pos : 0 < L.getD j.1 1 := by
          have hg : L.getD j.1 1 = L[j.1] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]
          rw [hg]; have := hgt L[j.1] (List.getElem_mem hjlt); omega
        have hq_pos := Nat.div_pos (Nat.le_of_dvd ha_pos hdvd) hp.pos
        dsimp only; rw [hg_set]
        conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
        rw [Nat.factorization_mul hp.ne_zero (Nat.ne_of_gt hq_pos), Finsupp.add_apply,
          hp.factorization_self, add_comm]
    rw [hbij, Finset.sum_product]
    have hinner : ∀ L ∈ orderedFactorizationsOfLen r n,
        ∑ j : Fin r, ((L.getD j.1 1).factorization p + 1) = n.factorization p + r := fun L hL ↦ by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one, hsum_L (Nat.ne_of_gt hn) L hL]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm, ordFactCount]
  omega

/-- Prime-multiplication recurrence for `ordFactSum`: for prime $p$, $n \ge 1$, and $r \ge 1$,
$$(v_p(n) + 1) F_r(p n) = (v_p(n) + r) F_r(n) + (r - 1) F_{r-1}(n).$$ -/
theorem ordFactSum_mul_prime {p n r : ℕ} (hp : p.Prime) (hn : 0 < n) (hr : 1 ≤ r) :
    (n.factorization p + 1) * ordFactSum r (p * n) =
      (n.factorization p + r) * ordFactSum r n + (r - 1) * ordFactSum (r - 1) n := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp only [ordFactSum_succ 0, Nat.sub_self, ordFactSum_zero, mul_zero, add_zero]
    have h1 := ordFactCount_mul_prime hp hn (r := 1) le_rfl
    rw [ordFactCount_zero_of_one_lt (by nlinarith [hp.one_lt] : 1 < p * n), add_zero]
    rcases eq_or_lt_of_le (show 1 ≤ n by omega) with h1' | hn1
    · subst h1'; simp at h1 ⊢; linarith
    · rw [ordFactCount_zero_of_one_lt hn1] at h1 ⊢; linarith
  · have h1 := ordFactCount_mul_prime hp hn hr
    have h2 := ordFactCount_mul_prime hp hn (r := r - 1) (by omega)
    rw [ordFactSum, ordFactSum, ordFactSum,
      ite_eq_right_of_eq_false _ _ (eq_false (by omega : r ≠ 0)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega : r ≠ 0)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega : r - 1 ≠ 0)), mul_add, h1, h2]
    zify [hr, show 1 ≤ r - 1 by omega]; ring

private lemma ordFactCount_cross_le {n r : ℕ} (hn : 0 < n) (hr : 2 ≤ r)
    (h1 : ordFactCount (r - 1) n * ordFactCount (r + 1) n ≤ ordFactCount r n ^ 2)
    (h2 : ordFactCount (r - 2) n * ordFactCount r n ≤ ordFactCount (r - 1) n ^ 2) :
    ordFactCount (r - 2) n * ordFactCount (r + 1) n ≤
      ordFactCount (r - 1) n * ordFactCount r n := by
  rcases Nat.eq_zero_or_pos (ordFactCount (r - 1) n) with h10 | h1p
  · rcases eq_or_lt_of_le (show 1 ≤ n by omega) with h1' | hn1
    · subst h1'; rw [ordFactCount_succ_one, mul_zero]; exact Nat.zero_le _
    · have h03 : ordFactCount (r - 2) n = 0 ∨ ordFactCount (r + 1) n = 0 := by
        by_contra hb; push Not at hb
        have h3p := ((ordFactCount_pos_iff hn1).mp (Nat.pos_of_ne_zero hb.2)).2
        have h1p' : 0 < ordFactCount (r - 1) n :=
          (ordFactCount_pos_iff hn1).mpr ⟨by omega, by omega⟩
        omega
      rcases h03 with h | h <;> simp [h]
  · rcases Nat.eq_zero_or_pos (ordFactCount r n) with h20 | h2p
    · rw [h20, zero_pow (by norm_num)] at h1
      have h30 := (mul_eq_zero.mp (Nat.eq_zero_of_le_zero h1)).resolve_left (Nat.ne_of_gt h1p)
      rw [h30, mul_zero]; exact Nat.zero_le _
    · have hm : (ordFactCount (r - 2) n * ordFactCount (r + 1) n) *
          (ordFactCount (r - 1) n * ordFactCount r n) ≤
          (ordFactCount (r - 1) n * ordFactCount r n) *
          (ordFactCount (r - 1) n * ordFactCount r n) := by
        calc
          _ = (ordFactCount (r - 2) n * ordFactCount r n) *
                (ordFactCount (r - 1) n * ordFactCount (r + 1) n) := by ring
          _ ≤ ordFactCount (r - 1) n ^ 2 * ordFactCount r n ^ 2 := Nat.mul_le_mul h2 h1
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right hm (Nat.mul_pos h1p h2p)

private lemma log_concave_step_int {e r a0 a1 a2 a3 : ℤ} (he : 0 ≤ e) (hr : 2 ≤ r)
    (hlc1 : a0 * a2 ≤ a1 ^ 2) (hlc2 : a1 * a3 ≤ a2 ^ 2) (hlc13 : a0 * a3 ≤ a1 * a2) :
    ((e + r - 1) * a1 + (r - 1) * a0) * ((e + r + 1) * a3 + (r + 1) * a2) ≤
      ((e + r) * a2 + r * a1) ^ 2 := by
  have hid : ((e + r) * a2 + r * a1) ^ 2 -
      ((e + r - 1) * a1 + (r - 1) * a0) * ((e + r + 1) * a3 + (r + 1) * a2) =
      ((e + r) ^ 2 - 1) * (a2 ^ 2 - a1 * a3) + (r ^ 2 - 1) * (a1 ^ 2 - a0 * a2) +
      (r - 1) * (e + r + 1) * (a1 * a2 - a0 * a3) + (a1 + a2) ^ 2 := by ring
  have hc1 : 0 ≤ (e + r) ^ 2 - 1 := by nlinarith
  have hc2 : 0 ≤ r ^ 2 - 1 := by nlinarith
  have hc3 : 0 ≤ (r - 1) * (e + r + 1) := by nlinarith
  linarith [mul_nonneg hc1 (sub_nonneg.mpr hlc2), mul_nonneg hc2 (sub_nonneg.mpr hlc1),
    mul_nonneg hc3 (sub_nonneg.mpr hlc13), sq_nonneg (a1 + a2)]

/-- Log-concavity of `ordFactCount`: for all $n \ge 1$ and $r \ge 1$,
$f_{r-1}(n) f_{r+1}(n) \le f_r(n)^2$. -/
theorem ordFactCount_log_concave {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) :
    ordFactCount (r - 1) n * ordFactCount (r + 1) n ≤ ordFactCount r n ^ 2 := by
  generalize hk : bigOmega n = k
  induction k generalizing n r with
  | zero =>
    have hn1 : n = 1 := by
      rcases eq_or_lt_of_le (show 1 ≤ n by omega) with h1 | hgt
      · exact h1.symm
      · have := bigOmega_pos_of_one_lt hgt; omega
    subst hn1; rw [ordFactCount_succ_one, mul_zero]; exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (by rintro rfl; simp at hk : n ≠ 1)
    have hm : 0 < m := by rcases Nat.eq_zero_or_pos m with rfl | h <;> [simp at hn; exact h]
    have hmk : bigOmega m = k := by
      rw [bigOmega_mul hp.ne_zero (Nat.ne_of_gt hm), bigOmega_prime hp] at hk; omega
    rcases eq_or_lt_of_le hr with rfl | hr2
    · rw [Nat.sub_self, ordFactCount_zero_of_one_lt (by nlinarith [hp.one_lt]), zero_mul]
      exact Nat.zero_le _
    · set e := m.factorization p
      have hlc2 := ih hm hr hmk
      have hlc1 := ih hm (r := r - 1) (by omega) hmk
      rw [show r - 1 - 1 = r - 2 by omega, show r - 1 + 1 = r by omega] at hlc1
      have hlc13 := ordFactCount_cross_le hm hr2 hlc2 hlc1
      have hrm := ordFactCount_mul_prime hp hm (r := r - 1) (by omega)
      have hr0 := ordFactCount_mul_prime hp hm hr
      have hrp := ordFactCount_mul_prime hp hm (r := r + 1) (by omega)
      simp only [Nat.add_sub_cancel, show r - 1 - 1 = r - 2 by omega] at hrm hrp
      have hsq : ((e + 1 : ℤ) ^ 2) * ((ordFactCount (r - 1) (p * m) : ℤ) *
            (ordFactCount (r + 1) (p * m) : ℤ)) ≤
          ((e + 1 : ℤ) ^ 2) * ((ordFactCount r (p * m) : ℤ) ^ 2) := by
        rw [show ((e + 1 : ℤ) ^ 2) * ((ordFactCount (r - 1) (p * m) : ℤ) *
              (ordFactCount (r + 1) (p * m) : ℤ)) =
              ((e + 1 : ℤ) * (ordFactCount (r - 1) (p * m) : ℤ)) *
              ((e + 1 : ℤ) * (ordFactCount (r + 1) (p * m) : ℤ)) by ring,
          show ((e + 1 : ℤ) ^ 2) * ((ordFactCount r (p * m) : ℤ) ^ 2) =
              ((e + 1 : ℤ) * (ordFactCount r (p * m) : ℤ)) ^ 2 by ring]
        have hrmz : (e + 1 : ℤ) * (ordFactCount (r - 1) (p * m) : ℤ) =
            ((e : ℤ) + (r : ℤ) - 1) * (ordFactCount (r - 1) m : ℤ) +
            ((r : ℤ) - 1) * (ordFactCount (r - 2) m : ℤ) := by
          have := congrArg (Nat.cast (R := ℤ)) hrm
          push_cast [hr, show 1 ≤ r - 1 by omega] at this; linarith
        have hr0z : (e + 1 : ℤ) * (ordFactCount r (p * m) : ℤ) =
            ((e : ℤ) + (r : ℤ)) * (ordFactCount r m : ℤ) +
            (r : ℤ) * (ordFactCount (r - 1) m : ℤ) := by
          have := congrArg (Nat.cast (R := ℤ)) hr0; push_cast [hr] at this; linarith
        have hrpz : (e + 1 : ℤ) * (ordFactCount (r + 1) (p * m) : ℤ) =
            ((e : ℤ) + (r : ℤ) + 1) * (ordFactCount (r + 1) m : ℤ) +
            ((r : ℤ) + 1) * (ordFactCount r m : ℤ) := by
          have := congrArg (Nat.cast (R := ℤ)) hrp; push_cast at this; linarith
        rw [hrmz, hr0z, hrpz]
        exact log_concave_step_int (Nat.cast_nonneg e) (by exact_mod_cast (show 2 ≤ r by omega))
          (by exact_mod_cast hlc1) (by exact_mod_cast hlc2) (by exact_mod_cast hlc13)
      exact_mod_cast le_of_mul_le_mul_left hsq (by positivity : (0 : ℤ) < (e + 1 : ℤ) ^ 2)

/-- Log-concavity of `ordFactSum`: for all $n \ge 1$ and $r \ge 1$,
$F_{r-1}(n) F_{r+1}(n) \le F_r(n)^2$. -/
theorem ordFactSum_log_concave {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) :
    ordFactSum (r - 1) n * ordFactSum (r + 1) n ≤ ordFactSum r n ^ 2 := by
  rcases eq_or_lt_of_le hr with rfl | hr2; · simp
  have h1 := ordFactCount_log_concave hn hr
  have h2 := ordFactCount_log_concave hn (r := r - 1) (by omega)
  have hr12 : r - 1 - 1 = r - 2 := by omega
  rw [hr12, show r - 1 + 1 = r by omega] at h2
  have h03 := ordFactCount_cross_le hn hr2 h1 h2
  rw [ordFactSum, ordFactSum, ordFactSum,
    ite_eq_right_of_eq_false _ _ (eq_false (by omega : r - 1 ≠ 0)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega : r + 1 ≠ 0)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega : r ≠ 0))]
  simp only [Nat.add_sub_cancel, hr12]
  zify at h1 h2 h03 ⊢; nlinarith

/-- One-step $\mathrm{TP}_2$ inequality for `ordFactSum`: for prime $p$, $x \ge 1$, and $r \ge 1$,
$F_{r-1}(px) F_r(x) \le F_r(px) F_{r-1}(x)$. -/
theorem ordFactSum_tp2_step {p x r : ℕ} (hp : p.Prime) (hx : 0 < x) (hr : 1 ≤ r) :
    ordFactSum (r - 1) (p * x) * ordFactSum r x ≤
      ordFactSum r (p * x) * ordFactSum (r - 1) x := by
  rcases eq_or_lt_of_le hr with rfl | hr2; · simp
  set e := x.factorization p
  have h1 := ordFactSum_mul_prime hp hx hr
  have h2 := ordFactSum_mul_prime hp hx (r := r - 1) (by omega)
  have hlc := ordFactSum_log_concave hx (r := r - 1) (by omega)
  rw [show r - 1 + 1 = r by omega] at hlc
  have hmul : (e + 1) * (ordFactSum (r - 1) (p * x) * ordFactSum r x) ≤
      (e + 1) * (ordFactSum r (p * x) * ordFactSum (r - 1) x) := by
    rw [show (e + 1) * (ordFactSum (r - 1) (p * x) * ordFactSum r x) =
          ((e + 1) * ordFactSum (r - 1) (p * x)) * ordFactSum r x by ring,
      show (e + 1) * (ordFactSum r (p * x) * ordFactSum (r - 1) x) =
          ((e + 1) * ordFactSum r (p * x)) * ordFactSum (r - 1) x by ring, h1, h2]
    zify [hr, show 1 ≤ r - 1 by omega] at hlc ⊢
    have : (0 : ℤ) ≤ (ordFactSum r x : ℤ) * (ordFactSum (r - 1) x : ℤ) := by positivity
    have : (0 : ℤ) ≤ (ordFactSum (r - 1) x : ℤ) ^ 2 := sq_nonneg _
    have : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast (show 2 ≤ r by omega)
    nlinarith
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos e)

/-- General $\mathrm{TP}_2$ along divisibility: if $x \mid y$ with $y > 0$ and $r \ge 1$, then
$F_{r-1}(y) F_r(x) \le F_r(y) F_{r-1}(x)$. -/
theorem ordFactSum_tp2_dvd {x y r : ℕ} (hy : 0 < y) (hxy : x ∣ y) (hr : 1 ≤ r) :
    ordFactSum (r - 1) y * ordFactSum r x ≤ ordFactSum r y * ordFactSum (r - 1) x := by
  obtain ⟨k, rfl⟩ := hxy
  have hx : 0 < x := by rcases Nat.eq_zero_or_pos x with rfl | h <;> [simp at hy; exact h]
  have hk : 0 < k := by rcases Nat.eq_zero_or_pos k with rfl | h <;> [simp at hy; exact h]
  generalize hm : bigOmega k = m
  induction m generalizing k with
  | zero =>
    have hk1 : k = 1 := by
      rcases eq_or_lt_of_le (show 1 ≤ k by omega) with h1 | hgt
      · exact h1.symm
      · have := bigOmega_pos_of_one_lt hgt; omega
    subst hk1; rw [mul_one, mul_comm]
  | succ m ih =>
    obtain ⟨p, hp, k', rfl⟩ := Nat.exists_prime_and_dvd (by rintro rfl; simp at hm : k ≠ 1)
    have hk' : 0 < k' := by rcases Nat.eq_zero_or_pos k' with rfl | h <;> [simp at hk; exact h]
    have hm' : bigOmega k' = m := by
      rw [bigOmega_mul hp.ne_zero (Nat.ne_of_gt hk'), bigOmega_prime hp] at hm; omega
    have hih := ih k' (Nat.mul_pos hx hk') hk' hm'
    have hstep := ordFactSum_tp2_step hp (Nat.mul_pos hx hk') hr
    rw [show x * (p * k') = p * (x * k') by ring]
    rcases eq_or_lt_of_le hr with rfl | hr2; · simp
    have hx_le : bigOmega x ≤ bigOmega (x * k') := by
      rw [bigOmega_mul (Nat.ne_of_gt hx) (Nat.ne_of_gt hk')]; omega
    rcases Nat.eq_zero_or_pos (ordFactSum (r - 1) (x * k')) with h0 | hpos
    · have hgt : bigOmega (x * k') + 1 < r - 1 := by
        by_contra hle
        have hpos' := (ordFactSum_pos_iff (Nat.mul_pos hx hk')).mpr
          ⟨by omega, Nat.le_of_not_lt hle⟩
        omega
      rw [ordFactSum_eq_zero_of_bigOmega_add_one_lt hx (by omega), mul_zero]; exact Nat.zero_le _
    · rcases Nat.eq_zero_or_pos (ordFactSum r (x * k')) with h0' | hpos'
      · have hgt : bigOmega (x * k') + 1 < r := by
          by_contra hle
          have hpos'' := (ordFactSum_pos_iff (Nat.mul_pos hx hk')).mpr
            ⟨hr, Nat.le_of_not_lt hle⟩
          omega
        rw [ordFactSum_eq_zero_of_bigOmega_add_one_lt hx (by omega), mul_zero]; exact Nat.zero_le _
      · have hcomb :
            (ordFactSum (r - 1) (p * (x * k')) * ordFactSum r x) *
              (ordFactSum r (x * k') * ordFactSum (r - 1) (x * k')) ≤
            (ordFactSum r (p * (x * k')) * ordFactSum (r - 1) x) *
              (ordFactSum r (x * k') * ordFactSum (r - 1) (x * k')) := by
          calc
            _ = (ordFactSum (r - 1) (p * (x * k')) * ordFactSum r (x * k')) *
                  (ordFactSum (r - 1) (x * k') * ordFactSum r x) := by ring
            _ ≤ (ordFactSum r (p * (x * k')) * ordFactSum (r - 1) (x * k')) *
                  (ordFactSum r (x * k') * ordFactSum (r - 1) x) := Nat.mul_le_mul hstep hih
            _ = _ := by ring
        exact Nat.le_of_mul_le_mul_right hcomb (Nat.mul_pos hpos' hpos)

/-- Log-submodularity of `ordFactSum`: if $x \mid y$ with $y > 0$, $p$ is prime, and $r \ge 1$,
then $F_r(x) F_r(p y) \le F_r(p x) F_r(y)$. -/
theorem ordFactSum_log_submod {x y p r : ℕ} (hy : 0 < y) (hxy : x ∣ y) (hp : p.Prime)
    (hr : 1 ≤ r) :
    ordFactSum r x * ordFactSum r (p * y) ≤ ordFactSum r (p * x) * ordFactSum r y := by
  have hx := Nat.pos_of_dvd_of_pos hxy hy
  set ex := x.factorization p; set ey := y.factorization p
  have hex_le : ex ≤ ey :=
    (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hx) (Nat.ne_of_gt hy)).mpr hxy p
  have hrec_x := ordFactSum_mul_prime hp hx hr
  have hrec_y := ordFactSum_mul_prime hp hy hr
  have htp2 := ordFactSum_tp2_dvd hy hxy hr
  have hmul : (ex + 1) * (ey + 1) * (ordFactSum r x * ordFactSum r (p * y)) ≤
      (ex + 1) * (ey + 1) * (ordFactSum r (p * x) * ordFactSum r y) := by
    rw [show (ex + 1) * (ey + 1) * (ordFactSum r x * ordFactSum r (p * y)) =
          (ex + 1) * ordFactSum r x * ((ey + 1) * ordFactSum r (p * y)) by ring,
      show (ex + 1) * (ey + 1) * (ordFactSum r (p * x) * ordFactSum r y) =
          (ey + 1) * ((ex + 1) * ordFactSum r (p * x)) * ordFactSum r y by ring, hrec_x, hrec_y]
    zify [hr] at htp2 hex_le ⊢
    have h1 : ((ey : ℤ) + 1) * (((ex : ℤ) + (r : ℤ)) * (ordFactSum r x : ℤ) +
          ((r : ℤ) - 1) * (ordFactSum (r - 1) x : ℤ)) * (ordFactSum r y : ℤ) -
        ((ex : ℤ) + 1) * (ordFactSum r x : ℤ) * (((ey : ℤ) + (r : ℤ)) * (ordFactSum r y : ℤ) +
          ((r : ℤ) - 1) * (ordFactSum (r - 1) y : ℤ)) =
        ((r : ℤ) - 1) * ((ey : ℤ) - (ex : ℤ)) * ((ordFactSum r x : ℤ) * (ordFactSum r y : ℤ)) +
        ((r : ℤ) - 1) * ((ex : ℤ) + 1) *
          ((ordFactSum r y : ℤ) * (ordFactSum (r - 1) x : ℤ) -
            (ordFactSum (r - 1) y : ℤ) * (ordFactSum r x : ℤ)) +
        ((r : ℤ) - 1) * ((ey : ℤ) - (ex : ℤ)) *
          ((ordFactSum r y : ℤ) * (ordFactSum (r - 1) x : ℤ)) := by ring
    have hr1z : (0 : ℤ) ≤ (r : ℤ) - 1 := by
      have : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
      linarith
    have hez : (0 : ℤ) ≤ (ey : ℤ) - (ex : ℤ) := by linarith
    linarith [mul_nonneg (mul_nonneg hr1z hez)
        (show (0 : ℤ) ≤ (ordFactSum r x : ℤ) * (ordFactSum r y : ℤ) by positivity),
      mul_nonneg (mul_nonneg hr1z (show (0 : ℤ) ≤ (ex : ℤ) + 1 by positivity))
        (sub_nonneg.mpr htp2),
      mul_nonneg (mul_nonneg hr1z hez)
        (show (0 : ℤ) ≤ (ordFactSum r y : ℤ) * (ordFactSum (r - 1) x : ℤ) by positivity)]
  exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (Nat.succ_pos ex) (Nat.succ_pos ey))

/-- Lemma: if $\alpha, n \in \mathbb{Z}^+$ satisfy
$2 v_q(\alpha) \le v_q(n)$ for every prime $q$, then for every prime $p \mid \alpha$ we have
$|\mathcal{T}(\alpha / p, [n])| < |\mathcal{T}(\alpha, [n])|$. -/
theorem lemma_partialOrder {α n p : ℕ} (hα : 0 < α) (hn : 0 < n)
    (hval : ∀ q : ℕ, 2 * α.factorization q ≤ n.factorization q)
    (hp : p.Prime) (hpα : p ∣ α) :
    (tilings (α / p) (interval n)).card < (tilings α (interval n)).card := by
  have hαn : α ∣ n := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hα) (Nat.ne_of_gt hn)).mp
    fun q ↦ by have := hval q; omega
  generalize hx_eq : α / p = x
  generalize hy_eq : n / α = y
  have hx : 0 < x := hx_eq ▸ Nat.div_pos (Nat.le_of_dvd hα hpα) hp.pos
  have hy : 0 < y := hy_eq ▸ Nat.div_pos (Nat.le_of_dvd hn hαn) hα
  have hpx : p * x = α := hx_eq ▸ Nat.mul_div_cancel' hpα
  have hαy : α * y = n := hy_eq ▸ Nat.mul_div_cancel' hαn
  have hxy_n : x * (p * y) = n := by rw [← hαy, ← hpx]; ring
  have hα_dvd_y : α ∣ y :=
    (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hα) (Nat.ne_of_gt hy)).mp fun q ↦ by
      have hq := hval q
      have hm := congrArg (fun f : ℕ →₀ ℕ ↦ f q)
        (Nat.factorization_mul (Nat.ne_of_gt hα) (Nat.ne_of_gt hy))
      rw [hαy, Finsupp.add_apply] at hm; omega
  have hx_dvd_y : x ∣ y := dvd_trans (hpx ▸ dvd_mul_left x p) hα_dvd_y
  have hbo_px : bigOmega (p * x) = bigOmega x + 1 := by
    rw [bigOmega_mul hp.ne_zero (Nat.ne_of_gt hx), bigOmega_prime hp]; omega
  have hpx_le_n : p * x ≤ n := hpx.symm ▸ Nat.le_of_dvd hn hαn
  have hbo_px_le : bigOmega (p * x) ≤ p * x := bigOmega_le_self
  have hN1 : min (bigOmega x) (bigOmega (p * y)) + 1 ≤ n + 1 := by
    have := bigOmega_le_self (n := x); have := min_le_left (bigOmega x) (bigOmega (p * y))
    have := Nat.le_mul_of_pos_left x hp.pos; omega
  have hN2 : min (bigOmega (p * x)) (bigOmega y) + 1 ≤ n + 1 := by
    have := min_le_left (bigOmega (p * x)) (bigOmega y); omega
  have hlhs : (tilings x (interval n)).card =
      ∑ r ∈ Finset.Icc 1 (n + 1), ordFactSum r x * ordFactSum r (p * y) := by
    rw [← hxy_n]
    exact card_tilings_eq_sum_ordFactSum_of_le hx (Nat.mul_pos hp.pos hy) (hxy_n.symm ▸ hN1)
  have hrhs : (tilings α (interval n)).card =
      ∑ r ∈ Finset.Icc 1 (n + 1), ordFactSum r (p * x) * ordFactSum r y := by
    have hpxy : (p * x) * y = n := by rw [hpx, hαy]
    rw [← hpxy, ← hpx]
    exact card_tilings_eq_sum_ordFactSum_of_le (Nat.mul_pos hp.pos hx) hy (hpxy.symm ▸ hN2)
  rw [hlhs, hrhs]
  refine Finset.sum_lt_sum
    (fun r hr ↦ ordFactSum_log_submod hy hx_dvd_y hp (Finset.mem_Icc.mp hr).1)
    ⟨bigOmega x + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [ordFactSum_eq_zero_of_bigOmega_add_one_lt hx (by omega), zero_mul]
  have hpos1 : 0 < ordFactSum (bigOmega x + 2) (p * x) := by
    rw [ordFactSum_pos_iff (Nat.mul_pos hp.pos hx), hbo_px]; omega
  have hbo_le : bigOmega (p * x) ≤ bigOmega y := by
    obtain ⟨k, hk⟩ := hα_dvd_y
    have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hk; omega
    have hbm := bigOmega_mul (Nat.ne_of_gt hα) hk0
    rw [← hk, ← hpx] at hbm; omega
  have hpos2 : 0 < ordFactSum (bigOmega x + 2) y := by
    rw [ordFactSum_pos_iff hy]; omega
  exact Nat.mul_pos hpos1 hpos2

end Papers.arxiv_2303_06717
