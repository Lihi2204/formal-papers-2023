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

public import Papers.arxiv_2303_06717.ScalingMaps
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Inclusion-Exclusion Enumeration and Palindromicity

This module formalizes:

- `primeProducts` ($\mathcal{P}_{(n,k)}$) and `lemma_tightBound2` (repaired with $2 \le n$ and a
  divisibility guard on $\alpha / v$; see `Errata.lean` for $n = 1$).
- `card_tilings_prime_pow`: prime-power specialization of `lemma_tightBound2`.
- `palindromic_of_mem_tilings`: every tiling $(A, B) \in \mathcal{T}(\alpha, [n])$ is palindromic
  with $\max A + \max B = n$, used in `HigherDim.lean` to prove .
-/

public section

open scoped Pointwise BigOperators

namespace Papers.arxiv_2303_06717

/-! ### 1. Inclusion-Exclusion Formula -/

/-- $\mathcal{P}_{(n,k)}$: the set of products of $k$ distinct prime divisors of $n$. -/
def primeProducts (n k : ℕ) : Finset ℕ :=
  (n.primeFactors.powersetCard k).image fun S ↦ ∏ p ∈ S, p

lemma primeProducts_def (n k : ℕ) :
    primeProducts n k = (n.primeFactors.powersetCard k).image fun S ↦ ∏ p ∈ S, p := by
  unfold primeProducts; rfl

private lemma prod_injOn_powerset_primeFactors (n : ℕ) :
    Set.InjOn (fun S : Finset ℕ ↦ ∏ p ∈ S, p) (n.primeFactors.powerset : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ hprod
  have hp₁ : ∀ p ∈ S₁, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₁ hp)
  have hp₂ : ∀ p ∈ S₂, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₂ hp)
  have hpf := congrArg Nat.primeFactors hprod
  rwa [Nat.primeFactors_prod hp₁, Nat.primeFactors_prod hp₂] at hpf

private lemma coprime_prod_of_forall {q : ℕ} {T : Finset ℕ} (h : ∀ p ∈ T, Nat.Coprime q p) :
    Nat.Coprime q (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert r U hrU ih =>
    rw [Finset.prod_insert hrU]
    exact (h r (Finset.mem_insert_self r U)).mul_right
      (ih fun p hp ↦ h p (Finset.mem_insert_of_mem hp))

private lemma prod_dvd_of_subset_primeFactors {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ n.primeFactors) : (∏ p ∈ S, p) ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hqT ih =>
    rw [Finset.prod_insert hqT]
    have hq_mem : q ∈ n.primeFactors := hS (Finset.mem_insert_self q T)
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
    have hT_sub : T ⊆ n.primeFactors := fun p hp ↦ hS (Finset.mem_insert_of_mem hp)
    have hT_dvd : (∏ p ∈ T, p) ∣ n := ih hT_sub
    have hcop : Nat.Coprime q (∏ p ∈ T, p) :=
      coprime_prod_of_forall fun p hp ↦
        (Nat.coprime_primes hq_prime (Nat.prime_of_mem_primeFactors (hT_sub hp))).mpr
          fun h ↦ hqT (h ▸ hp)
    exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd hT_dvd

private lemma prod_dvd_iff_subset_primeFactors {m n : ℕ} (hm : 0 < m) {S : Finset ℕ}
    (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p) ∣ m ↔ S ⊆ m.primeFactors := by
  constructor
  · intro hdvd p hp
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors (hS hp), dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd,
        Nat.ne_of_gt hm⟩
  · intro hsub
    exact prod_dvd_of_subset_primeFactors hsub

private lemma sum_powerset_neg_one_pow_succ (Q : Finset ℕ) :
    ∑ S ∈ Q.powerset.erase ∅, (-1 : ℤ) ^ (S.card + 1) = if Q.Nonempty then 1 else 0 := by
  have hall : ∑ S ∈ Q.powerset, (-1 : ℤ) ^ S.card = if Q = ∅ then 1 else 0 := by
    have h := Finset.prod_add (fun _ : ℕ ↦ (-1 : ℤ)) (fun _ : ℕ ↦ (1 : ℤ)) Q
    have hlhs : ∏ _ ∈ Q, ((-1 : ℤ) + (1 : ℤ)) = if Q = ∅ then 1 else 0 := by
      by_cases hQ : Q = ∅
      · simp [hQ]
      · simp only [neg_add_cancel, hQ, ↓reduceIte]
        exact Finset.prod_eq_zero_iff.mpr (by
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hQ
          exact ⟨x, hx, rfl⟩)
    rw [hlhs] at h
    have hrhs : ∑ S ∈ Q.powerset, (∏ _ ∈ S, (-1 : ℤ)) * (∏ _ ∈ Q \ S, (1 : ℤ)) =
        ∑ S ∈ Q.powerset, (-1 : ℤ) ^ S.card := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp [Finset.prod_const]
    rw [← hrhs, ← h]
  have herase : ∑ S ∈ Q.powerset.erase ∅, (-1 : ℤ) ^ S.card + (-1 : ℤ) ^ (∅ : Finset ℕ).card =
      ∑ S ∈ Q.powerset, (-1 : ℤ) ^ S.card :=
    Finset.sum_erase_add Q.powerset (fun S ↦ (-1 : ℤ) ^ S.card) (Finset.empty_mem_powerset Q)
  have hneg : ∑ S ∈ Q.powerset.erase ∅, (-1 : ℤ) ^ (S.card + 1) =
      -(∑ S ∈ Q.powerset.erase ∅, (-1 : ℤ) ^ S.card) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ by rw [pow_succ]; ring
  rw [hneg]
  simp only [Finset.card_empty, pow_zero] at herase
  by_cases hQ : Q = ∅
  · subst hQ
    simp
  · have hne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQ
    simp only [hQ, hne, ↓reduceIte] at hall ⊢
    linarith

/-- Lemma (, repaired for $n \ge 2$ with divisibility guard on $\alpha / v$;
see `Errata.lean` for the $n = 1$ boundary case):
$$|\mathcal{T}(\alpha, [n])| = \sum_{k=1}^{n} \sum_{v \in \mathcal{P}_{(n,k)}} (-1)^{k+1}
  \left(|\mathcal{T}(\alpha, [n/v])| +
    \mathbf{1}_{v \mid \alpha}\,|\mathcal{T}(\alpha/v, [n/v])|\right).$$ -/
theorem lemma_tightBound2 {α n : ℕ} (hα : 0 < α) (hn : 2 ≤ n) :
    ((tilings α (interval n)).card : ℤ) =
      ∑ k ∈ Finset.Icc 1 n, ∑ v ∈ primeProducts n k,
        (-1 : ℤ) ^ (k + 1) *
          (((tilings α (interval (n / v))).card : ℤ) +
            if v ∣ α then ((tilings (α / v) (interval (n / v))).card : ℤ) else 0) := by
  have hn_pos : 0 < n := by omega
  have hP_card_le : n.primeFactors.card ≤ n := by
    calc
      n.primeFactors.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card fun p hp ↦ by
        rw [Finset.mem_Icc]
        exact ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
          Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_primeFactors hp)⟩
      _ = n := by simp
  set P := n.primeFactors
  let term : ℕ → ℤ := fun v ↦
    ((tilings α (interval (n / v))).card : ℤ) +
      if v ∣ α then ((tilings (α / v) (interval (n / v))).card : ℤ) else 0
  have hrhs_eq :
      ∑ k ∈ Finset.Icc 1 n, ∑ v ∈ primeProducts n k, (-1 : ℤ) ^ (k + 1) * term v =
        ∑ S ∈ P.powerset.erase ∅, (-1 : ℤ) ^ (S.card + 1) * term (∏ p ∈ S, p) := by
    have hinner : ∀ k ∈ Finset.Icc 1 n,
        ∑ v ∈ primeProducts n k, (-1 : ℤ) ^ (k + 1) * term v =
          ∑ S ∈ P.powersetCard k, (-1 : ℤ) ^ (S.card + 1) * term (∏ p ∈ S, p) := by
      intro k _
      rw [primeProducts_def, Finset.sum_image]
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [(Finset.mem_powersetCard.mp hS).2]
      · intro S₁ hS₁ S₂ hS₂ hprod
        exact prod_injOn_powerset_primeFactors n
          (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS₁).1)
          (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS₂).1) hprod
    rw [Finset.sum_congr rfl hinner]
    symm
    have hmaps : ∀ S ∈ P.powerset.erase ∅, S.card ∈ Finset.Icc 1 n := by
      intro S hS
      obtain ⟨hSne, hSsub⟩ := Finset.mem_erase.mp hS
      rw [Finset.mem_Icc]
      exact ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne),
        (Finset.card_le_card (Finset.mem_powerset.mp hSsub)).trans hP_card_le⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext S
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset, Finset.mem_powersetCard]
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    constructor
    · rintro ⟨⟨_, hsub⟩, hcard⟩; exact ⟨hsub, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨fun h0 ↦ by rw [h0, Finset.card_empty] at hcard; omega, hsub⟩, hcard⟩
  rw [hrhs_eq]
  have hterm_eq : ∀ S ∈ P.powerset.erase ∅,
      term (∏ p ∈ S, p) =
        ∑ p ∈ tilings α (interval n),
          ((if (∏ q ∈ S, q) ∣ firstSegSize (abSwapMap p).1 n then (1 : ℤ) else 0) +
           (if (∏ q ∈ S, q) ∣ firstSegSize p.1 n then (1 : ℤ) else 0)) := by
    intro S hS
    have hSsub : S ⊆ P := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
    have hv_pos : 0 < ∏ q ∈ S, q :=
      Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors (hSsub hq)).pos
    have hvn : (∏ q ∈ S, q) ∣ n := prod_dvd_of_subset_primeFactors hSsub
    have hB := card_filter_dvd_firstSegSize_swap hv_pos hα hn_pos hvn
    have hA := card_filter_dvd_firstSegSize hv_pos hα hn_pos hvn
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_boole, hB, hA]
    dsimp only [term]
    split_ifs <;> simp
  calc
    ((tilings α (interval n)).card : ℤ)
      = ∑ _ ∈ tilings α (interval n), (1 : ℤ) := by simp
    _ = ∑ p ∈ tilings α (interval n),
          ∑ S ∈ P.powerset.erase ∅, (-1 : ℤ) ^ (S.card + 1) *
            ((if (∏ q ∈ S, q) ∣ firstSegSize (abSwapMap p).1 n then (1 : ℤ) else 0) +
             (if (∏ q ∈ S, q) ∣ firstSegSize p.1 n then (1 : ℤ) else 0)) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          obtain ⟨_, hT, _, hAcard, _, _, hks_pos⟩ := mem_tilings_interval_props hp
          have hdvd_αn : α ∣ n := by
            have h := hT.card_dvd; rwa [hAcard, card_interval] at h
          have hβ_pos : 0 < n / α := Nat.div_pos (Nat.le_of_dvd hn_pos hdvd_αn) hα
          have hswap : abSwapMap p ∈ tilings (n / α) (interval n) := by
            have hp' : p ∈ tilings α (interval (α * (n / α))) := by
              rwa [Nat.mul_div_cancel' hdvd_αn]
            have h := abSwapMap_mem_tilings hα hβ_pos hp'
            rwa [Nat.mul_div_cancel' hdvd_αn] at h
          have hksB_pos : 0 < firstSegSize (abSwapMap p).1 n :=
            firstSegSize_pos (one_mem_fst_of_mem_tilings_interval hswap)
          have hksA_dvd_n : firstSegSize p.1 n ∣ n :=
            (exists_preimage_scaleA hks_pos hα hn_pos hp (dvd_refl _)).2.1
          have hksB_dvd_n : firstSegSize (abSwapMap p).1 n ∣ n :=
            (exists_preimage_scaleA hksB_pos hβ_pos hn_pos hswap (dvd_refl _)).2.1
          set QA := (firstSegSize p.1 n).primeFactors
          set QB := (firstSegSize (abSwapMap p).1 n).primeFactors
          have hQA_sub : QA ⊆ P := Nat.primeFactors_mono hksA_dvd_n (Nat.ne_of_gt hn_pos)
          have hQB_sub : QB ⊆ P := Nat.primeFactors_mono hksB_dvd_n (Nat.ne_of_gt hn_pos)
          have hsum_split :
              ∑ S ∈ P.powerset.erase ∅, (-1 : ℤ) ^ (S.card + 1) *
                ((if (∏ q ∈ S, q) ∣ firstSegSize (abSwapMap p).1 n then (1 : ℤ) else 0) +
                 (if (∏ q ∈ S, q) ∣ firstSegSize p.1 n then (1 : ℤ) else 0)) =
              (∑ S ∈ QB.powerset.erase ∅, (-1 : ℤ) ^ (S.card + 1)) +
              (∑ S ∈ QA.powerset.erase ∅, (-1 : ℤ) ^ (S.card + 1)) := by
            have hdistrib : ∀ S ∈ P.powerset.erase ∅,
                (-1 : ℤ) ^ (S.card + 1) *
                  ((if (∏ q ∈ S, q) ∣ firstSegSize (abSwapMap p).1 n then (1 : ℤ) else 0) +
                   (if (∏ q ∈ S, q) ∣ firstSegSize p.1 n then (1 : ℤ) else 0)) =
                (if S ∈ QB.powerset.erase ∅ then (-1 : ℤ) ^ (S.card + 1) else 0) +
                (if S ∈ QA.powerset.erase ∅ then (-1 : ℤ) ^ (S.card + 1) else 0) := by
              intro S hS
              obtain ⟨hSne, hSsub⟩ := Finset.mem_erase.mp hS
              have hSsubP : S ⊆ P := Finset.mem_powerset.mp hSsub
              have hiffA : (∏ q ∈ S, q) ∣ firstSegSize p.1 n ↔ S ∈ QA.powerset.erase ∅ := by
                rw [prod_dvd_iff_subset_primeFactors hks_pos hSsubP, Finset.mem_erase,
                  Finset.mem_powerset]
                exact ⟨fun h ↦ ⟨hSne, h⟩, fun h ↦ h.2⟩
              have hiffB : (∏ q ∈ S, q) ∣ firstSegSize (abSwapMap p).1 n ↔
                  S ∈ QB.powerset.erase ∅ := by
                rw [prod_dvd_iff_subset_primeFactors hksB_pos hSsubP, Finset.mem_erase,
                  Finset.mem_powerset]
                exact ⟨fun h ↦ ⟨hSne, h⟩, fun h ↦ h.2⟩
              rw [mul_add]
              congr 1
              · by_cases h : S ∈ QB.powerset.erase ∅
                · simp [hiffB.mpr h, h]
                · simp [mt hiffB.mp h, h]
              · by_cases h : S ∈ QA.powerset.erase ∅
                · simp [hiffA.mpr h, h]
                · simp [mt hiffA.mp h, h]
            rw [Finset.sum_congr rfl hdistrib, Finset.sum_add_distrib]
            congr 1
            · rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
              ext S
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.trans hQB_sub⟩, h⟩⟩
            · rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
              ext S
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.trans hQA_sub⟩, h⟩⟩
          rw [hsum_split, sum_powerset_neg_one_pow_succ, sum_powerset_neg_one_pow_succ]
          rcases one_lt_firstSegSize_or_swap hα hn hp with hltA | hltB
          · have hksB1 := firstSegSize_swap_eq_one_of_one_lt hα hn_pos hp hltA
            have hQA_ne : QA.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have := Nat.primeFactors_eq_empty.mp hemp
              omega
            have hQB_emp : ¬ QB.Nonempty := by simp [QB, hksB1]
            simp [hQA_ne, hQB_emp]
          · have hksA1 : firstSegSize p.1 n = 1 := by
              have h := firstSegSize_swap_eq_one_of_one_lt hβ_pos hn_pos hswap hltB
              rwa [abSwapMap_involutive] at h
            have hQB_ne : QB.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have := Nat.primeFactors_eq_empty.mp hemp
              omega
            have hQA_emp : ¬ QA.Nonempty := by simp [QA, hksA1]
            simp [hQA_emp, hQB_ne]
    _ = ∑ S ∈ P.powerset.erase ∅, (-1 : ℤ) ^ (S.card + 1) * term (∏ p ∈ S, p) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          rw [hterm_eq S hS, Finset.mul_sum]

/-- Special case of `lemma_tightBound2` for a prime power $n = p^k$ ($k \ge 1$):
$|\mathcal{T}(\alpha, [p^k])| = |\mathcal{T}(\alpha, [p^{k-1}])| +
\mathbf{1}_{p \mid \alpha}\,|\mathcal{T}(\alpha / p, [p^{k-1}])|$. -/
theorem card_tilings_prime_pow {p k α : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hα : 0 < α) :
    (tilings α (interval (p ^ k))).card =
      (tilings α (interval (p ^ (k - 1)))).card +
        if p ∣ α then (tilings (α / p) (interval (p ^ (k - 1)))).card else 0 := by
  have hn : 2 ≤ p ^ k := by
    calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have htb := lemma_tightBound2 hα hn
  have hpf : (p ^ k).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
  have hpp1 : primeProducts (p ^ k) 1 = {p} := by
    rw [primeProducts_def, hpf, Finset.powersetCard_one]
    simp
  have hpp_gt : ∀ j ∈ Finset.Icc 1 (p ^ k), j ≠ 1 → primeProducts (p ^ k) j = ∅ := by
    intro j hj hne
    have hgt : 1 < j := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    rw [primeProducts_def, hpf, Finset.image_eq_empty, Finset.powersetCard_eq_empty]
    simp [hgt]
  have hsum :
      ∑ j ∈ Finset.Icc 1 (p ^ k), ∑ v ∈ primeProducts (p ^ k) j,
        (-1 : ℤ) ^ (j + 1) *
          (((tilings α (interval (p ^ k / v))).card : ℤ) +
            if v ∣ α then ((tilings (α / v) (interval (p ^ k / v))).card : ℤ) else 0) =
        ((tilings α (interval (p ^ k / p))).card : ℤ) +
          if p ∣ α then ((tilings (α / p) (interval (p ^ k / p))).card : ℤ) else 0 := by
    rw [Finset.sum_eq_single 1]
    · rw [hpp1, Finset.sum_singleton]
      norm_num
    · intro j hj hne
      rw [hpp_gt j hj hne, Finset.sum_empty]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  rw [hsum] at htb
  have hdiv : p ^ k / p = p ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
      exact Nat.mul_div_cancel _ hp.pos
  rw [hdiv] at htb
  exact_mod_cast htb

/-! ### 2. Palindromicity of Every One-Dimensional Tiling -/

/-- Every valid canonical tiling $(A, B) \in \mathcal{T}(\alpha, [n])$ is palindromic:
$\max A + \max B = n$, $a \in A \iff \max A + 1 - a \in A$, and $b \in B \iff \max B - b \in B$. -/
theorem palindromic_of_mem_tilings {α n : ℕ} (hα : 0 < α) (hn : 0 < n) {A B : Finset ℤ}
    (hp : (A, B) ∈ tilings α (interval n)) :
    ∃ hA : A.Nonempty, ∃ hB : B.Nonempty,
      A.max' hA + B.max' hB = (n : ℤ) ∧
      (∀ a : ℤ, a ∈ A ↔ A.max' hA + 1 - a ∈ A) ∧
      (∀ b : ℤ, b ∈ B ↔ B.max' hB - b ∈ B) := by
  induction n using Nat.strong_induction_on generalizing α A B with
  | ind n ih =>
    obtain ⟨_, hT, hcan, hAcard, hsub, h1A, _⟩ := mem_tilings_interval_props hp
    have hAne : A.Nonempty := ⟨1, h1A⟩
    have hBne : B.Nonempty := hcan.nonempty
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1n | hn2
    · have hn1 : n = 1 := h1n.symm
      subst hn1
      have hA1 : A = {1} := by
        ext x
        rw [Finset.mem_singleton]
        constructor
        · intro hx
          have := mem_interval.mp (hsub hx)
          omega
        · rintro rfl; exact h1A
      have hB0 : B = {0} := by
        have hBcard : B.card = 1 := by
          have := hT.card_eq
          rw [hA1, Finset.card_singleton, one_mul, card_interval] at this
          exact this.symm
        exact Finset.card_eq_one.mp hBcard |>.elim fun b hb ↦ by
          have h0 : (0 : ℤ) ∈ ({b} : Finset ℤ) := hb ▸ hcan.zero_mem
          rw [Finset.mem_singleton] at h0
          rw [hb, h0]
      refine ⟨hAne, hBne, ?_, ?_, ?_⟩
      · simp [hA1, hB0]
      · intro a; simp [hA1]; omega
      · intro b; simp [hB0]
    · have h_scale_case : ∀ {α' : ℕ} {A' B' : Finset ℤ}, 0 < α' →
          (A', B') ∈ tilings α' (interval n) → 1 < firstSegSize A' n →
          ∃ hA' : A'.Nonempty, ∃ hB' : B'.Nonempty,
            A'.max' hA' + B'.max' hB' = (n : ℤ) ∧
            (∀ a : ℤ, a ∈ A' ↔ A'.max' hA' + 1 - a ∈ A') ∧
            (∀ b : ℤ, b ∈ B' ↔ B'.max' hB' - b ∈ B') := by
        intro α' A' B' hα' hp' hks_gt
        set v := firstSegSize A' n
        have hv_pos : 0 < v := by omega
        obtain ⟨hv_α', hv_n, ⟨A₀, B₀⟩, hp₀, hsc_eq⟩ :=
          exists_preimage_scaleA hv_pos hα' hn hp' (dvd_refl v)
        have hα₀_pos : 0 < α' / v := Nat.div_pos (Nat.le_of_dvd hα' hv_α') hv_pos
        have hn₀_pos : 0 < n / v := Nat.div_pos (Nat.le_of_dvd hn hv_n) hv_pos
        have hn₀_lt : n / v < n := Nat.div_lt_self hn hks_gt
        obtain ⟨hA₀ne, hB₀ne, hsum₀, hpalA₀, hpalB₀⟩ := ih (n / v) hn₀_lt hα₀_pos hn₀_pos hp₀
        have hA'_eq : A' = (scaleA v (A₀, B₀)).1 := congrArg Prod.fst hsc_eq.symm
        have hB'_eq : B' = (scaleA v (A₀, B₀)).2 := congrArg Prod.snd hsc_eq.symm
        have hA'ne : A'.Nonempty := ⟨1, one_mem_fst_of_mem_tilings_interval hp'⟩
        have hB'ne : B'.Nonempty := ((mem_tilings hα').mp hp').2.1.nonempty
        have hvz : (0 : ℤ) < (v : ℤ) := Nat.cast_pos.mpr hv_pos
        have hmaxA' : A'.max' hA'ne = A₀.max' hA₀ne * (v : ℤ) := by
          apply le_antisymm
          · rw [Finset.max'_le_iff]
            intro x hx
            rw [hA'_eq, mem_scaleA_fst] at hx
            obtain ⟨m, hm, _, hxhi⟩ := hx
            have hm_le : m ≤ A₀.max' hA₀ne := Finset.le_max' A₀ m hm
            nlinarith
          · apply Finset.le_max'
            rw [hA'_eq, mul_mem_scaleA_fst_iff hv_pos]
            exact Finset.max'_mem A₀ hA₀ne
        have hmaxB' : B'.max' hB'ne = B₀.max' hB₀ne * (v : ℤ) := by
          apply le_antisymm
          · rw [Finset.max'_le_iff]
            intro y hy
            rw [hB'_eq, mem_scaleA_snd] at hy
            obtain ⟨b, hb, rfl⟩ := hy
            have hb_le : b ≤ B₀.max' hB₀ne := Finset.le_max' B₀ b hb
            nlinarith
          · apply Finset.le_max'
            rw [hB'_eq, mem_scaleA_snd]
            exact ⟨B₀.max' hB₀ne, Finset.max'_mem B₀ hB₀ne, rfl⟩
        refine ⟨hA'ne, hB'ne, ?_, ?_, ?_⟩
        · rw [hmaxA', hmaxB', ← add_mul, hsum₀]
          exact_mod_cast Nat.div_mul_cancel hv_n
        · intro x
          rw [hmaxA', hA'_eq, mem_scaleA_fst, mem_scaleA_fst]
          constructor
          · rintro ⟨m, hm, hlo, hhi⟩
            refine ⟨A₀.max' hA₀ne + 1 - m, (hpalA₀ m).mp hm, ?_, ?_⟩ <;> nlinarith
          · rintro ⟨m', hm', hlo, hhi⟩
            refine ⟨A₀.max' hA₀ne + 1 - m', ?_, ?_, ?_⟩
            · exact (hpalA₀ (A₀.max' hA₀ne + 1 - m')).mpr (by simpa using hm')
            · nlinarith
            · nlinarith
        · intro y
          rw [hmaxB', hB'_eq, mem_scaleA_snd, mem_scaleA_snd]
          constructor
          · rintro ⟨b, hb, rfl⟩
            exact ⟨B₀.max' hB₀ne - b, (hpalB₀ b).mp hb, by ring⟩
          · rintro ⟨b', hb', hby⟩
            refine ⟨B₀.max' hB₀ne - b', ?_, by linarith⟩
            exact (hpalB₀ (B₀.max' hB₀ne - b')).mpr (by simpa using hb')
      rcases one_lt_firstSegSize_or_swap hα hn2 hp with hltA | hltB
      · exact h_scale_case hα hp hltA
      · have hdvd_αn : α ∣ n := by
          have h := hT.card_dvd; rwa [hAcard, card_interval] at h
        have hβ_pos : 0 < n / α := Nat.div_pos (Nat.le_of_dvd hn hdvd_αn) hα
        have hswap : abSwapMap (A, B) ∈ tilings (n / α) (interval n) := by
          have hp' : (A, B) ∈ tilings α (interval (α * (n / α))) := by
            rwa [Nat.mul_div_cancel' hdvd_αn]
          have h := abSwapMap_mem_tilings hα hβ_pos hp'
          rwa [Nat.mul_div_cancel' hdvd_αn] at h
        obtain ⟨hA'ne, hB'ne, hsum', hpalA', hpalB'⟩ := h_scale_case hβ_pos hswap hltB
        simp only [abSwapMap_def] at hA'ne hB'ne hsum' hpalA' hpalB'
        have hmax1 : (B + {1}).max' hA'ne = B.max' hBne + 1 := by
          apply le_antisymm
          · rw [Finset.max'_le_iff]
            intro x hx
            obtain ⟨b, hb, w, hw, rfl⟩ := Finset.mem_add.mp hx
            rw [Finset.mem_singleton] at hw
            linarith [Finset.le_max' B b hb]
          · apply Finset.le_max'
            exact Finset.mem_add.mpr ⟨B.max' hBne, Finset.max'_mem B hBne, 1,
              Finset.mem_singleton_self 1, rfl⟩
        have hmax2 : (A + {-1}).max' hB'ne = A.max' hAne - 1 := by
          apply le_antisymm
          · rw [Finset.max'_le_iff]
            intro x hx
            obtain ⟨a, ha, w, hw, rfl⟩ := Finset.mem_add.mp hx
            rw [Finset.mem_singleton] at hw
            linarith [Finset.le_max' A a ha]
          · apply Finset.le_max'
            exact Finset.mem_add.mpr ⟨A.max' hAne, Finset.max'_mem A hAne, -1,
              Finset.mem_singleton_self (-1), by ring⟩
        rw [hmax1, hmax2] at hsum'
        rw [hmax1] at hpalA'
        rw [hmax2] at hpalB'
        refine ⟨hAne, hBne, by linarith, ?_, ?_⟩
        · have ha_iff : ∀ x : ℤ, x - 1 ∈ A + {-1} ↔ x ∈ A := by
            intro x
            simp only [Finset.mem_add, Finset.mem_singleton]
            constructor
            · rintro ⟨a', ha', _, rfl, heq⟩; have : a' = x := by omega
              exact this ▸ ha'
            · intro hx; exact ⟨x, hx, -1, rfl, by ring⟩
          intro a
          have h1 := hpalB' (a - 1)
          have h2 : A.max' hAne - 1 - (a - 1) = (A.max' hAne + 1 - a) - 1 := by ring
          rw [h2, ha_iff, ha_iff] at h1
          exact h1
        · have hb_iff : ∀ y : ℤ, y + 1 ∈ B + {1} ↔ y ∈ B := by
            intro y
            simp only [Finset.mem_add, Finset.mem_singleton]
            constructor
            · rintro ⟨b', hb', _, rfl, heq⟩; have : b' = y := by omega
              exact this ▸ hb'
            · intro hy; exact ⟨y, hy, 1, rfl, rfl⟩
          intro b
          have h1 := hpalA' (b + 1)
          have h2 : B.max' hBne + 1 + 1 - (b + 1) = (B.max' hBne - b) + 1 := by ring
          rw [h2, hb_iff, hb_iff] at h1
          exact h1

end Papers.arxiv_2303_06717
