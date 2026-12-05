module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Runqiao Li, "On the combinatorics of r-chain minimal and maximal excludants",
   arXiv:2312.02620, https://arxiv.org/abs/2312.02620v1, DOI:
   https://doi.org/10.1016/j.disc.2024.114187. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02620.MinimalExcludantBijection
public import Papers.arxiv_2312_02620.GeneratingFunctions

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss

/-!
# Generating Functions for $r$-Chain Minimal Excludants and Andrews--Newman Identity

Complex-analytic generating functions on the open unit disk $\lVert q \rVert < 1$ for residue-class
partitions, $M_{r+1}(n)$, the weighted and shifted $r$-chain minimal excludant series, and the
Andrews--Newman sum-of-mex
specialization from Sections 1 and 3 of `main.tex`
(`arXiv:2312.02620`, *On the combinatorics of $r$-chain minimal and maximal excludants*,
Bhoria--Eyyunni--Li), verified under standard Lean axioms.

## Main declarations

All declarations live in the `Papers.arxiv_2312_02620` namespace:
* Residue-class generating function and series split:
  `summable_norm_card_residueClassPartitions_mul_pow`,
  `summable_card_residueClassPartitions_mul_pow`,
  `hasSum_card_residueClassPartitions_mul_pow`, `tsum_card_residueClassPartitions_mul_pow`,
  `one_div_qPochhammerInf_pow_eq_one_add_tsum`, `sum_Icc_inv_qPochhammerInf_pow`.
* Generating function for `maxPartModPartitions n (r + 1)`:
  `summable_norm_card_maxPartModPartitions_mul_pow`,
  `summable_card_maxPartModPartitions_mul_pow`,
  `hasSum_card_maxPartModPartitions_mul_pow_residueClass`,
  `hasSum_card_maxPartModPartitions_mul_pow`, `tsum_card_maxPartModPartitions_mul_pow`.
* Weighted and shifted $r$-chain minimal excludant generating functions (`0 < r`, `‖q‖ < 1`):
  `hasSum_sum_mexChain_add_omegaWeight`, `tsum_sum_mexChain_add_omegaWeight`,
  `hasSum_sum_mexChain_add_pred`, `tsum_sum_mexChain_add_pred`,
  `hasSum_sum_mexChain_add_omegaWeight_residueClass`,
  `tsum_sum_mexChain_add_omegaWeight_residueClass`,
  `tsum_sum_mexChain_add_omegaWeight_eq_residueClass_rhs`,
  `hasSum_sum_mexChain`, `tsum_sum_mexChain`.
* Andrews--Newman sum-of-mex identity (`r = 1`), low-degree values, and `r = 0` sharpness:
  `hasSum_sigmaMex`, `tsum_sigmaMex`, `sigmaMex_small_values`, `mexChain_zero_right`,
  `hasSum_sum_mexChain_zero`, `sum_mexChain_add_omegaWeight_zero`,
  `tsum_sum_mexChain_add_omegaWeight_zero_ne_one`.

## Source correspondence

* `main.tex` (`arXiv:2312.02620`):
  - Section 1 (, , , , lines
    159--203): `hasSum_sigmaMex`, `tsum_sigmaMex`, `hasSum_sum_mexChain`, `tsum_sum_mexChain`,
    `hasSum_sum_mexChain_add_pred`, `tsum_sum_mexChain_add_pred`,
    `hasSum_sum_mexChain_add_omegaWeight`, `tsum_sum_mexChain_add_omegaWeight`.
  - Section 3 (, , residue-class split, $M_{r+1}(n)$, and
    combinatorial generating-function proofs of  and , lines
    343--389 and 469--477): `one_div_qPochhammerInf_pow_eq_one_add_tsum`,
    `sum_Icc_inv_qPochhammerInf_pow`, `hasSum_card_residueClassPartitions_mul_pow`,
    `hasSum_card_maxPartModPartitions_mul_pow_residueClass`,
    `hasSum_card_maxPartModPartitions_mul_pow`,
    `hasSum_sum_mexChain_add_omegaWeight_residueClass`, `hasSum_sum_mexChain_add_omegaWeight`,
    `hasSum_sum_mexChain_add_pred`.

## Formalization Notes

None in this module. (See `MinimalExcludantBijection.lean` for the Section 3 line 464 inverse
$\Gamma^{-1}$ note.)
-/

public section

namespace Papers.arxiv_2312_02620

open Filter Nat.Partition
open scoped BigOperators Finset Topology

/-! ### Section 1: Residue-Class Partition Generating Function and Series Split -/

private lemma norm_pow_lt_one_of_pos {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    (1 : ℂ) - q ^ k ≠ 0 := by
  have h : ‖q ^ k‖ < 1 := norm_pow_lt_one_of_pos hq hk
  exact sub_ne_zero.mpr fun heq ↦ by rw [← heq, norm_one] at h; exact h.false

private lemma summable_norm_card_finset {q : ℂ} (hq : ‖q‖ < 1)
    (s : ∀ n : ℕ, Finset n.Partition) :
    Summable fun n : ℕ ↦ ‖((s n).card : ℂ) * q ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_norm_card_partition_mul_pow hq)
  simp only [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ (s n))) (norm_nonneg _)

private lemma card_parts_le {n : ℕ} (p : n.Partition) : p.parts.card ≤ n := by
  have hle : ∀ s : Multiset ℕ, (∀ x ∈ s, 1 ≤ x) → s.card ≤ s.sum := fun s ↦
    Multiset.induction_on s (by simp) fun a s ih h ↦ by
      simp only [Multiset.card_cons, Multiset.sum_cons]
      have ha := h a (Multiset.mem_cons_self _ _)
      have hs := ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
      omega
  simpa only [p.parts_sum] using hle p.parts fun x hx ↦ p.parts_pos hx

private lemma hasSum_card_fibers {q : ℂ} (hq : ‖q‖ < 1)
    (tot : ∀ n : ℕ, Finset n.Partition) (slice : ∀ n : ℕ, ℕ → Finset n.Partition)
    (stat : ∀ {n : ℕ}, n.Partition → ℕ)
    (hfib : ∀ {n m : ℕ} {p : n.Partition}, p ∈ slice n m ↔ p ∈ tot n ∧ stat p = m)
    (hle : ∀ {n : ℕ} {p : n.Partition}, p ∈ tot n → stat p ≤ n)
    {g : ℕ → ℂ} (hg : ∀ m : ℕ, HasSum (fun n : ℕ ↦ ((slice n m).card : ℂ) * q ^ n) (g m)) :
    HasSum (fun n : ℕ ↦ ((tot n).card : ℂ) * q ^ n) (∑' m : ℕ, g m) := by
  have hpart : ∀ n : ℕ, (∑ m ∈ Finset.range (n + 1), (slice n m).card) = (tot n).card ∧
      ∀ m ∉ Finset.range (n + 1), slice n m = ∅ := fun n ↦ by
    refine ⟨?_, fun m hm ↦ Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      hm (Finset.mem_range.mpr (Nat.lt_succ_of_le ((hfib.mp hp).2 ▸ hle (hfib.mp hp).1)))⟩
    rw [← Finset.card_biUnion (fun m₁ _ m₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne ((hfib.mp hp₁).2.symm.trans (hfib.mp hp₂).2))]
    congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_range, hfib]
    exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨stat p, Nat.lt_succ_of_le (hle hp), hp, rfl⟩⟩
  let f : ℕ → ℕ → ℂ := fun n m ↦ ((slice n m).card : ℂ) * q ^ n
  have hrow : ∀ n : ℕ, HasSum (f n) (((tot n).card : ℂ) * q ^ n) := fun n ↦ by
    have hsumC : (∑ m ∈ Finset.range (n + 1), f n m) = ((tot n).card : ℂ) * q ^ n := by
      simp only [f, ← Finset.sum_mul, ← Nat.cast_sum, (hpart n).1]
    exact hsumC ▸ hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      simp only [f, (hpart n).2 m hm, Finset.card_empty, Nat.cast_zero, zero_mul]
  have hrowR : ∀ n : ℕ, HasSum (fun m : ℕ ↦ ‖f n m‖) ‖((tot n).card : ℂ) * q ^ n‖ := fun n ↦ by
    have hsumR : (∑ m ∈ Finset.range (n + 1), ‖f n m‖) = ‖((tot n).card : ℂ) * q ^ n‖ := by
      simp only [f, norm_mul, Complex.norm_natCast, ← Finset.sum_mul, ← Nat.cast_sum,
        (hpart n).1]
    exact hsumR ▸ hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      simp only [f, (hpart n).2 m hm, Finset.card_empty, Nat.cast_zero, zero_mul, norm_zero]
  have hprod : Summable (Function.uncurry f) :=
    ((summable_prod_of_nonneg (f := fun nm : ℕ × ℕ ↦ ‖Function.uncurry f nm‖)
      (fun _ ↦ norm_nonneg _)).mpr ⟨fun n ↦ (hrowR n).summable,
        (summable_norm_card_finset hq tot).congr fun n ↦ (hrowR n).tsum_eq.symm⟩).of_norm
  have hcomm := hprod.tsum_comm
  rw [tsum_congr fun n ↦ (hrow n).tsum_eq, tsum_congr fun m ↦ (hg m).tsum_eq] at hcomm
  exact hcomm ▸ (summable_norm_card_finset hq tot).of_norm.hasSum

private lemma sum_map_mul_add (s : Multiset ℕ) (M m : ℕ) :
    (s.map (fun a ↦ M * a + m)).sum = M * s.sum + s.card * m := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih]; ring

private lemma sum_filter_pos_eq_sum (s : Multiset ℕ) : (s.filter (0 < ·)).sum = s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.filter_cons]; split_ifs with ha
    · rw [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_cons, ih]
    · rw [zero_add, ih, Multiset.sum_cons, show a = 0 by omega, zero_add]

private lemma sum_eq_mul_sum_div_add_card_mul {s : Multiset ℕ} {M m : ℕ}
    (hs : ∀ x ∈ s, x % M = m) :
    s.sum = M * (s.map (· / M)).sum + s.card * m := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have hm := hs a (Multiset.mem_cons_self _ _)
    have hadd : a = M * (a / M) + m := by have := Nat.div_add_mod a M; omega
    calc (a ::ₘ s).sum = a + s.sum := Multiset.sum_cons a s
      _ = (M * (a / M) + m) + (M * (s.map (· / M)).sum + s.card * m) := by
          rw [ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)]; omega
      _ = M * ((a ::ₘ s).map (· / M)).sum + (a ::ₘ s).card * m := by simp; ring

private lemma card_residueClass_parts_card_eq {m M : ℕ} (hm : 0 < m) (hM : m < M) (k n : ℕ) :
    ((residueClassPartitions n m M).filter fun p ↦ p.parts.card = k).card =
      if k * m ≤ n ∧ M ∣ n - k * m then
        (Finset.univ.filter fun ν : ((n - k * m) / M).Partition ↦ ν.largestPart ≤ k).card
      else 0 := by
  have hM0 : 0 < M := lt_trans hm hM
  split_ifs with hcond
  · obtain ⟨hkm, hMdvd⟩ := hcond
    set c := (n - k * m) / M
    have hMc : M * c + k * m = n := by rw [Nat.mul_div_cancel' hMdvd, Nat.sub_add_cancel hkm]
    let mkPart : ∀ ν ∈ Finset.univ.filter (fun ν : c.Partition ↦ ν.largestPart ≤ k),
        n.Partition := fun ν hν ↦
      ⟨ν.conjugate.parts.map (M * · + m) + Multiset.replicate (k - ν.conjugate.parts.card) m,
       fun hx ↦ (Multiset.mem_add.mp hx).elim
         (fun h1 ↦ by obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp h1; omega)
         (fun h2 ↦ (Multiset.mem_replicate.mp h2).2 ▸ hm),
       by
         have hle : ν.conjugate.parts.card ≤ k := by
           rw [card_conjugate_parts]; exact (Finset.mem_filter.mp hν).2
         rw [Multiset.sum_add, sum_map_mul_add, ν.conjugate.parts_sum, Multiset.sum_replicate,
           smul_eq_mul, add_assoc (M * c), ← Nat.add_mul, Nat.add_sub_of_le hle, hMc]⟩
    symm; refine Finset.card_bij mkPart (fun ν hν ↦ ?_) (fun ν₁ _ ν₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
    · have hle : ν.conjugate.parts.card ≤ k := by
        rw [card_conjugate_parts]; exact (Finset.mem_filter.mp hν).2
      refine Finset.mem_filter.mpr ⟨mem_residueClassPartitions.mpr fun x hx ↦ ?_, ?_⟩
      · rcases Multiset.mem_add.mp hx with h1 | h2
        · obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp h1; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hM]
        · rw [(Multiset.mem_replicate.mp h2).2, Nat.mod_eq_of_lt hM]
      · dsimp only [mkPart]
        rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate, Nat.add_sub_of_le hle]
    · have hrec : ∀ ν : c.Partition,
          ((ν.conjugate.parts.map (M * · + m) +
            Multiset.replicate (k - ν.conjugate.parts.card) m).map (· / M)).filter (0 < ·) =
            ν.conjugate.parts := fun ν ↦ by
        have hz : (Multiset.replicate (k - ν.conjugate.parts.card) (m / M)).filter (0 < ·) = 0 :=
          Multiset.filter_eq_nil.mpr fun x hx ↦ by
            rw [(Multiset.mem_replicate.mp hx).2, Nat.div_eq_of_lt hM]; exact lt_irrefl 0
        have hcomp : ν.conjugate.parts.map ((· / M) ∘ fun a ↦ M * a + m) = ν.conjugate.parts := by
          conv_rhs => rw [← Multiset.map_id' ν.conjugate.parts]
          exact Multiset.map_congr rfl fun a _ ↦ by
            simp only [Function.comp_apply, Nat.mul_add_div hM0, Nat.div_eq_of_lt hM, add_zero]
        rw [Multiset.map_add, Multiset.map_map, Multiset.map_replicate, Multiset.filter_add,
          hz, add_zero, hcomp]
        exact Multiset.filter_eq_self.mpr fun a ha ↦ ν.conjugate.parts_pos ha
      have hconj : ν₁.conjugate = ν₂.conjugate := Nat.Partition.ext <| by
        rw [← hrec ν₁, ← hrec ν₂]
        exact congrArg (fun q : n.Partition ↦ (q.parts.map (· / M)).filter (0 < ·)) heq
      simpa only [conjugate_conjugate] using congrArg conjugate hconj
    · obtain ⟨hres, hcard⟩ := Finset.mem_filter.mp hp
      have hmod := mem_residueClassPartitions.mp hres
      let μ_parts := (p.parts.map (· / M)).filter (0 < ·)
      have hsum_eq := sum_eq_mul_sum_div_add_card_mul hmod
      rw [p.parts_sum, hcard] at hsum_eq
      have hμ_sum : μ_parts.sum = c := Nat.eq_of_mul_eq_mul_left hM0 <| by
        rw [show μ_parts.sum = (p.parts.map (· / M)).sum from sum_filter_pos_eq_sum _]; omega
      let μ : c.Partition := ⟨μ_parts, fun hx ↦ (Multiset.mem_filter.mp hx).2, hμ_sum⟩
      refine ⟨μ.conjugate, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [largestPart_conjugate, ← hcard]
        exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by rw [Multiset.card_map])⟩,
        Nat.Partition.ext ?_⟩
      dsimp only [mkPart]; rw [conjugate_conjugate]
      have hflt : μ_parts = (p.parts.filter fun x ↦ 0 < x / M).map (· / M) :=
        Multiset.filter_map _ _ _
      have hmap : μ_parts.map (M * · + m) = p.parts.filter fun x ↦ 0 < x / M := by
        rw [hflt, Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id' (p.parts.filter fun x ↦ 0 < x / M)]
        refine Multiset.map_congr rfl fun x hx ↦ ?_
        have hmx := hmod x (Multiset.mem_of_mem_filter hx); have had := Nat.div_add_mod x M
        dsimp only [Function.comp_apply, id_eq]; omega
      have hμ_card : μ_parts.card = (p.parts.filter fun x ↦ 0 < x / M).card := by
        rw [hflt, Multiset.card_map]
      have hcard_not : (p.parts.filter fun x ↦ ¬ 0 < x / M).card = k - μ_parts.card := by
        have hc := congrArg Multiset.card (Multiset.filter_add_not (fun x ↦ 0 < x / M) p.parts)
        rw [Multiset.card_add, hcard, ← hμ_card] at hc; omega
      have hrep : Multiset.replicate (k - μ_parts.card) m =
          p.parts.filter fun x ↦ ¬ 0 < x / M := by
        rw [← hcard_not]; symm; refine Multiset.eq_replicate_card.mpr fun x hx ↦ ?_
        obtain ⟨hxp, hx0⟩ := Multiset.mem_filter.mp hx
        have hdiv0 : x / M = 0 := Nat.eq_zero_of_not_pos hx0
        have hmx := hmod x hxp; have had := Nat.div_add_mod x M
        rw [hdiv0, mul_zero, zero_add] at had; rw [← had, hmx]
      rw [hmap, hrep]; exact Multiset.filter_add_not _ _
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hcard; apply hcond
    have hsum_eq := sum_eq_mul_sum_div_add_card_mul (mem_residueClassPartitions.mp hp)
    rw [p.parts_sum, hcard] at hsum_eq
    exact ⟨by omega, ⟨(p.parts.map (· / M)).sum, by omega⟩⟩

/-- Absolute summability of the residue-class partition generating function on
$\lVert q \rVert < 1$. -/
theorem summable_norm_card_residueClassPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1)
    (m M : ℕ) :
    Summable fun n : ℕ ↦ ‖((residueClassPartitions n m M).card : ℂ) * q ^ n‖ :=
  summable_norm_card_finset hq fun n ↦ residueClassPartitions n m M

/-- Summability of the residue-class partition generating function on $\lVert q \rVert < 1$. -/
theorem summable_card_residueClassPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (m M : ℕ) :
    Summable fun n : ℕ ↦ ((residueClassPartitions n m M).card : ℂ) * q ^ n :=
  (summable_norm_card_residueClassPartitions_mul_pow hq m M).of_norm

/-- Generating function (`HasSum` form) for partitions with all parts congruent to $m \pmod M$ on
$\lVert q \rVert < 1$ ($0 < m < M$). -/
theorem hasSum_card_residueClassPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {m M : ℕ}
    (hm : 0 < m) (hM : m < M) :
    HasSum (fun n : ℕ ↦ ((residueClassPartitions n m M).card : ℂ) * q ^ n)
      (1 / TauCeti.qPochhammerInf (q ^ m) (q ^ M)) := by
  have hM0 : 0 < M := lt_trans hm hM
  have hqm : ‖q ^ m‖ < 1 := norm_pow_lt_one_of_pos hq hm
  have hqM : ‖q ^ M‖ < 1 := norm_pow_lt_one_of_pos hq hM0
  have hslice : ∀ k : ℕ, HasSum
      (fun n : ℕ ↦
        (((residueClassPartitions n m M).filter fun p ↦ p.parts.card = k).card : ℂ) * q ^ n)
      ((q ^ m) ^ k / TauCeti.qPochhammer (q ^ M) (q ^ M) k) := fun k ↦ by
    have hinj : Function.Injective fun c : ℕ ↦ k * m + M * c :=
      fun _ _ h ↦ mul_right_injective₀ hM0.ne' (add_left_cancel h)
    have hsup : ∀ n ∉ Set.range (fun c : ℕ ↦ k * m + M * c),
        (((residueClassPartitions n m M).filter fun p ↦ p.parts.card = k).card : ℂ) * q ^ n =
          0 := fun n hn ↦ by
      rw [card_residueClass_parts_card_eq hm hM k n]
      rw [ite_eq_right fun ⟨_, hdvd⟩ ↦ hn ⟨(n - k * m) / M, by
        dsimp only; rw [Nat.mul_div_cancel' hdvd]; omega⟩]
      simp
    rw [← hinj.hasSum_iff hsup]
    have hmul := (hasSum_card_largestPart_le_mul_pow hqM k).mul_left ((q ^ m) ^ k)
    rw [mul_one_div] at hmul
    refine hmul.congr_fun fun c ↦ ?_
    dsimp only [Function.comp_apply]
    rw [card_residueClass_parts_card_eq hm hM k (k * m + M * c)]
    have hcnd : k * m ≤ k * m + M * c ∧ M ∣ (k * m + M * c) - k * m :=
      ⟨Nat.le_add_right _ _, ⟨c, by omega⟩⟩
    rw [ite_eq_left hcnd, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left c hM0,
      mul_comm k m, pow_add, pow_mul, pow_mul]
    ring
  have htot := hasSum_card_fibers hq (fun n ↦ residueClassPartitions n m M)
    (fun n k ↦ (residueClassPartitions n m M).filter fun p ↦ p.parts.card = k)
    (fun p ↦ p.parts.card) (by simp) (fun {n} {p} _ ↦ card_parts_le p) hslice
  rwa [(QCalculus.hasSum_inv_qPochhammer_mul_pow hqM hqm).tsum_eq] at htot

/-- Generating function (`tsum` form) for partitions with all parts congruent to $m \pmod M$ on
$\lVert q \rVert < 1$ ($0 < m < M$). -/
theorem tsum_card_residueClassPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {m M : ℕ}
    (hm : 0 < m) (hM : m < M) :
    (∑' n : ℕ, ((residueClassPartitions n m M).card : ℂ) * q ^ n) =
      1 / TauCeti.qPochhammerInf (q ^ m) (q ^ M) :=
  (hasSum_card_residueClassPartitions_mul_pow hq hm hM).tsum_eq

/-- Splitting off the constant term $1$ in Euler's $q$-exponential series for
$1 / (q^m; q^M)_\infty$ on $\lVert q \rVert < 1$ ($0 < m, 0 < M$). -/
theorem one_div_qPochhammerInf_pow_eq_one_add_tsum {q : ℂ} (hq : ‖q‖ < 1) {m M : ℕ}
    (hm : 0 < m) (hM : 0 < M) :
    1 / TauCeti.qPochhammerInf (q ^ m) (q ^ M) =
      1 + ∑' k : ℕ, (q ^ m) ^ (k + 1) / TauCeti.qPochhammer (q ^ M) (q ^ M) (k + 1) := by
  have h := QCalculus.hasSum_inv_qPochhammer_mul_pow
    (norm_pow_lt_one_of_pos hq hM) (norm_pow_lt_one_of_pos hq hm)
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]; simp

private lemma sum_Icc_one_pow (x : ℂ) (r : ℕ) :
    (∑ m ∈ Finset.Icc 1 r, x ^ m) = ∑ j ∈ Finset.range r, x ^ (j + 1) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1), Finset.sum_range_succ, ih]

/-- Geometric summation across the residue-class reciprocal products on $\lVert q \rVert < 1$
($0 < r$). -/
theorem sum_Icc_inv_qPochhammerInf_pow {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (_hr : 0 < r) :
    (∑ m ∈ Finset.Icc 1 r, 1 / TauCeti.qPochhammerInf (q ^ m) (q ^ (r + 1))) =
      (r : ℂ) + ∑' k : ℕ, q ^ (k + 1) * (1 - q ^ (r * (k + 1))) /
        ((1 - q ^ (k + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1)) := by
  have hsumm : ∀ m ∈ Finset.Icc 1 r, Summable fun k : ℕ ↦
      (q ^ m) ^ (k + 1) / TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1) :=
    fun m hm ↦ (QCalculus.hasSum_inv_qPochhammer_mul_pow
      (norm_pow_lt_one_of_pos hq (Nat.succ_pos r))
      (norm_pow_lt_one_of_pos hq (Finset.mem_Icc.mp hm).1)).summable.comp_injective
        Nat.succ_injective
  have hsplit : (∑ m ∈ Finset.Icc 1 r, 1 / TauCeti.qPochhammerInf (q ^ m) (q ^ (r + 1))) =
      (r : ℂ) + ∑ m ∈ Finset.Icc 1 r,
        ∑' k : ℕ, (q ^ m) ^ (k + 1) / TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1) := by
    calc (∑ m ∈ Finset.Icc 1 r, 1 / TauCeti.qPochhammerInf (q ^ m) (q ^ (r + 1)))
        = ∑ m ∈ Finset.Icc 1 r, (1 + ∑' k : ℕ, (q ^ m) ^ (k + 1) /
            TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1)) :=
          Finset.sum_congr rfl fun m hm ↦ one_div_qPochhammerInf_pow_eq_one_add_tsum hq
            (Finset.mem_Icc.mp hm).1 (Nat.succ_pos r)
      _ = (r : ℂ) + ∑ m ∈ Finset.Icc 1 r, ∑' k : ℕ, (q ^ m) ^ (k + 1) /
            TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            show r + 1 - 1 = r by omega, nsmul_eq_mul, mul_one]
  rw [hsplit, ← Summable.tsum_finsetSum hsumm]; congr 1
  refine tsum_congr fun k ↦ ?_
  rw [← Finset.sum_div]
  have hpow : (∑ m ∈ Finset.Icc 1 r, (q ^ m) ^ (k + 1)) =
      ∑ m ∈ Finset.Icc 1 r, (q ^ (k + 1)) ^ m :=
    Finset.sum_congr rfl fun m _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hpow, sum_Icc_one_pow]
  have hne : (1 : ℂ) - q ^ (k + 1) ≠ 0 := one_sub_pow_ne_zero hq (Nat.succ_pos k)
  have hqne : q ^ (k + 1) ≠ 1 := fun h ↦ hne (sub_eq_zero.mpr h.symm)
  have hgeom : (∑ j ∈ Finset.range r, (q ^ (k + 1)) ^ (j + 1)) =
      q ^ (k + 1) * (1 - q ^ (r * (k + 1))) / (1 - q ^ (k + 1)) := by
    have hshift : (∑ j ∈ Finset.range r, (q ^ (k + 1)) ^ (j + 1)) =
        q ^ (k + 1) * ∑ j ∈ Finset.range r, (q ^ (k + 1)) ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
    rw [hshift, geom_sum_eq hqne, ← pow_mul, mul_comm (k + 1) r]
    field_simp [hne]; ring
  rw [hgeom, div_div]

/-! ### Section 2: Generating Function for $M_{r+1}(n)$ -/

/-- Absolute summability of $\sum_{n = 0}^\infty M_m(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_norm_card_maxPartModPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    Summable fun n : ℕ ↦ ‖((maxPartModPartitions n m).card : ℂ) * q ^ n‖ :=
  summable_norm_card_finset hq fun n ↦ maxPartModPartitions n m

/-- Summability of $\sum_{n = 0}^\infty M_m(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_card_maxPartModPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    Summable fun n : ℕ ↦ ((maxPartModPartitions n m).card : ℂ) * q ^ n :=
  (summable_norm_card_maxPartModPartitions_mul_pow hq m).of_norm

/-- Generating function (`HasSum` form) for `maxPartModPartitions n (r + 1)` expressed via the
residue-class products ($0 < r$, $\lVert q \rVert < 1$). -/
theorem hasSum_card_maxPartModPartitions_mul_pow_residueClass {q : ℂ} (hq : ‖q‖ < 1)
    {r : ℕ} (hr : 0 < r) :
    HasSum (fun n : ℕ ↦ ((maxPartModPartitions n (r + 1)).card : ℂ) * q ^ n)
      (-(r - 1 : ℂ) +
        ∑ m ∈ Finset.Icc 1 r, 1 / TauCeti.qPochhammerInf (q ^ m) (q ^ (r + 1))) := by
  have hsum : HasSum (fun n : ℕ ↦
      ∑ m ∈ Finset.Icc 1 r, ((residueClassPartitions n m (r + 1)).card : ℂ) * q ^ n)
      (∑ m ∈ Finset.Icc 1 r, 1 / TauCeti.qPochhammerInf (q ^ m) (q ^ (r + 1))) :=
    hasSum_sum fun m hm ↦
      hasSum_card_residueClassPartitions_mul_pow hq (Finset.mem_Icc.mp hm).1
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
  refine ((hasSum_ite_eq 0 (-(r - 1 : ℂ))).add hsum).congr_fun fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte, pow_zero, mul_one, card_maxPartModPartitions_zero,
      card_residueClassPartitions_zero, Nat.cast_one, Finset.sum_const, Nat.card_Icc,
      show r + 1 - 1 = r by omega, nsmul_eq_mul]
    ring
  · rw [ite_eq_right hn.ne', zero_add, ← Finset.sum_mul, ← Nat.cast_sum,
      card_maxPartModPartitions_of_pos hn hr]

/-- Generating function (`HasSum` form) for $M_{r+1}(n)$ on $\lVert q \rVert < 1$ ($0 < r$). -/
theorem hasSum_card_maxPartModPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r) :
    HasSum (fun n : ℕ ↦ ((maxPartModPartitions n (r + 1)).card : ℂ) * q ^ n)
      (1 + ∑' k : ℕ, q ^ (k + 1) * (1 - q ^ (r * (k + 1))) /
        ((1 - q ^ (k + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1))) := by
  have h := hasSum_card_maxPartModPartitions_mul_pow_residueClass hq hr
  rwa [sum_Icc_inv_qPochhammerInf_pow hq hr,
    show -(r - 1 : ℂ) + ((r : ℂ) + ∑' k : ℕ, q ^ (k + 1) * (1 - q ^ (r * (k + 1))) /
      ((1 - q ^ (k + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1))) =
      1 + ∑' k : ℕ, q ^ (k + 1) * (1 - q ^ (r * (k + 1))) /
        ((1 - q ^ (k + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1)) by ring] at h

/-- Generating function (`tsum` form) for $M_{r+1}(n)$ on $\lVert q \rVert < 1$ ($0 < r$). -/
theorem tsum_card_maxPartModPartitions_mul_pow {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r) :
    (∑' n : ℕ, ((maxPartModPartitions n (r + 1)).card : ℂ) * q ^ n) =
      1 + ∑' k : ℕ, q ^ (k + 1) * (1 - q ^ (r * (k + 1))) /
        ((1 - q ^ (k + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1)) :=
  (hasSum_card_maxPartModPartitions_mul_pow hq hr).tsum_eq

/-! ### Section 3: Weighted and Shifted $r$-Chain Minimal Excludant Series -/

/-- Weighted $r$-chain minimal excludant generating function (`HasSum` form), proved combinatorially
via `gammaEquiv` ($0 < r$, $\lVert q \rVert < 1$). -/
theorem hasSum_sum_mexChain_add_omegaWeight {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r) :
    HasSum
      (fun n : ℕ ↦ (∑ p : n.Partition, ((mexChain p r + omegaWeight r p : ℕ) : ℂ)) * q ^ n)
      ((TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q) *
        (1 + ∑' k : ℕ, q ^ (k + 1) * (1 - q ^ (r * (k + 1))) /
          ((1 - q ^ (k + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1)))) := by
  have hcauchy := hasSum_natCast_cauchy_antidiagonal
    (summable_norm_card_countRestricted_mul_pow hq (r + 1))
    (summable_norm_card_maxPartModPartitions_mul_pow hq (r + 1))
    (hasSum_card_countRestricted_mul_pow hq (by omega : 0 < r + 1))
    (hasSum_card_maxPartModPartitions_mul_pow hq hr)
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [← Nat.cast_sum, sum_mexChain_add_omegaWeight_eq_sum_antidiagonal n hr]

/-- Weighted $r$-chain minimal excludant generating function (`tsum` form), proved combinatorially
via `gammaEquiv` ($0 < r$, $\lVert q \rVert < 1$). -/
theorem tsum_sum_mexChain_add_omegaWeight {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r) :
    (∑' n : ℕ, (∑ p : n.Partition, ((mexChain p r + omegaWeight r p : ℕ) : ℂ)) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q) *
        (1 + ∑' k : ℕ, q ^ (k + 1) * (1 - q ^ (r * (k + 1))) /
          ((1 - q ^ (k + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1))) :=
  (hasSum_sum_mexChain_add_omegaWeight hq hr).tsum_eq

/-- Shifted $r$-chain minimal excludant generating function (`HasSum` form), proved combinatorially
via `gammaStarEquiv` ($0 < r$, $\lVert q \rVert < 1$). -/
theorem hasSum_sum_mexChain_add_pred {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r) :
    HasSum
      (fun n : ℕ ↦ (∑ p : n.Partition, ((mexChain p r + r - 1 : ℕ) : ℂ)) * q ^ n)
      ((TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q) *
        ∑ m ∈ Finset.Icc 1 r, 1 / TauCeti.qPochhammerInf (q ^ m) (q ^ (r + 1))) := by
  let g : ℕ → ℕ := fun b ↦ ∑ m ∈ Finset.Icc 1 r, (residueClassPartitions b m (r + 1)).card
  have hg_norm : Summable fun b : ℕ ↦ ‖(g b : ℂ) * q ^ b‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun b ↦ ?_)
      ((summable_norm_card_partition_mul_pow hq).mul_left (r : ℝ))
    simp only [norm_mul, Complex.norm_natCast]
    have hle : g b ≤ r * Fintype.card b.Partition :=
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_le_univ _).trans (by
        rw [Finset.sum_const, Nat.card_Icc, show r + 1 - 1 = r by omega, smul_eq_mul])
    have hle' : (g b : ℝ) ≤ (r : ℝ) * (Fintype.card b.Partition : ℝ) := by exact_mod_cast hle
    calc (g b : ℝ) * ‖q ^ b‖ ≤ ((r : ℝ) * Fintype.card b.Partition) * ‖q ^ b‖ :=
          mul_le_mul_of_nonneg_right hle' (norm_nonneg _)
      _ = (r : ℝ) * (Fintype.card b.Partition * ‖q ^ b‖) := by ring
  have hgS : HasSum (fun b : ℕ ↦ (g b : ℂ) * q ^ b)
      (∑ m ∈ Finset.Icc 1 r, 1 / TauCeti.qPochhammerInf (q ^ m) (q ^ (r + 1))) := by
    have hs := hasSum_sum fun m (hm : m ∈ Finset.Icc 1 r) ↦
      hasSum_card_residueClassPartitions_mul_pow hq (Finset.mem_Icc.mp hm).1
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)
    refine hs.congr_fun fun b ↦ ?_; simp only [g, Nat.cast_sum, Finset.sum_mul]
  have hcauchy := hasSum_natCast_cauchy_antidiagonal
    (summable_norm_card_countRestricted_mul_pow hq (r + 1)) hg_norm
    (hasSum_card_countRestricted_mul_pow hq (by omega : 0 < r + 1)) hgS
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [← Nat.cast_sum, sum_mexChain_add_pred_eq_sum_residueClassPartitions n hr]

/-- Shifted $r$-chain minimal excludant generating function (`tsum` form), proved combinatorially
via `gammaStarEquiv` ($0 < r$, $\lVert q \rVert < 1$). -/
theorem tsum_sum_mexChain_add_pred {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r) :
    (∑' n : ℕ, (∑ p : n.Partition, ((mexChain p r + r - 1 : ℕ) : ℂ)) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q) *
        ∑ m ∈ Finset.Icc 1 r, 1 / TauCeti.qPochhammerInf (q ^ m) (q ^ (r + 1)) :=
  (hasSum_sum_mexChain_add_pred hq hr).tsum_eq

/-- Residue-class form of the weighted $r$-chain minimal excludant generating function (`HasSum`
form), deduced analytically from `hasSum_sum_mexChain_add_pred` via
`sum_mexChain_add_omegaWeight_add_boundedGap` and
`card_boundedGapPartitions_eq_card_countRestricted` ($0 < r$, $\lVert q \rVert < 1$). -/
theorem hasSum_sum_mexChain_add_omegaWeight_residueClass {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ}
    (hr : 0 < r) :
    HasSum
      (fun n : ℕ ↦ (∑ p : n.Partition, ((mexChain p r + omegaWeight r p : ℕ) : ℂ)) * q ^ n)
      ((TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q) *
          (∑ m ∈ Finset.Icc 1 r, 1 / TauCeti.qPochhammerInf (q ^ m) (q ^ (r + 1))) -
        ((r : ℂ) - 1) *
          (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q)) := by
  have hsub := (hasSum_sum_mexChain_add_pred hq hr).sub
    ((hasSum_card_countRestricted_mul_pow hq (by omega : 0 < r + 1)).const_smul ((r : ℂ) - 1))
  rw [smul_eq_mul] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  have hid := congrArg (Nat.cast (R := ℂ)) (sum_mexChain_add_omegaWeight_add_boundedGap n hr)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one, Nat.cast_sum, Nat.cast_sum,
    card_boundedGapPartitions_eq_card_countRestricted] at hid
  rw [smul_eq_mul]
  calc (∑ p : n.Partition, ((mexChain p r + omegaWeight r p : ℕ) : ℂ)) * q ^ n
      = ((∑ p : n.Partition, ((mexChain p r + r - 1 : ℕ) : ℂ)) -
          ((r : ℂ) - 1) * ((countRestricted n (r + 1)).card : ℂ)) * q ^ n := by
          rw [← hid]; ring
    _ = (∑ p : n.Partition, ((mexChain p r + r - 1 : ℕ) : ℂ)) * q ^ n -
          ((r : ℂ) - 1) * (((countRestricted n (r + 1)).card : ℂ) * q ^ n) := by ring

/-- Residue-class form of the weighted $r$-chain minimal excludant generating function (`tsum`
form) ($0 < r$, $\lVert q \rVert < 1$). -/
theorem tsum_sum_mexChain_add_omegaWeight_residueClass {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ}
    (hr : 0 < r) :
    (∑' n : ℕ, (∑ p : n.Partition, ((mexChain p r + omegaWeight r p : ℕ) : ℂ)) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q) *
          (∑ m ∈ Finset.Icc 1 r, 1 / TauCeti.qPochhammerInf (q ^ m) (q ^ (r + 1))) -
        ((r : ℂ) - 1) *
          (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q) :=
  (hasSum_sum_mexChain_add_omegaWeight_residueClass hq hr).tsum_eq

/-- Analytic equivalence between the residue-class and $M_{r+1}(n)$ right-hand sides on
$\lVert q \rVert < 1$ ($0 < r$). -/
theorem tsum_sum_mexChain_add_omegaWeight_eq_residueClass_rhs {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ}
    (hr : 0 < r) :
    (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q) *
        (∑ m ∈ Finset.Icc 1 r, 1 / TauCeti.qPochhammerInf (q ^ m) (q ^ (r + 1))) -
      ((r : ℂ) - 1) *
        (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q) =
    (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q) *
      (1 + ∑' k : ℕ, q ^ (k + 1) * (1 - q ^ (r * (k + 1))) /
        ((1 - q ^ (k + 1)) * TauCeti.qPochhammer (q ^ (r + 1)) (q ^ (r + 1)) (k + 1))) := by
  rw [sum_Icc_inv_qPochhammerInf_pow hq hr]; ring

/-- Generating function (`HasSum` form) for the unweighted sum of $r$-chain minimal excludants
over all partitions on $\lVert q \rVert < 1$ ($0 < r$). -/
theorem hasSum_sum_mexChain {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r) :
    HasSum (fun n : ℕ ↦ (∑ p : n.Partition, (mexChain p r : ℂ)) * q ^ n)
      (-(((r : ℂ) - 1) / TauCeti.qPochhammerInf q q) +
        (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q) *
          ∑ m ∈ Finset.Icc 1 r, 1 / TauCeti.qPochhammerInf (q ^ m) (q ^ (r + 1))) := by
  have hsub := (hasSum_sum_mexChain_add_pred hq hr).sub
    ((hasSum_card_partition_mul_pow hq).const_smul ((r : ℂ) - 1))
  have hrhs : (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q) *
        (∑ m ∈ Finset.Icc 1 r, 1 / TauCeti.qPochhammerInf (q ^ m) (q ^ (r + 1))) -
      ((r : ℂ) - 1) • (1 / TauCeti.qPochhammerInf q q) =
      -(((r : ℂ) - 1) / TauCeti.qPochhammerInf q q) +
        (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q) *
          ∑ m ∈ Finset.Icc 1 r, 1 / TauCeti.qPochhammerInf (q ^ m) (q ^ (r + 1)) := by
    rw [smul_eq_mul]; ring
  rw [hrhs] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  have hid := congrArg (Nat.cast (R := ℂ)) (sum_mexChain_add_pred_eq_sum_mexChain_add n hr)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one, Nat.cast_sum, Nat.cast_sum]
    at hid
  rw [smul_eq_mul]
  calc (∑ p : n.Partition, (mexChain p r : ℂ)) * q ^ n
      = ((∑ p : n.Partition, ((mexChain p r + r - 1 : ℕ) : ℂ)) -
          ((r : ℂ) - 1) * (Fintype.card n.Partition : ℂ)) * q ^ n := by rw [hid]; ring
    _ = (∑ p : n.Partition, ((mexChain p r + r - 1 : ℕ) : ℂ)) * q ^ n -
          ((r : ℂ) - 1) * ((Fintype.card n.Partition : ℂ) * q ^ n) := by ring

/-- Generating function (`tsum` form) for the unweighted sum of $r$-chain minimal excludants over
all partitions on $\lVert q \rVert < 1$ ($0 < r$). -/
theorem tsum_sum_mexChain {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r) :
    (∑' n : ℕ, (∑ p : n.Partition, (mexChain p r : ℂ)) * q ^ n) =
      -(((r : ℂ) - 1) / TauCeti.qPochhammerInf q q) +
        (TauCeti.qPochhammerInf (q ^ (r + 1)) (q ^ (r + 1)) / TauCeti.qPochhammerInf q q) *
          ∑ m ∈ Finset.Icc 1 r, 1 / TauCeti.qPochhammerInf (q ^ m) (q ^ (r + 1)) :=
  (hasSum_sum_mexChain hq hr).tsum_eq

/-! ### Section 4: Andrews--Newman Identity, Small-Value Evaluations, and Sharpness -/

/-- Andrews--Newman sum-of-mex generating function (`HasSum` form) on $\lVert q \rVert < 1$:
$\sum_{n = 0}^\infty \sigma\mathrm{mex}(n) q^n = (-q; q)_\infty^2$. -/
theorem hasSum_sigmaMex {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (sigmaMex n : ℂ) * q ^ n) (TauCeti.qPochhammerInf (-q) q ^ 2) := by
  have h1 := hasSum_sum_mexChain hq Nat.one_pos
  have hP : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hO : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_of_pos hq two_pos) hq
  have hodd : TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
    simpa only [← sq] using QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  have hneg := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
  have hrhs : -(((1 : ℕ) : ℂ) - 1) / TauCeti.qPochhammerInf q q +
      (TauCeti.qPochhammerInf (q ^ (1 + 1)) (q ^ (1 + 1)) / TauCeti.qPochhammerInf q q) *
        ∑ m ∈ Finset.Icc 1 1, 1 / TauCeti.qPochhammerInf (q ^ m) (q ^ (1 + 1)) =
      TauCeti.qPochhammerInf (-q) q ^ 2 := by
    simp only [Nat.cast_one, sub_self, neg_zero, zero_div, zero_add, Finset.Icc_self,
      Finset.sum_singleton, pow_one, show 1 + 1 = 2 by rfl]
    field_simp [hP, hO]
    calc TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
        = TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q := hneg
      _ = (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
            TauCeti.qPochhammerInf (-q) q := by rw [hodd]
      _ = TauCeti.qPochhammerInf (-q) q ^ 2 *
            (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2)) := by
          rw [hneg]; ring
      _ = TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2) *
            TauCeti.qPochhammerInf (-q) q ^ 2 := by ring
  rw [← neg_div] at h1
  rw [hrhs] at h1
  refine h1.congr_fun fun n ↦ ?_
  simp only [mexChain_one, sigmaMex_def, Nat.cast_sum]

/-- Andrews--Newman sum-of-mex generating function (`tsum` form) on $\lVert q \rVert < 1$:
$\sum_{n = 0}^\infty \sigma\mathrm{mex}(n) q^n = (-q; q)_\infty^2$. -/
theorem tsum_sigmaMex {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (sigmaMex n : ℂ) * q ^ n) = TauCeti.qPochhammerInf (-q) q ^ 2 :=
  (hasSum_sigmaMex hq).tsum_eq

private lemma parts_eq_replicate_of_largestPart_eq_one {n : ℕ} {p : n.Partition}
    (hlp : p.largestPart = 1) : p.parts = Multiset.replicate n 1 := by
  have hall : ∀ a ∈ p.parts, a = 1 := fun a ha ↦ by
    have ha1 := p.parts_pos ha; have ha2 := hlp ▸ le_largestPart_of_mem ha; omega
  have hrep := Multiset.eq_replicate_card.mpr hall
  have hsum := congrArg Multiset.sum hrep
  rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
  rw [hrep, ← hsum]

private lemma erase_largestPart_eq_zero {n : ℕ} (hn : 0 < n) {p : n.Partition}
    (hp : p.largestPart = n) : p.parts.erase n = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun x hx ↦ ?_
  have hxp := p.parts_pos (Multiset.mem_of_mem_erase hx)
  have hmem := hp ▸ largestPart_mem_parts hn p
  have hs := congrArg Multiset.sum (Multiset.cons_erase hmem)
  rw [p.parts_sum, Multiset.sum_cons] at hs
  have hle := Multiset.le_sum_of_mem hx
  omega

private lemma parts_eq_singleton_one (p : (1 : ℕ).Partition) : p.parts = {1} := by
  have h1 := largestPart_pos (by omega : 0 < 1) p
  have h2 := largestPart_le p
  rw [parts_eq_replicate_of_largestPart_eq_one (by omega), Multiset.replicate_one]

/-- Exact low-degree evaluations of $\sigma\mathrm{mex}(n)$ for $n = 0, 1, 2, 3$, matching the
initial coefficients $1, 2, 3, 6$ of $(-q; q)_\infty^2$. -/
theorem sigmaMex_small_values :
    sigmaMex 0 = 1 ∧ sigmaMex 1 = 2 ∧ sigmaMex 2 = 3 ∧ sigmaMex 3 = 6 := by
  refine ⟨sigmaMex_zero, ?_, ?_, ?_⟩
  · let p1 : (1 : ℕ).Partition := ⟨{1}, by decide, by decide⟩
    have huniv : (Finset.univ : Finset (1 : ℕ).Partition) = {p1} := by
      ext p; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Nat.Partition.ext (parts_eq_singleton_one p)
    have hm1 : p1.mex = 2 := Nat.Partition.mex_eq_iff.mpr
      ⟨by omega, by simp [p1], fun m hm1 hm2 ↦ by
        obtain rfl : m = 1 := by omega
        simp [p1]⟩
    rw [sigmaMex_def, huniv, Finset.sum_singleton, hm1]
  · let p2 : (2 : ℕ).Partition := ⟨{2}, by decide, by decide⟩
    let p11 : (2 : ℕ).Partition := ⟨{1, 1}, by decide, by decide⟩
    have hne : p2 ≠ p11 := fun h ↦ by
      have hc := congrArg (fun q : (2 : ℕ).Partition ↦ 2 ∈ q.parts) h
      have h2 : (2 : ℕ) ∈ p2.parts := by simp [p2]
      rw [hc] at h2; revert h2; simp [p11]
    have huniv : (Finset.univ : Finset (2 : ℕ).Partition) = {p2, p11} := by
      ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have h1 := largestPart_pos (by omega : 0 < 2) p; have h2 := largestPart_le p
      rcases (by omega : p.largestPart = 1 ∨ p.largestPart = 2) with hlp | hlp
      · right; exact Nat.Partition.ext (parts_eq_replicate_of_largestPart_eq_one hlp)
      · left; apply Nat.Partition.ext
        have hmem := hlp ▸ largestPart_mem_parts (by omega : 0 < 2) p
        rw [← Multiset.cons_erase hmem, erase_largestPart_eq_zero (by omega : 0 < 2) hlp]; rfl
    have hm2 : p2.mex = 1 := Nat.Partition.mex_eq_iff.mpr
      ⟨by omega, by simp [p2], fun _ _ _ ↦ by omega⟩
    have hm11 : p11.mex = 2 := Nat.Partition.mex_eq_iff.mpr
      ⟨by omega, by simp [p11], fun m hm1 hm2' ↦ by
        obtain rfl : m = 1 := by omega
        simp [p11]⟩
    rw [sigmaMex_def, huniv, Finset.sum_pair hne, hm2, hm11]
  · let p3 : (3 : ℕ).Partition := ⟨{3}, by decide, by decide⟩
    let p21 : (3 : ℕ).Partition := ⟨{2, 1}, by decide, by decide⟩
    let p111 : (3 : ℕ).Partition := ⟨{1, 1, 1}, by decide, by decide⟩
    have hne1 : p3 ≠ p21 := fun h ↦ by
      have hc := congrArg (fun q : (3 : ℕ).Partition ↦ 3 ∈ q.parts) h
      have h3 : (3 : ℕ) ∈ p3.parts := by simp [p3]
      rw [hc] at h3; revert h3; simp [p21]
    have hne2 : p3 ≠ p111 := fun h ↦ by
      have hc := congrArg (fun q : (3 : ℕ).Partition ↦ 3 ∈ q.parts) h
      have h3 : (3 : ℕ) ∈ p3.parts := by simp [p3]
      rw [hc] at h3; revert h3; simp [p111]
    have hne3 : p21 ≠ p111 := fun h ↦ by
      have hc := congrArg (fun q : (3 : ℕ).Partition ↦ 2 ∈ q.parts) h
      have h2 : (2 : ℕ) ∈ p21.parts := by simp [p21]
      rw [hc] at h2; revert h2; simp [p111]
    have huniv : (Finset.univ : Finset (3 : ℕ).Partition) = {p3, p21, p111} := by
      ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have h1 := largestPart_pos (by omega : 0 < 3) p; have h2 := largestPart_le p
      rcases (by omega : p.largestPart = 1 ∨ p.largestPart = 2 ∨ p.largestPart = 3) with
          hlp | hlp | hlp
      · right; right; exact Nat.Partition.ext (parts_eq_replicate_of_largestPart_eq_one hlp)
      · right; left; apply Nat.Partition.ext
        have hmem := hlp ▸ largestPart_mem_parts (by omega : 0 < 3) p
        have hs := congrArg Multiset.sum (Multiset.cons_erase hmem)
        rw [p.parts_sum, Multiset.sum_cons] at hs
        let q : (1 : ℕ).Partition := ⟨p.parts.erase 2,
          fun hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx), by omega⟩
        have hq := parts_eq_singleton_one q
        change p.parts.erase 2 = {1} at hq
        rw [← Multiset.cons_erase hmem, hq]; rfl
      · left; apply Nat.Partition.ext
        have hmem := hlp ▸ largestPart_mem_parts (by omega : 0 < 3) p
        rw [← Multiset.cons_erase hmem, erase_largestPart_eq_zero (by omega : 0 < 3) hlp]; rfl
    have hm3 : p3.mex = 1 := Nat.Partition.mex_eq_iff.mpr
      ⟨by omega, by simp [p3], fun _ _ _ ↦ by omega⟩
    have hm21 : p21.mex = 3 := Nat.Partition.mex_eq_iff.mpr
      ⟨by omega, by simp [p21], fun m hm1 hm2' ↦ by
        rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl <;> simp [p21]⟩
    have hm111 : p111.mex = 2 := Nat.Partition.mex_eq_iff.mpr
      ⟨by omega, by simp [p111], fun m hm1 hm2' ↦ by
        obtain rfl : m = 1 := by omega
        simp [p111]⟩
    rw [sigmaMex_def, huniv, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3,
      hm3, hm21, hm111]
    norm_num

/-- At `r = 0`, `mexChain p 0 = 1` for every partition `p`. -/
@[simp] theorem mexChain_zero_right {n : ℕ} (p : n.Partition) : mexChain p 0 = 1 :=
  mexChain_eq_iff.mpr ⟨Nat.one_pos, by simp, fun _ hj0 hj1 ↦ by omega⟩

/-- Sharpness of `hr : 0 < r`: at `r = 0`, `∑ p : n.Partition, mexChain p 0` collapses to
`Fintype.card n.Partition` and its generating function is `1 / (q; q)_\infty`. -/
theorem hasSum_sum_mexChain_zero {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (∑ p : n.Partition, (mexChain p 0 : ℂ)) * q ^ n)
      (1 / TauCeti.qPochhammerInf q q) := by
  refine (hasSum_card_partition_mul_pow hq).congr_fun fun n ↦ ?_
  simp [mexChain_zero_right]

/-- Sharpness of `hr : 0 < r` for the weighted sum: at `r = 0`, `mexChain p 0 + omegaWeight 0 p`
equals `1`, so `∑ p : n.Partition, (mexChain p 0 + omegaWeight 0 p) = Fintype.card n.Partition`. -/
theorem sum_mexChain_add_omegaWeight_zero (n : ℕ) :
    (∑ p : n.Partition, (mexChain p 0 + omegaWeight 0 p)) = Fintype.card n.Partition := by
  have hw0 : ∀ p : n.Partition, omegaWeight 0 p = 0 := fun p ↦ by
    rw [omegaWeight_def]; split_ifs <;> rfl
  simp [mexChain_zero_right, hw0]

/-- Sharpness witness showing the `0 < r` hypothesis in `tsum_sum_mexChain_add_omegaWeight` is
essential: at `r = 0` and `q = 1 / 2`, the series sums to `1 / (1 / 2; 1 / 2)_\infty ≠ 1`, whereas
the `r ≥ 1` right-hand side formula collapses to `1`. -/
theorem tsum_sum_mexChain_add_omegaWeight_zero_ne_one :
    (∑' n : ℕ, (∑ p : n.Partition, ((mexChain p 0 + omegaWeight 0 p : ℕ) : ℂ)) * (1 / 2 : ℂ) ^ n) ≠
      1 := by
  have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hsum : HasSum (fun n : ℕ ↦ (Fintype.card n.Partition : ℂ) * (1 / 2 : ℂ) ^ n)
      (1 / TauCeti.qPochhammerInf (1 / 2) (1 / 2)) := hasSum_card_partition_mul_pow hhalf
  have hre : HasSum (fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) * (1 / 2 : ℝ) ^ n)
      (1 / TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2)).re := by
    refine (Complex.reCLM.hasSum hsum).congr_fun fun n ↦ ?_
    have hcoe : (Fintype.card n.Partition : ℂ) * (1 / 2 : ℂ) ^ n =
        (((Fintype.card n.Partition : ℝ) * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
      push_cast; rfl
    rw [Complex.reCLM_apply, hcoe, Complex.ofReal_re]
  have hge : (3 / 2 : ℝ) ≤ (1 / TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2)).re := by
    have hp := hre.summable.sum_le_tsum (Finset.range 2) fun n _ ↦ by positivity
    rw [hre.tsum_eq] at hp
    have hc0 : Fintype.card (0 : ℕ).Partition = 1 := Fintype.card_unique
    have hc1 : Fintype.card (1 : ℕ).Partition = 1 := by
      let p1 : (1 : ℕ).Partition := ⟨{1}, by decide, by decide⟩
      have huniv : (Finset.univ : Finset (1 : ℕ).Partition) = {p1} := by
        ext p; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Nat.Partition.ext (parts_eq_singleton_one p)
      rw [← Finset.card_univ, huniv, Finset.card_singleton]
    rw [Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1] at hp
    linarith
  have heq :
      (∑' n : ℕ, (∑ p : n.Partition, ((mexChain p 0 + omegaWeight 0 p : ℕ) : ℂ)) *
          (1 / 2 : ℂ) ^ n) =
        1 / TauCeti.qPochhammerInf (1 / 2) (1 / 2) := by
    rw [← hsum.tsum_eq]; congr 1; ext n
    rw [← Nat.cast_sum, sum_mexChain_add_omegaWeight_zero n]
  intro h1
  rw [heq] at h1
  have hre1 := congrArg Complex.re h1
  rw [Complex.one_re] at hre1
  linarith

end Papers.arxiv_2312_02620
