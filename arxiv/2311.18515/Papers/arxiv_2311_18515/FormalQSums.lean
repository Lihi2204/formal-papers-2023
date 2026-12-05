module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Se Wook Jang, Byeong Moon Kim, Kwang Hoon
   Kim, "The Euler-Glaisher Theorem over Totally Real Number Fields", arXiv:2311.18515,
   https://arxiv.org/abs/2311.18515v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18515.BasicDefinitions
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Formal Power $q$-Sums and Infinite Product Generating Functions over Totally Real Number Fields

Let $K$ be a totally real number field with ring of integers $\mathcal{O}_K$ and totally positive
cone $\mathcal{O}_K^+$. This module formalizes Section 3 of Jang, Kim, and Kim (`arXiv:2311.18515`):

1. **Analytic $q$-series identities over $\mathbb{Z}^+$**:
   For $H \subseteq \mathbb{Z}^+$ and $|q| < 1$, we prove convergence and generating-function
   identities for unrestricted and bounded-multiplicity partitions
   (`summable_natPartCountIn_mul_pow`, `multipliable_one_div_one_sub_pow`,
   `tsum_natPartCountIn_eq_tprod`, `summable_natPartCountInLe_mul_pow`,
   `multipliable_geomSum_pow`, `tsum_natPartCountInLe_eq_tprod_geomSum`,
   `tprod_geomSum_eq_tprod_div`).
2. **The ring of formal power $q$-sums**:
   We define `FormalQSum K` ($\mathbb{R}[[q]]_{\mathcal{O}_K^+ \cup \{0\}}$) with `CommRing`,
   `Algebra ℝ`, `Inv`/`Div`, monomials `qPow`, subset subgroups/subrings
   (`formalQSumAddSubgroup`, `formalQSumSubring`), coefficientwise topology, infinite sums and
   stabilizing infinite products (`hasProd_of_eventually_const_coeff`,
   `multipliable_of_finite_coeff_ne`, `tprod_mul_tprod`, `tprod_prod`), geometric units
   $(1 - q^\delta)^{-1}$, and the base-$d$ ray product identity (`tprod_geomSum_pow_mul`).
3. **Partition generating functions over $K$**:
   We define `partGenFun K H` and `partGenFunLe K H d` and prove the formal infinite-product
   identities for $H \subseteq \mathcal{O}_K^+$ (`partGenFun_eq_tprod`,
   `partGenFunLe_eq_tprod_geomSum`, `partGenFunLe_eq_tprod_div`).

## Main declarations

- `Papers.arxiv_2311_18515.tsum_natPartCountIn_eq_tprod`,
  `Papers.arxiv_2311_18515.tsum_natPartCountInLe_eq_tprod_geomSum`,
  `Papers.arxiv_2311_18515.tprod_geomSum_eq_tprod_div`: classical analytic $q$-series
  generating functions for $|q| < 1$.
- `Papers.arxiv_2311_18515.FormalQSum`, `Papers.arxiv_2311_18515.qPow`,
  `Papers.arxiv_2311_18515.formalQSumAddSubgroup`,
  `Papers.arxiv_2311_18515.formalQSumSubring`: formal power $q$-sums over $\mathcal{O}_K^+ \cup
  \{0\}$ and their $H$-supported subgroups and subrings.
- `Papers.arxiv_2311_18515.hasProd_of_eventually_const_coeff`,
  `Papers.arxiv_2311_18515.multipliable_of_finite_coeff_ne`,
  `Papers.arxiv_2311_18515.tprod_mul_tprod`, `Papers.arxiv_2311_18515.tprod_prod`,
  `Papers.arxiv_2311_18515.one_div_one_sub_qPow_eq_tsum`,
  `Papers.arxiv_2311_18515.tprod_geomSum_pow_mul`: infinite sums, infinite products, and
  geometric-series units in `FormalQSum K`.
- `Papers.arxiv_2311_18515.partGenFun`, `Papers.arxiv_2311_18515.partGenFunLe`,
  `Papers.arxiv_2311_18515.partGenFun_eq_tprod`,
  `Papers.arxiv_2311_18515.partGenFunLe_eq_tprod_geomSum`,
  `Papers.arxiv_2311_18515.partGenFunLe_eq_tprod_div`: formal generating-function identities for
  unrestricted and bounded-multiplicity partitions over $K$.

## Source correspondence

- `main.tex` (Section 3, lines 96–175):
  - Analytic $q$-series (`\label{''H''}`, lines 99–111): `summable_natPartCountIn_mul_pow`,
    `multipliable_one_div_one_sub_pow`, `tsum_natPartCountIn_eq_tprod`,
    `summable_natPartCountInLe_mul_pow`, `multipliable_geomSum_pow`,
    `tsum_natPartCountInLe_eq_tprod_geomSum`, `tprod_geomSum_eq_tprod_div`.
  - Formal $q$-sum ring, topology, and infinite products (lines 113–153): `FormalQSum`, `qPow`,
    `formalQSumAddSubgroup`, `formalQSumSubring`, `hasProd_of_eventually_const_coeff`,
    `multipliable_of_finite_coeff_ne`, `tprod_mul_tprod`, `one_div_one_sub_qPow_eq_tsum`,
    `tprod_one_sub_qPow_mul_tprod_geom`, `tprod_one_div_one_sub_qPow_eq_tprod_tsum`.
  - Formal generating functions (`\label{hd}`, lines 155–173): `partGenFun`, `partGenFunLe`,
    `partGenFun_eq_tprod`, `partGenFunLe_eq_tprod_geomSum`, `partGenFunLe_eq_tprod_div`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NumberField Topology
open Filter

namespace Papers.arxiv_2311_18515

/-! ### Classical Analytic $q$-Series Identities for $|q| < 1$ -/

private noncomputable def natPartCountPred (H : Set ℕ) (c : ℕ → Bool) (m : ℕ) : ℕ :=
  {μ : m.Partition |
    (∀ x ∈ μ.parts, x ∈ H) ∧ ∀ x ∈ μ.parts, c (Multiset.count x μ.parts) = true}.ncard

private lemma natPartCountPred_eq_card_filter (H : Set ℕ) [DecidablePred (· ∈ H)]
    (c : ℕ → Bool) (m : ℕ) :
    natPartCountPred H c m = (Finset.univ.filter fun μ : m.Partition ↦
      (∀ x ∈ μ.parts, x ∈ H) ∧ ∀ x ∈ μ.parts, c (Multiset.count x μ.parts) = true).card := by
  rw [natPartCountPred, ← Set.ncard_coe_finset]; congr 1; ext μ; simp

private lemma natPartCountIn_eq_pred (H : Set ℕ) (m : ℕ) :
    natPartCountIn H m = natPartCountPred H (fun _ ↦ true) m := by
  classical
  rw [natPartCountIn_eq_card_filter, natPartCountPred_eq_card_filter]; congr 1; ext μ; simp

private lemma natPartCountInLe_eq_pred (H : Set ℕ) (d m : ℕ) :
    natPartCountInLe H d m = natPartCountPred H (fun k ↦ decide (k ≤ d)) m := by
  classical
  rw [natPartCountInLe_eq_card_filter, natPartCountPred_eq_card_filter]; congr 1; ext μ; simp

private lemma natPartCountPred_mono {H₁ H₂ : Set ℕ} (hH : H₁ ⊆ H₂) (c : ℕ → Bool) (m : ℕ) :
    natPartCountPred H₁ c m ≤ natPartCountPred H₂ c m := by
  classical
  rw [natPartCountPred_eq_card_filter, natPartCountPred_eq_card_filter]
  refine Finset.card_le_card fun μ hμ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ ⊢
  exact ⟨fun x hx ↦ hH (hμ.1 x hx), hμ.2⟩

private lemma natPartCountPred_eq_of_eq_on_Icc {H₁ H₂ : Set ℕ} {N m : ℕ} (hm : m ≤ N)
    (hH : ∀ x ∈ Finset.Icc 1 N, x ∈ H₁ ↔ x ∈ H₂) (c : ℕ → Bool) :
    natPartCountPred H₁ c m = natPartCountPred H₂ c m := by
  classical
  rw [natPartCountPred_eq_card_filter, natPartCountPred_eq_card_filter]
  congr 1; ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_left fun _ ↦ forall₂_congr fun x hx ↦
    hH x (Finset.mem_Icc.mpr ⟨μ.parts_pos hx, (μ.le_of_mem_parts hx).trans hm⟩)

private lemma natPartCountPred_empty (c : ℕ → Bool) (m : ℕ) :
    natPartCountPred ∅ c m = if m = 0 then 1 else 0 := by
  classical
  rw [natPartCountPred_eq_card_filter]; split_ifs with hm
  · subst hm
    have hsub : (Finset.univ.filter fun μ : Nat.Partition 0 ↦
        (∀ x ∈ μ.parts, x ∈ (∅ : Set ℕ)) ∧
          ∀ x ∈ μ.parts, c (Multiset.count x μ.parts) = true) = Finset.univ := by ext μ; simp
    rw [hsub, Finset.card_univ, Fintype.card_unique]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; rintro μ _ ⟨h1, -⟩
    exact (Multiset.exists_mem_of_ne_zero fun h0 ↦
      hm (by simpa [h0] using μ.parts_sum.symm)).elim fun x hx ↦ h1 x hx

private lemma partition_heq {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {ν₁ : m₁.Partition} {ν₂ : m₂.Partition} (hparts : ν₁.parts = ν₂.parts) : HEq ν₁ ν₂ := by
  subst hm; exact heq_of_eq (Nat.Partition.ext hparts)

private lemma multiset_eq_replicate_add_filter {α : Type*} [DecidableEq α]
    (s : Multiset α) (a : α) :
    s = Multiset.replicate (Multiset.count a s) a + s.filter (· ≠ a) := by
  ext x; rw [Multiset.count_add, Multiset.count_replicate]
  by_cases hxa : x = a
  · subst hxa; simp
  · simp [hxa, Ne.symm hxa]

private lemma multiset_filter_ne_replicate_add {α : Type*} [DecidableEq α] {a : α} {s : Multiset α}
    (has : a ∉ s) (k : ℕ) : (Multiset.replicate k a + s).filter (· ≠ a) = s := by
  ext x; by_cases hxa : x = a
  · subst hxa; simp [Multiset.count_eq_zero.mpr has]
  · simp [Multiset.count_replicate, hxa, Ne.symm hxa]

private lemma multiset_count_replicate_add {α : Type*} [DecidableEq α] {a : α} {s : Multiset α}
    (has : a ∉ s) (k : ℕ) : Multiset.count a (Multiset.replicate k a + s) = k := by
  rw [Multiset.count_add, Multiset.count_replicate_self, Multiset.count_eq_zero.mpr has, add_zero]

private lemma multiset_count_ne_replicate_add {α : Type*} [DecidableEq α] {a x : α} (hxa : x ≠ a)
    (s : Multiset α) (k : ℕ) :
    Multiset.count x (Multiset.replicate k a + s) = Multiset.count x s := by
  rw [Multiset.count_add, Multiset.count_eq_zero.mpr fun h ↦ hxa (Multiset.eq_of_mem_replicate h),
    zero_add]

private lemma count_self_of_forall {α : Type*} [DecidableEq α] {s : Multiset α} {c : ℕ → Bool}
    (hc0 : c 0 = true) (hs : ∀ x ∈ s, c (Multiset.count x s) = true) (a : α) :
    c (Multiset.count a s) = true := by
  by_cases hk0 : Multiset.count a s = 0
  · simpa [hk0] using hc0
  · exact hs a (Multiset.count_pos.mp (Nat.pos_of_ne_zero hk0))

private lemma multiset_sum_split {s : Multiset ℕ} {a m : ℕ} (hs : s.sum = m) :
    (s.filter (· ≠ a)).sum + Multiset.count a s * a = m := by
  have hms := congrArg Multiset.sum (multiset_eq_replicate_add_filter s a)
  rw [hs, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hms; omega

private lemma natPartCountPred_insert {F : Finset ℕ} {a : ℕ} (ha : 0 < a) (haF : a ∉ F)
    (c : ℕ → Bool) (hc0 : c 0 = true) (m : ℕ) :
    natPartCountPred (insert a (F : Set ℕ)) c m =
      ∑ p ∈ Finset.antidiagonal m,
        natPartCountPred (F : Set ℕ) c p.1 * (if a ∣ p.2 ∧ c (p.2 / a) = true then 1 else 0) := by
  classical
  let Q : Finset (ℕ × ℕ) :=
    (Finset.antidiagonal m).filter fun p : ℕ × ℕ ↦ a ∣ p.2 ∧ c (p.2 / a) = true
  let T : Finset (Σ p : ℕ × ℕ, p.1.Partition) :=
    Q.sigma fun p ↦ Finset.univ.filter fun ν : p.1.Partition ↦
      (∀ x ∈ ν.parts, x ∈ (F : Set ℕ)) ∧ ∀ x ∈ ν.parts, c (Multiset.count x ν.parts) = true
  have hRHS : (∑ p ∈ Finset.antidiagonal m, natPartCountPred (F : Set ℕ) c p.1 *
      (if a ∣ p.2 ∧ c (p.2 / a) = true then 1 else 0)) = T.card := by
    rw [Finset.card_sigma]; simp only [Q, Finset.sum_filter, natPartCountPred_eq_card_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp
  rw [natPartCountPred_eq_card_filter, hRHS]
  refine Finset.card_nbij'
    (fun μ ↦ ⟨((μ.parts.filter (· ≠ a)).sum, Multiset.count a μ.parts * a),
      ⟨μ.parts.filter (· ≠ a), fun hx ↦ μ.parts_pos (Multiset.mem_of_mem_filter hx), rfl⟩⟩)
    (fun ⟨p, ν⟩ ↦ if hp : p ∈ Q then
      ⟨Multiset.replicate (p.2 / a) a + ν.parts,
        fun hx ↦ (Multiset.mem_add.mp hx).elim
          (fun hr ↦ (Multiset.eq_of_mem_replicate hr).symm ▸ ha) ν.parts_pos,
        by obtain ⟨hanti, hdvd, _⟩ := Finset.mem_filter.mp hp
           rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Nat.div_mul_cancel hdvd,
             ν.parts_sum, add_comm]
           exact Finset.mem_antidiagonal.mp hanti⟩
      else default) ?_ ?_ ?_ ?_
  · intro μ hμ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hμ
    simp only [T, Q, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
      Finset.mem_univ, true_and]
    refine ⟨⟨multiset_sum_split μ.parts_sum, dvd_mul_left a _, by
      rw [Nat.mul_div_cancel _ ha]; exact count_self_of_forall hc0 hμ.2 a⟩,
      fun x hx ↦ by obtain ⟨hxμ, hxa⟩ := Multiset.mem_filter.mp hx
                    exact (Set.mem_insert_iff.mp (hμ.1 x hxμ)).elim (fun h ↦ (hxa h).elim) id,
      fun x hx ↦ by obtain ⟨hxμ, hxa⟩ := Multiset.mem_filter.mp hx; simp [hxa, hμ.2 x hxμ]⟩
  · rintro ⟨p, ν⟩ hT
    simp only [T, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
      true_and] at hT
    obtain ⟨hpQ, hνF, hνc⟩ := hT; obtain ⟨_, _, hck⟩ := Finset.mem_filter.mp hpQ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, dite_eq_left hpQ]
    refine ⟨fun x hx ↦ (Multiset.mem_add.mp hx).elim
      (fun hr ↦ (Multiset.eq_of_mem_replicate hr).symm ▸ Set.mem_insert a _)
      (fun hxν ↦ Set.mem_insert_of_mem a (hνF x hxν)), fun x hx ↦ ?_⟩
    have haν : a ∉ ν.parts := fun haν ↦ haF (Finset.mem_coe.mp (hνF a haν))
    by_cases hxa : x = a
    · subst hxa; simpa [multiset_count_replicate_add haν] using hck
    · rw [multiset_count_ne_replicate_add hxa]
      exact hνc x ((Multiset.mem_add.mp hx).elim
        (fun hr ↦ (hxa (Multiset.eq_of_mem_replicate hr)).elim) id)
  · intro μ hμ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hμ
    have hmemQ : ((μ.parts.filter (· ≠ a)).sum, Multiset.count a μ.parts * a) ∈ Q := by
      simp only [Q, Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨multiset_sum_split μ.parts_sum, dvd_mul_left a _, by
        rw [Nat.mul_div_cancel _ ha]; exact count_self_of_forall hc0 hμ.2 a⟩
    dsimp only; rw [dite_eq_left hmemQ]
    exact Nat.Partition.ext (by
      dsimp only; rw [Nat.mul_div_cancel _ ha]
      exact (multiset_eq_replicate_add_filter μ.parts a).symm)
  · rintro ⟨p, ν⟩ hT
    simp only [T, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
      true_and] at hT
    obtain ⟨hpQ, hνF, _⟩ := hT; obtain ⟨_, hdvd, _⟩ := Finset.mem_filter.mp hpQ
    dsimp only; rw [dite_eq_left hpQ]
    have haν : a ∉ ν.parts := fun haν ↦ haF (Finset.mem_coe.mp (hνF a haν))
    have hfilt := multiset_filter_ne_replicate_add haν (p.2 / a)
    have hcnta := multiset_count_replicate_add haν (p.2 / a)
    have hp1 : ((Multiset.replicate (p.2 / a) a + ν.parts).filter (· ≠ a)).sum = p.1 := by
      rw [hfilt, ν.parts_sum]
    exact Sigma.ext (Prod.ext hp1 (by dsimp only; rw [hcnta, Nat.div_mul_cancel hdvd]))
      (partition_heq hp1 hfilt)

private lemma summable_indicator_mul_pow (a : ℕ) (c : ℕ → Bool) {q : ℝ} (hq : |q| < 1) :
    Summable (fun m : ℕ ↦ ‖(if a ∣ m ∧ c (m / a) = true then (1 : ℝ) else 0) * q ^ m‖) := by
  refine (summable_geometric_of_abs_lt_one (abs_abs q ▸ hq)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]; split_ifs <;> simp [pow_nonneg (abs_nonneg q)]

private lemma tsum_indicator_mul_pow {a : ℕ} (ha : 0 < a) (c : ℕ → Bool) (q : ℝ) :
    (∑' m : ℕ, (if a ∣ m ∧ c (m / a) = true then (1 : ℝ) else 0) * q ^ m) =
      ∑' k : ℕ, (if c k = true then (1 : ℝ) else 0) * q ^ (k * a) := by
  have hinj : Function.Injective (fun k : ℕ ↦ k * a) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right ha h
  rw [← hinj.tsum_eq
    (f := fun m : ℕ ↦ (if a ∣ m ∧ c (m / a) = true then (1 : ℝ) else 0) * q ^ m)]
  · exact tsum_congr fun k ↦ by rw [Nat.mul_div_cancel _ ha]; simp [dvd_mul_left]
  · intro m hm
    have hcond : a ∣ m ∧ c (m / a) = true := by by_contra hnot; exact hm (by simp [hnot])
    exact ⟨m / a, Nat.div_mul_cancel hcond.1⟩

private lemma summable_and_tsum_natPartCountPred_finset (F : Finset ℕ) (hF : ∀ n ∈ F, 0 < n)
    (c : ℕ → Bool) (hc0 : c 0 = true) {q : ℝ} (hq : |q| < 1) :
    Summable (fun m : ℕ ↦ ‖(natPartCountPred (F : Set ℕ) c m : ℝ) * q ^ m‖) ∧
      (∑' m : ℕ, (natPartCountPred (F : Set ℕ) c m : ℝ) * q ^ m) =
        ∏ a ∈ F, ∑' k : ℕ, (if c k = true then (1 : ℝ) else 0) * q ^ (k * a) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, Finset.prod_empty]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      have hm0 : m ≠ 0 := by simpa using hm
      simp [natPartCountPred_empty, hm0], ?_⟩
    rw [tsum_eq_single 0]
    · simp [natPartCountPred_empty]
    · intro b' hb'; simp [natPartCountPred_empty, hb']
  | @insert a F haF ih =>
    have ha := hF a (Finset.mem_insert_self a F)
    have ⟨ih_sum, ih_eq⟩ := ih fun n hn ↦ hF n (Finset.mem_insert_of_mem hn)
    let g : ℕ → ℝ := fun m ↦ (if a ∣ m ∧ c (m / a) = true then (1 : ℝ) else 0) * q ^ m
    have hg_sum := summable_indicator_mul_pow a c hq
    have hconv : ∀ m : ℕ, (natPartCountPred (insert a (F : Set ℕ)) c m : ℝ) * q ^ m =
        ∑ p ∈ Finset.antidiagonal m,
          ((natPartCountPred (F : Set ℕ) c p.1 : ℝ) * q ^ p.1) * g p.2 := fun m ↦ by
      rw [natPartCountPred_insert ha haF c hc0 m, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      dsimp only [g]; rw [Nat.cast_mul, ← Finset.mem_antidiagonal.mp hp, pow_add]
      split_ifs <;> simp [mul_assoc, mul_left_comm]
    rw [Finset.coe_insert]
    refine ⟨by simpa only [hconv] using
      summable_norm_sum_mul_antidiagonal_of_summable_norm ih_sum hg_sum, ?_⟩
    rw [Finset.prod_insert haF, mul_comm, ← ih_eq, ← tsum_indicator_mul_pow ha c q,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih_sum hg_sum]
    exact tsum_congr hconv

private lemma one_div_one_sub_le_exp {x r : ℝ} (hx0 : 0 ≤ x) (hxr : x ≤ r) (hr : r < 1) :
    1 / (1 - x) ≤ Real.exp (x / (1 - r)) := by
  have hdiv : 1 / (1 - x) = x / (1 - x) + 1 := by field_simp [show 1 - x ≠ 0 by linarith]; ring
  have hle : x / (1 - x) ≤ x / (1 - r) :=
    div_le_div_of_nonneg_left hx0 (by linarith) (by linarith)
  linarith [Real.add_one_le_exp (x / (1 - r))]

private lemma prod_one_div_one_sub_le_exp (F : Finset ℕ) (hF : ∀ n ∈ F, 0 < n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∏ n ∈ F, (1 / (1 - r ^ n)) ≤ Real.exp (1 / (1 - r) ^ 2) := by
  have hle1 : ∀ n ∈ F, r ^ n ≤ r := fun n hn ↦ by
    simpa using pow_le_pow_of_le_one hr0 hr1.le (hF n hn)
  calc ∏ n ∈ F, (1 / (1 - r ^ n))
      ≤ ∏ n ∈ F, Real.exp (r ^ n / (1 - r)) := Finset.prod_le_prod₀ (fun n hn ↦ by
          have hpos : 0 < 1 - r ^ n := by linarith [hle1 n hn]
          positivity) fun n hn ↦ one_div_one_sub_le_exp (pow_nonneg hr0 n) (hle1 n hn) hr1
    _ = Real.exp ((∑ n ∈ F, r ^ n) / (1 - r)) := by rw [← Real.exp_sum, Finset.sum_div]
    _ ≤ Real.exp (1 / (1 - r) ^ 2) := Real.exp_le_exp.mpr <| by
        have hgeom := summable_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hr0])
        have hsum_le : ∑ n ∈ F, r ^ n ≤ 1 / (1 - r) :=
          (hgeom.sum_le_tsum F fun _ _ ↦ pow_nonneg hr0 _).trans_eq
            (by rw [tsum_geometric_of_abs_lt_one (by rwa [abs_of_nonneg hr0]), ← one_div])
        calc (∑ n ∈ F, r ^ n) / (1 - r) ≤ (1 / (1 - r)) / (1 - r) :=
              div_le_div_of_nonneg_right hsum_le (by linarith)
          _ = 1 / (1 - r) ^ 2 := by rw [div_div, sq]

private lemma summable_natPartCountPred_mul_pow {H : Set ℕ} (hH : ∀ n ∈ H, 0 < n)
    (c : ℕ → Bool) (hc0 : c 0 = true) {q : ℝ} (hq : |q| < 1) :
    Summable (fun n : ℕ ↦ ‖(natPartCountPred H c n : ℝ) * q ^ n‖) := by
  classical
  simp_rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow]
  refine summable_of_sum_range_le (c := Real.exp (1 / (1 - |q|) ^ 2))
    (fun _ ↦ by positivity) fun N ↦ ?_
  let F : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ H)
  have hF : ∀ n ∈ F, 0 < n := fun n hn ↦ hH n (Finset.mem_filter.mp hn).2
  have hsum_F := summable_and_tsum_natPartCountPred_finset F hF c hc0 (abs_abs q ▸ hq)
  calc ∑ m ∈ Finset.range N, (natPartCountPred H c m : ℝ) * |q| ^ m
      = ∑ m ∈ Finset.range N, (natPartCountPred (F : Set ℕ) c m : ℝ) * |q| ^ m :=
        Finset.sum_congr rfl fun m hm ↦ by
          rw [natPartCountPred_eq_of_eq_on_Icc (Finset.mem_range.mp hm).le (fun x hx ↦
            ⟨fun h ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2,
              fun h ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hx, h⟩)⟩) c]
    _ ≤ ∑' m : ℕ, (natPartCountPred (F : Set ℕ) c m : ℝ) * |q| ^ m :=
        hsum_F.1.of_norm.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
    _ = ∏ a ∈ F, ∑' k : ℕ, (if c k = true then (1 : ℝ) else 0) * |q| ^ (k * a) := hsum_F.2
    _ ≤ ∏ a ∈ F, (1 / (1 - |q| ^ a)) := Finset.prod_le_prod₀
        (fun _ _ ↦ tsum_nonneg fun _ ↦ by split_ifs <;> positivity) fun a ha ↦ by
      have hqa : |(|q| ^ a)| < 1 := by
        rw [abs_of_nonneg (pow_nonneg (abs_nonneg q) a)]
        exact (pow_le_pow_of_le_one (abs_nonneg q) hq.le (hF a ha)).trans_lt (by simpa using hq)
      have hgeom : Summable (fun k : ℕ ↦ |q| ^ (k * a)) := by
        simpa only [← pow_mul'] using summable_geometric_of_abs_lt_one hqa
      exact ((hgeom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun _ ↦ by
        split_ifs <;> simp [pow_nonneg (abs_nonneg q)]).tsum_le_tsum
        (fun _ ↦ by split_ifs <;> simp [pow_nonneg (abs_nonneg q)]) hgeom).trans_eq
        (by simp_rw [mul_comm _ a, pow_mul]; rw [tsum_geometric_of_abs_lt_one hqa, one_div])
    _ ≤ Real.exp (1 / (1 - |q|) ^ 2) := prod_one_div_one_sub_le_exp F hF (abs_nonneg q) hq

private lemma hasProd_natPartCountPred {H : Set ℕ} (hH : ∀ n ∈ H, 0 < n)
    (c : ℕ → Bool) (hc0 : c 0 = true) {q : ℝ} (hq : |q| < 1) :
    HasProd (fun n : H ↦ ∑' k : ℕ, (if c k = true then (1 : ℝ) else 0) * q ^ (k * (n : ℕ)))
      (∑' m : ℕ, (natPartCountPred H c m : ℝ) * q ^ m) := by
  classical
  have hsum_norm := summable_natPartCountPred_mul_pow hH c hc0 hq
  have hsum_abs : Summable (fun m : ℕ ↦ (natPartCountPred H c m : ℝ) * |q| ^ m) := by
    simpa only [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow] using hsum_norm
  have hsum_q := hsum_norm.of_norm
  rw [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε; obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum_abs.hasSum.tendsto_sum_nat) ε hε
  refine ⟨(Finset.Icc 1 N).subtype (· ∈ H), fun F hF₀F ↦ ?_⟩
  let F' : Finset ℕ := F.image Subtype.val
  have hF'_sub : (F' : Set ℕ) ⊆ H := fun _ hn ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hn); exact a.2
  have hF' := summable_and_tsum_natPartCountPred_finset F' (fun n hn ↦ hH n (hF'_sub hn)) c hc0 hq
  have hprod_eq : (∏ n ∈ F, ∑' k : ℕ, (if c k = true then (1 : ℝ) else 0) * q ^ (k * (n : ℕ))) =
      ∑' m : ℕ, (natPartCountPred (F' : Set ℕ) c m : ℝ) * q ^ m := by
    rw [← Finset.prod_image (f := fun m : ℕ ↦
      ∑' k : ℕ, (if c k = true then (1 : ℝ) else 0) * q ^ (k * m)) (fun _ _ _ _ h ↦ Subtype.ext h)]
    exact hF'.2.symm
  have hhead : ∑ m ∈ Finset.range N, (natPartCountPred (F' : Set ℕ) c m : ℝ) * q ^ m =
      ∑ m ∈ Finset.range N, (natPartCountPred H c m : ℝ) * q ^ m :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [natPartCountPred_eq_of_eq_on_Icc (Finset.mem_range.mp hm).le (fun x hx ↦
        ⟨fun hxF' ↦ hF'_sub hxF', fun hxH ↦ Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨x, hxH⟩, hF₀F (Finset.mem_subtype.mpr hx), rfl⟩)⟩) c]
  have hdiff_sum : Summable (fun m : ℕ ↦ ((natPartCountPred (F' : Set ℕ) c (m + N) : ℝ) -
      natPartCountPred H c (m + N)) * q ^ (m + N)) := by
    simp_rw [sub_mul]
    exact ((summable_nat_add_iff N).mpr hF'.1.of_norm).sub ((summable_nat_add_iff N).mpr hsum_q)
  have hsub_eq : (∏ n ∈ F, ∑' k : ℕ, (if c k = true then (1 : ℝ) else 0) * q ^ (k * (n : ℕ))) -
      ∑' m : ℕ, (natPartCountPred H c m : ℝ) * q ^ m =
        ∑' m : ℕ, ((natPartCountPred (F' : Set ℕ) c (m + N) : ℝ) -
          natPartCountPred H c (m + N)) * q ^ (m + N) := by
    rw [hprod_eq, ← hF'.1.of_norm.sum_add_tsum_nat_add N, ← hsum_q.sum_add_tsum_nat_add N, hhead,
      add_sub_add_left_eq_sub, ← ((summable_nat_add_iff N).mpr hF'.1.of_norm).tsum_sub
      ((summable_nat_add_iff N).mpr hsum_q)]; simp_rw [sub_mul]
  have hdiff_le : |∑' m : ℕ, ((natPartCountPred (F' : Set ℕ) c (m + N) : ℝ) -
        natPartCountPred H c (m + N)) * q ^ (m + N)| ≤
      ∑' m : ℕ, (natPartCountPred H c (m + N) : ℝ) * |q| ^ (m + N) := by
    refine (norm_tsum_le_tsum_norm hdiff_sum.norm).trans
      (hdiff_sum.norm.tsum_le_tsum (fun m ↦ ?_) ((summable_nat_add_iff N).mpr hsum_abs))
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hle := Nat.cast_le (α := ℝ).mpr (natPartCountPred_mono hF'_sub c (m + N))
    have h0 : (0 : ℝ) ≤ natPartCountPred (F' : Set ℕ) c (m + N) := Nat.cast_nonneg _
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (abs_nonneg q) _)
  have hN_lt := hN N le_rfl; rw [Real.dist_eq] at hN_lt ⊢; rw [hsub_eq]
  have hnonneg := hsum_abs.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
  rw [abs_of_nonpos (sub_nonpos.mpr hnonneg)] at hN_lt
  linarith [hdiff_le, (hsum_abs.sum_add_tsum_nat_add N).symm]

private lemma tsum_pow_mul_eq_one_div {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : |q| < 1) :
    (∑' k : ℕ, (if (fun _ : ℕ ↦ true) k = true then (1 : ℝ) else 0) * q ^ (k * n)) =
      1 / (1 - q ^ n) := by
  have hqn : |q ^ n| < 1 := by
    rw [abs_pow]; exact (pow_le_pow_of_le_one (abs_nonneg q) hq.le hn).trans_lt (by simpa using hq)
  simp_rw [ite_true, one_mul, mul_comm _ n, pow_mul]
  rw [tsum_geometric_of_abs_lt_one hqn, one_div]

private lemma tsum_pow_mul_le_eq_geomSum (n d : ℕ) (q : ℝ) :
    (∑' k : ℕ, (if decide (k ≤ d) = true then (1 : ℝ) else 0) * q ^ (k * n)) =
      ∑ k ∈ Finset.range (d + 1), q ^ (k * n) := by
  rw [tsum_eq_sum (s := Finset.range (d + 1))]
  · exact Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range, Nat.lt_succ_iff] at hk; simp [hk]
  · intro k hk; rw [Finset.mem_range, Nat.lt_succ_iff] at hk; simp [hk]

/-- Summability of the unrestricted partition generating series $\sum_{n \ge 0} p(''H'', n) q^n$
for $H \subseteq \mathbb{Z}^+$ and $|q| < 1$. -/
theorem summable_natPartCountIn_mul_pow {H : Set ℕ} (hH : ∀ n ∈ H, 0 < n)
    {q : ℝ} (hq : |q| < 1) : Summable (fun n : ℕ ↦ (natPartCountIn H n : ℝ) * q ^ n) := by
  simp_rw [natPartCountIn_eq_pred]
  exact (summable_natPartCountPred_mul_pow hH (fun _ ↦ true) rfl hq).of_norm

/-- Multipliability of the Euler product $\prod_{n \in H} (1 - q^n)^{-1}$ for
$H \subseteq \mathbb{Z}^+$ and $|q| < 1$. -/
theorem multipliable_one_div_one_sub_pow {H : Set ℕ} (hH : ∀ n ∈ H, 0 < n)
    {q : ℝ} (hq : |q| < 1) : Multipliable (fun n : H ↦ 1 / (1 - q ^ (n : ℕ))) :=
  ((hasProd_natPartCountPred hH (fun _ ↦ true) rfl hq).congr_fun fun n ↦
    (tsum_pow_mul_eq_one_div (hH n.1 n.2) hq).symm).multipliable

/-- Generating-function identity $\sum_{n \ge 0} p(''H'', n) q^n = \prod_{n \in H} (1 - q^n)^{-1}$
for $H \subseteq \mathbb{Z}^+$ and $|q| < 1$. -/
theorem tsum_natPartCountIn_eq_tprod {H : Set ℕ} (hH : ∀ n ∈ H, 0 < n)
    {q : ℝ} (hq : |q| < 1) :
    ∑' n : ℕ, (natPartCountIn H n : ℝ) * q ^ n = ∏' n : H, (1 / (1 - q ^ (n : ℕ))) := by
  simp_rw [natPartCountIn_eq_pred]
  exact ((hasProd_natPartCountPred hH (fun _ ↦ true) rfl hq).congr_fun fun n ↦
    (tsum_pow_mul_eq_one_div (hH n.1 n.2) hq).symm).tprod_eq.symm

/-- Summability of the bounded-multiplicity partition generating series
$\sum_{n \ge 0} p(''H''(\le d), n) q^n$ for $H \subseteq \mathbb{Z}^+$ and $|q| < 1$. -/
theorem summable_natPartCountInLe_mul_pow {H : Set ℕ} (hH : ∀ n ∈ H, 0 < n)
    {q : ℝ} (hq : |q| < 1) (d : ℕ) :
    Summable (fun n : ℕ ↦ (natPartCountInLe H d n : ℝ) * q ^ n) := by
  simp_rw [natPartCountInLe_eq_pred]
  exact (summable_natPartCountPred_mul_pow hH (fun k ↦ decide (k ≤ d)) (by simp) hq).of_norm

/-- Multipliability of $\prod_{n \in H} \sum_{k=0}^d q^{kn}$ for $H \subseteq \mathbb{Z}^+$ and
$|q| < 1$. -/
theorem multipliable_geomSum_pow {H : Set ℕ} (hH : ∀ n ∈ H, 0 < n)
    {q : ℝ} (hq : |q| < 1) (d : ℕ) :
    Multipliable (fun n : H ↦ ∑ k ∈ Finset.range (d + 1), q ^ (k * (n : ℕ))) :=
  ((hasProd_natPartCountPred hH (fun k ↦ decide (k ≤ d)) (by simp) hq).congr_fun fun n ↦
    (tsum_pow_mul_le_eq_geomSum n.1 d q).symm).multipliable

/-- Generating-function identity
$\sum_{n \ge 0} p(''H''(\le d), n) q^n = \prod_{n \in H} \sum_{k=0}^d q^{kn}$ for
$H \subseteq \mathbb{Z}^+$ and $|q| < 1$. -/
theorem tsum_natPartCountInLe_eq_tprod_geomSum {H : Set ℕ} (hH : ∀ n ∈ H, 0 < n)
    {q : ℝ} (hq : |q| < 1) (d : ℕ) :
    ∑' n : ℕ, (natPartCountInLe H d n : ℝ) * q ^ n =
      ∏' n : H, (∑ k ∈ Finset.range (d + 1), q ^ (k * (n : ℕ))) := by
  simp_rw [natPartCountInLe_eq_pred]
  exact ((hasProd_natPartCountPred hH (fun k ↦ decide (k ≤ d)) (by simp) hq).congr_fun fun n ↦
    (tsum_pow_mul_le_eq_geomSum n.1 d q).symm).tprod_eq.symm

/-- Identity $\prod_{n \in H} \sum_{k=0}^d q^{kn} = \prod_{n \in H} \frac{1 - q^{(d+1)n}}{1 - q^n}$
for $H \subseteq \mathbb{Z}^+$ and $|q| < 1$. -/
theorem tprod_geomSum_eq_tprod_div {H : Set ℕ} (hH : ∀ n ∈ H, 0 < n)
    {q : ℝ} (hq : |q| < 1) (d : ℕ) :
    ∏' n : H, (∑ k ∈ Finset.range (d + 1), q ^ (k * (n : ℕ))) =
      ∏' n : H, ((1 - q ^ ((d + 1) * (n : ℕ))) / (1 - q ^ (n : ℕ))) := by
  refine tprod_congr fun n ↦ ?_
  have hqn : q ^ (n : ℕ) ≠ 1 := fun h1 ↦ by
    have hlt : |q ^ (n : ℕ)| < 1 := by
      rw [abs_pow]
      exact (pow_le_pow_of_le_one (abs_nonneg q) hq.le (hH n.1 n.2)).trans_lt (by simpa using hq)
    rw [h1, abs_one] at hlt; exact lt_irrefl 1 hlt
  have hgeom : ∑ k ∈ Finset.range (d + 1), q ^ (k * (n : ℕ)) =
      (q ^ ((d + 1) * (n : ℕ)) - 1) / (q ^ (n : ℕ) - 1) := by
    simp_rw [mul_comm _ (n : ℕ), pow_mul]; exact geom_sum_eq hqn (d + 1)
  rw [hgeom]; field_simp [sub_ne_zero.mpr hqn]; ring

/-! ### The Ring of Formal Power $q$-Sums $\mathbb{R}[[q]]_{\mathcal{O}_K^+ \cup \{0\}}$ -/

/-- A formal power $q$-sum $\sum_{\delta \in \mathcal{O}_K^+ \cup \{0\}} a_\delta q^\delta$ with
real coefficients supported on $\mathcal{O}_K^+ \cup \{0\}$. -/
@[ext]
structure FormalQSum (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K] where
  /-- The coefficient $a_\delta \in \mathbb{R}$ of $q^\delta$. -/
  coeff : 𝓞 K → ℝ
  /-- Coefficients vanish outside $\mathcal{O}_K^+ \cup \{0\}$. -/
  support_subset : Function.support coeff ⊆ totallyPosOrZero K

section FormalQSumRing

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

@[simp]
theorem FormalQSum.coeff_mk (c : 𝓞 K → ℝ) (hc : Function.support c ⊆ totallyPosOrZero K)
    (δ : 𝓞 K) : (⟨c, hc⟩ : FormalQSum K).coeff δ = c δ := rfl

/-- Two formal $q$-sums with equal coefficients at every $\delta \in \mathcal{O}_K$ are equal. -/
theorem FormalQSum.ext_coeff {f g : FormalQSum K} (h : ∀ δ : 𝓞 K, f.coeff δ = g.coeff δ) : f = g :=
  FormalQSum.ext (funext h)

/-- Every formal $q$-sum has zero coefficient outside $\mathcal{O}_K^+ \cup \{0\}$. -/
theorem FormalQSum.coeff_eq_zero_of_notMem {f : FormalQSum K} {δ : 𝓞 K}
    (hδ : δ ∉ totallyPosOrZero K) : f.coeff δ = 0 := by
  by_contra h; exact hδ (f.support_subset (Function.mem_support.mpr h))

instance : Zero (FormalQSum K) := ⟨⟨0, by simp⟩⟩
noncomputable instance : One (FormalQSum K) :=
  ⟨⟨Set.indicator {0} fun _ ↦ 1,
    Set.support_indicator_subset.trans (Set.singleton_subset_iff.mpr zero_mem_totallyPosOrZero)⟩⟩

instance : Add (FormalQSum K) := ⟨fun f g ↦ ⟨fun δ ↦ f.coeff δ + g.coeff δ, fun _ hδ ↦
  (Function.support_add f.coeff g.coeff hδ).elim (f.support_subset ·) (g.support_subset ·)⟩⟩

instance : Neg (FormalQSum K) := ⟨fun f ↦ ⟨fun δ ↦ -f.coeff δ, fun _ hδ ↦
  f.support_subset (by simpa [Function.mem_support] using hδ)⟩⟩

instance : Sub (FormalQSum K) := ⟨fun f g ↦ ⟨fun δ ↦ f.coeff δ - g.coeff δ, fun _ hδ ↦
  (Function.support_sub f.coeff g.coeff hδ).elim (f.support_subset ·) (g.support_subset ·)⟩⟩

instance : SMul ℝ (FormalQSum K) := ⟨fun c f ↦ ⟨fun δ ↦ c * f.coeff δ, fun _ hδ ↦
  f.support_subset (Function.mem_support.mpr fun h0 ↦ (Function.mem_support.mp hδ) (by simp [h0]))⟩⟩

noncomputable instance : Mul (FormalQSum K) := ⟨fun f g ↦
  ⟨fun γ ↦ ∑ p ∈ addAntidiag K γ, f.coeff p.1 * g.coeff p.2, fun _ hγ ↦ by
    by_contra hnot
    exact (Function.mem_support.mp hγ) (by simp [addAntidiag_eq_empty_of_notMem hnot])⟩⟩

@[simp] theorem FormalQSum.zero_coeff (δ : 𝓞 K) : (0 : FormalQSum K).coeff δ = 0 := rfl

@[simp] theorem FormalQSum.one_coeff [DecidableEq (𝓞 K)] (δ : 𝓞 K) :
    (1 : FormalQSum K).coeff δ = if δ = 0 then 1 else 0 := by
  change Set.indicator {0} (fun _ ↦ (1 : ℝ)) δ = _; by_cases h : δ = 0 <;> simp [h]

/-- Constant coefficient of `1 : FormalQSum K`. -/
theorem FormalQSum.one_coeff_zero : (1 : FormalQSum K).coeff 0 = 1 := by
  change Set.indicator {0} (fun _ ↦ (1 : ℝ)) (0 : 𝓞 K) = 1; simp

/-- Coefficients of `1 : FormalQSum K` at nonzero exponents vanish. -/
theorem FormalQSum.one_coeff_of_ne_zero {δ : 𝓞 K} (hδ : δ ≠ 0) :
    (1 : FormalQSum K).coeff δ = 0 := by
  change Set.indicator {0} (fun _ ↦ (1 : ℝ)) δ = 0; simp [hδ]

@[simp] theorem FormalQSum.add_coeff (f g : FormalQSum K) (δ : 𝓞 K) :
    (f + g).coeff δ = f.coeff δ + g.coeff δ := rfl
@[simp] theorem FormalQSum.neg_coeff (f : FormalQSum K) (δ : 𝓞 K) :
    (-f).coeff δ = -f.coeff δ := rfl
@[simp] theorem FormalQSum.sub_coeff (f g : FormalQSum K) (δ : 𝓞 K) :
    (f - g).coeff δ = f.coeff δ - g.coeff δ := rfl
@[simp] theorem FormalQSum.smul_coeff (c : ℝ) (f : FormalQSum K) (δ : 𝓞 K) :
    (c • f).coeff δ = c * f.coeff δ := rfl
@[simp] theorem FormalQSum.mul_coeff (f g : FormalQSum K) (γ : 𝓞 K) :
    (f * g).coeff γ = ∑ p ∈ addAntidiag K γ, f.coeff p.1 * g.coeff p.2 := rfl

/-- The constant coefficient of a product is the product of the constant coefficients. -/
theorem FormalQSum.mul_coeff_zero (f g : FormalQSum K) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by simp

private lemma smul_one_mul_coeff (c : ℝ) (f : FormalQSum K) (γ : 𝓞 K) :
    ((c • (1 : FormalQSum K)) * f).coeff γ = c * f.coeff γ := by
  classical
  rw [FormalQSum.mul_coeff]
  by_cases hγ : γ ∈ totallyPosOrZero K
  · rw [Finset.sum_eq_single (0, γ)]
    · simp
    · intro p hp_in hp
      have hp1 : p.1 ≠ 0 := fun hp0 ↦ hp (Prod.ext hp0 (by
        simpa [hp0] using (mem_addAntidiag.mp hp_in).2.2))
      simp [hp1]
    · exact fun hnot ↦ (hnot (mem_addAntidiag.mpr ⟨zero_mem_totallyPosOrZero, hγ, zero_add γ⟩)).elim
  · rw [addAntidiag_eq_empty_of_notMem hγ, Finset.sum_empty,
      FormalQSum.coeff_eq_zero_of_notMem hγ, mul_zero]

noncomputable instance : CommRing (FormalQSum K) where
  add_assoc _ _ _ := FormalQSum.ext_coeff fun _ ↦ add_assoc _ _ _
  zero_add _ := FormalQSum.ext_coeff fun _ ↦ zero_add _
  add_zero _ := FormalQSum.ext_coeff fun _ ↦ add_zero _
  nsmul n f := (n : ℝ) • f
  nsmul_zero _ := FormalQSum.ext_coeff fun _ ↦ by change ((0 : ℕ) : ℝ) * _ = 0; simp
  nsmul_succ n _ := FormalQSum.ext_coeff fun _ ↦ by
    change ((n + 1 : ℕ) : ℝ) * _ = (n : ℝ) * _ + _; push_cast; ring
  zsmul z f := (z : ℝ) • f
  zsmul_zero' _ := FormalQSum.ext_coeff fun _ ↦ by change ((0 : ℤ) : ℝ) * _ = 0; simp
  zsmul_succ' n _ := FormalQSum.ext_coeff fun _ ↦ by
    change (((n + 1 : ℕ) : ℤ) : ℝ) * _ = ((n : ℤ) : ℝ) * _ + _; push_cast; ring
  zsmul_neg' n _ := FormalQSum.ext_coeff fun _ ↦ by
    change ((Int.negSucc n : ℤ) : ℝ) * _ = -((((n + 1 : ℕ) : ℤ) : ℝ) * _); push_cast; ring
  neg_add_cancel _ := FormalQSum.ext_coeff fun _ ↦ neg_add_cancel _
  add_comm _ _ := FormalQSum.ext_coeff fun _ ↦ add_comm _ _
  left_distrib _ _ _ := FormalQSum.ext_coeff fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
  right_distrib _ _ _ := FormalQSum.ext_coeff fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
  zero_mul _ := FormalQSum.ext_coeff fun _ ↦ by simp
  mul_zero _ := FormalQSum.ext_coeff fun _ ↦ by simp
  mul_assoc f g h := FormalQSum.ext_coeff fun γ ↦ by
    simp only [FormalQSum.mul_coeff, Finset.sum_mul, Finset.mul_sum]
    calc ∑ x ∈ addAntidiag K γ, ∑ i ∈ addAntidiag K x.1, f.coeff i.1 * g.coeff i.2 * h.coeff x.2
        = ∑ x ∈ (addAntidiag K γ).sigma (fun p ↦ addAntidiag K p.1),
            f.coeff x.2.1 * g.coeff x.2.2 * h.coeff x.1.2 := Finset.sum_sigma' _ _ _
      _ = ∑ x ∈ (addAntidiag K γ).sigma (fun p ↦ addAntidiag K p.2),
            f.coeff x.1.1 * (g.coeff x.2.1 * h.coeff x.2.2) := by
          refine Finset.sum_bij (fun x _ ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
            ?_ ?_ ?_ fun _ _ ↦ mul_assoc _ _ _
          · rintro ⟨p, q⟩ hx; rw [Finset.mem_sigma, mem_addAntidiag, mem_addAntidiag] at hx ⊢
            exact ⟨⟨hx.2.1, add_mem_totallyPosOrZero hx.2.2.1 hx.1.2.1,
              by rw [← add_assoc, hx.2.2.2, hx.1.2.2]⟩, ⟨hx.2.2.1, hx.1.2.1, rfl⟩⟩
          · rintro ⟨p₁, q₁⟩ hx₁ ⟨p₂, q₂⟩ hx₂ heq
            rw [Finset.mem_sigma, mem_addAntidiag, mem_addAntidiag] at hx₁ hx₂
            simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at heq
            exact Sigma.ext (Prod.ext (by rw [← hx₁.2.2.2, ← hx₂.2.2.2, heq.1.1, heq.2.1])
              heq.2.2) (heq_of_eq (Prod.ext heq.1.1 heq.2.1))
          · rintro ⟨⟨a, bc⟩, ⟨b, c⟩⟩ hy
            rw [Finset.mem_sigma, mem_addAntidiag, mem_addAntidiag] at hy
            exact ⟨⟨(a + b, c), (a, b)⟩, by
              rw [Finset.mem_sigma, mem_addAntidiag, mem_addAntidiag]
              exact ⟨⟨add_mem_totallyPosOrZero hy.1.1 hy.2.1, hy.2.2.1,
                by rw [add_assoc, hy.2.2.2, hy.1.2.2]⟩, ⟨hy.1.1, hy.2.1, rfl⟩⟩, by simp [hy.2.2.2]⟩
      _ = ∑ x ∈ addAntidiag K γ,
            ∑ i ∈ addAntidiag K x.2, f.coeff x.1 * (g.coeff i.1 * h.coeff i.2) :=
          (Finset.sum_sigma' (addAntidiag K γ) (fun p ↦ addAntidiag K p.2)
            (fun p q ↦ f.coeff p.1 * (g.coeff q.1 * h.coeff q.2))).symm
  one_mul f := FormalQSum.ext_coeff fun γ ↦ by
    have h := smul_one_mul_coeff 1 f γ
    simpa [show (1 : ℝ) • (1 : FormalQSum K) = 1 from FormalQSum.ext_coeff fun _ ↦ by simp] using h
  mul_one f := FormalQSum.ext_coeff fun γ ↦ by
    rw [show f * 1 = 1 * f from FormalQSum.ext_coeff fun _ ↦ Finset.sum_equiv
      (Equiv.prodComm (𝓞 K) (𝓞 K)) (fun _ ↦ swap_mem_addAntidiag.symm) fun _ _ ↦ mul_comm _ _]
    have h := smul_one_mul_coeff 1 f γ
    simpa [show (1 : ℝ) • (1 : FormalQSum K) = 1 from FormalQSum.ext_coeff fun _ ↦ by simp] using h
  mul_comm f g := FormalQSum.ext_coeff fun γ ↦ Finset.sum_equiv (Equiv.prodComm (𝓞 K) (𝓞 K))
    (fun _ ↦ swap_mem_addAntidiag.symm) (fun _ _ ↦ mul_comm _ _)
  natCast n := (n : ℝ) • (1 : FormalQSum K)
  natCast_zero := FormalQSum.ext_coeff fun _ ↦ by simp
  natCast_succ n := FormalQSum.ext_coeff fun δ ↦ by
    change (((n + 1 : ℕ) : ℝ) * (1 : FormalQSum K).coeff δ) =
      ((n : ℝ) * (1 : FormalQSum K).coeff δ) + (1 : FormalQSum K).coeff δ
    push_cast; ring
  intCast z := (z : ℝ) • (1 : FormalQSum K)
  intCast_ofNat n := FormalQSum.ext_coeff fun δ ↦ by
    change (((n : ℕ) : ℤ) : ℝ) * (1 : FormalQSum K).coeff δ =
      ((n : ℕ) : ℝ) * (1 : FormalQSum K).coeff δ
    push_cast; rfl
  intCast_negSucc n := FormalQSum.ext_coeff fun δ ↦ by
    change ((Int.negSucc n : ℤ) : ℝ) * (1 : FormalQSum K).coeff δ =
      -(((n + 1 : ℕ) : ℝ) * (1 : FormalQSum K).coeff δ)
    push_cast; ring

@[simp] theorem FormalQSum.natCast_coeff [DecidableEq (𝓞 K)] (n : ℕ) (δ : 𝓞 K) :
    (n : FormalQSum K).coeff δ = if δ = 0 then (n : ℝ) else 0 := by
  change ((n : ℝ) • (1 : FormalQSum K)).coeff δ = _
  rw [FormalQSum.smul_coeff, FormalQSum.one_coeff]; split_ifs <;> simp

@[simp] theorem FormalQSum.intCast_coeff [DecidableEq (𝓞 K)] (z : ℤ) (δ : 𝓞 K) :
    (z : FormalQSum K).coeff δ = if δ = 0 then (z : ℝ) else 0 := by
  change ((z : ℝ) • (1 : FormalQSum K)).coeff δ = _
  rw [FormalQSum.smul_coeff, FormalQSum.one_coeff]; split_ifs <;> simp

noncomputable instance : Algebra ℝ (FormalQSum K) where
  algebraMap :=
    { toFun := fun c ↦ c • (1 : FormalQSum K)
      map_one' := FormalQSum.ext_coeff fun _ ↦ by simp
      map_mul' a b := FormalQSum.ext_coeff fun γ ↦ by rw [smul_one_mul_coeff]; simp [mul_assoc]
      map_zero' := FormalQSum.ext_coeff fun _ ↦ by simp
      map_add' a b := FormalQSum.ext_coeff fun _ ↦ by simp [add_mul] }
  commutes' _ _ := mul_comm _ _
  smul_def' c f := by exact FormalQSum.ext_coeff fun γ ↦ (smul_one_mul_coeff c f γ).symm

@[simp] theorem FormalQSum.algebraMap_coeff [DecidableEq (𝓞 K)] (c : ℝ) (δ : 𝓞 K) :
    (algebraMap ℝ (FormalQSum K) c).coeff δ = if δ = 0 then c else 0 := by
  change (c • (1 : FormalQSum K)).coeff δ = _
  rw [FormalQSum.smul_coeff, FormalQSum.one_coeff]; split_ifs <;> simp

/-- Coefficient of a finite sum of formal $q$-sums. -/
theorem FormalQSum.sum_coeff {ι : Type*} (s : Finset ι) (f : ι → FormalQSum K) (δ : 𝓞 K) :
    (∑ i ∈ s, f i).coeff δ = ∑ i ∈ s, (f i).coeff δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

noncomputable instance : Inv (FormalQSum K) := ⟨Ring.inverse⟩
noncomputable instance : Div (FormalQSum K) := ⟨fun f g ↦ f * g⁻¹⟩

/-- Inversion in `FormalQSum K` is `Ring.inverse`. -/
theorem FormalQSum.inv_def (f : FormalQSum K) : f⁻¹ = Ring.inverse f := rfl

/-- Division in `FormalQSum K` is multiplication by `Ring.inverse`. -/
theorem FormalQSum.div_eq_mul_inv (f g : FormalQSum K) : f / g = f * g⁻¹ := rfl

/-! #### Monomials $q^\delta$ and Substructures $\mathbb{R}[[q]]_H$ -/

/-- The formal monomial $q^\delta$ for $\delta \in \mathcal{O}_K^+ \cup \{0\}$, and $0$
otherwise. -/
noncomputable def qPow (δ : 𝓞 K) : FormalQSum K where
  coeff := Set.indicator (totallyPosOrZero K ∩ {δ}) fun _ ↦ 1
  support_subset := Set.support_indicator_subset.trans Set.inter_subset_left

/-- Explicit coefficient formula for `qPow δ`. -/
theorem qPow_coeff (δ γ : 𝓞 K) [Decidable (δ ∈ totallyPosOrZero K ∧ γ = δ)] :
    (qPow (K := K) δ).coeff γ = if δ ∈ totallyPosOrZero K ∧ γ = δ then 1 else 0 := by
  by_cases h : δ ∈ totallyPosOrZero K ∧ γ = δ
  · rw [ite_eq_left h, qPow]; simp [h.1, h.2]
  · rw [ite_eq_right h, qPow]
    change Set.indicator (totallyPosOrZero K ∩ {δ}) (fun _ ↦ (1 : ℝ)) γ = 0
    rw [Set.indicator_of_notMem]; rintro ⟨hγ, rfl⟩; exact h ⟨hγ, rfl⟩

@[simp]
theorem coeff_qPow [DecidableEq (𝓞 K)] {δ : 𝓞 K} (hδ : δ ∈ totallyPosOrZero K) (γ : 𝓞 K) :
    (qPow (K := K) δ).coeff γ = if γ = δ then 1 else 0 := by
  by_cases h : γ = δ <;> simp [qPow, hδ, h]

/-- Outside $\mathcal{O}_K^+ \cup \{0\}$, `qPow δ` vanishes. -/
theorem qPow_of_notMem {δ : 𝓞 K} (hδ : δ ∉ totallyPosOrZero K) : qPow (K := K) δ = 0 :=
  FormalQSum.ext_coeff fun _ ↦ by simp [qPow, hδ]

/-- The coefficient of $q^\delta$ at $\delta \in \mathcal{O}_K^+ \cup \{0\}$ is $1$. -/
theorem coeff_qPow_self {δ : 𝓞 K} (hδ : δ ∈ totallyPosOrZero K) :
    (qPow (K := K) δ).coeff δ = 1 := by simp [qPow, hδ]

/-- The coefficient of $q^\delta$ at $\gamma \ne \delta$ is $0$. -/
theorem coeff_qPow_of_ne {δ γ : 𝓞 K} (h : γ ≠ δ) :
    (qPow (K := K) δ).coeff γ = 0 := by simp [qPow, h]

/-- Coefficient of $c \cdot q^\delta$ for $\delta \in \mathcal{O}_K^+ \cup \{0\}$. -/
theorem smul_qPow_coeff [DecidableEq (𝓞 K)] (c : ℝ) {δ : 𝓞 K} (hδ : δ ∈ totallyPosOrZero K)
    (γ : 𝓞 K) : (c • qPow (K := K) δ).coeff γ = if γ = δ then c else 0 := by
  rw [FormalQSum.smul_coeff, coeff_qPow hδ]; split_ifs <;> simp

@[simp] theorem qPow_zero : qPow (K := K) 0 = 1 := by
  classical
  exact FormalQSum.ext_coeff fun γ ↦ by
    rw [coeff_qPow zero_mem_totallyPosOrZero, FormalQSum.one_coeff]

/-- Multiplicative law $q^{\alpha + \beta} = q^\alpha q^\beta$ for
$\alpha, \beta \in \mathcal{O}_K^+ \cup \{0\}$. -/
theorem qPow_add {α β : 𝓞 K} (hα : α ∈ totallyPosOrZero K) (hβ : β ∈ totallyPosOrZero K) :
    qPow (K := K) (α + β) = qPow α * qPow β := by
  classical
  refine FormalQSum.ext_coeff fun γ ↦ ?_
  rw [coeff_qPow (add_mem_totallyPosOrZero hα hβ), FormalQSum.mul_coeff]
  by_cases hγ : γ = α + β
  · subst hγ; rw [Finset.sum_eq_single (α, β)]
    · simp [hα, hβ]
    · intro p _ hp; rw [coeff_qPow hα, coeff_qPow hβ]
      by_cases hp1 : p.1 = α
      · have hp2 : p.2 ≠ β := fun h2 ↦ hp (Prod.ext hp1 h2)
        simp [hp2]
      · simp [hp1]
    · intro hnot; exact (hnot (mem_addAntidiag.mpr ⟨hα, hβ, rfl⟩)).elim
  · rw [ite_eq_right hγ]
    refine (Finset.sum_eq_zero fun p hp ↦ ?_).symm
    obtain ⟨_, _, hsum⟩ := mem_addAntidiag.mp hp; rw [coeff_qPow hα, coeff_qPow hβ]
    by_cases hp1 : p.1 = α
    · have hp2 : p.2 ≠ β := fun h2 ↦ hγ (by rw [← hsum, hp1, h2])
      simp [hp2]
    · simp [hp1]

/-- Power law $(q^\delta)^k = q^{k \cdot \delta}$ for $\delta \in \mathcal{O}_K^+ \cup \{0\}$. -/
theorem qPow_nsmul {δ : 𝓞 K} (hδ : δ ∈ totallyPosOrZero K) (k : ℕ) :
    (qPow (K := K) δ) ^ k = qPow (k • δ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, succ_nsmul, qPow_add (nsmul_mem_totallyPosOrZero k hδ) hδ]

end FormalQSumRing

/-- The additive subgroup $\mathbb{R}[[q]]_H$ of formal $q$-sums supported on
$H \subseteq \mathcal{O}_K$. -/
def formalQSumAddSubgroup (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (H : Set (𝓞 K)) : AddSubgroup (FormalQSum K) where
  carrier := {f | Function.support f.coeff ⊆ H}
  zero_mem' := by simp
  add_mem' {f g} hf hg := (Function.support_add f.coeff g.coeff).trans (Set.union_subset hf hg)
  neg_mem' {f} hf _ hδ := hf (by simpa [Function.mem_support] using hδ)

/-- The subring $\mathbb{R}[[q]]_H$ of formal $q$-sums supported on an additively closed subset
$H \subseteq \mathcal{O}_K^+ \cup \{0\}$ containing $0$. -/
def formalQSumSubring (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (H : Set (𝓞 K)) (_hH : H ⊆ totallyPosOrZero K) (h0 : (0 : 𝓞 K) ∈ H)
    (hadd : ∀ ⦃α β⦄, α ∈ H → β ∈ H → α + β ∈ H) : Subring (FormalQSum K) where
  carrier := {f | Function.support f.coeff ⊆ H}
  zero_mem' := by simp
  one_mem' δ hδ := by
    classical
    rw [Function.mem_support, FormalQSum.one_coeff] at hδ
    rwa [show δ = 0 by by_contra hne; exact hδ (ite_eq_right hne)]
  add_mem' {f g} hf hg := (Function.support_add f.coeff g.coeff).trans (Set.union_subset hf hg)
  neg_mem' {f} hf _ hδ := hf (by simpa [Function.mem_support] using hδ)
  mul_mem' {f g} hf hg γ hγ := by
    rw [Function.mem_support, FormalQSum.mul_coeff] at hγ; by_contra hnot
    refine hγ (Finset.sum_eq_zero fun p hp ↦ ?_); obtain ⟨_, _, hsum⟩ := mem_addAntidiag.mp hp
    by_cases hp1 : p.1 ∈ H
    · by_cases hp2 : p.2 ∈ H
      · exact (hnot (hsum ▸ hadd hp1 hp2)).elim
      · simp [show g.coeff p.2 = 0 by by_contra hne; exact hp2 (hg (Function.mem_support.mpr hne))]
    · simp [show f.coeff p.1 = 0 by by_contra hne; exact hp1 (hf (Function.mem_support.mpr hne))]

private noncomputable def traceCone (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (γ : 𝓞 K) : Finset (𝓞 K) := by
  classical
  exact insert 0 (finite_totallyPosIntegers_trace_le (Algebra.trace ℤ (𝓞 K) γ : ℝ)).toFinset

section

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

@[simp] theorem mem_formalQSumAddSubgroup {H : Set (𝓞 K)} {f : FormalQSum K} :
    f ∈ formalQSumAddSubgroup K H ↔ Function.support f.coeff ⊆ H := Iff.rfl

@[simp] theorem mem_formalQSumSubring {H : Set (𝓞 K)} (hH : H ⊆ totallyPosOrZero K)
    (h0 : (0 : 𝓞 K) ∈ H) (hadd : ∀ ⦃α β⦄, α ∈ H → β ∈ H → α + β ∈ H) {f : FormalQSum K} :
    f ∈ formalQSumSubring K H hH h0 hadd ↔ Function.support f.coeff ⊆ H := Iff.rfl

/-! #### Coefficientwise Topology and Infinite Sums -/

instance instTopologicalSpaceFormalQSum : TopologicalSpace (FormalQSum K) :=
  TopologicalSpace.induced FormalQSum.coeff inferInstance

private lemma isInducing_coeff : Topology.IsInducing (FormalQSum.coeff (K := K)) := ⟨rfl⟩
private lemma isEmbedding_coeff : Topology.IsEmbedding (FormalQSum.coeff (K := K)) :=
  ⟨isInducing_coeff, fun _ _ h ↦ FormalQSum.ext h⟩
instance instT2SpaceFormalQSum : T2Space (FormalQSum K) := isEmbedding_coeff.t2Space
instance instT3SpaceFormalQSum : T3Space (FormalQSum K) := isEmbedding_coeff.t3Space

/-- For each $\delta \in \mathcal{O}_K$, coefficient extraction `f ↦ f.coeff δ` is continuous. -/
@[fun_prop] theorem continuous_coeff (δ : 𝓞 K) : Continuous (fun f : FormalQSum K ↦ f.coeff δ) :=
  (continuous_apply δ).comp isInducing_coeff.continuous

/-- Convergence in `FormalQSum K` is equivalent to coefficientwise convergence. -/
theorem tendsto_iff_forall_coeff_tendsto {ι : Type*} (f : ι → FormalQSum K) (u : Filter ι)
    (g : FormalQSum K) :
    Tendsto f u (𝓝 g) ↔ ∀ δ : 𝓞 K, Tendsto (fun i ↦ (f i).coeff δ) u (𝓝 (g.coeff δ)) :=
  isInducing_coeff.tendsto_nhds_iff.trans tendsto_pi_nhds

instance instIsTopologicalRingFormalQSum : IsTopologicalRing (FormalQSum K) where
  continuous_add := isInducing_coeff.continuous_iff.mpr (continuous_pi fun δ ↦
    ((continuous_coeff δ).comp continuous_fst).add ((continuous_coeff δ).comp continuous_snd))
  continuous_mul := isInducing_coeff.continuous_iff.mpr (continuous_pi fun γ ↦ by
    simp only [Function.comp_def, FormalQSum.mul_coeff]; fun_prop)
  continuous_neg := isInducing_coeff.continuous_iff.mpr (continuous_pi fun δ ↦
    (continuous_coeff δ).neg)

instance instContinuousSMulRealFormalQSum : ContinuousSMul ℝ (FormalQSum K) where
  continuous_smul := isInducing_coeff.continuous_iff.mpr (continuous_pi fun δ ↦
    continuous_fst.mul ((continuous_coeff δ).comp continuous_snd))

/-- An infinite sum in `FormalQSum K` converges to `g` iff each coefficient series converges to
`g.coeff δ`. -/
theorem hasSum_iff_forall_coeff {ι : Type*} {f : ι → FormalQSum K} {g : FormalQSum K} :
    HasSum f g ↔ ∀ δ : 𝓞 K, HasSum (fun i ↦ (f i).coeff δ) (g.coeff δ) := by
  simp_rw [HasSum, tendsto_iff_forall_coeff_tendsto, FormalQSum.sum_coeff]

/-- A family in `FormalQSum K` is summable iff each coefficient family is summable in
$\mathbb{R}$. -/
theorem summable_iff_forall_coeff {ι : Type*} {f : ι → FormalQSum K} :
    Summable f ↔ ∀ δ : 𝓞 K, Summable (fun i ↦ (f i).coeff δ) := by
  refine ⟨fun ⟨g, hg⟩ δ ↦ ⟨g.coeff δ, (hasSum_iff_forall_coeff.mp hg) δ⟩, fun h ↦ ?_⟩
  choose c hc using h
  refine ⟨⟨c, fun δ hδ ↦ ?_⟩, hasSum_iff_forall_coeff.mpr hc⟩
  by_contra hnot
  have hcδ := hc δ; simp_rw [fun i : ι ↦ FormalQSum.coeff_eq_zero_of_notMem hnot] at hcδ
  exact (Function.mem_support.mp hδ) (hcδ.unique hasSum_zero)

/-- The coefficient of a `tsum` in `FormalQSum K` equals the `tsum` of the coefficients. -/
theorem coeff_tsum {ι : Type*} {f : ι → FormalQSum K} (hf : Summable f) (δ : 𝓞 K) :
    (∑' i : ι, f i).coeff δ = ∑' i : ι, (f i).coeff δ :=
  ((hasSum_iff_forall_coeff.mp hf.hasSum) δ).tsum_eq.symm

/-! #### Stabilizing Infinite Products and Geometric Units -/

/-- An infinite product in `FormalQSum K` converges to `g` if every coefficient stabilizes to
`g.coeff γ` on cofinal finite subsets. -/
theorem hasProd_of_eventually_const_coeff {ι : Type*} (f : ι → FormalQSum K) (g : FormalQSum K)
    (h : ∀ γ : 𝓞 K, ∃ s₀ : Finset ι, ∀ s : Finset ι, s₀ ⊆ s →
      (∏ i ∈ s, f i).coeff γ = g.coeff γ) : HasProd f g :=
  (tendsto_iff_forall_coeff_tendsto _ _ _).mpr fun γ ↦
    let ⟨_, hs₀⟩ := h γ; tendsto_atTop_of_eventually_const hs₀

private lemma mem_traceCone_of_mem {γ α : 𝓞 K} (hγ : α ∈ totallyPosOrZero K)
    (hle : Algebra.trace ℤ (𝓞 K) α ≤ Algebra.trace ℤ (𝓞 K) γ) : α ∈ traceCone K γ := by
  classical
  rw [traceCone, Finset.mem_insert]
  rcases mem_totallyPosOrZero.mp hγ with rfl | hα
  · exact Or.inl rfl
  · refine Or.inr ((Set.Finite.mem_toFinset _).mpr ⟨hα, ?_⟩)
    rw [trace_rat_eq_trace_int_real]; exact Int.cast_le.mpr hle

private lemma mem_traceCone_of_addAntidiag {γ α : 𝓞 K} (hα : α ∈ traceCone K γ)
    {p : 𝓞 K × 𝓞 K} (hp : p ∈ addAntidiag K α) : p.2 ∈ traceCone K γ := by
  classical
  obtain ⟨hp1, hp2, hsum⟩ := mem_addAntidiag.mp hp
  rw [traceCone, Finset.mem_insert] at hα
  rcases hα with rfl | hα'
  · rw [((add_eq_zero_iff_of_mem_totallyPosOrZero hp1 hp2).mp hsum).2, traceCone]
    exact Finset.mem_insert_self 0 _
  · rw [Set.Finite.mem_toFinset] at hα'
    have hα_tr : Algebra.trace ℤ (𝓞 K) α ≤ Algebra.trace ℤ (𝓞 K) γ := by
      have hle := hα'.2; rw [trace_rat_eq_trace_int_real] at hle; exact Int.cast_le.mp hle
    have h1 := trace_int_nonneg_of_mem_totallyPosOrZero hp1
    exact mem_traceCone_of_mem hp2 (by rw [← hsum, map_add] at *; linarith)

/-- If every coefficient stabilizes along `{i | (f i).coeff γ ≠ 1.coeff γ}` being finite,
then every finite product stabilizes at each $\gamma$ on a cofinal finite subset $s_0$. -/
theorem exists_finset_prod_coeff_eq_of_finite_coeff_ne {ι : Type*} (f : ι → FormalQSum K)
    (hfin : ∀ γ : 𝓞 K, {i : ι | (f i).coeff γ ≠ (1 : FormalQSum K).coeff γ}.Finite) (γ : 𝓞 K) :
    ∃ s₀ : Finset ι, ∀ s : Finset ι, s₀ ⊆ s →
      (∏ i ∈ s, f i).coeff γ = (∏ i ∈ s₀, f i).coeff γ := by
  classical
  by_cases hγ : γ ∈ totallyPosOrZero K
  · let s₀ : Finset ι := (traceCone K γ).biUnion fun δ ↦ (hfin δ).toFinset
    refine ⟨s₀, fun s hs ↦ ?_⟩
    have hstep : ∀ t : Finset ι, Disjoint s₀ t →
        ∀ α ∈ traceCone K γ, (∏ i ∈ s₀ ∪ t, f i).coeff α = (∏ i ∈ s₀, f i).coeff α := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => intro _ _ _; simp
      | @insert a t ha ih =>
        intro hdisj α hα
        have has₀ : a ∉ s₀ := Finset.disjoint_left.mp hdisj.symm (Finset.mem_insert_self a t)
        have hfa : ∀ β ∈ traceCone K γ, (f a).coeff β = (1 : FormalQSum K).coeff β := fun β hβ ↦ by
          by_contra hne; exact has₀ (Finset.mem_biUnion.mpr ⟨β, hβ, (hfin β).mem_toFinset.mpr hne⟩)
        rw [Finset.union_insert, Finset.prod_insert (by simp [has₀, ha]), mul_comm,
          FormalQSum.mul_coeff]
        calc ∑ p ∈ addAntidiag K α, (∏ i ∈ s₀ ∪ t, f i).coeff p.1 * (f a).coeff p.2
            = ∑ p ∈ addAntidiag K α,
                (∏ i ∈ s₀ ∪ t, f i).coeff p.1 * (1 : FormalQSum K).coeff p.2 :=
              Finset.sum_congr rfl fun p hp ↦ by rw [hfa p.2 (mem_traceCone_of_addAntidiag hα hp)]
          _ = ((∏ i ∈ s₀ ∪ t, f i) * 1).coeff α := (FormalQSum.mul_coeff _ _ α).symm
          _ = (∏ i ∈ s₀, f i).coeff α := by
              rw [mul_one]; exact ih (hdisj.mono_right (Finset.subset_insert a t)) α hα
    rw [← Finset.union_sdiff_of_subset hs]
    exact hstep (s \ s₀) disjoint_sdiff_self_right γ (mem_traceCone_of_mem hγ le_rfl)
  · exact ⟨∅, fun s _ ↦ by simp [FormalQSum.coeff_eq_zero_of_notMem hγ]⟩

/-- An infinite product $\prod_{i \in \iota} f_i$ converges in `FormalQSum K` whenever for every
$\gamma \in \mathcal{O}_K$, only finitely many factors differ from $1$ at $\gamma$. -/
theorem multipliable_of_finite_coeff_ne {ι : Type*} (f : ι → FormalQSum K)
    (hfin : ∀ γ : 𝓞 K, {i : ι | (f i).coeff γ ≠ (1 : FormalQSum K).coeff γ}.Finite) :
    Multipliable f := by
  classical
  have hex := exists_finset_prod_coeff_eq_of_finite_coeff_ne f hfin
  exact ⟨⟨fun γ ↦ (∏ i ∈ (hex γ).choose, f i).coeff γ, fun γ hγ ↦ by
    by_contra hnot
    exact (Function.mem_support.mp hγ) (FormalQSum.coeff_eq_zero_of_notMem hnot)⟩,
    hasProd_of_eventually_const_coeff f _ fun γ ↦ ⟨(hex γ).choose, (hex γ).choose_spec⟩⟩

/-- If finite partial products have constant $\gamma$-coefficient $c$ on all $s \supseteq s_0$,
then $(\prod'_i f_i)_\gamma = c$. -/
theorem coeff_tprod_eq_of_eventually_const {ι : Type*} {f : ι → FormalQSum K}
    (hf : Multipliable f) {γ : 𝓞 K} {c : ℝ} {s₀ : Finset ι}
    (hc : ∀ s : Finset ι, s₀ ⊆ s → (∏ i ∈ s, f i).coeff γ = c) : (∏' i : ι, f i).coeff γ = c :=
  tendsto_nhds_unique ((tendsto_iff_forall_coeff_tendsto _ _ _).mp hf.hasProd γ)
    (tendsto_atTop_of_eventually_const hc)

/-- Multiplicativity of convergent infinite products in `FormalQSum K`. -/
theorem tprod_mul_tprod {ι : Type*} {f g : ι → FormalQSum K} (hf : Multipliable f)
    (hg : Multipliable g) : (∏' i : ι, f i) * (∏' i : ι, g i) = ∏' i : ι, (f i * g i) :=
  (hf.tprod_mul hg).symm

/-- Reindexing an infinite product in `FormalQSum K` along an equivalence. -/
theorem tprod_equiv {ι κ : Type*} (e : ι ≃ κ) (f : κ → FormalQSum K) :
    (∏' i : ι, f (e i)) = ∏' k : κ, f k := e.tprod_eq f

/-- Fubini theorem for multipliable products over `β × γ` in `FormalQSum K`. -/
theorem tprod_prod {β γ : Type*} {f : β × γ → FormalQSum K} (hf : Multipliable f)
    (hb : ∀ b : β, Multipliable fun c : γ ↦ f (b, c)) :
    (∏' p : β × γ, f p) = ∏' b : β, ∏' c : γ, f (b, c) := hf.tprod_prod' hb

/-- Fubini theorem for products over `β × γ` satisfying the finite-coefficient-deviation
condition. -/
theorem tprod_prod_of_finite_coeff_ne {β γ : Type*} (f : β × γ → FormalQSum K)
    (hfin : ∀ δ : 𝓞 K, {p : β × γ | (f p).coeff δ ≠ (1 : FormalQSum K).coeff δ}.Finite) :
    (∏' p : β × γ, f p) = ∏' b : β, ∏' c : γ, f (b, c) :=
  tprod_prod (multipliable_of_finite_coeff_ne f hfin) fun b ↦
    multipliable_of_finite_coeff_ne (fun c ↦ f (b, c)) fun δ ↦
      ((hfin δ).preimage fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2).subset fun _ h ↦ h

private lemma le_trace_int_nsmul {δ : 𝓞 K} (hδ : δ ∈ totallyPosIntegers K) (k : ℕ) :
    (k : ℤ) ≤ Algebra.trace ℤ (𝓞 K) (k • δ) := by
  have htr := one_le_trace_int_of_mem_totallyPosIntegers hδ
  rw [← natCast_zsmul, map_zsmul, smul_eq_mul]; nlinarith

private lemma nsmul_injective_of_mem_totallyPosIntegers {δ : 𝓞 K}
    (hδ : δ ∈ totallyPosIntegers K) : Function.Injective (fun k : ℕ ↦ k • δ) := by
  intro k₁ k₂ h; have htr := one_le_trace_int_of_mem_totallyPosIntegers hδ
  have htr_eq := congrArg (Algebra.trace ℤ (𝓞 K)) h
  simp_rw [← natCast_zsmul, map_zsmul, smul_eq_mul] at htr_eq
  exact Nat.cast_injective (mul_right_cancel₀ (by omega) htr_eq)

/-- Summability of the geometric series $\sum_{k \ge 0} q^{k\delta}$ in `FormalQSum K` for
$\delta \in \mathcal{O}_K^+$. -/
theorem summable_qPow_nsmul {δ : 𝓞 K} (hδ : δ ∈ totallyPosIntegers K) :
    Summable (fun k : ℕ ↦ qPow (K := K) (k • δ)) := by
  classical
  refine summable_iff_forall_coeff.mpr fun γ ↦ summable_of_ne_finset_zero
    (s := Finset.range ((Algebra.trace ℤ (𝓞 K) γ).natAbs + 1)) fun k hk ↦
      coeff_qPow_of_ne (δ := k • δ) fun heq ↦ by
        have hle := heq ▸ le_trace_int_nsmul hδ k; rw [Finset.mem_range, not_lt] at hk; omega

private lemma one_sub_qPow_mul_sum_range {δ : 𝓞 K} (hδ : δ ∈ totallyPosIntegers K) (N : ℕ) :
    (1 - qPow (K := K) δ) * ∑ k ∈ Finset.range N, qPow (K := K) (k • δ) =
      1 - qPow (K := K) (N • δ) := by
  rw [Finset.mul_sum]
  have hterm : ∀ k : ℕ, (1 - qPow (K := K) δ) * qPow (K := K) (k • δ) =
      qPow (K := K) (k • δ) - qPow (K := K) ((k + 1) • δ) := fun k ↦ by
    have hδ0 := subset_totallyPosOrZero hδ
    rw [sub_mul, one_mul, succ_nsmul, add_comm (k • δ) δ,
      qPow_add hδ0 (nsmul_mem_totallyPosOrZero k hδ0)]
  simp_rw [hterm]; rw [Finset.sum_range_sub' (fun k ↦ qPow (K := K) (k • δ)) N]; simp

/-- Geometric series identity $(1 - q^\delta) \sum_{k=0}^\infty q^{k\delta} = 1$ in
`FormalQSum K` for $\delta \in \mathcal{O}_K^+$. -/
theorem one_sub_qPow_mul_tsum {δ : 𝓞 K} (hδ : δ ∈ totallyPosIntegers K) :
    (1 - qPow (K := K) δ) * (∑' k : ℕ, qPow (K := K) (k • δ)) = 1 := by
  have hm := (summable_qPow_nsmul hδ).hasSum.mul_left (1 - qPow (K := K) δ)
  have hlim : Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.range N, (1 - qPow (K := K) δ) * qPow (k • δ)) atTop (𝓝 1) := by
    simp_rw [← Finset.mul_sum, one_sub_qPow_mul_sum_range hδ, tendsto_iff_forall_coeff_tendsto]
    exact fun γ ↦ tendsto_atTop_of_eventually_const
      (i₀ := (Algebra.trace ℤ (𝓞 K) γ).natAbs + 1) fun N hN ↦ by
        rw [FormalQSum.sub_coeff, coeff_qPow_of_ne (δ := N • δ) fun heq ↦ by
          have hle := heq ▸ le_trace_int_nsmul hδ N; omega, sub_zero]
  exact tendsto_nhds_unique hm.tendsto_sum_nat hlim

/-- For $\delta \in \mathcal{O}_K^+$, $1 - q^\delta$ is a unit in `FormalQSum K`. -/
theorem isUnit_one_sub_qPow {δ : 𝓞 K} (hδ : δ ∈ totallyPosIntegers K) :
    IsUnit (1 - qPow (K := K) δ) := isUnit_iff_exists_inv.mpr ⟨_, one_sub_qPow_mul_tsum hδ⟩

/-- Inverse identity $(1 - q^\delta)^{-1} = \sum_{k=0}^\infty q^{k\delta}$ in `FormalQSum K`. -/
theorem inv_one_sub_qPow_eq_tsum {δ : 𝓞 K} (hδ : δ ∈ totallyPosIntegers K) :
    (1 - qPow (K := K) δ)⁻¹ = ∑' k : ℕ, qPow (K := K) (k • δ) :=
  (isUnit_one_sub_qPow hδ).mul_left_cancel (by
    rw [FormalQSum.inv_def, Ring.mul_inverse_cancel _ (isUnit_one_sub_qPow hδ),
      one_sub_qPow_mul_tsum hδ])

/-- Division identity $\frac{1}{1 - q^\delta} = \sum_{k=0}^\infty q^{k\delta}$ in
`FormalQSum K`. -/
theorem one_div_one_sub_qPow_eq_tsum {δ : 𝓞 K} (hδ : δ ∈ totallyPosIntegers K) :
    (1 : FormalQSum K) / (1 - qPow (K := K) δ) = ∑' k : ℕ, qPow (K := K) (k • δ) :=
  (FormalQSum.div_eq_mul_inv _ _).trans ((one_mul _).trans (inv_one_sub_qPow_eq_tsum hδ))

/-- Finite geometric sum $\sum_{k=0}^{d-1} q^{k\delta} = \frac{1 - q^{d\delta}}{1 - q^\delta}$ in
`FormalQSum K` for $\delta \in \mathcal{O}_K^+$. -/
theorem geomSum_qPow_eq_div {δ : 𝓞 K} (hδ : δ ∈ totallyPosIntegers K) (d : ℕ) :
    ∑ k ∈ Finset.range d, qPow (K := K) (k • δ) =
      (1 - qPow (K := K) (d • δ)) / (1 - qPow (K := K) δ) := by
  rw [FormalQSum.div_eq_mul_inv, ← one_sub_qPow_mul_sum_range hδ d, mul_comm (1 - qPow δ),
    mul_assoc, FormalQSum.inv_def, Ring.mul_inverse_cancel _ (isUnit_one_sub_qPow hδ), mul_one]

/-- Multipliability of $\prod_{\delta \in H} (1 - q^\delta)$ for $H \subseteq \mathcal{O}_K^+$. -/
theorem multipliable_one_sub_qPow {H : Set (𝓞 K)} (hH : H ⊆ totallyPosIntegers K) :
    Multipliable (fun δ : H ↦ 1 - qPow (K := K) (δ : 𝓞 K)) := by
  classical
  refine multipliable_of_finite_coeff_ne _ fun γ ↦ ?_
  by_cases hγ : γ = 0
  · subst hγ
    refine Set.Finite.subset Set.finite_empty fun δ hδ ↦ ?_
    rw [Set.mem_ofPred_eq, FormalQSum.sub_coeff,
      coeff_qPow_of_ne (ne_zero_of_mem_totallyPosIntegers (hH δ.2)).symm, sub_zero] at hδ
    exact hδ rfl
  · refine ((Set.finite_singleton γ).preimage fun _ _ _ _ h ↦ Subtype.ext h).subset
        fun δ hδ ↦ ?_
    rw [Set.mem_ofPred_eq, FormalQSum.sub_coeff, FormalQSum.one_coeff_of_ne_zero hγ,
      zero_sub, ne_eq, neg_eq_zero] at hδ
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    by_contra hne; exact hδ (coeff_qPow_of_ne (Ne.symm hne))

/-- Multipliability of $\prod_{\delta \in H} \sum_{k=0}^\infty q^{k\delta}$ for
$H \subseteq \mathcal{O}_K^+$. -/
theorem multipliable_tsum_qPow {H : Set (𝓞 K)} (hH : H ⊆ totallyPosIntegers K) :
    Multipliable (fun δ : H ↦ ∑' k : ℕ, qPow (K := K) (k • (δ : 𝓞 K))) := by
  classical
  refine multipliable_of_finite_coeff_ne _ fun γ ↦ ?_
  refine ((Finset.finite_toSet (traceCone K γ)).preimage fun _ _ _ _ h ↦ Subtype.ext h).subset
    fun δ hδ ↦ ?_
  rw [Set.mem_ofPred_eq, coeff_tsum (summable_qPow_nsmul (hH δ.2)) γ] at hδ
  rw [Set.mem_preimage, Finset.mem_coe]
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hval : (∑' k : ℕ, (qPow (K := K) (k • (δ : 𝓞 K))).coeff 0) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro k hk; have h := (nsmul_injective_of_mem_totallyPosIntegers (hH δ.2)).ne hk
        rw [zero_nsmul] at h; exact coeff_qPow_of_ne h.symm
    rw [hval, FormalQSum.one_coeff_zero] at hδ; exact (hδ rfl).elim
  · rw [FormalQSum.one_coeff_of_ne_zero hγ0] at hδ
    have hex : ∃ k : ℕ, (qPow (K := K) (k • (δ : 𝓞 K))).coeff γ ≠ 0 := by
      by_contra hno; push Not at hno; simp_rw [hno, tsum_zero] at hδ; exact hδ rfl
    obtain ⟨k, hk⟩ := hex
    have hk_eq : γ = k • (δ : 𝓞 K) := by by_contra hne; exact hk (coeff_qPow_of_ne hne)
    have hk0 : k ≠ 0 := by rintro rfl; rw [zero_nsmul] at hk_eq; exact hγ0 hk_eq
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have h1 := trace_int_nonneg_of_mem_totallyPosOrZero
      (nsmul_mem_totallyPosOrZero k' (subset_totallyPosOrZero (hH δ.2)))
    exact mem_traceCone_of_mem (subset_totallyPosOrZero (hH δ.2))
      (by rw [hk_eq, succ_nsmul, add_comm, map_add]; linarith)

/-- Infinite Euler cancellation $\prod_{\delta \in H} (1 - q^\delta) \cdot
\prod_{\delta \in H} \sum_{k=0}^\infty q^{k\delta} = 1$ for $H \subseteq \mathcal{O}_K^+$. -/
theorem tprod_one_sub_qPow_mul_tprod_geom {H : Set (𝓞 K)} (hH : H ⊆ totallyPosIntegers K) :
    (∏' δ : H, (1 - qPow (K := K) (δ : 𝓞 K))) *
      (∏' δ : H, ∑' k : ℕ, qPow (K := K) (k • (δ : 𝓞 K))) = 1 := by
  rw [tprod_mul_tprod (multipliable_one_sub_qPow hH) (multipliable_tsum_qPow hH)]
  simp_rw [fun δ : H ↦ one_sub_qPow_mul_tsum (hH δ.2)]; exact tprod_one

/-- Product rewrite $\prod_{\delta \in H} \frac{1}{1 - q^\delta} =
\prod_{\delta \in H} \sum_{k=0}^\infty q^{k\delta}$ for $H \subseteq \mathcal{O}_K^+$. -/
theorem tprod_one_div_one_sub_qPow_eq_tprod_tsum {H : Set (𝓞 K)}
    (hH : H ⊆ totallyPosIntegers K) :
    (∏' δ : H, ((1 : FormalQSum K) / (1 - qPow (K := K) (δ : 𝓞 K)))) =
      ∏' δ : H, ∑' k : ℕ, qPow (K := K) (k • (δ : 𝓞 K)) :=
  tprod_congr fun δ ↦ one_div_one_sub_qPow_eq_tsum (hH δ.2)

/-- Multipliability of the base-$d$ ray product
$\prod_{k=0}^\infty \sum_{i=0}^{d-1} q^{i d^k \delta}$ in `FormalQSum K` for $d \ge 2$ and
$\delta \in \mathcal{O}_K^+$. -/
theorem multipliable_geomSum_pow_mul {d : ℕ} (hd : 2 ≤ d) {δ : 𝓞 K}
    (hδ : δ ∈ totallyPosIntegers K) :
    Multipliable (fun k : ℕ ↦ ∑ i ∈ Finset.range d, qPow (K := K) (i • ((d ^ k) • δ))) := by
  classical
  refine multipliable_of_finite_coeff_ne _ fun γ ↦ ?_
  by_cases hγ0 : γ = 0
  · subst hγ0; refine Set.Finite.subset Set.finite_empty fun k hk ↦ ?_
    rw [Set.mem_ofPred_eq, FormalQSum.sum_coeff, FormalQSum.one_coeff_zero] at hk
    exact hk (Finset.sum_eq_single 0 (fun i _ hi ↦ coeff_qPow_of_ne (by
      rw [← mul_nsmul']
      exact (ne_zero_of_mem_totallyPosIntegers (nsmul_mem_totallyPosIntegers
        (Nat.mul_pos (Nat.pos_of_ne_zero hi) (pow_pos (by omega) k)) hδ)).symm))
      (fun h0 ↦ (h0 (Finset.mem_range.mpr (by omega))).elim) |>.trans (by simp))
  · refine (Set.finite_Iio ((Algebra.trace ℤ (𝓞 K) γ).natAbs + 1)).subset fun k hk ↦ ?_
    rw [Set.mem_ofPred_eq, FormalQSum.sum_coeff, FormalQSum.one_coeff_of_ne_zero hγ0] at hk
    obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have hi0 : i ≠ 0 := fun hi0 ↦ by
      rw [hi0, zero_smul, qPow_zero] at hi_ne; exact hi_ne (FormalQSum.one_coeff_of_ne_zero hγ0)
    have heq : γ = i • ((d ^ k) • δ) := by by_contra hne; exact hi_ne (coeff_qPow_of_ne hne)
    rw [← mul_nsmul'] at heq
    have hle := heq ▸ le_trace_int_nsmul hδ (i * d ^ k)
    have hkd := Nat.lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < 2)) (Nat.pow_le_pow_left hd k)
    have hmul := Nat.le_mul_of_pos_left (d ^ k) (Nat.pos_of_ne_zero hi0)
    rw [Set.mem_Iio]; omega

/-- Base-$d$ ray product identity
$\prod_{k=0}^\infty \sum_{i=0}^{d-1} q^{i d^k \delta} = \frac{1}{1 - q^\delta}$ in
`FormalQSum K` for $d \ge 2$ and $\delta \in \mathcal{O}_K^+$. -/
theorem tprod_geomSum_pow_mul {d : ℕ} (hd : 2 ≤ d) {δ : 𝓞 K} (hδ : δ ∈ totallyPosIntegers K) :
    (∏' k : ℕ, ∑ i ∈ Finset.range d, qPow (K := K) (i • ((d ^ k) • δ))) =
      1 / (1 - qPow (K := K) δ) := by
  have hpart : ∀ N : ℕ,
      (∏ k ∈ Finset.range N, ∑ i ∈ Finset.range d, qPow (K := K) (i • ((d ^ k) • δ))) =
        ∑ m ∈ Finset.range (d ^ N), qPow (K := K) (m • δ) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, ih, Finset.sum_mul_sum]
      have hterm : ∀ m i : ℕ, qPow (K := K) (m • δ) * qPow (K := K) (i • ((d ^ N) • δ)) =
          qPow (K := K) ((m + i * d ^ N) • δ) := fun m i ↦ by
        have hδ0 := subset_totallyPosOrZero hδ
        rw [← mul_nsmul', ← qPow_add (nsmul_mem_totallyPosOrZero _ hδ0)
          (nsmul_mem_totallyPosOrZero _ hδ0), add_nsmul]
      simp_rw [hterm, ← Finset.sum_product']
      refine Finset.sum_bij (fun p _ ↦ p.1 + p.2 * d ^ N) ?_ ?_ ?_ fun _ _ ↦ rfl
      · rintro ⟨m, i⟩ hp; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_range, pow_succ]; nlinarith
      · rintro ⟨m₁, i₁⟩ hp₁ ⟨m₂, i₂⟩ hp₂ heq
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
        have hdpos : 0 < d ^ N := pow_pos (by omega) N
        exact Prod.ext
          (by simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1,
            Nat.mod_eq_of_lt hp₂.1] using congrArg (· % d ^ N) heq)
          (by simpa [Nat.add_mul_div_right _ _ hdpos, Nat.div_eq_of_lt hp₁.1,
            Nat.div_eq_of_lt hp₂.1] using congrArg (· / d ^ N) heq)
      · intro k hk; rw [Finset.mem_range, pow_succ] at hk
        have hdpos : 0 < d ^ N := pow_pos (by omega) N
        refine ⟨(k % d ^ N, k / d ^ N), Finset.mem_product.mpr ⟨Finset.mem_range.mpr
          (Nat.mod_lt _ hdpos), Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hk)⟩, ?_⟩
        rw [mul_comm (k / d ^ N), add_comm (k % d ^ N), Nat.div_add_mod]
  have hrange : Tendsto Finset.range atTop atTop := Filter.tendsto_atTop_atTop.mpr fun s ↦
    ⟨s.sup id + 1, fun _ hn _ hx ↦
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hx) hn)⟩
  have hpow : Tendsto (fun N : ℕ ↦ d ^ N) atTop atTop := Filter.tendsto_atTop_atTop.mpr fun B ↦
    ⟨B, fun n hn ↦
      hn.trans ((Nat.lt_pow_self (by omega : 1 < 2)).le.trans (Nat.pow_le_pow_left hd n))⟩
  rw [one_div_one_sub_qPow_eq_tsum hδ]
  exact tendsto_nhds_unique (((multipliable_geomSum_pow_mul hd hδ).hasProd.comp hrange).congr hpart)
    ((summable_qPow_nsmul hδ).hasSum.tendsto_sum_nat.comp hpow)

end

/-! ### Partition Generating Functions over Totally Real Number Fields (Lemma 3.2) -/

section PartitionGeneratingFunctions

/-- The formal generating function $F_H(q) = \sum_{\delta \in \mathcal{O}_K^+ \cup \{0\}}
p(H, \delta) q^\delta$ of partitions with parts in $H$. -/
noncomputable def partGenFun (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (H : Set (𝓞 K)) : FormalQSum K where
  coeff δ := (partCountSub (partsIn H) δ : ℝ)
  support_subset _ hδ := by
    by_contra hnot
    exact (Function.mem_support.mp hδ) (by simp [partCountSub_eq_zero_of_notMem hnot])

/-- The formal generating function $F_{H(\le d)}(q) = \sum_{\delta \in \mathcal{O}_K^+ \cup \{0\}}
p(H(\le d), \delta) q^\delta$ of partitions with parts in $H$ and each part appearing at most
$d$ times. -/
noncomputable def partGenFunLe (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (H : Set (𝓞 K)) (d : ℕ) : FormalQSum K where
  coeff δ := (partCountSub (partsInCountLe H d) δ : ℝ)
  support_subset _ hδ := by
    by_contra hnot
    exact (Function.mem_support.mp hδ) (by simp [partCountSub_eq_zero_of_notMem hnot])

private noncomputable def partCountPred (K : Type*) [Field K] (H : Set (𝓞 K))
    (c : ℕ → Bool) (γ : 𝓞 K) : ℕ :=
  partCountSub {μ : Partition K |
    (∀ x ∈ μ.parts, x ∈ H) ∧ ∀ x ∈ μ.parts, c (partMult μ x) = true} γ

private noncomputable def partGenFunPred (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (H : Set (𝓞 K)) (c : ℕ → Bool) : FormalQSum K where
  coeff γ := (partCountPred K H c γ : ℝ)
  support_subset _ hγ := by
    by_contra hnot
    exact (Function.mem_support.mp hγ)
      (by simp [partCountPred, partCountSub_eq_zero_of_notMem hnot])

private lemma partCountPred_eq_partCountIn {K : Type*} [Field K] (H : Set (𝓞 K)) (γ : 𝓞 K) :
    partCountSub (partsIn H) γ = partCountPred K H (fun _ ↦ true) γ :=
  partCountSub_congr fun _ _ ↦ by simp [mem_partsIn]

private lemma partCountPred_eq_partCountInLe {K : Type*} [Field K] (H : Set (𝓞 K)) (d : ℕ)
    (γ : 𝓞 K) :
    partCountSub (partsInCountLe H d) γ = partCountPred K H (fun k ↦ decide (k ≤ d)) γ :=
  partCountSub_congr fun _ _ ↦ by simp [mem_partsInCountLe]

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

@[simp] theorem partGenFun_coeff (H : Set (𝓞 K)) (δ : 𝓞 K) :
    (partGenFun K H).coeff δ = (partCountSub (partsIn H) δ : ℝ) := rfl

/-- Constant coefficient of `partGenFun K H` is `1`. -/
theorem partGenFun_coeff_zero (H : Set (𝓞 K)) : (partGenFun K H).coeff 0 = 1 := by simp

@[simp] theorem partGenFunLe_coeff (H : Set (𝓞 K)) (d : ℕ) (δ : 𝓞 K) :
    (partGenFunLe K H d).coeff δ = (partCountSub (partsInCountLe H d) δ : ℝ) := rfl

/-- Constant coefficient of `partGenFunLe K H d` is `1`. -/
theorem partGenFunLe_coeff_zero (H : Set (𝓞 K)) (d : ℕ) :
    (partGenFunLe K H d).coeff 0 = 1 := by simp

private lemma partCountPred_empty_zero (c : ℕ → Bool) : partCountPred K ∅ c 0 = 1 :=
  partCountSub_zero_of_mem (by simp [emptyPartition_parts])

private lemma partCountPred_empty_of_ne_zero (c : ℕ → Bool) {γ : 𝓞 K} (hγ : γ ≠ 0) :
    partCountPred K ∅ c γ = 0 := by
  classical
  rw [partCountPred, partCountSub_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro μ hμ ⟨hμ0, _⟩
  exact hγ (by
    rw [← mem_partitionsOf.mp hμ, Multiset.eq_zero_of_forall_notMem hμ0, Multiset.sum_zero])

private lemma partCountPred_eq_of_eq_on_traceCone {H₁ H₂ : Set (𝓞 K)} {γ : 𝓞 K}
    (h : ∀ x ∈ traceCone K γ, x ∈ H₁ ↔ x ∈ H₂) (c : ℕ → Bool) :
    partCountPred K H₁ c γ = partCountPred K H₂ c γ := by
  refine partCountSub_congr fun μ hsum ↦ and_congr_left fun _ ↦ forall₂_congr fun x hx ↦ h x ?_
  have hle : Algebra.trace ℤ (𝓞 K) x ≤ Algebra.trace ℤ (𝓞 K) γ := by
    obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem hx
    have hr0 := trace_int_nonneg_of_mem_totallyPosOrZero (multiset_sum_mem_totallyPosOrZero
      fun y hy ↦ subset_totallyPosOrZero (μ.parts_totallyPos y (hr ▸ Multiset.mem_cons_of_mem hy)))
    have htr := congrArg (Algebra.trace ℤ (𝓞 K)) (congrArg Multiset.sum hr)
    rw [hsum, Multiset.sum_cons, map_add] at htr; linarith
  exact mem_traceCone_of_mem (subset_totallyPosOrZero (μ.parts_totallyPos x hx)) hle

omit [NumberField K] [NumberField.IsTotallyReal K] in
private lemma multiset_sum_split_K [DecidableEq (𝓞 K)] {s : Multiset (𝓞 K)} {a γ : 𝓞 K}
    (hs : s.sum = γ) : (s.filter (· ≠ a)).sum + (Multiset.count a s) • a = γ := by
  have hms := congrArg Multiset.sum (multiset_eq_replicate_add_filter s a)
  rw [hs, Multiset.sum_add, Multiset.sum_replicate] at hms; rw [add_comm, ← hms]

private lemma partCountPred_insert {F : Finset (𝓞 K)} {a : 𝓞 K} (ha : a ∈ totallyPosIntegers K)
    (haF : a ∉ F) (c : ℕ → Bool) (hc0 : c 0 = true) (γ : 𝓞 K)
    [DecidablePred (fun p : 𝓞 K × 𝓞 K ↦ ∃ k : ℕ, c k = true ∧ k • a = p.2)] :
    partCountPred K (insert a (F : Set (𝓞 K))) c γ =
      ∑ p ∈ addAntidiag K γ, partCountPred K (F : Set (𝓞 K)) c p.1 *
        (if ∃ k : ℕ, c k = true ∧ k • a = p.2 then 1 else 0) := by
  classical
  let Q : Finset (𝓞 K × 𝓞 K) :=
    (addAntidiag K γ).filter fun p ↦ ∃ k : ℕ, c k = true ∧ k • a = p.2
  let T : Finset (Σ p : 𝓞 K × 𝓞 K, Partition K) :=
    Q.sigma fun p ↦ (partitionsOf K p.1).filter fun ν ↦
      (∀ x ∈ ν.parts, x ∈ (F : Set (𝓞 K))) ∧ ∀ x ∈ ν.parts, c (Multiset.count x ν.parts) = true
  have hRHS : (∑ p ∈ addAntidiag K γ, partCountPred K (F : Set (𝓞 K)) c p.1 *
      (if ∃ k : ℕ, c k = true ∧ k • a = p.2 then 1 else 0)) = T.card := by
    rw [Finset.card_sigma]; simp only [Q, Finset.sum_filter, partCountPred,
      partCountSub_eq_card_filter, Set.mem_ofPred_eq, partMult_eq_count]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp
  rw [partCountPred, partCountSub_eq_card_filter, hRHS]
  refine Finset.card_nbij'
    (fun μ ↦ ⟨((μ.parts.filter (· ≠ a)).sum, (Multiset.count a μ.parts) • a),
      ⟨μ.parts.filter (· ≠ a), fun x hx ↦
        μ.parts_totallyPos x (Multiset.mem_of_mem_filter hx)⟩⟩)
    (fun ⟨p, ν⟩ ↦ if hp : p ∈ Q then
      ⟨Multiset.replicate (Finset.mem_filter.mp hp).2.choose a + ν.parts,
        fun x hx ↦ (Multiset.mem_add.mp hx).elim
          (fun hr ↦ (Multiset.eq_of_mem_replicate hr).symm ▸ ha) (ν.parts_totallyPos x)⟩
      else emptyPartition K) ?_ ?_ ?_ ?_
  · intro μ hμ
    simp only [Finset.mem_coe, Finset.mem_filter, mem_partitionsOf, partMult_eq_count] at hμ
    simp only [T, Q, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, mem_addAntidiag,
      mem_partitionsOf]
    refine ⟨⟨⟨multiset_sum_mem_totallyPosOrZero fun x hx ↦
      subset_totallyPosOrZero (μ.parts_totallyPos x (Multiset.mem_of_mem_filter hx)),
      nsmul_mem_totallyPosOrZero _ (subset_totallyPosOrZero ha), multiset_sum_split_K hμ.1⟩,
      ⟨Multiset.count a μ.parts, count_self_of_forall hc0 hμ.2.2 a, rfl⟩⟩, trivial,
      fun x hx ↦ by obtain ⟨hxμ, hxa⟩ := Multiset.mem_filter.mp hx
                    exact (Set.mem_insert_iff.mp (hμ.2.1 x hxμ)).elim (fun h ↦ (hxa h).elim) id,
      fun x hx ↦ by obtain ⟨hxμ, hxa⟩ := Multiset.mem_filter.mp hx; simp [hxa, hμ.2.2 x hxμ]⟩
  · rintro ⟨p, ν⟩ hT
    simp only [T, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, mem_partitionsOf] at hT
    obtain ⟨hpQ, hνsum, hνF, hνc⟩ := hT
    have hspec := (Finset.mem_filter.mp hpQ).2.choose_spec
    have hpsum := (mem_addAntidiag.mp (Finset.mem_filter.mp hpQ).1).2.2
    simp only [Finset.mem_coe, Finset.mem_filter, mem_partitionsOf, partMult_eq_count,
      dite_eq_left hpQ]
    refine ⟨by rw [Multiset.sum_add, Multiset.sum_replicate, hspec.2, hνsum, add_comm, hpsum],
      fun x hx ↦ (Multiset.mem_add.mp hx).elim
        (fun hr ↦ (Multiset.eq_of_mem_replicate hr).symm ▸ Set.mem_insert a _)
        (fun hxν ↦ Set.mem_insert_of_mem a (hνF x hxν)), fun x hx ↦ ?_⟩
    have haν : a ∉ ν.parts := fun haν ↦ haF (Finset.mem_coe.mp (hνF a haν))
    by_cases hxa : x = a
    · subst hxa; simpa [multiset_count_replicate_add haν] using hspec.1
    · rw [multiset_count_ne_replicate_add hxa]
      exact hνc x ((Multiset.mem_add.mp hx).elim
        (fun hr ↦ (hxa (Multiset.eq_of_mem_replicate hr)).elim) id)
  · intro μ hμ
    simp only [Finset.mem_coe, Finset.mem_filter, mem_partitionsOf, partMult_eq_count] at hμ
    have hmemQ : ((μ.parts.filter (· ≠ a)).sum, (Multiset.count a μ.parts) • a) ∈ Q := by
      simp only [Q, Finset.mem_filter, mem_addAntidiag]
      exact ⟨⟨multiset_sum_mem_totallyPosOrZero fun x hx ↦
        subset_totallyPosOrZero (μ.parts_totallyPos x (Multiset.mem_of_mem_filter hx)),
        nsmul_mem_totallyPosOrZero _ (subset_totallyPosOrZero ha), multiset_sum_split_K hμ.1⟩,
        Multiset.count a μ.parts, count_self_of_forall hc0 hμ.2.2 a, rfl⟩
    dsimp only; rw [dite_eq_left hmemQ]
    have hk_eq := nsmul_injective_of_mem_totallyPosIntegers ha
      (Finset.mem_filter.mp hmemQ).2.choose_spec.2
    exact Partition.ext (by
      dsimp only; rw [hk_eq]; exact (multiset_eq_replicate_add_filter μ.parts a).symm)
  · rintro ⟨p, ν⟩ hT
    simp only [T, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, mem_partitionsOf] at hT
    obtain ⟨hpQ, hνsum, hνF, _⟩ := hT
    have hspec := (Finset.mem_filter.mp hpQ).2.choose_spec
    dsimp only; rw [dite_eq_left hpQ]
    have haν : a ∉ ν.parts := fun haν ↦ haF (Finset.mem_coe.mp (hνF a haν))
    have hfilt := multiset_filter_ne_replicate_add haν (Finset.mem_filter.mp hpQ).2.choose
    have hcnta := multiset_count_replicate_add haν (Finset.mem_filter.mp hpQ).2.choose
    have hp1 : ((Multiset.replicate (Finset.mem_filter.mp hpQ).2.choose a + ν.parts).filter
        (· ≠ a)).sum = p.1 := by rw [hfilt, hνsum]
    exact Sigma.ext (Prod.ext hp1 (by dsimp only; rw [hcnta, hspec.2]))
      (heq_of_eq (Partition.ext hfilt))

private lemma partGenFunPred_finset (F : Finset (𝓞 K)) (hF : ∀ δ ∈ F, δ ∈ totallyPosIntegers K)
    (c : ℕ → Bool) (hc0 : c 0 = true) :
    partGenFunPred K (F : Set (𝓞 K)) c =
      ∏ δ ∈ F, ∑' k : ℕ, (if c k = true then (1 : ℝ) else 0) • qPow (K := K) (k • δ) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine FormalQSum.ext_coeff fun γ ↦ ?_; simp only [Finset.coe_empty, Finset.prod_empty]
    by_cases hγ : γ = 0
    · subst hγ; change (partCountPred K ∅ c 0 : ℝ) = (1 : FormalQSum K).coeff 0
      rw [partCountPred_empty_zero, Nat.cast_one, FormalQSum.one_coeff_zero]
    · change (partCountPred K ∅ c γ : ℝ) = (1 : FormalQSum K).coeff γ
      rw [partCountPred_empty_of_ne_zero c hγ, Nat.cast_zero, FormalQSum.one_coeff_of_ne_zero hγ]
  | @insert a F haF ih =>
    have ha := hF a (Finset.mem_insert_self a F)
    have ih' := ih fun δ hδ ↦ hF δ (Finset.mem_insert_of_mem hδ)
    let ga : FormalQSum K := ∑' k : ℕ, (if c k = true then (1 : ℝ) else 0) • qPow (K := K) (k • a)
    have hga_sum : Summable fun k : ℕ ↦
        (if c k = true then (1 : ℝ) else 0) • qPow (K := K) (k • a) :=
      summable_iff_forall_coeff.mpr fun γ ↦ summable_of_ne_finset_zero
        (s := Finset.range ((Algebra.trace ℤ (𝓞 K) γ).natAbs + 1)) fun k hk ↦ by
          rw [FormalQSum.smul_coeff, coeff_qPow_of_ne (δ := k • a) fun heq ↦ by
            have hle := heq ▸ le_trace_int_nsmul ha k
            rw [Finset.mem_range, not_lt] at hk; omega, mul_zero]
    have hga_coeff : ∀ γ : 𝓞 K,
        ga.coeff γ = if ∃ k : ℕ, c k = true ∧ k • a = γ then 1 else 0 := fun γ ↦ by
      dsimp only [ga]; rw [coeff_tsum hga_sum γ]
      by_cases hex : ∃ k : ℕ, c k = true ∧ k • a = γ
      · obtain ⟨k, hck, rfl⟩ := hex
        rw [ite_eq_left ⟨k, hck, rfl⟩, tsum_eq_single k]
        · rw [FormalQSum.smul_coeff,
            coeff_qPow_self (nsmul_mem_totallyPosOrZero k (subset_totallyPosOrZero ha))]; simp [hck]
        · intro k' hk'
          rw [FormalQSum.smul_coeff,
            coeff_qPow_of_ne ((nsmul_injective_of_mem_totallyPosIntegers ha).ne hk'.symm), mul_zero]
      · rw [ite_eq_right hex]
        exact (tsum_congr fun k ↦ by
          by_cases hck : c k = true
          · rw [FormalQSum.smul_coeff, coeff_qPow_of_ne fun heq ↦ hex ⟨k, hck, heq.symm⟩, mul_zero]
          · rw [FormalQSum.smul_coeff, ite_eq_right hck, zero_mul]).trans tsum_zero
    rw [Finset.coe_insert, Finset.prod_insert haF, mul_comm, ← ih']
    refine FormalQSum.ext_coeff fun γ ↦ ?_
    change (partCountPred K (insert a (F : Set (𝓞 K))) c γ : ℝ) =
      (partGenFunPred K (F : Set (𝓞 K)) c * ga).coeff γ
    rw [partCountPred_insert ha haF c hc0 γ, FormalQSum.mul_coeff, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_mul, hga_coeff p.2]; split_ifs <;> simp [partGenFunPred]

private lemma partGenFunPred_eq_tprod {H : Set (𝓞 K)} (hH : H ⊆ totallyPosIntegers K)
    (c : ℕ → Bool) (hc0 : c 0 = true) :
    partGenFunPred K H c =
      ∏' δ : H, ∑' k : ℕ, (if c k = true then (1 : ℝ) else 0) • qPow (K := K) (k • (δ : 𝓞 K)) := by
  classical
  refine (hasProd_of_eventually_const_coeff _ (partGenFunPred K H c) fun γ ↦ ?_).tprod_eq.symm
  refine ⟨(traceCone K γ).subtype (· ∈ H), fun F hF₀F ↦ ?_⟩
  let F' : Finset (𝓞 K) := F.image Subtype.val
  have hF'_sub : (F' : Set (𝓞 K)) ⊆ H := fun _ hx ↦ by
    obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact δ.2
  rw [← Finset.prod_image (f := fun δ : 𝓞 K ↦
      ∑' k : ℕ, (if c k = true then (1 : ℝ) else 0) • qPow (K := K) (k • δ))
      (fun _ _ _ _ h ↦ Subtype.ext h),
    ← partGenFunPred_finset F' (fun _ hx ↦ hH (hF'_sub hx)) c hc0]
  exact congrArg Nat.cast (partCountPred_eq_of_eq_on_traceCone (fun x hx ↦
    ⟨fun hxF' ↦ hF'_sub hxF', fun hxH ↦ Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨x, hxH⟩, hF₀F (Finset.mem_subtype.mpr hx), rfl⟩)⟩) c)

/-- **Unrestricted Partition Generating Function**: for $H \subseteq \mathcal{O}_K^+$,
$$F_H(q) = \prod_{\delta \in H} \frac{1}{1 - q^\delta} =
\prod_{\delta \in H} \sum_{k=0}^\infty q^{k\delta}$$
in `FormalQSum K`. -/
theorem partGenFun_eq_tprod {H : Set (𝓞 K)} (hH : H ⊆ totallyPosIntegers K) :
    partGenFun K H = ∏' δ : H, ((1 : FormalQSum K) / (1 - qPow (K := K) (δ : 𝓞 K))) := by
  rw [show partGenFun K H = partGenFunPred K H (fun _ ↦ true) from FormalQSum.ext_coeff fun _ ↦ by
    simp [partGenFun, partGenFunPred, partCountPred_eq_partCountIn],
    partGenFunPred_eq_tprod hH _ rfl]
  exact tprod_congr fun δ ↦ by
    simp_rw [ite_true, one_smul]; exact (one_div_one_sub_qPow_eq_tsum (hH δ.2)).symm

/-- **Bounded-Multiplicity Partition Generating Function (Sum Form)**: for
$H \subseteq \mathcal{O}_K^+$ and $d \in \mathbb{N}$,
$$F_{H(\le d)}(q) = \prod_{\delta \in H} \sum_{k=0}^d q^{k\delta}$$
in `FormalQSum K`. -/
theorem partGenFunLe_eq_tprod_geomSum {H : Set (𝓞 K)} (hH : H ⊆ totallyPosIntegers K) (d : ℕ) :
    partGenFunLe K H d =
      ∏' δ : H, ∑ k ∈ Finset.range (d + 1), qPow (K := K) (k • (δ : 𝓞 K)) := by
  rw [show partGenFunLe K H d = partGenFunPred K H (fun k ↦ decide (k ≤ d)) from
    FormalQSum.ext_coeff fun _ ↦ by
      simp [partGenFunLe, partGenFunPred, partCountPred_eq_partCountInLe],
    partGenFunPred_eq_tprod hH _ (by simp)]
  refine tprod_congr fun δ ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (d + 1))]
  · exact Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range, Nat.lt_succ_iff] at hk; simp [hk]
  · intro k hk; rw [Finset.mem_range, Nat.lt_succ_iff] at hk; simp [hk]

/-- **Bounded-Multiplicity Partition Generating Function (Quotient Form)**: for
$H \subseteq \mathcal{O}_K^+$ and $d \in \mathbb{N}$,
$$F_{H(\le d)}(q) = \prod_{\delta \in H} \frac{1 - q^{(d+1)\delta}}{1 - q^\delta}$$
in `FormalQSum K`. -/
theorem partGenFunLe_eq_tprod_div {H : Set (𝓞 K)} (hH : H ⊆ totallyPosIntegers K) (d : ℕ) :
    partGenFunLe K H d =
      ∏' δ : H, ((1 - qPow (K := K) ((d + 1) • (δ : 𝓞 K))) / (1 - qPow (K := K) (δ : 𝓞 K))) :=
  (partGenFunLe_eq_tprod_geomSum hH d).trans
    (tprod_congr fun δ ↦ geomSum_qPow_eq_div (hH δ.2) (d + 1))

end PartitionGeneratingFunctions

end Papers.arxiv_2311_18515
