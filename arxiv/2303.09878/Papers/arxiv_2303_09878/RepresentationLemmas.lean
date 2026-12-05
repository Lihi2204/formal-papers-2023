module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Z. Kiss and Csaba Sándor,
   "Unique representations of integers by linear forms", arXiv:2303.09878,
   https://arxiv.org/abs/2303.09878, Journal of Combinatorial Theory, Series A (2025),
   doi:10.1016/j.jcta.2025.106007. Original paper copyright (c) 2023-2025 Sándor Z. Kiss and
   Csaba Sándor, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09878.FinsuppBridges

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Fin

/-!
# Mixed-Radix Representation and Collision Lemmas

Foundational representation, vanishing, and collision lemmas for Sándor Z. Kiss and Csaba Sándor,
*"Unique representations of integers by linear forms"*
([arXiv:2303.09878](https://arxiv.org/abs/2303.09878)): mixed-radix direct-sum bijections for
$S + T$, finitely supported unique representations and strict upper bounds for $(\Lambda_b, A_b)$,
exact truncated representation counts $R_{A,\underline{\lambda}}(n) \in \{1, 0\}$, the subset-sum
collision criterion $R_{S,\underline{\mu}}(N) \ge 2$, and reusable collision, cancellation, and
threshold-dichotomy lemmas for `IsUniqueFinsuppRep`.

## Main declarations

* `Papers.arxiv_2303_09878.existsUnique_mem_exponentSFin_add_exponentTFin_pred`,
  `Papers.arxiv_2303_09878.existsUnique_mem_exponentSFin_add_exponentTFin`.
* `Papers.arxiv_2303_09878.existsUnique_finsupp_coeffSetFin_digitSetFin_pred`,
  `Papers.arxiv_2303_09878.finsupp_sum_lt_of_coeffSetFin_digitSetFin_pred`,
  `Papers.arxiv_2303_09878.existsUnique_finsupp_coeffSetFin_digitSetFin`,
  `Papers.arxiv_2303_09878.finsupp_sum_lt_of_coeffSetFin_digitSetFin`.
* `Papers.arxiv_2303_09878.linearRepCount_digitSetFin_pred_of_one_le`,
  `Papers.arxiv_2303_09878.linearRepCount_digitSetFin_pred`,
  `Papers.arxiv_2303_09878.linearRepCount_digitSetFin_of_one_le`,
  `Papers.arxiv_2303_09878.linearRepCount_digitSetFin`,
  `Papers.arxiv_2303_09878.exists_two_le_linearRepCount_of_subsum_eq`.
* `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.zero_mem`,
  `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.one_le_of_mem_left`,
  `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.eq_of_sum_eq`,
  `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.eq_single_of_sum_eq_mul`,
  `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.eq_of_mul_eq_mul`,
  `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.one_mem_left`,
  `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.one_mem_right`,
  `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.not_mem_inter_of_one_lt`,
  `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.ne_univ_of_exists_ne_left`,
  `Papers.arxiv_2303_09878.IsUniqueFinsuppRep.mem_union_and_not_mem_inter_of_threshold`.

## Source correspondence

Section 2 (`main.tex`, lines 189–260, 289–298, 378–385, 506–528, 587–610) of `arXiv:2303.09878`:
* Mixed-radix $S + T$ bijection (`main.tex`, lines 208–226) and base-$\lambda$ expansion
  (`main.tex`, lines 226–239): `existsUnique_mem_exponentSFin_add_exponentTFin*`,
  `existsUnique_finsupp_coeffSetFin_digitSetFin*`,
  `finsupp_sum_lt_of_coeffSetFin_digitSetFin*`.
* Lemma 2.1(i)–(ii) (`main.tex`, lines 193–204) and Lemma 2.2 (`main.tex`, lines 243–259):
  `linearRepCount_digitSetFin*`, `exists_two_le_linearRepCount_of_subsum_eq`.
* Initial elements, multiplicative collisions, and stage-endpoint dichotomy (`main.tex`,
  lines 289–298, 378–385, 506–528, 587–610): `IsUniqueFinsuppRep` API.

## Formalization Notes

* In Lemma 2.1(ii) (`main.tex`, lines 194, 200–203), $v_k$ (`v (k - 1)` in 0-based indexing)
  appears in $A_\lambda(u_1, v_1, \dots, u_k, v_k)$ and $V_k$ without being listed in the lemma
  header; per $v_i \in \mathbb{Z}^+$ (`main.tex`, line 99), `1 ≤ v (k - 1)` is included in
  `linearRepCount_digitSetFin` (and relaxed to `1 ≤ u r`, `1 ≤ v r` in
  `linearRepCount_digitSetFin_of_one_le`).
* In Lemma 2.2 (`main.tex`, lines 243–251), strict monotonicity $\mu_1 < \dots < \mu_r$ is unused
  in the proof and omitted from `exists_two_le_linearRepCount_of_subsum_eq`.
-/

public section

namespace Papers.arxiv_2303_09878

/-! ### 1. Mixed-radix direct-sum bijections for `exponentSFin` and `exponentTFin` -/

private lemma mem_exponentSFin_succ_iff {u v : ℕ → ℕ} {k s : ℕ} :
    s ∈ exponentSFin u v (k + 1) ↔
      ∃ s₀ ∈ exponentSFin u v k, ∃ q < u k,
        s = s₀ + q * (partialProd u k * partialProd v k) := by
  rw [mem_exponentSFin_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl⟩
    rw [Fin.sum_univ_castSucc]
    exact ⟨_, mem_exponentSFin_iff.mpr ⟨fun h ↦ i h.castSucc, fun h ↦ hi h.castSucc, rfl⟩,
      i (Fin.last k), hi (Fin.last k), by simp only [Fin.val_castSucc, Fin.val_last]⟩
  · rintro ⟨s₀, hs₀, q, hq, rfl⟩
    obtain ⟨i₀, hi₀, rfl⟩ := mem_exponentSFin_iff.mp hs₀
    refine ⟨Fin.snoc i₀ q, fun h ↦ Fin.lastCases
      (by simpa only [Fin.snoc_last, Fin.val_last] using hq)
      (fun r ↦ by simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hi₀ r) h, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]

private lemma mem_exponentTFin_succ_iff {u v : ℕ → ℕ} {k t : ℕ} :
    t ∈ exponentTFin u v (k + 1) ↔
      ∃ t₀ ∈ exponentTFin u v k, ∃ q < v k,
        t = t₀ + q * (partialProd u (k + 1) * partialProd v k) := by
  rw [mem_exponentTFin_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, rfl⟩
    rw [Fin.sum_univ_castSucc]
    exact ⟨_, mem_exponentTFin_iff.mpr ⟨fun h ↦ j h.castSucc, fun h ↦ hj h.castSucc, rfl⟩,
      j (Fin.last k), hj (Fin.last k), by simp only [Fin.val_castSucc, Fin.val_last]⟩
  · rintro ⟨t₀, ht₀, q, hq, rfl⟩
    obtain ⟨j₀, hj₀, rfl⟩ := mem_exponentTFin_iff.mp ht₀
    refine ⟨Fin.snoc j₀ q, fun h ↦ Fin.lastCases
      (by simpa only [Fin.snoc_last, Fin.val_last] using hq)
      (fun r ↦ by simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hj₀ r) h, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]

private lemma directSum_step_left {A B C : Set ℕ} {M d : ℕ}
    (hC : ∀ c, c ∈ C ↔ ∃ a ∈ A, ∃ q < d, c = a + q * M)
    (hAB_lt : ∀ a ∈ A, ∀ b ∈ B, a + b < M)
    (hAB_uniq : ∀ r < M, ∃! ab : ℕ × ℕ, ab.1 ∈ A ∧ ab.2 ∈ B ∧ ab.1 + ab.2 = r) :
    (∀ c ∈ C, ∀ b ∈ B, c + b < M * d) ∧
      ∀ m < M * d, ∃! cb : ℕ × ℕ, cb.1 ∈ C ∧ cb.2 ∈ B ∧ cb.1 + cb.2 = m := by
  refine ⟨fun c hc b hb ↦ ?_, fun m hm ↦ ?_⟩
  · obtain ⟨a, ha, q, hq, rfl⟩ := (hC c).mp hc
    have hab := hAB_lt a ha b hb; have hle := Nat.mul_le_mul_left M hq; linarith
  · have hM : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm
    obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀, hab₀⟩, huniq₀⟩ := hAB_uniq (m % M) (Nat.mod_lt m hM)
    refine ⟨(a₀ + (m / M) * M, b₀),
      ⟨(hC _).mpr ⟨a₀, ha₀, m / M, Nat.div_lt_of_lt_mul hm, rfl⟩, hb₀,
        by have := Nat.div_add_mod m M; linarith⟩, ?_⟩
    rintro ⟨c, b⟩ ⟨hc, hb, hcb⟩
    obtain ⟨a, ha, q, -, rfl⟩ := (hC c).mp hc
    have hab_lt : a + b < M := hAB_lt a ha b hb
    have heq_m : (a + b) + q * M = m := by linarith
    have hmod : a + b = m % M := by
      rw [← heq_m, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hab_lt]
    have hdiv : q = m / M := by
      rw [← heq_m, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hab_lt, zero_add]
    rcases Prod.mk.inj (huniq₀ (a, b) ⟨ha, hb, hmod⟩) with ⟨rfl, rfl⟩; rw [hdiv]

private lemma directSum_step_right {A B C : Set ℕ} {M d : ℕ}
    (hC : ∀ c, c ∈ C ↔ ∃ b ∈ B, ∃ q < d, c = b + q * M)
    (hAB_lt : ∀ a ∈ A, ∀ b ∈ B, a + b < M)
    (hAB_uniq : ∀ r < M, ∃! ab : ℕ × ℕ, ab.1 ∈ A ∧ ab.2 ∈ B ∧ ab.1 + ab.2 = r) :
    (∀ a ∈ A, ∀ c ∈ C, a + c < M * d) ∧
      ∀ m < M * d, ∃! ac : ℕ × ℕ, ac.1 ∈ A ∧ ac.2 ∈ C ∧ ac.1 + ac.2 = m := by
  have hsym := directSum_step_left hC (fun b hb a ha ↦ add_comm b a ▸ hAB_lt a ha b hb)
    fun r hr ↦ by
      obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀, hab₀⟩, huniq₀⟩ := hAB_uniq r hr
      exact ⟨(b₀, a₀), ⟨hb₀, ha₀, add_comm b₀ a₀ ▸ hab₀⟩, fun ⟨b, a⟩ ⟨hb, ha, hba⟩ ↦ by
        rcases Prod.mk.inj (huniq₀ (a, b) ⟨ha, hb, add_comm a b ▸ hba⟩) with ⟨rfl, rfl⟩; rfl⟩
  refine ⟨fun a ha c hc ↦ add_comm a c ▸ hsym.1 c hc a ha, fun m hm ↦ ?_⟩
  obtain ⟨⟨c₀, a₀⟩, ⟨hc₀, ha₀, hca₀⟩, huniq⟩ := hsym.2 m hm
  exact ⟨(a₀, c₀), ⟨ha₀, hc₀, add_comm a₀ c₀ ▸ hca₀⟩, fun ⟨a, c⟩ ⟨ha, hc, hac⟩ ↦ by
    rcases Prod.mk.inj (huniq (c, a) ⟨hc, ha, add_comm c a ▸ hac⟩) with ⟨rfl, rfl⟩; rfl⟩

private lemma exponentSFin_exponentTFin_combined (u v : ℕ → ℕ) (k : ℕ) :
    (∀ s ∈ exponentSFin u v k, ∀ t ∈ exponentTFin u v k,
        s + t < partialProd u k * partialProd v k) ∧
      ∀ m < partialProd u k * partialProd v k,
        ∃! st : ℕ × ℕ,
          st.1 ∈ exponentSFin u v k ∧ st.2 ∈ exponentTFin u v k ∧ st.1 + st.2 = m := by
  induction k with
  | zero =>
    simp only [exponentSFin_zero, exponentTFin_zero, partialProd_zero, mul_one,
      Set.mem_singleton_iff]
    refine ⟨by rintro _ rfl _ rfl; omega, fun m hm ↦ ?_⟩
    obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
    exact ⟨(0, 0), ⟨rfl, rfl, rfl⟩, by rintro ⟨s, t⟩ ⟨rfl, rfl, -⟩; rfl⟩
  | succ k ih =>
    have hpred := directSum_step_left (d := u k) (fun _ ↦ mem_exponentSFin_succ_iff) ih.1 ih.2
    rw [mul_right_comm, ← partialProd_succ u k] at hpred
    have hfull := directSum_step_right (d := v k) (fun _ ↦ mem_exponentTFin_succ_iff)
      hpred.1 hpred.2
    rwa [mul_assoc, ← partialProd_succ v k] at hfull

private lemma exponentSFin_pred_combined (u v : ℕ → ℕ) (k : ℕ) :
    (∀ s ∈ exponentSFin u v (k + 1), ∀ t ∈ exponentTFin u v k,
        s + t < partialProd u (k + 1) * partialProd v k) ∧
      ∀ m < partialProd u (k + 1) * partialProd v k,
        ∃! st : ℕ × ℕ,
          st.1 ∈ exponentSFin u v (k + 1) ∧ st.2 ∈ exponentTFin u v k ∧ st.1 + st.2 = m := by
  have ih := exponentSFin_exponentTFin_combined u v k
  have hpred := directSum_step_left (d := u k) (fun _ ↦ mem_exponentSFin_succ_iff) ih.1 ih.2
  rwa [partialProd_succ, mul_right_comm]

/-- When `1 ≤ k`, `1 ≤ u r` for `r < k`, and `1 ≤ v r` for `r < k - 1`, every
`m < partialProd u k * partialProd v (k - 1)` decomposes uniquely as `s + t` with
`s ∈ exponentSFin u v k` and `t ∈ exponentTFin u v (k - 1)`. -/
theorem existsUnique_mem_exponentSFin_add_exponentTFin_pred {u v : ℕ → ℕ} {k m : ℕ}
    (hk : 1 ≤ k) (hu : ∀ r < k, 1 ≤ u r) (hv : ∀ r < k - 1, 1 ≤ v r)
    (hm : m < partialProd u k * partialProd v (k - 1)) :
    ∃! st : ℕ × ℕ,
      st.1 ∈ exponentSFin u v k ∧ st.2 ∈ exponentTFin u v (k - 1) ∧ st.1 + st.2 = m := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ k₀ =>
    rcases eq_or_ne m 0 with rfl | _
    · exact ⟨(0, 0), ⟨zero_mem_exponentSFin hu, zero_mem_exponentTFin hv, rfl⟩,
        fun ⟨s, t⟩ ⟨_, _, hst⟩ ↦ Prod.ext (by omega) (by omega)⟩
    · exact (exponentSFin_pred_combined u v k₀).2 m (by simpa only [Nat.add_sub_cancel] using hm)

/-- When `1 ≤ u r` and `1 ≤ v r` for `r < k`, every `m < partialProd u k * partialProd v k`
decomposes uniquely as `s + t` with `s ∈ exponentSFin u v k` and `t ∈ exponentTFin u v k`. -/
theorem existsUnique_mem_exponentSFin_add_exponentTFin {u v : ℕ → ℕ} {k m : ℕ}
    (hu : ∀ r < k, 1 ≤ u r) (hv : ∀ r < k, 1 ≤ v r)
    (hm : m < partialProd u k * partialProd v k) :
    ∃! st : ℕ × ℕ,
      st.1 ∈ exponentSFin u v k ∧ st.2 ∈ exponentTFin u v k ∧ st.1 + st.2 = m := by
  rcases eq_or_ne m 0 with rfl | _
  · exact ⟨(0, 0), ⟨zero_mem_exponentSFin hu, zero_mem_exponentTFin hv, rfl⟩,
      fun ⟨s, t⟩ ⟨_, _, hst⟩ ↦ Prod.ext (by omega) (by omega)⟩
  · exact (exponentSFin_exponentTFin_combined u v k).2 m hm

/-! ### 2. `Finsupp` unique representation and upper-bound vanishing -/

private lemma sum_range_digits_lt_pow {b M : ℕ} {δ : ℕ → ℕ} (hδ : ∀ m < M, δ m < b) :
    ∑ m ∈ Finset.range M, δ m * b ^ m < b ^ M := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hlt := ih fun m hm ↦ hδ m (Nat.lt_succ_of_lt hm)
    have hk : (δ k + 1) * b ^ k ≤ b * b ^ k := Nat.mul_le_mul_right _ (hδ k (Nat.lt_succ_self k))
    linarith

private lemma eq_sum_finset_of_mem_digitSums {b : ℕ} (hb : 2 ≤ b) {F : Finset ℕ}
    {a : ℕ} (ha : a ∈ digitSums b (↑F : Set ℕ)) :
    a = ∑ t ∈ F, ((a / b ^ t) % b) * b ^ t := by
  obtain ⟨δ, hδ, ha_eq⟩ := (mem_digitSums_finset_iff hb).mp ha
  refine ha_eq.trans (Finset.sum_congr rfl fun t ht ↦ ?_)
  have hmod := finset_sum_div_pow_mod (by omega) hδ t
  simp only [ht, ↓reduceIte, ← ha_eq] at hmod
  rw [hmod]

private lemma finsupp_sum_eq_range_of_directSum {b M : ℕ} (hb : 2 ≤ b) {S T : Set ℕ}
    (hS_fin : S.Finite) (hT_fin : T.Finite)
    (hST_lt : ∀ s ∈ S, ∀ t ∈ T, s + t < M)
    (hST_uniq : ∀ m < M, ∃! st : ℕ × ℕ, st.1 ∈ S ∧ st.2 ∈ T ∧ st.1 + st.2 = m)
    {f : ℕ →₀ ℕ} (hsupp : (↑f.support : Set ℕ) ⊆ (fun s ↦ b ^ s) '' S)
    (hval : ∀ μ ∈ f.support, f μ ∈ digitSums b T) :
    ∃ δ : ℕ → ℕ, (∀ m < M, δ m < b) ∧
      (∀ s ∈ S, ∀ t ∈ T, δ (s + t) = (f (b ^ s) / b ^ t) % b) ∧
      f.sum (fun μ c ↦ μ * c) = ∑ m ∈ Finset.range M, δ m * b ^ m := by
  classical
  let pairOf : ℕ → ℕ × ℕ := fun m ↦ if hm : m < M then Classical.choose (hST_uniq m hm) else (0, 0)
  have hpair_spec : ∀ m (hm : m < M),
      (pairOf m).1 ∈ S ∧ (pairOf m).2 ∈ T ∧ (pairOf m).1 + (pairOf m).2 = m := fun m hm ↦ by
    simpa only [pairOf, hm, ↓reduceDIte] using (Classical.choose_spec (hST_uniq m hm)).1
  have hpair_eq : ∀ s ∈ S, ∀ t ∈ T, pairOf (s + t) = (s, t) := fun s hs t ht ↦ by
    have hlt : s + t < M := hST_lt s hs t ht
    simpa only [pairOf, hlt, ↓reduceDIte] using
      ((Classical.choose_spec (hST_uniq (s + t) hlt)).2 (s, t) ⟨hs, ht, rfl⟩).symm
  let δ : ℕ → ℕ := fun m ↦ (f (b ^ (pairOf m).1) / b ^ (pairOf m).2) % b
  refine ⟨δ, fun _ _ ↦ Nat.mod_lt _ (by omega), fun s hs t ht ↦ by simp [δ, hpair_eq s hs t ht],
    ?_⟩
  have hsupp_img : f.support ⊆ hS_fin.toFinset.image (fun s ↦ b ^ s) := fun μ hμ ↦ by
    obtain ⟨s, hsS, rfl⟩ := hsupp hμ
    exact Finset.mem_image.mpr ⟨s, hS_fin.mem_toFinset.mpr hsS, rfl⟩
  rw [Finsupp.sum_of_support_subset f hsupp_img _ (fun _ _ ↦ mul_zero _),
    Finset.sum_image fun _ _ _ _ hpow ↦ Nat.pow_right_injective hb hpow]
  have hexpand : ∀ s ∈ hS_fin.toFinset,
      b ^ s * f (b ^ s) = ∑ t ∈ hT_fin.toFinset, δ (s + t) * b ^ (s + t) := fun s hs ↦ by
    have hsS : s ∈ S := hS_fin.mem_toFinset.mp hs
    have hf_mem : f (b ^ s) ∈ digitSums b (↑hT_fin.toFinset : Set ℕ) := by
      rw [hT_fin.coe_toFinset]
      by_cases hmem : b ^ s ∈ f.support
      · exact hval (b ^ s) hmem
      · rw [Finsupp.notMem_support_iff.mp hmem]; exact zero_mem_digitSums (by omega)
    rw [eq_sum_finset_of_mem_digitSums hb hf_mem, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [δ, hpair_eq s hsS t (hT_fin.mem_toFinset.mp ht), pow_add]
    ring
  rw [Finset.sum_congr rfl hexpand, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ p.1 + p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact Finset.mem_range.mpr (hST_lt p.1 (hS_fin.mem_toFinset.mp hp1)
      p.2 (hT_fin.mem_toFinset.mp hp2))
  · intro p hp q hq heq
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    exact (hpair_eq p.1 (hS_fin.mem_toFinset.mp hp1) p.2 (hT_fin.mem_toFinset.mp hp2)).symm.trans
      (heq ▸ hpair_eq q.1 (hS_fin.mem_toFinset.mp hq1) q.2 (hT_fin.mem_toFinset.mp hq2))
  · intro m hm
    obtain ⟨hmS, hmT, hmsum⟩ := hpair_spec m (Finset.mem_range.mp hm)
    exact ⟨pairOf m, Finset.mem_product.mpr
      ⟨hS_fin.mem_toFinset.mpr hmS, hT_fin.mem_toFinset.mpr hmT⟩, hmsum⟩

private lemma existsUnique_finsupp_of_directSum {b M n : ℕ} (hb : 2 ≤ b) {S T : Set ℕ}
    (hS_fin : S.Finite) (hT_fin : T.Finite)
    (hST_lt : ∀ s ∈ S, ∀ t ∈ T, s + t < M)
    (hST_uniq : ∀ m < M, ∃! st : ℕ × ℕ, st.1 ∈ S ∧ st.2 ∈ T ∧ st.1 + st.2 = m)
    (hn : n < b ^ M) :
    ∃! f : ℕ →₀ ℕ,
      (↑f.support : Set ℕ) ⊆ (fun s ↦ b ^ s) '' S ∧
        (∀ μ ∈ f.support, f μ ∈ digitSums b T) ∧
        f.sum (fun μ c ↦ μ * c) = n := by
  classical
  let a : ℕ → ℕ := fun s ↦ ∑ t ∈ hT_fin.toFinset, ((n / b ^ (s + t)) % b) * b ^ t
  have ha_mem : ∀ s, a s ∈ digitSums b T := fun s ↦ by
    rw [← hT_fin.coe_toFinset, mem_digitSums_finset_iff hb]
    exact ⟨fun t ↦ (n / b ^ (s + t)) % b, fun _ _ ↦ Nat.mod_lt _ (by omega), rfl⟩
  let emb : ℕ ↪ ℕ := ⟨fun s ↦ b ^ s, Nat.pow_right_injective hb⟩
  let g : ℕ →₀ ℕ := Finsupp.onFinset hS_fin.toFinset (fun s ↦ if s ∈ S then a s else 0)
    (fun s hs ↦ by by_contra hnot; simp [hS_fin.mem_toFinset.not.mp hnot] at hs)
  let f₀ : ℕ →₀ ℕ := Finsupp.embDomain emb g
  have hf₀_apply : ∀ s ∈ S, f₀ (b ^ s) = a s := fun s hs ↦
    (Finsupp.embDomain_apply_self emb g s).trans (by simp [g, hs])
  have hf₀_supp : (↑f₀.support : Set ℕ) ⊆ (fun s ↦ b ^ s) '' S := fun μ hμ ↦ by
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hμ
    have hrange : μ ∈ Set.range emb := by
      by_contra hnot; exact hμ (Finsupp.embDomain_of_notMem_range _ _ _ hnot)
    obtain ⟨s, rfl⟩ := hrange
    have hgs : g s ≠ 0 := by rwa [Finsupp.embDomain_apply_self emb g s] at hμ
    have hsS : s ∈ S := by by_contra hnot; simp [g, hnot] at hgs
    exact ⟨s, hsS, rfl⟩
  have hf₀_val : ∀ μ ∈ f₀.support, f₀ μ ∈ digitSums b T := fun μ hμ ↦ by
    obtain ⟨s, hsS, rfl⟩ := hf₀_supp hμ; rw [hf₀_apply s hsS]; exact ha_mem s
  obtain ⟨δ₀, -, hδ₀_st, hf₀_sum⟩ :=
    finsupp_sum_eq_range_of_directSum hb hS_fin hT_fin hST_lt hST_uniq hf₀_supp hf₀_val
  have hn_mem : n ∈ digitSums b (↑(Finset.range M) : Set ℕ) :=
    (mem_digitSums_iff_forall_mod_eq_zero hb).mpr fun t ht ↦ by
      rw [Finset.mem_coe, Finset.mem_range, not_lt] at ht
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) ht)), Nat.zero_mod]
  have hf₀_sum_eq : f₀.sum (fun μ c ↦ μ * c) = n := by
    rw [hf₀_sum, eq_sum_finset_of_mem_digitSums hb hn_mem]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨⟨s, t⟩, ⟨hs, ht, rfl⟩, -⟩ := hST_uniq m (Finset.mem_range.mp hm)
    rw [hδ₀_st s hs t ht, hf₀_apply s hs]
    have hmod := finset_sum_div_pow_mod (b := b) (F := hT_fin.toFinset) (by omega)
      (fun t' _ ↦ Nat.mod_lt (n / b ^ (s + t')) (by omega)) t
    simpa only [a, hT_fin.mem_toFinset.mpr ht, ↓reduceIte] using congrArg (· * b ^ (s + t)) hmod
  refine ⟨f₀, ⟨hf₀_supp, hf₀_val, hf₀_sum_eq⟩, fun f ⟨hf_supp, hf_val, hf_sum⟩ ↦ ?_⟩
  obtain ⟨δ, hδ_lt, hδ_st, hsum_eq⟩ :=
    finsupp_sum_eq_range_of_directSum hb hS_fin hT_fin hST_lt hST_uniq hf_supp hf_val
  ext μ; by_cases hμ : μ ∈ (fun s ↦ b ^ s) '' S
  · obtain ⟨s, hsS, rfl⟩ := hμ
    have hf_mem : f (b ^ s) ∈ digitSums b (↑hT_fin.toFinset : Set ℕ) := by
      rw [hT_fin.coe_toFinset]; by_cases hmem : b ^ s ∈ f.support
      · exact hf_val (b ^ s) hmem
      · rw [Finsupp.notMem_support_iff.mp hmem]; exact zero_mem_digitSums (by omega)
    rw [eq_sum_finset_of_mem_digitSums hb hf_mem, hf₀_apply s hsS]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htT : t ∈ T := hT_fin.mem_toFinset.mp ht
    have hm_mem : s + t ∈ Finset.range M := Finset.mem_range.mpr (hST_lt s hsS t htT)
    have hmod := finset_sum_div_pow_mod (by omega) (fun m hm ↦ hδ_lt m (Finset.mem_range.mp hm))
      (s + t)
    simp only [hm_mem, ↓reduceIte, ← hsum_eq, hf_sum, hδ_st s hsS t htT] at hmod; rw [hmod]
  · rw [Finsupp.notMem_support_iff.mp fun hm ↦ hμ (hf_supp hm),
      Finsupp.notMem_support_iff.mp fun hm ↦ hμ (hf₀_supp hm)]

/-- Under `2 ≤ b`, `1 ≤ k`, `1 ≤ u r` for `r < k`, and `1 ≤ v r` for `r < k - 1`, every
`n < b ^ (partialProd u k * partialProd v (k - 1))` admits a unique finitely supported
representation over `coeffSetFin b u v k` with nonzero digits in `digitSetFin b u v (k - 1)`. -/
theorem existsUnique_finsupp_coeffSetFin_digitSetFin_pred {b k n : ℕ} {u v : ℕ → ℕ}
    (hb : 2 ≤ b) (hk : 1 ≤ k) (hu : ∀ r < k, 1 ≤ u r) (hv : ∀ r < k - 1, 1 ≤ v r)
    (hn : n < b ^ (partialProd u k * partialProd v (k - 1))) :
    ∃! f : ℕ →₀ ℕ,
      (↑f.support : Set ℕ) ⊆ coeffSetFin b u v k ∧
        (∀ μ ∈ f.support, f μ ∈ digitSetFin b u v (k - 1)) ∧
        f.sum (fun μ c ↦ μ * c) = n := by
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [coeffSetFin_def, digitSetFin_def]
  exact existsUnique_finsupp_of_directSum hb (exponentSFin_finite u v (k₀ + 1))
    (exponentTFin_finite u v _) (fun _ hs _ ht ↦ (exponentSFin_pred_combined u v k₀).1 _ hs _ ht)
    (fun _ hm ↦ existsUnique_mem_exponentSFin_add_exponentTFin_pred hk hu hv hm) hn

/-- Under `2 ≤ b`, `1 ≤ k`, `1 ≤ u r` for `r < k`, and `1 ≤ v r` for `r < k - 1`, any `f : ℕ →₀ ℕ`
supported in `coeffSetFin b u v k` with nonzero values in `digitSetFin b u v (k - 1)` has weighted
sum strictly below `b ^ (partialProd u k * partialProd v (k - 1))`. -/
theorem finsupp_sum_lt_of_coeffSetFin_digitSetFin_pred {b k : ℕ} {u v : ℕ → ℕ}
    (hb : 2 ≤ b) (hk : 1 ≤ k) (hu : ∀ r < k, 1 ≤ u r) (hv : ∀ r < k - 1, 1 ≤ v r)
    {f : ℕ →₀ ℕ} (hsupp : (↑f.support : Set ℕ) ⊆ coeffSetFin b u v k)
    (hval : ∀ μ ∈ f.support, f μ ∈ digitSetFin b u v (k - 1)) :
    f.sum (fun μ c ↦ μ * c) < b ^ (partialProd u k * partialProd v (k - 1)) := by
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [coeffSetFin_def] at hsupp
  simp_rw [digitSetFin_def] at hval
  obtain ⟨δ, hδ_lt, -, hsum⟩ := finsupp_sum_eq_range_of_directSum hb
    (exponentSFin_finite u v (k₀ + 1)) (exponentTFin_finite u v _)
    (fun _ hs _ ht ↦ (exponentSFin_pred_combined u v k₀).1 _ hs _ ht)
    (fun _ hm ↦ existsUnique_mem_exponentSFin_add_exponentTFin_pred hk hu hv hm) hsupp hval
  exact hsum ▸ sum_range_digits_lt_pow hδ_lt

/-- Under `2 ≤ b` and `1 ≤ u r`, `1 ≤ v r` for `r < k`, every
`n < b ^ (partialProd u k * partialProd v k)` admits a unique finitely supported representation
over `coeffSetFin b u v k` with nonzero digits in `digitSetFin b u v k`. -/
theorem existsUnique_finsupp_coeffSetFin_digitSetFin {b k n : ℕ} {u v : ℕ → ℕ}
    (hb : 2 ≤ b) (hu : ∀ r < k, 1 ≤ u r) (hv : ∀ r < k, 1 ≤ v r)
    (hn : n < b ^ (partialProd u k * partialProd v k)) :
    ∃! f : ℕ →₀ ℕ,
      (↑f.support : Set ℕ) ⊆ coeffSetFin b u v k ∧
        (∀ μ ∈ f.support, f μ ∈ digitSetFin b u v k) ∧
        f.sum (fun μ c ↦ μ * c) = n := by
  rw [coeffSetFin_def, digitSetFin_def]
  exact existsUnique_finsupp_of_directSum hb (exponentSFin_finite u v k)
    (exponentTFin_finite u v k)
    (fun _ hs _ ht ↦ (exponentSFin_exponentTFin_combined u v k).1 _ hs _ ht)
    (fun _ hm ↦ existsUnique_mem_exponentSFin_add_exponentTFin hu hv hm) hn

/-- Under `2 ≤ b` and `1 ≤ u r`, `1 ≤ v r` for `r < k`, any `f : ℕ →₀ ℕ` supported in
`coeffSetFin b u v k` with nonzero values in `digitSetFin b u v k` has weighted sum strictly below
`b ^ (partialProd u k * partialProd v k)`. -/
theorem finsupp_sum_lt_of_coeffSetFin_digitSetFin {b k : ℕ} {u v : ℕ → ℕ}
    (hb : 2 ≤ b) (hu : ∀ r < k, 1 ≤ u r) (hv : ∀ r < k, 1 ≤ v r)
    {f : ℕ →₀ ℕ} (hsupp : (↑f.support : Set ℕ) ⊆ coeffSetFin b u v k)
    (hval : ∀ μ ∈ f.support, f μ ∈ digitSetFin b u v k) :
    f.sum (fun μ c ↦ μ * c) < b ^ (partialProd u k * partialProd v k) := by
  rw [coeffSetFin_def] at hsupp
  simp_rw [digitSetFin_def] at hval
  obtain ⟨δ, hδ_lt, -, hsum⟩ := finsupp_sum_eq_range_of_directSum hb (exponentSFin_finite u v k)
    (exponentTFin_finite u v k)
    (fun _ hs _ ht ↦ (exponentSFin_exponentTFin_combined u v k).1 _ hs _ ht)
    (fun _ hm ↦ existsUnique_mem_exponentSFin_add_exponentTFin hu hv hm) hsupp hval
  exact hsum ▸ sum_range_digits_lt_pow hδ_lt

/-! ### 3. Exact `linearRepCount` evaluations at truncated stages -/

private lemma linearRepCount_stage_of_finsupp {A Λ : Set ℕ} {m B : ℕ} {lam : Fin m → ℕ}
    (h0 : 0 ∈ A) (hΛ_pos : ∀ μ ∈ Λ, 1 ≤ μ)
    (hlam_mono : StrictMono lam) (hlam_range : Set.range lam = Λ)
    (huniq : ∀ n < B, ∃! f : ℕ →₀ ℕ,
      (↑f.support : Set ℕ) ⊆ Λ ∧ (∀ μ ∈ f.support, f μ ∈ A) ∧ f.sum (fun μ c ↦ μ * c) = n)
    (hlt : ∀ f : ℕ →₀ ℕ, (↑f.support : Set ℕ) ⊆ Λ → (∀ μ ∈ f.support, f μ ∈ A) →
      f.sum (fun μ c ↦ μ * c) < B) :
    (∀ n < B, linearRepCount A lam n = 1) ∧
      (∀ n, B ≤ n → linearRepCount A lam n = 0) := by
  let emb : Fin m ↪ ℕ := ⟨lam, hlam_mono.injective⟩
  have hlam_pos : ∀ i, 1 ≤ lam i := fun i ↦ hΛ_pos (lam i) (hlam_range ▸ Set.mem_range_self i)
  let toFinsupp : (Fin m → ℕ) → (ℕ →₀ ℕ) :=
    fun a ↦ Finsupp.embDomain emb (Finsupp.equivFunOnFinite.symm a)
  have hto_apply : ∀ (a : Fin m → ℕ) (i : Fin m), toFinsupp a (lam i) = a i := fun a i ↦ by
    simpa [toFinsupp, emb] using
      Finsupp.embDomain_apply_self emb (Finsupp.equivFunOnFinite.symm a) i
  have hto_supp : ∀ a : Fin m → ℕ, (↑(toFinsupp a).support : Set ℕ) ⊆ Λ := fun a μ hμ ↦ by
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hμ
    rw [← hlam_range]; by_contra hnot; exact hμ (Finsupp.embDomain_of_notMem_range _ _ _ hnot)
  have hto_val : ∀ a : Fin m → ℕ, (∀ i, a i ∈ A) →
      ∀ μ ∈ (toFinsupp a).support, toFinsupp a μ ∈ A := fun a ha μ hμ ↦ by
    obtain ⟨i, rfl⟩ := hlam_range.symm ▸ hto_supp a hμ; rw [hto_apply a i]; exact ha i
  have hto_sum : ∀ a : Fin m → ℕ,
      (toFinsupp a).sum (fun μ c ↦ μ * c) = ∑ i : Fin m, lam i * a i := fun a ↦ by
    dsimp only [toFinsupp]; rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]; rfl
  have hto_leftInv : ∀ {f : ℕ →₀ ℕ}, (↑f.support : Set ℕ) ⊆ Λ →
      toFinsupp (fun i ↦ f (lam i)) = f := fun {f} hfsupp ↦ by
    ext μ; by_cases hμ : μ ∈ Set.range lam
    · obtain ⟨i, rfl⟩ := hμ; exact hto_apply _ i
    · dsimp only [toFinsupp]; rw [Finsupp.embDomain_of_notMem_range _ _ _ hμ]; by_contra hne
      exact hμ (hlam_range.symm ▸ hfsupp (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [linearRepCount_eq_one_iff hlam_pos]
    obtain ⟨f₀, ⟨hf₀_supp, hf₀_val, hf₀_sum⟩, hf₀_uniq⟩ := huniq n hn
    refine ⟨fun i ↦ f₀ (lam i), ⟨fun i ↦ ?_, ?_⟩, fun a ⟨haA, hasum⟩ ↦ ?_⟩
    · dsimp only; by_cases hi : lam i ∈ f₀.support
      · exact hf₀_val (lam i) hi
      · rw [Finsupp.notMem_support_iff.mp hi]; exact h0
    · rw [← hto_sum, hto_leftInv hf₀_supp, hf₀_sum]
    · have heq := hf₀_uniq (toFinsupp a) ⟨hto_supp a, hto_val a haA, (hto_sum a).trans hasum⟩
      exact funext fun i ↦ (hto_apply a i).symm.trans (by rw [heq])
  · rw [linearRepCount_eq_zero_iff_forall hlam_pos]
    intro a haA
    have hsum_lt := hlt (toFinsupp a) (hto_supp a) (hto_val a haA)
    rw [hto_sum a] at hsum_lt; omega

/-- Under `2 ≤ b`, `1 ≤ k`, `1 ≤ u r` for `r < k`, and `1 ≤ v r` for `r < k - 1`, if `lam` is a
strictly increasing enumeration of `coeffSetFin b u v k`, then
`linearRepCount (digitSetFin b u v (k - 1)) lam n` is `1` below
`b ^ (partialProd u k * partialProd v (k - 1))` and `0` from that threshold onward. -/
theorem linearRepCount_digitSetFin_pred_of_one_le {b k m : ℕ} {u v : ℕ → ℕ} {lam : Fin m → ℕ}
    (hb : 2 ≤ b) (hk : 1 ≤ k) (hu : ∀ r < k, 1 ≤ u r) (hv : ∀ r < k - 1, 1 ≤ v r)
    (hlam_mono : StrictMono lam) (hlam_range : Set.range lam = coeffSetFin b u v k) :
    (∀ n < b ^ (partialProd u k * partialProd v (k - 1)),
      linearRepCount (digitSetFin b u v (k - 1)) lam n = 1) ∧
    (∀ n, b ^ (partialProd u k * partialProd v (k - 1)) ≤ n →
      linearRepCount (digitSetFin b u v (k - 1)) lam n = 0) :=
  linearRepCount_stage_of_finsupp
    (digitSetFin_def b u v (k - 1) ▸ zero_mem_digitSums (by omega))
    (fun _ hμ ↦ pos_of_mem_coeffSetFin (by omega) hμ) hlam_mono hlam_range
    (fun _ hn ↦ existsUnique_finsupp_coeffSetFin_digitSetFin_pred hb hk hu hv hn)
    (fun _ hfs hfv ↦ finsupp_sum_lt_of_coeffSetFin_digitSetFin_pred hb hk hu hv hfs hfv)

/-- Under `2 ≤ b`, `1 ≤ k`, `2 ≤ u r` and `2 ≤ v r` for `r < k - 1`, and `1 ≤ u (k - 1)`, if `lam`
is a strictly increasing enumeration of `coeffSetFin b u v k`, then
`linearRepCount (digitSetFin b u v (k - 1)) lam n` is `1` below
`b ^ (partialProd u k * partialProd v (k - 1))` and `0` from that threshold onward. -/
theorem linearRepCount_digitSetFin_pred {b k m : ℕ} {u v : ℕ → ℕ} {lam : Fin m → ℕ}
    (hb : 2 ≤ b) (hk : 1 ≤ k) (hu : ∀ r < k - 1, 2 ≤ u r) (hv : ∀ r < k - 1, 2 ≤ v r)
    (huk : 1 ≤ u (k - 1)) (hlam_mono : StrictMono lam)
    (hlam_range : Set.range lam = coeffSetFin b u v k) :
    (∀ n < b ^ (partialProd u k * partialProd v (k - 1)),
      linearRepCount (digitSetFin b u v (k - 1)) lam n = 1) ∧
    (∀ n, b ^ (partialProd u k * partialProd v (k - 1)) ≤ n →
      linearRepCount (digitSetFin b u v (k - 1)) lam n = 0) := by
  refine linearRepCount_digitSetFin_pred_of_one_le hb hk (fun r hr ↦ ?_)
    (fun r hr ↦ le_trans (by decide) (hv r hr)) hlam_mono hlam_range
  by_cases hr' : r < k - 1
  · exact le_trans (by decide) (hu r hr')
  · exact (show r = k - 1 by omega) ▸ huk

/-- Under `2 ≤ b` and `1 ≤ u r`, `1 ≤ v r` for `r < k`, if `lam` is a strictly increasing
enumeration of `coeffSetFin b u v k`, then `linearRepCount (digitSetFin b u v k) lam n` is `1`
below `b ^ (partialProd u k * partialProd v k)` and `0` from that threshold onward. -/
theorem linearRepCount_digitSetFin_of_one_le {b k m : ℕ} {u v : ℕ → ℕ} {lam : Fin m → ℕ}
    (hb : 2 ≤ b) (hu : ∀ r < k, 1 ≤ u r) (hv : ∀ r < k, 1 ≤ v r)
    (hlam_mono : StrictMono lam) (hlam_range : Set.range lam = coeffSetFin b u v k) :
    (∀ n < b ^ (partialProd u k * partialProd v k),
      linearRepCount (digitSetFin b u v k) lam n = 1) ∧
    (∀ n, b ^ (partialProd u k * partialProd v k) ≤ n →
      linearRepCount (digitSetFin b u v k) lam n = 0) :=
  linearRepCount_stage_of_finsupp
    (digitSetFin_def b u v k ▸ zero_mem_digitSums (by omega))
    (fun _ hμ ↦ pos_of_mem_coeffSetFin (by omega) hμ) hlam_mono hlam_range
    (fun _ hn ↦ existsUnique_finsupp_coeffSetFin_digitSetFin hb hu hv hn)
    (fun _ hfs hfv ↦ finsupp_sum_lt_of_coeffSetFin_digitSetFin hb hu hv hfs hfv)

/-- Under `2 ≤ b`, `1 ≤ k`, `2 ≤ u r` and `2 ≤ v r` for `r < k - 1`, `1 ≤ u (k - 1)`, and
`1 ≤ v (k - 1)`, if `lam` is a strictly increasing enumeration of `coeffSetFin b u v k`, then
`linearRepCount (digitSetFin b u v k) lam n` is `1` below
`b ^ (partialProd u k * partialProd v k)` and `0` from that threshold onward. -/
theorem linearRepCount_digitSetFin {b k m : ℕ} {u v : ℕ → ℕ} {lam : Fin m → ℕ}
    (hb : 2 ≤ b) (hk : 1 ≤ k) (hu : ∀ r < k - 1, 2 ≤ u r) (hv : ∀ r < k - 1, 2 ≤ v r)
    (huk : 1 ≤ u (k - 1)) (hvk : 1 ≤ v (k - 1)) (hlam_mono : StrictMono lam)
    (hlam_range : Set.range lam = coeffSetFin b u v k) :
    (∀ n < b ^ (partialProd u k * partialProd v k),
      linearRepCount (digitSetFin b u v k) lam n = 1) ∧
    (∀ n, b ^ (partialProd u k * partialProd v k) ≤ n →
      linearRepCount (digitSetFin b u v k) lam n = 0) := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ k₀ =>
    simp only [Nat.add_sub_cancel] at hu hv huk hvk
    refine linearRepCount_digitSetFin_of_one_le hb (fun r hr ↦ ?_) (fun r hr ↦ ?_)
      hlam_mono hlam_range
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · exact le_trans (by decide) (hu r hlt)
      · exact huk
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · exact le_trans (by decide) (hv r hlt)
      · exact hvk

/-! ### 4. Subset-sum collision criterion for `linearRepCount` -/

/-- If `0 ∈ S`, all weights `mu i` are positive, and two distinct index subsets
`I, J : Finset (Fin r)` admit nonzero entries in `S` with equal `mu`-weighted sums, then some
`N : ℕ` satisfies `2 ≤ linearRepCount S mu N`. -/
theorem exists_two_le_linearRepCount_of_subsum_eq {S : Set ℕ} (h0 : 0 ∈ S) {r : ℕ}
    {mu : Fin r → ℕ} (hmu_pos : ∀ i, 1 ≤ mu i) {I J : Finset (Fin r)} (hIJ : I ≠ J)
    {sI sJ : Fin r → ℕ} (hsI_mem : ∀ i ∈ I, sI i ∈ S) (hsI_ne : ∀ i ∈ I, sI i ≠ 0)
    (hsJ_mem : ∀ j ∈ J, sJ j ∈ S) (hsJ_ne : ∀ j ∈ J, sJ j ≠ 0)
    (hsum : ∑ i ∈ I, mu i * sI i = ∑ j ∈ J, mu j * sJ j) :
    ∃ N : ℕ, 2 ≤ linearRepCount S mu N := by
  classical
  have hmem : ∀ (K : Finset (Fin r)) (sK : Fin r → ℕ), (∀ k ∈ K, sK k ∈ S) →
      (fun k ↦ if k ∈ K then sK k else 0) ∈ linearRepSet S mu (∑ k ∈ K, mu k * sK k) := by
    intro K sK hsK
    rw [mem_linearRepSet_iff]
    refine ⟨fun k ↦ by by_cases hk : k ∈ K <;> simp [hk, h0, hsK], ?_⟩
    rw [← Finset.sum_subset (Finset.subset_univ K)]
    · exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    · intro k _ hk; simp [hk]
  refine ⟨∑ i ∈ I, mu i * sI i, (two_le_linearRepCount_iff hmu_pos).mpr
    ⟨_, _, hmem I sI hsI_mem, hsum ▸ hmem J sJ hsJ_mem, fun hab ↦ hIJ (Finset.ext fun x ↦ ?_)⟩⟩
  refine ⟨fun hxI ↦ by_contra fun hxJ ↦ ?_, fun hxJ ↦ by_contra fun hxI ↦ ?_⟩
  · have hx_eq := congrFun hab x; simp only [hxI, hxJ, ↓reduceIte] at hx_eq
    exact hsI_ne x hxI hx_eq
  · have hx_eq := congrFun hab x; simp only [hxI, hxJ, ↓reduceIte] at hx_eq
    exact hsJ_ne x hxJ hx_eq.symm

/-! ### 5. Collision and threshold consequences of `IsUniqueFinsuppRep` -/

/-- If `IsUniqueFinsuppRep Λ A` holds, then `0 ∈ A`. -/
theorem IsUniqueFinsuppRep.zero_mem {Λ A : Set ℕ} (h : IsUniqueFinsuppRep Λ A) : 0 ∈ A :=
  (isUniqueFinsuppRep_iff.mp h).1

/-- If `IsUniqueFinsuppRep Λ A` holds, every element `μ ∈ Λ` satisfies `1 ≤ μ`. -/
theorem IsUniqueFinsuppRep.one_le_of_mem_left {Λ A : Set ℕ} (h : IsUniqueFinsuppRep Λ A)
    {μ : ℕ} (hμ : μ ∈ Λ) : 1 ≤ μ :=
  (isUniqueFinsuppRep_iff.mp h).2.1 μ hμ

/-- Under `IsUniqueFinsuppRep Λ A`, any two finitely supported functions `f, g : ℕ →₀ ℕ` with
supports in `Λ`, nonzero values in `A`, and equal weighted sums are equal. -/
theorem IsUniqueFinsuppRep.eq_of_sum_eq {Λ A : Set ℕ} (h : IsUniqueFinsuppRep Λ A)
    {f g : ℕ →₀ ℕ} (hf_supp : (↑f.support : Set ℕ) ⊆ Λ) (hf_val : ∀ μ ∈ f.support, f μ ∈ A)
    (hg_supp : (↑g.support : Set ℕ) ⊆ Λ) (hg_val : ∀ μ ∈ g.support, g μ ∈ A)
    (hsum : f.sum (fun μ c ↦ μ * c) = g.sum (fun μ c ↦ μ * c)) :
    f = g := by
  obtain ⟨f₀, -, huniq⟩ := (isUniqueFinsuppRep_iff.mp h).2.2 (g.sum (fun μ c ↦ μ * c))
  exact (huniq f ⟨hf_supp, hf_val, hsum⟩).trans (huniq g ⟨hg_supp, hg_val, rfl⟩).symm

private lemma single_valid {Λ A : Set ℕ} {μ₀ a₀ : ℕ}
    (hμ₀ : μ₀ ∈ Λ) (ha₀ : a₀ ∈ A) (ha₀_ne : a₀ ≠ 0) :
    (↑(Finsupp.single μ₀ a₀).support : Set ℕ) ⊆ Λ ∧
      (∀ μ ∈ (Finsupp.single μ₀ a₀).support, Finsupp.single μ₀ a₀ μ ∈ A) ∧
      (Finsupp.single μ₀ a₀).sum (fun μ c ↦ μ * c) = μ₀ * a₀ := by
  have hsupp : (Finsupp.single μ₀ a₀).support = {μ₀} := Finsupp.support_single μ₀ ha₀_ne
  refine ⟨?_, fun μ hμ ↦ ?_, ?_⟩
  · rw [hsupp, Finset.coe_singleton, Set.singleton_subset_iff]; exact hμ₀
  · rw [hsupp, Finset.mem_singleton] at hμ; subst hμ; simpa only [Finsupp.single_eq_same] using ha₀
  · rw [Finsupp.sum, hsupp, Finset.sum_singleton, Finsupp.single_eq_same]

/-- Under `IsUniqueFinsuppRep Λ A`, if a valid `(Λ, A)`-supported function `f` has weighted sum
`μ₀ * a₀` with `μ₀ ∈ Λ`, `a₀ ∈ A`, and `a₀ ≠ 0`, then `f = Finsupp.single μ₀ a₀`. -/
theorem IsUniqueFinsuppRep.eq_single_of_sum_eq_mul {Λ A : Set ℕ} (h : IsUniqueFinsuppRep Λ A)
    {f : ℕ →₀ ℕ} (hf_supp : (↑f.support : Set ℕ) ⊆ Λ) (hf_val : ∀ μ ∈ f.support, f μ ∈ A)
    {μ₀ a₀ : ℕ} (hμ₀ : μ₀ ∈ Λ) (ha₀ : a₀ ∈ A) (ha₀_ne : a₀ ≠ 0)
    (hsum : f.sum (fun μ c ↦ μ * c) = μ₀ * a₀) :
    f = Finsupp.single μ₀ a₀ := by
  obtain ⟨hs_supp, hs_val, hs_sum⟩ := single_valid hμ₀ ha₀ ha₀_ne
  exact h.eq_of_sum_eq hf_supp hf_val hs_supp hs_val (hsum.trans hs_sum.symm)

/-- Multiplicative cancellation under `IsUniqueFinsuppRep Λ A`: if `μ₁, μ₂ ∈ Λ` and nonzero
`a₁, a₂ ∈ A` satisfy `μ₁ * a₁ = μ₂ * a₂`, then `μ₁ = μ₂` and `a₁ = a₂`. -/
theorem IsUniqueFinsuppRep.eq_of_mul_eq_mul {Λ A : Set ℕ} (h : IsUniqueFinsuppRep Λ A)
    {μ₁ μ₂ a₁ a₂ : ℕ} (hμ₁ : μ₁ ∈ Λ) (hμ₂ : μ₂ ∈ Λ) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (ha₁_ne : a₁ ≠ 0) (ha₂_ne : a₂ ≠ 0) (hmul : μ₁ * a₁ = μ₂ * a₂) :
    μ₁ = μ₂ ∧ a₁ = a₂ := by
  obtain ⟨hs₁_supp, hs₁_val, hs₁_sum⟩ := single_valid hμ₁ ha₁ ha₁_ne
  have heq := h.eq_single_of_sum_eq_mul hs₁_supp hs₁_val hμ₂ ha₂ ha₂_ne (hs₁_sum.trans hmul)
  have hmem : μ₁ ∈ (Finsupp.single μ₂ a₂).support := by
    rw [← heq, Finsupp.support_single μ₁ ha₁_ne]; exact Finset.mem_singleton_self μ₁
  obtain rfl : μ₁ = μ₂ := Finset.mem_singleton.mp (Finsupp.support_single μ₂ ha₂_ne ▸ hmem)
  exact ⟨rfl, by simpa only [Finsupp.single_eq_same] using DFunLike.congr_fun heq μ₁⟩

private lemma one_mem_left_and_right_of_isUniqueFinsuppRep {Λ A : Set ℕ}
    (h : IsUniqueFinsuppRep Λ A) : 1 ∈ Λ ∧ 1 ∈ A := by
  obtain ⟨f, ⟨hf_supp, hf_val, hf_sum⟩, -⟩ := (isUniqueFinsuppRep_iff.mp h).2.2 1
  have hne : f.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    simp [Finsupp.support_eq_empty.mp hemp] at hf_sum
  obtain ⟨μ₀, hμ₀⟩ := hne
  have hle : μ₀ * f μ₀ ≤ 1 :=
    hf_sum ▸ Finset.single_le_sum (f := fun ν ↦ ν * f ν) (fun _ _ ↦ Nat.zero_le _) hμ₀
  have hmul : μ₀ * f μ₀ = 1 := le_antisymm hle (Nat.mul_pos
    (h.one_le_of_mem_left (hf_supp hμ₀)) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hμ₀)))
  exact ⟨Nat.eq_one_of_mul_eq_one_right hmul ▸ hf_supp hμ₀,
    Nat.eq_one_of_mul_eq_one_left hmul ▸ hf_val μ₀ hμ₀⟩

/-- If `IsUniqueFinsuppRep Λ A` holds, then `1 ∈ Λ`. -/
theorem IsUniqueFinsuppRep.one_mem_left {Λ A : Set ℕ} (h : IsUniqueFinsuppRep Λ A) : 1 ∈ Λ :=
  (one_mem_left_and_right_of_isUniqueFinsuppRep h).1

/-- If `IsUniqueFinsuppRep Λ A` holds, then `1 ∈ A`. -/
theorem IsUniqueFinsuppRep.one_mem_right {Λ A : Set ℕ} (h : IsUniqueFinsuppRep Λ A) : 1 ∈ A :=
  (one_mem_left_and_right_of_isUniqueFinsuppRep h).2

/-- Under `IsUniqueFinsuppRep Λ A`, no integer `x > 1` can belong to both `Λ` and `A`. -/
theorem IsUniqueFinsuppRep.not_mem_inter_of_one_lt {Λ A : Set ℕ} (h : IsUniqueFinsuppRep Λ A)
    {x : ℕ} (hx : 1 < x) : ¬ (x ∈ Λ ∧ x ∈ A) := by
  rintro ⟨hxΛ, hxA⟩
  have heq := h.eq_of_mul_eq_mul h.one_mem_left hxΛ hxA h.one_mem_right
    (by omega) one_ne_zero (by rw [one_mul, mul_one])
  omega

/-- Under `IsUniqueFinsuppRep Λ A`, if `Λ` contains at least two distinct elements, then `A` is a
proper subset of `ℕ`. -/
theorem IsUniqueFinsuppRep.ne_univ_of_exists_ne_left {Λ A : Set ℕ} (h : IsUniqueFinsuppRep Λ A)
    (hΛ : ∃ μ₁ ∈ Λ, ∃ μ₂ ∈ Λ, μ₁ ≠ μ₂) : A ≠ Set.univ := fun hA ↦ by
  obtain ⟨μ₁, hμ₁, μ₂, hμ₂, hne⟩ := hΛ
  have := h.one_le_of_mem_left hμ₁; have := h.one_le_of_mem_left hμ₂
  exact hne (h.eq_of_mul_eq_mul hμ₁ hμ₂ (hA ▸ Set.mem_univ μ₂) (hA ▸ Set.mem_univ μ₁)
    (by omega) (by omega) (mul_comm μ₁ μ₂)).1

/-- Threshold dichotomy for `IsUniqueFinsuppRep Λ A`: if `1 < M`, `Λ ∩ Set.Iio M = Λ₀`,
`A ∩ Set.Iio M = A₀`, and every `(Λ₀, A₀)`-supported function has weighted sum strictly below
`M`, then `M` belongs to `A ∪ Λ` and not to `A ∩ Λ`. -/
theorem IsUniqueFinsuppRep.mem_union_and_not_mem_inter_of_threshold {Λ A Λ₀ A₀ : Set ℕ}
    (h : IsUniqueFinsuppRep Λ A) {M : ℕ} (hM : 1 < M)
    (hΛ₀ : Λ ∩ Set.Iio M = Λ₀) (hA₀ : A ∩ Set.Iio M = A₀)
    (hlt : ∀ f : ℕ →₀ ℕ, (↑f.support : Set ℕ) ⊆ Λ₀ →
      (∀ μ ∈ f.support, f μ ∈ A₀) → f.sum (fun μ c ↦ μ * c) < M) :
    M ∈ A ∪ Λ ∧ M ∉ A ∩ Λ := by
  refine ⟨?_, fun ⟨hMA, hMΛ⟩ ↦ h.not_mem_inter_of_one_lt hM ⟨hMΛ, hMA⟩⟩
  obtain ⟨f, ⟨hf_supp, hf_val, hf_sum⟩, -⟩ := (isUniqueFinsuppRep_iff.mp h).2.2 M
  have hterm_le : ∀ μ ∈ f.support, μ * f μ ≤ M := fun μ hμ ↦
    hf_sum ▸ Finset.single_le_sum (f := fun ν ↦ ν * f ν) (fun _ _ ↦ Nat.zero_le _) hμ
  by_contra hnot
  have hsub_Λ₀ : (↑f.support : Set ℕ) ⊆ Λ₀ := fun μ hμ ↦ hΛ₀ ▸ ⟨hf_supp hμ, Set.mem_Iio.mpr <|
    by_contra fun hge ↦ by
      have ha_pos : 1 ≤ f μ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hμ)
      have hμ_eq : μ = M := le_antisymm
        (le_trans (Nat.le_mul_of_pos_right μ ha_pos) (hterm_le μ hμ)) (Nat.not_lt.mp hge)
      exact hnot (Or.inr (hμ_eq ▸ hf_supp hμ))⟩
  have hsub_A₀ : ∀ μ ∈ f.support, f μ ∈ A₀ := fun μ hμ ↦ hA₀ ▸ ⟨hf_val μ hμ, Set.mem_Iio.mpr <|
    by_contra fun hge ↦ by
      have hμ_pos : 1 ≤ μ := h.one_le_of_mem_left (hf_supp hμ)
      have ha_eq : f μ = M := le_antisymm
        (le_trans (Nat.le_mul_of_pos_left (f μ) hμ_pos) (hterm_le μ hμ)) (Nat.not_lt.mp hge)
      exact hnot (Or.inl (ha_eq ▸ hf_val μ hμ))⟩
  exact (ne_of_lt (hlt f hsub_Λ₀ hsub_A₀)) hf_sum

end Papers.arxiv_2303_09878

end
