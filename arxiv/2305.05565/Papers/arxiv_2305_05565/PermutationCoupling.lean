module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Arpino, Daniil Dmitriev, Nicolo
   Grometto, "Greedy Heuristics and Linear Relaxations for the Random Hitting Set Problem",
   arXiv:2305.05565 (v1), https://arxiv.org/abs/2305.05565v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05565.GreedyDefs
public import Papers.arxiv_2305_05565.ProgramBounds

import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Permutation Prefix Coupling and `J`-Copy De-Randomization

Probabilistic reduction machinery from `BlockGreedy` to `Greedy` for the Bernoulli random
hitting-set problem:
- **Uniform permutation prefix-block probability**: the event `prefixMatchSet A K`, its exact
  product probability identity under `uniformPermMeasure n`, the universal lower bound
  `exp (-2 * K) ≤ (uniformPermMeasure n).real (prefixMatchSet A K)` for `1 ≤ K` and `4 * K ≤ n`,
  and the one-copy dominance bound `measureReal_valBGr_ge_valGr`.
- **`J`-copy de-randomization engine**: product-measure amplification over
  `(bernoulliMatrixMeasure m n p).prod (Measure.pi fun _ : Fin J ↦ uniformPermMeasure n)` bounding
  `(bernoulliMatrixMeasure m n p).real {A | B < valGr A}` in terms of single-permutation
  `BlockGreedy` tail bounds (`measureReal_valGr_gt_le_of_valBGr`).

## Main declarations

- `Papers.arxiv_2305_05565.prefixMatchSet`,
  `Papers.arxiv_2305_05565.measureReal_prefixMatchSet_eq_prod`,
  `Papers.arxiv_2305_05565.exp_neg_two_mul_le_measureReal_prefixMatchSet`,
  `Papers.arxiv_2305_05565.measureReal_valBGr_ge_valGr`
- `Papers.arxiv_2305_05565.measureReal_forall_valBGr_lt_valGr_le`,
  `Papers.arxiv_2305_05565.measureReal_valGr_gt_le_of_valBGr`

## Source correspondence

- `arXiv:2305.05565v1`, Section 5.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

/-! ### Section 1: Uniform Permutation Prefix-Block Probability -/

section PrefixMatchProbability

variable {m n : ℕ}

/-- Prefix-matching permutation event `M_g`: at every greedy step `s < min (greedySteps A) K`,
the selected column `(greedyTrace A)[s]` lies in `⋃_{r ≤ s} B_r(π)`. -/
def prefixMatchSet (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {π | ∀ (s : ℕ) (hs : s < (greedyTrace A).length), s < K →
    (greedyTrace A)[s] ∈ (Finset.range (s + 1)).biUnion (blockOfPerm n K π)}

theorem prefixMatchSet_def (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ) :
    prefixMatchSet A K = {π | ∀ (s : ℕ) (hs : s < (greedyTrace A).length), s < K →
      (greedyTrace A)[s] ∈ (Finset.range (s + 1)).biUnion (blockOfPerm n K π)} := by rfl

@[simp, grind =]
theorem mem_prefixMatchSet_iff {A : Matrix (Fin m) (Fin n) (Fin 2)} {K : ℕ}
    {π : Equiv.Perm (Fin n)} :
    π ∈ prefixMatchSet A K ↔ ∀ (s : ℕ) (hs : s < (greedyTrace A).length), s < K →
      (greedyTrace A)[s] ∈ (Finset.range (s + 1)).biUnion (blockOfPerm n K π) := by rfl

private lemma mem_biUnion_range_blockOfPerm_iff {K s : ℕ} (hs : s < K) (π : Equiv.Perm (Fin n))
    (j : Fin n) :
    j ∈ (Finset.range (s + 1)).biUnion (blockOfPerm n K π) ↔
      (π.symm j).val < (s + 1) * (n / K) := by
  rw [Finset.mem_biUnion]
  refine ⟨fun ⟨r, hr, hjr⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrK : r < K := lt_of_le_of_lt hr_le hs
    rw [blockOfPerm_def] at hjr
    simp only [hrK, ↓reduceIte, Finset.mem_map] at hjr
    obtain ⟨i, hi, hπi⟩ := hjr
    have hi_eq : i = π.symm j := by simpa using congrArg π.symm hπi
    subst hi_eq
    have hi_lt : (π.symm j).val < (r + 1) * (n / K) := (Finset.mem_filter.mp hi).2.2
    exact lt_of_lt_of_le hi_lt (Nat.mul_le_mul_right (n / K) (Nat.succ_le_succ hr_le))
  · have hq_pos : 0 < n / K := by
      by_contra h0
      simp [Nat.eq_zero_of_not_pos h0] at hlt
    let r : ℕ := (π.symm j).val / (n / K)
    have hr_lt : r < s + 1 := (Nat.div_lt_iff_lt_mul hq_pos).mpr hlt
    have hrK : r < K := lt_of_le_of_lt (Nat.lt_succ_iff.mp hr_lt) hs
    refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
    rw [blockOfPerm_def]
    simp only [hrK, ↓reduceIte, Finset.mem_map]
    refine ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
    · exact Nat.div_mul_le_self (π.symm j).val (n / K)
    · have hmod : (n / K) * r + (π.symm j).val % (n / K) = (π.symm j).val :=
        Nat.div_add_mod (π.symm j).val (n / K)
      have hrem : (π.symm j).val % (n / K) < n / K := Nat.mod_lt (π.symm j).val hq_pos
      rw [Nat.add_one_mul, Nat.mul_comm r (n / K)]
      omega

private lemma card_filter_val_lt {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter (fun y : Fin N ↦ y.val < k)).card = k := by
  have hbij : (Finset.univ.filter (fun y : Fin N ↦ y.val < k)).map
      ⟨Fin.val, Fin.val_injective⟩ = Finset.range k := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_range]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hk⟩, hx, rfl⟩⟩
  simpa using congrArg Finset.card hbij

private def permPrefixFinset (L : List (Fin n)) (b : ℕ → ℕ) (r : ℕ) (hr : r ≤ L.length) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun ρ : Equiv.Perm (Fin n) ↦
    ∀ (s : ℕ) (hs : s < r), (ρ (L[s]'(lt_of_lt_of_le hs hr))).val < b s

private lemma card_permPrefixFinset_succ {L : List (Fin n)} (hnd : L.Nodup) {b : ℕ → ℕ}
    {r : ℕ} (hr : r < L.length) (hmono : ∀ s < r, b s ≤ b r) (hbr : b r ≤ n) :
    (permPrefixFinset L b (r + 1) hr).card * (n - r) =
      (permPrefixFinset L b r hr.le).card * (b r - r) := by
  let Fr := permPrefixFinset L b r hr.le
  let Fr1 := permPrefixFinset L b (r + 1) hr
  let Sr : Finset (Fin n) := (L.take r).toFinset
  let Ur : Finset (Fin n) := Finset.univ \ Sr
  let v : Fin n := L[r]
  have hSr_card : Sr.card = r := by
    rw [List.toFinset_card_of_nodup hnd.take, List.length_take_of_le hr.le]
  have hUr_card : Ur.card = n - r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Sr), Finset.card_fin, hSr_card]
  have hLs_mem_Sr : ∀ (s : ℕ) (hs : s < r), L[s]'(lt_of_lt_of_le hs hr.le) ∈ Sr := by
    intro s hs
    have hlen_take : s < (L.take r).length := by simpa [List.length_take_of_le hr.le] using hs
    have hmem : (L.take r)[s] ∈ Sr := List.mem_toFinset.mpr (List.getElem_mem hlen_take)
    simpa [List.getElem_take] using hmem
  have hLs_ne_v : ∀ (s : ℕ) (hs : s < r), L[s]'(lt_of_lt_of_le hs hr.le) ≠ v := by
    intro s hs heq
    exact hs.ne ((hnd.getElem_inj_iff (i := s) (j := r)
      (hi := lt_of_lt_of_le hs hr.le) (hj := hr)).mp heq)
  let swapPair : Equiv.Perm (Equiv.Perm (Fin n) × Fin n) :=
    { toFun := fun p ↦ ((Equiv.swap v p.2).trans p.1, p.2)
      invFun := fun p ↦ ((Equiv.swap v p.2).trans p.1, p.2)
      left_inv := fun ⟨ρ, u⟩ ↦ by ext x <;> simp
      right_inv := fun ⟨ρ, u⟩ ↦ by ext x <;> simp }
  have hswap_Fr : ∀ {ρ : Equiv.Perm (Fin n)} {u : Fin n}, u ∈ Ur →
      (((Equiv.swap v u).trans ρ) ∈ Fr ↔ ρ ∈ Fr) := by
    intro ρ u hu
    have hu_not : u ∉ Sr := (Finset.mem_sdiff.mp hu).2
    simp only [Fr, permPrefixFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.trans_apply]
    refine forall₂_congr fun s hs ↦ ?_
    have hne_u : L[s]'(lt_of_lt_of_le hs hr.le) ≠ u := fun h ↦ hu_not (h ▸ hLs_mem_Sr s hs)
    rw [Equiv.swap_apply_of_ne_of_ne (hLs_ne_v s hs) hne_u]
  have hswap_Fr1 : ∀ {ρ : Equiv.Perm (Fin n)} {u : Fin n}, ρ ∈ Fr → u ∈ Ur →
      (((Equiv.swap v u).trans ρ) ∈ Fr1 ↔ (ρ u).val < b r) := by
    intro ρ u hρ hu
    have hρ' : ((Equiv.swap v u).trans ρ) ∈ Fr := (hswap_Fr hu).mpr hρ
    simp only [Fr, permPrefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hρ'
    simp only [Fr1, permPrefixFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ?_, fun hlt s hs ↦ ?_⟩
    · have hr_lt := h r (Nat.lt_succ_self r)
      simpa [v, Equiv.trans_apply, Equiv.swap_apply_left] using hr_lt
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs_lt | rfl
      · exact hρ' s hs_lt
      · simpa [v, Equiv.trans_apply, Equiv.swap_apply_left] using hlt
  have hFr1_sub : Fr1 ⊆ Fr := by
    intro ρ hρ
    simp only [Fr, Fr1, permPrefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    exact fun s hs ↦ hρ s (Nat.lt_succ_of_lt hs)
  let P : Finset (Equiv.Perm (Fin n) × Fin n) :=
    (Fr ×ˢ Ur).filter fun p ↦ ((Equiv.swap v p.2).trans p.1) ∈ Fr1
  have hP_map : P.map swapPair.toEmbedding = Fr1 ×ˢ Ur := by
    ext ⟨ρ', u⟩
    simp only [P, swapPair, Finset.mem_map, Finset.mem_filter, Finset.mem_product,
      Equiv.coe_fn_mk, Function.Embedding.coeFn_mk, Prod.exists, Prod.mk.injEq]
    refine ⟨?_, fun ⟨hρ', hu⟩ ↦ ?_⟩
    · rintro ⟨ρ, u₀, ⟨⟨_, hu₀⟩, hFr1⟩, rfl, rfl⟩
      exact ⟨hFr1, hu₀⟩
    · refine ⟨(Equiv.swap v u).trans ρ', u, ⟨⟨(hswap_Fr hu).mpr (hFr1_sub hρ'), hu⟩, ?_⟩,
        by ext x; simp, rfl⟩
      have hinv : (Equiv.swap v u).trans ((Equiv.swap v u).trans ρ') = ρ' := by ext x; simp
      rwa [hinv]
  have hcard1 : P.card = Fr1.card * (n - r) := by
    have hc := congrArg Finset.card hP_map
    rwa [Finset.card_map, Finset.card_product, hUr_card] at hc
  let pairEmb (ρ : Equiv.Perm (Fin n)) : Fin n ↪ Equiv.Perm (Fin n) × Fin n :=
    ⟨fun u ↦ (ρ, u), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hpairEmb : ∀ ρ u, pairEmb ρ u = (ρ, u) := fun _ _ ↦ rfl
  have hP_biUnion : P = Fr.biUnion (fun ρ ↦
      (Ur.filter (fun u ↦ (ρ u).val < b r)).map (pairEmb ρ)) := by
    ext ⟨ρ, u⟩
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
      hpairEmb, Prod.mk.injEq]
    refine ⟨fun ⟨⟨hρ, hu⟩, h1⟩ ↦ ⟨ρ, hρ, u, ⟨hu, (hswap_Fr1 hρ hu).mp h1⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨ρ₀, hρ₀, u₀, ⟨hu₀, hlt⟩, rfl, rfl⟩
    exact ⟨⟨hρ₀, hu₀⟩, (hswap_Fr1 hρ₀ hu₀).mpr hlt⟩
  have hdisj : (Fr : Set (Equiv.Perm (Fin n))).PairwiseDisjoint
      (fun ρ ↦ (Ur.filter (fun u ↦ (ρ u).val < b r)).map (pairEmb ρ)) := by
    intro ρ₁ _ ρ₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    rintro ⟨_, _⟩ h1 h2
    simp only [Finset.mem_map, hpairEmb, Prod.mk.injEq] at h1 h2
    obtain ⟨_, _, rfl, rfl⟩ := h1
    obtain ⟨_, _, hρeq, _⟩ := h2
    exact hne hρeq.symm
  have hfiber : ∀ ρ ∈ Fr, (Ur.filter (fun u ↦ (ρ u).val < b r)).card = b r - r := by
    intro ρ hρ
    let T : Finset (Fin n) := Finset.univ.filter (fun y : Fin n ↦ y.val < b r)
    have hsub : Sr.map ρ.toEmbedding ⊆ T := by
      intro y hy
      rw [Finset.mem_map] at hy
      obtain ⟨x, hxSr, rfl⟩ := hy
      have hx_mem : x ∈ L.take r := List.mem_toFinset.mp hxSr
      obtain ⟨s, hs_len, rfl⟩ := List.getElem_of_mem hx_mem
      have hs_lt : s < r := by simpa [List.length_take_of_le hr.le] using hs_len
      simp only [Fr, permPrefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      have hlt_s : (ρ (L[s]'(lt_of_lt_of_le hs_lt hr.le))).val < b s := hρ s hs_lt
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply,
        List.getElem_take]
      exact lt_of_lt_of_le hlt_s (hmono s hs_lt)
    have himg : (Ur.filter (fun u ↦ (ρ u).val < b r)).map ρ.toEmbedding =
        T \ (Sr.map ρ.toEmbedding) := by
      ext y
      simp only [Ur, T, Finset.mem_map, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Equiv.toEmbedding_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, ⟨hu_not, hlt⟩, rfl⟩
        exact ⟨hlt, fun ⟨u', hu', heq⟩ ↦ hu_not (ρ.injective heq ▸ hu')⟩
      · rintro ⟨hlt, hnot⟩
        refine ⟨ρ.symm y, ⟨fun hmem ↦ hnot ⟨ρ.symm y, hmem, by simp⟩, by simpa using hlt⟩,
          by simp⟩
    have hc := congrArg Finset.card himg
    rwa [Finset.card_map, Finset.card_sdiff_of_subset hsub, card_filter_val_lt hbr,
      Finset.card_map, hSr_card] at hc
  have hcard2 : P.card = Fr.card * (b r - r) := by
    rw [hP_biUnion, Finset.card_biUnion hdisj]
    have hsum : (∑ ρ ∈ Fr, ((Ur.filter (fun u ↦ (ρ u).val < b r)).map (pairEmb ρ)).card) =
        ∑ _ρ ∈ Fr, (b r - r) :=
      Finset.sum_congr rfl fun ρ hρ ↦ by rw [Finset.card_map, hfiber ρ hρ]
    rw [hsum, Finset.sum_const, smul_eq_mul]
  exact hcard1.symm.trans hcard2

private lemma card_permPrefixFinset_div_factorial {L : List (Fin n)} (hnd : L.Nodup) {b : ℕ → ℕ}
    (hmono : Monotone b) (hle_n : ∀ s < L.length, b s ≤ n) :
    ∀ (r : ℕ) (hr : r ≤ L.length),
      ((permPrefixFinset L b r hr).card : ℝ) / (n.factorial : ℝ) =
        ∏ s ∈ Finset.range r, (((b s - s : ℕ) : ℝ) / ((n - s : ℕ) : ℝ))
  | 0, hr => by
    have huniv : permPrefixFinset L b 0 hr = Finset.univ := by
      ext ρ; simp [permPrefixFinset]
    rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Finset.prod_range_zero,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  | r + 1, hr => by
    have hr_lt : r < L.length := Nat.lt_of_succ_le hr
    have hL_le_n : L.length ≤ n := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hr_lt_n : r < n := lt_of_lt_of_le hr_lt hL_le_n
    have hsub_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr_lt_n)
    have hstep := card_permPrefixFinset_succ hnd hr_lt (fun s hs ↦ hmono hs.le) (hle_n r hr_lt)
    have hstep_real : ((permPrefixFinset L b (r + 1) hr).card : ℝ) * ((n - r : ℕ) : ℝ) =
        ((permPrefixFinset L b r hr_lt.le).card : ℝ) * ((b r - r : ℕ) : ℝ) := by
      exact_mod_cast hstep
    have hcard_eq : ((permPrefixFinset L b (r + 1) hr).card : ℝ) =
        ((permPrefixFinset L b r hr_lt.le).card : ℝ) *
          (((b r - r : ℕ) : ℝ) / ((n - r : ℕ) : ℝ)) := by
      rw [← mul_div_assoc, eq_div_iff hsub_pos.ne']
      exact hstep_real
    rw [hcard_eq, mul_div_right_comm,
      card_permPrefixFinset_div_factorial hnd hmono hle_n r hr_lt.le, Finset.prod_range_succ]

/-- Exact product formula for the uniform permutation probability of `prefixMatchSet A K`. -/
theorem measureReal_prefixMatchSet_eq_prod (A : Matrix (Fin m) (Fin n) (Fin 2)) (K : ℕ) :
    (uniformPermMeasure n).real (prefixMatchSet A K) =
      ∏ s ∈ Finset.range (min (greedySteps A) K),
        ((((s + 1) * (n / K) - s : ℕ) : ℝ) / ((n - s : ℕ) : ℝ)) := by
  classical
  let L : List (Fin n) := (greedyTrace A).take K
  let b : ℕ → ℕ := fun s ↦ (s + 1) * (n / K)
  have hnd : L.Nodup := (nodup_greedyTrace A).take
  have hlen : L.length = min (greedySteps A) K := by
    rw [List.length_take, greedySteps_def, min_comm]
  have hmono : Monotone b := fun s₁ s₂ hs ↦ Nat.mul_le_mul_right (n / K) (Nat.succ_le_succ hs)
  have hle_n : ∀ s < L.length, b s ≤ n := by
    intro s hs
    have hsK : s < K := lt_of_lt_of_le hs (hlen ▸ Nat.min_le_right _ _)
    exact (Nat.mul_le_mul_right (n / K) (Nat.succ_le_of_lt hsK)).trans (Nat.mul_div_le n K)
  let F : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (· ∈ prefixMatchSet A K)
  have hcoe : prefixMatchSet A K = (F : Set (Equiv.Perm (Fin n))) := by ext π; simp [F]
  let invEmb : Equiv.Perm (Fin n) ↪ Equiv.Perm (Fin n) :=
    (Equiv.inv (Equiv.Perm (Fin n))).toEmbedding
  have hmap : F.map invEmb = permPrefixFinset L b L.length le_rfl := by
    ext ρ
    simp only [F, invEmb, permPrefixFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Equiv.toEmbedding_apply, Equiv.inv_apply, mem_prefixMatchSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨π, hπ, rfl⟩ s hs
      have hs_gr : s < (greedyTrace A).length :=
        lt_of_lt_of_le hs (by rw [hlen, greedySteps_def]; exact Nat.min_le_left _ _)
      have hs_K : s < K := lt_of_lt_of_le hs (hlen ▸ Nat.min_le_right _ _)
      have hmem := (mem_biUnion_range_blockOfPerm_iff hs_K π ((greedyTrace A)[s])).mp
        (hπ s hs_gr hs_K)
      simpa [L, b, List.getElem_take] using hmem
    · intro hρ
      refine ⟨ρ⁻¹, fun s hs_gr hs_K ↦ ?_, inv_inv ρ⟩
      have hs_L : s < L.length := by
        rw [hlen, ← greedySteps_def] at *
        exact lt_min hs_gr hs_K
      rw [mem_biUnion_range_blockOfPerm_iff hs_K]
      simpa [L, b, List.getElem_take, Equiv.Perm.inv_def] using hρ s hs_L
  have hcard : F.card = (permPrefixFinset L b L.length le_rfl).card := by
    simpa using congrArg Finset.card hmap
  rw [hcoe, uniformPermMeasure_real_coe_finset, hcard,
    card_permPrefixFinset_div_factorial hnd hmono hle_n L.length le_rfl, hlen]

private lemma pow_div_exp_le_factorial : ∀ K : ℕ, ((K : ℝ) / Real.exp 1) ^ K ≤ (K.factorial : ℝ)
  | 0 => by norm_num
  | K + 1 => by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp only [Nat.zero_add, pow_one, Nat.factorial_one, Nat.cast_one]
      exact (div_le_one (Real.exp_pos 1)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    · have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have h1 : 1 + 1 / (K : ℝ) ≤ Real.exp (1 / (K : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (K : ℝ))]
      have hpow : (1 + 1 / (K : ℝ)) ^ K ≤ Real.exp 1 := by
        calc
          (1 + 1 / (K : ℝ)) ^ K ≤ (Real.exp (1 / (K : ℝ))) ^ K :=
            pow_le_pow_left₀ (by positivity) h1 K
          _ = Real.exp ((K : ℝ) * (1 / (K : ℝ))) := (Real.exp_nat_mul (1 / (K : ℝ)) K).symm
          _ = Real.exp 1 := by rw [mul_one_div_cancel hKr.ne']
      have hratio : ((K + 1 : ℝ) / (K : ℝ)) ^ K / Real.exp 1 ≤ 1 := by
        rw [div_le_one hexp_pos, show (K + 1 : ℝ) / (K : ℝ) = 1 + 1 / (K : ℝ) by
          field_simp [hKr.ne']]
        exact hpow
      have hid : (((K + 1 : ℕ) : ℝ) / Real.exp 1) ^ (K + 1) =
          (((K + 1 : ℝ) / (K : ℝ)) ^ K / Real.exp 1) *
            ((K + 1 : ℝ) * ((K : ℝ) / Real.exp 1) ^ K) := by
        push_cast
        rw [pow_succ, div_pow, div_pow, div_pow]
        field_simp [hKr.ne', hexp_pos.ne']
      rw [hid, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      calc
        (((K + 1 : ℝ) / (K : ℝ)) ^ K / Real.exp 1) * ((K + 1 : ℝ) * ((K : ℝ) / Real.exp 1) ^ K)
          ≤ 1 * ((K + 1 : ℝ) * ((K : ℝ) / Real.exp 1) ^ K) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = (K + 1 : ℝ) * ((K : ℝ) / Real.exp 1) ^ K := one_mul _
        _ ≤ (K + 1 : ℝ) * (K.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left (pow_div_exp_le_factorial K) (by positivity)

private lemma prod_range_le_of_le {f : ℕ → ℝ} {g K : ℕ} (hg : g ≤ K)
    (hf0 : ∀ s < K, 0 ≤ f s) (hf1 : ∀ s < K, f s ≤ 1) :
    (∏ s ∈ Finset.range K, f s) ≤ ∏ s ∈ Finset.range g, f s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hg
  clear hg
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Finset.prod_range_succ]
    have hlt : g + d < g + (d + 1) := Nat.lt_succ_self (g + d)
    have hprod_nn : 0 ≤ ∏ s ∈ Finset.range (g + d), f s :=
      Finset.prod_nonneg fun s hs ↦ hf0 s (lt_trans (Finset.mem_range.mp hs) hlt)
    exact (mul_le_of_le_one_right hprod_nn (hf1 (g + d) hlt)).trans
      (ih (fun s hs ↦ hf0 s (lt_trans hs hlt)) (fun s hs ↦ hf1 s (lt_trans hs hlt)))

private lemma prod_range_add_one_eq_factorial :
    ∀ K : ℕ, (∏ s ∈ Finset.range K, ((s : ℝ) + 1)) = (K.factorial : ℝ)
  | 0 => by simp
  | K + 1 => by
    rw [Finset.prod_range_succ, prod_range_add_one_eq_factorial K, Nat.factorial_succ,
      Nat.cast_mul]
    push_cast
    ring

/-- Universal prefix-matching probability lower bound: whenever `1 ≤ K` and `4 * K ≤ n`,
`Real.exp (-2 * (K : ℝ)) ≤ (uniformPermMeasure n).real (prefixMatchSet A K)`. -/
theorem exp_neg_two_mul_le_measureReal_prefixMatchSet (A : Matrix (Fin m) (Fin n) (Fin 2))
    {K : ℕ} (hK : 1 ≤ K) (hn : 4 * K ≤ n) :
    Real.exp (-2 * (K : ℝ)) ≤ (uniformPermMeasure n).real (prefixMatchSet A K) := by
  have hK_pos : 0 < K := hK
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hq_ge4 : 4 ≤ n / K := by
    have hmod := Nat.div_add_mod n K
    have hrem := Nat.mod_lt n hK_pos
    have : 4 * K < K * (n / K + 1) := by
      rw [Nat.mul_add_one]
      omega
    exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left hK_pos).mp (by simpa [Nat.mul_comm] using this))
  have hdiv_lb : (4 / 5 : ℝ) * ((n : ℝ) / (K : ℝ)) ≤ ((n / K : ℕ) : ℝ) := by
    have hmod : (K : ℝ) * ((n / K : ℕ) : ℝ) + ((n % K : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.div_add_mod n K
    have hrem : ((n % K : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (Nat.mod_lt n hK_pos).le
    have hq4 : (4 : ℝ) ≤ ((n / K : ℕ) : ℝ) := by exact_mod_cast hq_ge4
    rw [mul_div_assoc', div_le_iff₀ hKr_pos]
    nlinarith
  have hterm : ∀ s < K,
      ((s : ℝ) + 1) / (2 * (K : ℝ)) ≤
        ((((s + 1) * (n / K) - s : ℕ) : ℝ) / ((n - s : ℕ) : ℝ)) := by
    intro s hs
    have hs_le_num : s ≤ (s + 1) * (n / K) := by
      have : (s + 1) * 4 ≤ (s + 1) * (n / K) := Nat.mul_le_mul_left (s + 1) hq_ge4
      omega
    have hs_lt_n : s < n := by omega
    have hden_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hs_lt_n)
    have hden_le : ((n - s : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.sub_le n s
    have hstep1 : ((((s + 1) * (n / K) - s : ℕ) : ℝ) / (n : ℝ)) ≤
        ((((s + 1) * (n / K) - s : ℕ) : ℝ) / ((n - s : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le
    refine le_trans ?_ hstep1
    rw [Nat.cast_sub hs_le_num, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h4Kn : 4 * (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsn : (s : ℝ) / (n : ℝ) ≤ ((s : ℝ) + 1) / (4 * (K : ℝ)) := by
      calc
        (s : ℝ) / (n : ℝ) ≤ ((s : ℝ) + 1) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hn_pos.le
        _ ≤ ((s : ℝ) + 1) / (4 * (K : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h4Kn
    have hnum_lb : ((s : ℝ) + 1) * ((4 / 5 : ℝ) * ((n : ℝ) / (K : ℝ))) ≤
        ((s : ℝ) + 1) * ((n / K : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hdiv_lb (by positivity)
    have hsub_div :
        (((s : ℝ) + 1) * ((4 / 5 : ℝ) * ((n : ℝ) / (K : ℝ))) - (s : ℝ)) / (n : ℝ) =
          (4 / 5 : ℝ) * (((s : ℝ) + 1) / (K : ℝ)) - (s : ℝ) / (n : ℝ) := by
      field_simp [hn_pos.ne', hKr_pos.ne']
    have hstep2 : (4 / 5 : ℝ) * (((s : ℝ) + 1) / (K : ℝ)) - (s : ℝ) / (n : ℝ) ≤
        (((s : ℝ) + 1) * ((n / K : ℕ) : ℝ) - (s : ℝ)) / (n : ℝ) := by
      rw [← hsub_div]
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hstep3 : ((s : ℝ) + 1) / (2 * (K : ℝ)) ≤
        (4 / 5 : ℝ) * (((s : ℝ) + 1) / (K : ℝ)) - ((s : ℝ) + 1) / (4 * (K : ℝ)) := by
      have hpos_t : 0 ≤ ((s : ℝ) + 1) / (K : ℝ) := by positivity
      have heq1 : ((s : ℝ) + 1) / (2 * (K : ℝ)) = (1 / 2 : ℝ) * (((s : ℝ) + 1) / (K : ℝ)) := by
        ring
      have heq2 : ((s : ℝ) + 1) / (4 * (K : ℝ)) = (1 / 4 : ℝ) * (((s : ℝ) + 1) / (K : ℝ)) := by
        ring
      rw [heq1, heq2]
      linarith
    linarith
  let g : ℕ := min (greedySteps A) K
  have hg_le : g ≤ K := Nat.min_le_right _ _
  rw [measureReal_prefixMatchSet_eq_prod]
  have hprod1 : (∏ s ∈ Finset.range g, (((s : ℝ) + 1) / (2 * (K : ℝ)))) ≤
      ∏ s ∈ Finset.range g, ((((s + 1) * (n / K) - s : ℕ) : ℝ) / ((n - s : ℕ) : ℝ)) :=
    Finset.prod_le_prod₀ (fun s _ ↦ by positivity)
      (fun s hs ↦ hterm s (lt_of_lt_of_le (Finset.mem_range.mp hs) hg_le))
  have hprod2 : (∏ s ∈ Finset.range K, (((s : ℝ) + 1) / (2 * (K : ℝ)))) ≤
      ∏ s ∈ Finset.range g, (((s : ℝ) + 1) / (2 * (K : ℝ))) :=
    prod_range_le_of_le hg_le (fun s _ ↦ by positivity) fun s hs ↦ by
      rw [div_le_one (by positivity)]
      have hsK : (s : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hs)
      linarith
  have hprod_eval : (∏ s ∈ Finset.range K, (((s : ℝ) + 1) / (2 * (K : ℝ)))) =
      (K.factorial : ℝ) / (2 * (K : ℝ)) ^ K := by
    rw [Finset.prod_div_distrib, prod_range_add_one_eq_factorial, Finset.prod_const,
      Finset.card_range]
  have hstirling : (1 / (2 * Real.exp 1)) ^ K ≤ (K.factorial : ℝ) / (2 * (K : ℝ)) ^ K := by
    have heq : (1 / (2 * Real.exp 1)) ^ K =
        ((K : ℝ) / Real.exp 1) ^ K / (2 * (K : ℝ)) ^ K := by
      rw [div_pow, div_pow, mul_pow, mul_pow, one_pow]
      field_simp [hKr_pos.ne', (Real.exp_pos 1).ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (pow_div_exp_le_factorial K) (by positivity)
  have hexp_le : Real.exp (-2 * (K : ℝ)) ≤ (1 / (2 * Real.exp 1)) ^ K := by
    have h2e : 2 * Real.exp 1 ≤ Real.exp 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc
        2 * Real.exp 1 ≤ Real.exp 1 * Real.exp 1 :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have hexp_neg2 : Real.exp (-2) ≤ 1 / (2 * Real.exp 1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) h2e
    calc
      Real.exp (-2 * (K : ℝ)) = Real.exp ((K : ℝ) * (-2)) := by ring_nf
      _ = (Real.exp (-2)) ^ K := Real.exp_nat_mul (-2) K
      _ ≤ (1 / (2 * Real.exp 1)) ^ K := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_neg2 K
  exact hexp_le.trans (hstirling.trans (hprod_eval.symm.le.trans (hprod2.trans hprod1)))

/-- One-copy coupling lower bound: for any IP-feasible matrix `A`, `1 ≤ K`, and `4 * K ≤ n`,
a uniform random permutation `π` satisfies `valGr A ≤ valBGr A K π` with probability at least
`Real.exp (-2 * (K : ℝ))`. -/
theorem measureReal_valBGr_ge_valGr {A : Matrix (Fin m) (Fin n) (Fin 2)} (hfeas : IsIPFeasible A)
    {K : ℕ} (hK : 1 ≤ K) (hn : 4 * K ≤ n) :
    Real.exp (-2 * (K : ℝ)) ≤ (uniformPermMeasure n).real {π | valGr A ≤ valBGr A K π} := by
  have hdiv : 0 < n / K := Nat.div_pos (by omega) hK
  refine (exp_neg_two_mul_le_measureReal_prefixMatchSet A hK hn).trans (measureReal_mono ?_)
  intro π hπ
  exact valGr_le_valBGr_of_prefix_mem hfeas hdiv (mem_prefixMatchSet_iff.mp hπ)

end PrefixMatchProbability

/-! ### Section 2: `J`-Copy De-Randomization Engine -/

section JCopyDerandomization

/-- Over `J` independent uniform permutations `π_0, ..., π_{J - 1}`, for any IP-feasible matrix
`A` with `1 ≤ K` and `4 * K ≤ n`, the probability that every copy has `valBGr A K (π_j) < valGr A`
is at most `Real.exp (-(J : ℝ) * Real.exp (-2 * (K : ℝ)))`. -/
theorem measureReal_forall_valBGr_lt_valGr_le {m n K : ℕ} (J : ℕ)
    {A : Matrix (Fin m) (Fin n) (Fin 2)} (hfeas : IsIPFeasible A) (hK : 1 ≤ K) (hn : 4 * K ≤ n) :
    (Measure.pi fun _ : Fin J ↦ uniformPermMeasure n).real
        {πs : Fin J → Equiv.Perm (Fin n) | ∀ j : Fin J, valBGr A K (πs j) < valGr A} ≤
      Real.exp (-(J : ℝ) * Real.exp (-2 * (K : ℝ))) := by
  let S : Set (Equiv.Perm (Fin n)) := {π | valBGr A K π < valGr A}
  have hpi_set : {πs : Fin J → Equiv.Perm (Fin n) | ∀ j : Fin J, valBGr A K (πs j) < valGr A} =
      Set.pi Set.univ (fun _ : Fin J ↦ S) := by ext πs; simp [S]
  have hmeas : (Measure.pi fun _ : Fin J ↦ uniformPermMeasure n)
        (Set.pi Set.univ (fun _ : Fin J ↦ S)) = (uniformPermMeasure n S) ^ J := by
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_fin]
  have hreal : (Measure.pi fun _ : Fin J ↦ uniformPermMeasure n).real
        {πs : Fin J → Equiv.Perm (Fin n) | ∀ j : Fin J, valBGr A K (πs j) < valGr A} =
      ((uniformPermMeasure n).real S) ^ J := by
    rw [hpi_set, measureReal_def, hmeas, ENNReal.toReal_pow, ← measureReal_def]
  have hS_compl : S = {π : Equiv.Perm (Fin n) | valGr A ≤ valBGr A K π}ᶜ := by
    ext π; simp [S]
  have hS_ub : (uniformPermMeasure n).real S ≤ 1 - Real.exp (-2 * (K : ℝ)) := by
    rw [hS_compl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    linarith [measureReal_valBGr_ge_valGr hfeas hK hn]
  have h1_sub_le : 1 - Real.exp (-2 * (K : ℝ)) ≤ Real.exp (-Real.exp (-2 * (K : ℝ))) := by
    linarith [Real.add_one_le_exp (-Real.exp (-2 * (K : ℝ)))]
  rw [hreal]
  calc
    ((uniformPermMeasure n).real S) ^ J
      ≤ (1 - Real.exp (-2 * (K : ℝ))) ^ J :=
        pow_le_pow_left₀ measureReal_nonneg hS_ub J
    _ ≤ (Real.exp (-Real.exp (-2 * (K : ℝ)))) ^ J :=
        pow_le_pow_left₀ ((measureReal_nonneg (μ := uniformPermMeasure n) (s := S)).trans hS_ub)
          h1_sub_le J
    _ = Real.exp ((J : ℝ) * (-Real.exp (-2 * (K : ℝ)))) := (Real.exp_nat_mul _ J).symm
    _ = Real.exp (-(J : ℝ) * Real.exp (-2 * (K : ℝ))) := by ring_nf

/-- Abstract `J`-copy de-randomization bound on the joint product measure
`(bernoulliMatrixMeasure m n p).prod (Measure.pi fun _ : Fin J ↦ uniformPermMeasure n)`:
if `1 ≤ K`, `4 * K ≤ n`, `1 ≤ J`, `B < ⊤`, and `ℙ(valBGr A K π > B) ≤ q` for every permutation
`π`, then `ℙ(valGr A > B) ≤ J * q + exp (-J * exp (-2 * K))`. -/
theorem measureReal_valGr_gt_le_of_valBGr {m n K J : ℕ} {p : unitInterval} {B : ℝ≥0∞} {q : ℝ}
    (hK : 1 ≤ K) (hn : 4 * K ≤ n) (hJ : 1 ≤ J) (hB : B < ⊤)
    (hBGr : ∀ π : Equiv.Perm (Fin n),
      (bernoulliMatrixMeasure m n p).real {A | B < valBGr A K π} ≤ q) :
    (bernoulliMatrixMeasure m n p).real {A | B < valGr A} ≤
      (J : ℝ) * q + Real.exp (-(J : ℝ) * Real.exp (-2 * (K : ℝ))) := by
  let μA : Measure (Matrix (Fin m) (Fin n) (Fin 2)) := bernoulliMatrixMeasure m n p
  let μπ : Measure (Fin J → Equiv.Perm (Fin n)) := Measure.pi fun _ : Fin J ↦ uniformPermMeasure n
  let μ : Measure (Matrix (Fin m) (Fin n) (Fin 2) × (Fin J → Equiv.Perm (Fin n))) := μA.prod μπ
  have hq_nn : 0 ≤ q := measureReal_nonneg.trans (hBGr 1)
  let E₀ : Set (Matrix (Fin m) (Fin n) (Fin 2) × (Fin J → Equiv.Perm (Fin n))) :=
    {A | B < valGr A} ×ˢ Set.univ
  let E₁ : Fin J → Set (Matrix (Fin m) (Fin n) (Fin 2) × (Fin J → Equiv.Perm (Fin n))) :=
    fun j ↦ {ω | B < valBGr ω.1 K (ω.2 j)}
  let E₂ : Set (Matrix (Fin m) (Fin n) (Fin 2) × (Fin J → Equiv.Perm (Fin n))) :=
    {ω | IsIPFeasible ω.1 ∧ ∀ j : Fin J, valBGr ω.1 K (ω.2 j) < valGr ω.1}
  have hE₀_eq : μ.real E₀ = μA.real {A | B < valGr A} := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  have hsub : E₀ ⊆ (⋃ j ∈ (Finset.univ : Finset (Fin J)), E₁ j) ∪ E₂ := by
    rintro ⟨A, πs⟩ ⟨hA, _⟩
    by_cases hfeas : IsIPFeasible A
    · by_cases hex : ∃ j : Fin J, B < valBGr A K (πs j)
      · obtain ⟨j, hj⟩ := hex
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hj⟩)
      · push Not at hex
        exact Or.inr ⟨hfeas, fun j ↦ (hex j).trans_lt hA⟩
    · let j₀ : Fin J := ⟨0, hJ⟩
      refine Or.inl (Set.mem_iUnion₂.mpr ⟨j₀, Finset.mem_univ j₀, ?_⟩)
      change B < valBGr A K (πs j₀)
      simp only [valBGr_def, hfeas, ↓reduceIte]
      exact hB
  have hE₁_le : ∀ j : Fin J, μ.real (E₁ j) ≤ q := by
    intro j
    have hm₁ : MeasurableSet (E₁ j) := MeasurableSet.of_discrete
    have hprod_symm : μ (E₁ j) = ∫⁻ πs, μA {A | B < valBGr A K (πs j)} ∂μπ :=
      Measure.prod_apply_symm hm₁
    have hslice : ∀ πs : Fin J → Equiv.Perm (Fin n),
        μA {A | B < valBGr A K (πs j)} ≤ ENNReal.ofReal q := by
      intro πs
      rw [← ENNReal.ofReal_toReal (measure_ne_top μA _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (hBGr (πs j))
    have hle : μ (E₁ j) ≤ ENNReal.ofReal q := by
      calc
        μ (E₁ j) = ∫⁻ πs, μA {A | B < valBGr A K (πs j)} ∂μπ := hprod_symm
        _ ≤ ∫⁻ _πs, ENNReal.ofReal q ∂μπ := lintegral_mono hslice
        _ = ENNReal.ofReal q := by simp
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hq_nn)
  have hE₂_le : μ.real E₂ ≤ Real.exp (-(J : ℝ) * Real.exp (-2 * (K : ℝ))) := by
    let r : ℝ := Real.exp (-(J : ℝ) * Real.exp (-2 * (K : ℝ)))
    have hr_nn : 0 ≤ r := Real.exp_nonneg _
    have hm₂ : MeasurableSet E₂ := MeasurableSet.of_discrete
    have hprod : μ E₂ = ∫⁻ A, μπ (Prod.mk A ⁻¹' E₂) ∂μA := Measure.prod_apply hm₂
    have hslice : ∀ A : Matrix (Fin m) (Fin n) (Fin 2),
        μπ (Prod.mk A ⁻¹' E₂) ≤ ENNReal.ofReal r := by
      intro A
      by_cases hfeas : IsIPFeasible A
      · have hpre : Prod.mk A ⁻¹' E₂ =
            {πs : Fin J → Equiv.Perm (Fin n) | ∀ j : Fin J, valBGr A K (πs j) < valGr A} := by
          ext πs; simp [E₂, hfeas]
        rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top μπ _), ← measureReal_def]
        exact ENNReal.ofReal_le_ofReal (measureReal_forall_valBGr_lt_valGr_le J hfeas hK hn)
      · have hpre : Prod.mk A ⁻¹' E₂ = ∅ := by ext πs; simp [E₂, hfeas]
        simp [hpre]
    have hle : μ E₂ ≤ ENNReal.ofReal r := by
      calc
        μ E₂ = ∫⁻ A, μπ (Prod.mk A ⁻¹' E₂) ∂μA := hprod
        _ ≤ ∫⁻ _A, ENNReal.ofReal r ∂μA := lintegral_mono hslice
        _ = ENNReal.ofReal r := by simp
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hr_nn)
  rw [← hE₀_eq]
  calc
    μ.real E₀ ≤ μ.real ((⋃ j ∈ (Finset.univ : Finset (Fin J)), E₁ j) ∪ E₂) :=
      measureReal_mono hsub
    _ ≤ μ.real (⋃ j ∈ (Finset.univ : Finset (Fin J)), E₁ j) + μ.real E₂ :=
      measureReal_union_le _ _
    _ ≤ (∑ j ∈ (Finset.univ : Finset (Fin J)), μ.real (E₁ j)) + μ.real E₂ :=
      add_le_add (measureReal_biUnion_finset_le _ _) le_rfl
    _ ≤ (∑ _j ∈ (Finset.univ : Finset (Fin J)), q) +
          Real.exp (-(J : ℝ) * Real.exp (-2 * (K : ℝ))) :=
      add_le_add (Finset.sum_le_sum fun j _ ↦ hE₁_le j) hE₂_le
    _ = (J : ℝ) * q + Real.exp (-(J : ℝ) * Real.exp (-2 * (K : ℝ))) := by
      simp [Finset.sum_const, nsmul_eq_mul]

end JCopyDerandomization

end Papers.arxiv_2305_05565
