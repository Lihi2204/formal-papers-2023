module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, Noga Ron-Zewi, Shubhangi
   Saraf, "Simple Constructions of Unique Neighbor Expanders from Error-correcting Codes",
   arXiv:2310.19149 (v1), https://arxiv.org/abs/2310.19149v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2310_19149.CombinatorialConstruction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Intended-Domain Non-Vacuity Witnesses for Theorem 4.5

Constructs explicit families of $(16, q)$-biregular $(16, \delta, 1/8)$-combinatorial expanders for
arbitrary $q \ge 1$ via finite permutation counting, and instantiates both
`Papers.arxiv_2310_19149.comb_UN_single` and `Papers.arxiv_2310_19149.thm_comb_UN` on genuine
non-degenerate outer expanders with $16 / \mu \le q$ and $1 \le c$.

## Main declarations

- `Papers.arxiv_2310_19149.comb_UN_single_witness`: concrete non-vacuity witness instantiating
  `comb_UN_single` on a $(16, q)$-biregular combinatorial expander with $16 / \mu \le q$ and
  $1 \le c$.
- `Papers.arxiv_2310_19149.thm_comb_UN_witness`: concrete non-vacuity witness instantiating
  `thm_comb_UN` on an unbounded strictly increasing sequence $n_k = (k + 1) q$ of
  $(16, q)$-biregular combinatorial expanders with $16 / \mu \le q$ and $1 \le c$.

## Source correspondence

Companion intended-domain instantiation for Theorem 4.5 in
`Main.tex`, Section 4.3.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2310_19149

section BiregularWitnesses

private abbrev BiregConfig (m q : ℕ) : Type :=
  Fin 16 → Equiv.Perm (Fin m × Fin q)

private def biregGraphOf {m q : ℕ} (σ : BiregConfig m q) :
    BipartiteGraph (Fin m × Fin q) (Fin m × Fin 16) :=
  BipartiteGraph.ofAdj (fun u v ↦ (σ v.2 u).1 = v.1)

private lemma biregGraphOf_isBiregular {m q : ℕ} (σ : BiregConfig m q) :
    (biregGraphOf σ).IsBiregular 16 q := by
  rw [BipartiteGraph.isBiregular_iff_degrees]
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · have hset : (biregGraphOf σ).topNeighborFinset u =
        Finset.univ.image (fun j : Fin 16 ↦ ((σ j u).1, j)) := by
      ext w
      simp only [BipartiteGraph.mem_topNeighborFinset, biregGraphOf, BipartiteGraph.ofAdj_adj,
        Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ⟨w.2, Prod.ext h rfl⟩, ?_⟩
      rintro ⟨j, rfl⟩
      rfl
    rw [BipartiteGraph.leftDegree_def, hset,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_univ, Fintype.card_fin]
  · have hset : (biregGraphOf σ).botNeighborFinset v =
        Finset.univ.image (fun y : Fin q ↦ (σ v.2).symm (v.1, y)) := by
      ext u
      simp only [BipartiteGraph.mem_botNeighborFinset, biregGraphOf, BipartiteGraph.ofAdj_adj,
        Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ⟨(σ v.2 u).2, ?_⟩, fun ⟨y, hy⟩ ↦ ?_⟩
      · exact (σ v.2).symm_apply_eq.mpr (Prod.ext h.symm rfl)
      · rw [← hy, Equiv.apply_symm_apply]
    rw [BipartiteGraph.rightDegree_def, hset,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj ((σ v.2).symm.injective h)).2),
      Finset.card_univ, Fintype.card_fin]

private lemma card_rightNeighbors_biregGraphOf {m q : ℕ} (σ : BiregConfig m q)
    (S : Finset (Fin m × Fin q)) :
    #((biregGraphOf σ).rightNeighbors S) =
      ∑ j : Fin 16, #(S.image (fun u ↦ (σ j u).1)) := by
  have hset : (biregGraphOf σ).rightNeighbors S =
      Finset.univ.biUnion (fun j : Fin 16 ↦
        (S.image (fun u ↦ (σ j u).1)).image (fun w ↦ (w, j))) := by
    ext ⟨w, j⟩
    rw [(biregGraphOf σ).mem_rightNeighbors_iff S (w, j), Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, huw⟩
      exact ⟨j, Finset.mem_univ j,
        Finset.mem_image.mpr ⟨(σ j u).1, Finset.mem_image_of_mem _ hu, Prod.ext huw rfl⟩⟩
    · rintro ⟨j', _, hmem⟩
      obtain ⟨w', hw', hp⟩ := Finset.mem_image.mp hmem
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact ⟨u, hu, rfl⟩
  have hdisj : (↑(Finset.univ : Finset (Fin 16)) : Set (Fin 16)).PairwiseDisjoint
      (fun j : Fin 16 ↦ (S.image (fun u ↦ (σ j u).1)).image (fun w ↦ (w, j))) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨w, j⟩ hx₁ hx₂
    obtain ⟨w₁, _, hp₁⟩ := Finset.mem_image.mp hx₁
    obtain ⟨w₂, _, hp₂⟩ := Finset.mem_image.mp hx₂
    exact hne ((Prod.mk.inj hp₁).2.trans (Prod.mk.inj hp₂).2.symm)
  rw [hset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)

private lemma card_rightNeighbors_biregGraphOf_of_card_eq_one {m q : ℕ} (σ : BiregConfig m q)
    {S : Finset (Fin m × Fin q)} (hS : #S = 1) :
    #((biregGraphOf σ).rightNeighbors S) = 16 := by
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hS
  rw [card_rightNeighbors_biregGraphOf]
  simp

private lemma exists_superset_fin_card_eq {m r : ℕ} (A : Finset (Fin m)) (hAr : #A ≤ r)
    (hrm : r ≤ m) :
    ∃ T : Finset (Fin m), A ⊆ T ∧ #T = r := by
  have hdiff : r - #A ≤ #(Finset.univ \ A) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.mpr fun x hxA hxB ↦ (Finset.mem_sdiff.mp (hBsub hxB)).2 hxA
  refine ⟨A ∪ B, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hBcard]
  omega

private lemma exists_eight_bad_coords {m q : ℕ} (σ : BiregConfig m q)
    {S : Finset (Fin m × Fin q)} (hSm : #S ≤ m)
    (hlt : #((biregGraphOf σ).rightNeighbors S) < 2 * #S) :
    ∃ (J : Finset (Fin 16)) (_ : J ∈ (Finset.univ : Finset (Fin 16)).powersetCard 8)
      (f : J → (Finset.univ : Finset (Fin m)).powersetCard (#S / 2)),
      ∀ j : J, ∀ u ∈ S, (σ j.1 u).1 ∈ (f j).1 := by
  classical
  let t : ℕ := #S / 2
  let good : Finset (Fin 16) :=
    Finset.univ.filter (fun j : Fin 16 ↦ t + 1 ≤ #(S.image (fun u ↦ (σ j u).1)))
  have hgood_lt : #good < 8 := by
    by_contra! hge
    have hsum : 8 * (t + 1) ≤ ∑ j : Fin 16, #(S.image (fun u ↦ (σ j u).1)) := by
      calc
        8 * (t + 1) ≤ #good * (t + 1) := Nat.mul_le_mul_right (t + 1) hge
        _ = ∑ _ ∈ good, (t + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ j ∈ good, #(S.image (fun u ↦ (σ j u).1)) :=
            Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j : Fin 16, #(S.image (fun u ↦ (σ j u).1)) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ good)
    rw [← card_rightNeighbors_biregGraphOf] at hsum
    omega
  have hcompl_ge : 8 ≤ #(Finset.univ \ good) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ good), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hcompl_ge
  have hJ_mem : J ∈ (Finset.univ : Finset (Fin 16)).powersetCard 8 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ_card⟩
  have hJ_le : ∀ j : J, #(S.image (fun u ↦ (σ j.1 u).1)) ≤ t := by
    intro j
    have hj_not_good : j.1 ∉ good := (Finset.mem_sdiff.mp (hJ_sub j.2)).2
    have hnot : ¬ (t + 1 ≤ #(S.image (fun u ↦ (σ j.1 u).1))) := by
      simpa [good] using hj_not_good
    omega
  have hT_ex : ∀ j : J, ∃ T ∈ (Finset.univ : Finset (Fin m)).powersetCard t,
      S.image (fun u ↦ (σ j.1 u).1) ⊆ T := by
    intro j
    obtain ⟨T, hsub, hTcard⟩ :=
      exists_superset_fin_card_eq (S.image (fun u ↦ (σ j.1 u).1)) (hJ_le j) (by omega)
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, hsub⟩
  refine ⟨J, hJ_mem, fun j ↦ ⟨(hT_ex j).choose, (hT_ex j).choose_spec.1⟩, fun j u hu ↦ ?_⟩
  exact (hT_ex j).choose_spec.2 (Finset.mem_image_of_mem _ hu)

private lemma sub_pow_le_descFactorial (n s : ℕ) : (n - s) ^ s ≤ n.descFactorial s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    have h1 : n - (s + 1) ≤ n - s := by omega
    have h2 : (n - (s + 1)) ^ s ≤ n.descFactorial s := (Nat.pow_le_pow_left h1 s).trans ih
    exact Nat.mul_le_mul h1 h2

private lemma one_add_inv_pow_le_three {k : ℕ} (hk : 1 ≤ k) :
    (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (k : ℝ))]
  have h2 : (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  have h3 : (Real.exp (1 / (k : ℝ))) ^ k = Real.exp 1 := by
    rw [← Real.exp_nat_mul, mul_one_div_cancel (ne_of_gt hk_pos)]
  exact h2.trans (h3.trans_le (le_of_lt Real.exp_one_lt_three))

private lemma pow_le_factorial_mul_three_pow (k : ℕ) :
    (k : ℝ) ^ k ≤ (k.factorial : ℝ) * (3 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num [Nat.factorial_succ]
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hstep : ((k : ℝ) + 1) ^ k ≤ 3 * (k : ℝ) ^ k := by
        calc
          ((k : ℝ) + 1) ^ k = ((1 + 1 / (k : ℝ)) * (k : ℝ)) ^ k := by
            congr 1
            rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hk_pos)]
          _ = (1 + 1 / (k : ℝ)) ^ k * (k : ℝ) ^ k := mul_pow _ _ _
          _ ≤ 3 * (k : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (one_add_inv_pow_le_three hk) (by positivity)
      calc
        ((k + 1 : ℕ) : ℝ) ^ (k + 1) = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k := by
          push_cast
          rw [pow_succ']
        _ ≤ ((k : ℝ) + 1) * (3 * (k : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ ((k : ℝ) + 1) * (3 * ((k.factorial : ℝ) * (3 : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ih (by norm_num)) (by positivity)
        _ = (((k + 1) * k.factorial : ℕ) : ℝ) * (3 : ℝ) ^ (k + 1) := by
          push_cast
          rw [pow_succ']
          ring
        _ = ((k + 1).factorial : ℝ) * (3 : ℝ) ^ (k + 1) := by
          rw [Nat.factorial_succ]

private lemma choose_le_three_mul_div_pow (n s : ℕ) (hs : 1 ≤ s) :
    (Nat.choose n s : ℝ) ≤ (3 * (n : ℝ) / (s : ℝ)) ^ s := by
  have hnat : Nat.choose n s * s.factorial ≤ n ^ s := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact n.descFactorial_le_pow s
  have hreal : (Nat.choose n s : ℝ) * (s.factorial : ℝ) ≤ (n : ℝ) ^ s := by
    exact_mod_cast hnat
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hmul : (Nat.choose n s : ℝ) * (s : ℝ) ^ s ≤ (3 * (n : ℝ)) ^ s := by
    calc
      (Nat.choose n s : ℝ) * (s : ℝ) ^ s
          ≤ (Nat.choose n s : ℝ) * ((s.factorial : ℝ) * (3 : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left (pow_le_factorial_mul_three_pow s) (Nat.cast_nonneg _)
      _ = ((Nat.choose n s : ℝ) * (s.factorial : ℝ)) * (3 : ℝ) ^ s := by ring
      _ ≤ (n : ℝ) ^ s * (3 : ℝ) ^ s := mul_le_mul_of_nonneg_right hreal (by positivity)
      _ = (3 * (n : ℝ)) ^ s := by
            rw [← mul_pow]
            ring
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact hmul

private lemma subtypeEquiv_eq_of_restrictPerm_eq {α : Type*} [Fintype α] [DecidableEq α]
    {S img₁ img₂ : Finset α} (himg : img₁ = img₂)
    {hcard₁ : Fintype.card {x : α // x ∉ S} = Fintype.card α - #S}
    {hcard₂ : Fintype.card {y : α // y ∉ img₁} = Fintype.card α - #S}
    {hcard₂' : Fintype.card {y : α // y ∉ img₂} = Fintype.card α - #S}
    (g₁ : {x : α // x ∉ S} ≃ {y : α // y ∉ img₁})
    (g₂ : {x : α // x ∉ S} ≃ {y : α // y ∉ img₂})
    (h : ((Fintype.equivFinOfCardEq hcard₁).symm.trans g₁).trans
        (Fintype.equivFinOfCardEq hcard₂) =
      ((Fintype.equivFinOfCardEq hcard₁).symm.trans g₂).trans
        (Fintype.equivFinOfCardEq hcard₂')) :
    ∀ x : {x : α // x ∉ S}, (g₁ x : α) = (g₂ x : α) := by
  subst himg
  intro x
  have hx := Equiv.congr_fun h (Fintype.equivFinOfCardEq hcard₁ x)
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at hx
  exact congrArg Subtype.val hx

private lemma card_filter_perm_mapsTo_le {α : Type*} [Fintype α] [DecidableEq α]
    (S B : Finset α) :
    #(Finset.univ.filter (fun τ : Equiv.Perm α ↦ ∀ u ∈ S, τ u ∈ B)) ≤
      (#B) ^ (#S) * (Fintype.card α - #S).factorial := by
  classical
  let s : ℕ := #S
  let N : ℕ := Fintype.card α
  have hcard₁ : Fintype.card {x : α // x ∉ S} = N - s := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  let P := {τ : Equiv.Perm α // ∀ u ∈ S, τ u ∈ B}
  have hcard_P :
      #(Finset.univ.filter (fun τ : Equiv.Perm α ↦ ∀ u ∈ S, τ u ∈ B)) = Fintype.card P := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let φ : P → (S → B) × Equiv.Perm (Fin (N - s)) := fun τ ↦
    (fun u ↦ ⟨τ.1 u, τ.2 u.1 u.2⟩,
      ((Fintype.equivFinOfCardEq hcard₁).symm.trans
        (τ.1.subtypeEquiv (q := fun y ↦ y ∉ S.image τ.1) (fun x ↦
          ⟨fun hx hmem ↦ hx (by
              obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
              exact τ.1.injective heq ▸ hu),
            fun hmem hx ↦ hmem (Finset.mem_image_of_mem _ hx)⟩))).trans
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype_compl, Fintype.card_coe,
            Finset.card_image_of_injective S τ.1.injective])))
  have hφ_inj : Function.Injective φ := by
    intro τ₁ τ₂ h
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ S
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) ⟨x, hx⟩)
    · have himg : S.image τ₁.1 = S.image τ₂.1 := by
        refine Finset.image_congr fun u hu ↦ ?_
        exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) ⟨u, hu⟩)
      exact subtypeEquiv_eq_of_restrictPerm_eq himg _ _ (congrArg Prod.snd h) ⟨x, hx⟩
  have hle := Fintype.card_le_of_injective φ hφ_inj
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_perm, Fintype.card_fin] at hle
  rwa [hcard_P]

private noncomputable def badForSJF {m q : ℕ} (t : ℕ) (S : Finset (Fin m × Fin q))
    (J : Finset (Fin 16)) (f : J → (Finset.univ : Finset (Fin m)).powersetCard t) :
    Finset (BiregConfig m q) := by
  classical
  exact Finset.univ.filter (fun σ ↦ ∀ j : J, ∀ u ∈ S, (σ j.1 u).1 ∈ (f j).1)

private lemma card_badForSJF_le {m q : ℕ} (t : ℕ) (S : Finset (Fin m × Fin q))
    (J : Finset (Fin 16)) (hJ : J ∈ (Finset.univ : Finset (Fin 16)).powersetCard 8)
    (f : J → (Finset.univ : Finset (Fin m)).powersetCard t) :
    #(badForSJF t S J f) ≤
      ((t * q) ^ (#S) * (m * q - #S).factorial) ^ 8 * ((m * q).factorial) ^ 8 := by
  classical
  let s : ℕ := #S
  let P := {σ : BiregConfig m q // ∀ j : J, ∀ u ∈ S, (σ j.1 u).1 ∈ (f j).1}
  have hcard_P : #(badForSJF t S J f) = Fintype.card P := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let SubPerm (j : J) :=
    {τ : Equiv.Perm (Fin m × Fin q) // ∀ u ∈ S, τ u ∈ (f j).1 ×ˢ (Finset.univ : Finset (Fin q))}
  let φ : P → (∀ j : J, SubPerm j) × (∀ _ : {j : Fin 16 // j ∉ J}, Equiv.Perm (Fin m × Fin q)) :=
    fun σ ↦
      (fun j ↦ ⟨σ.1 j.1, fun u hu ↦ Finset.mem_product.mpr ⟨σ.2 j u hu, Finset.mem_univ _⟩⟩,
        fun j ↦ σ.1 j.1)
  have hφ_inj : Function.Injective φ := by
    intro σ₁ σ₂ h
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ J
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) ⟨j, hj⟩)
    · exact congrFun (congrArg Prod.snd h) ⟨j, hj⟩
  have hle := Fintype.card_le_of_injective φ hφ_inj
  have hJ_card : #J = 8 := (Finset.mem_powersetCard.mp hJ).2
  have hcard_L : Fintype.card (Fin m × Fin q) = m * q := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hpi₁ : Fintype.card (∀ j : J, SubPerm j) ≤
      ((t * q) ^ s * (m * q - s).factorial) ^ 8 := by
    rw [Fintype.card_pi]
    calc
      ∏ j : J, Fintype.card (SubPerm j)
          ≤ ∏ _ : J, ((t * q) ^ s * (m * q - s).factorial) := by
            refine Finset.prod_le_prod fun j _ ↦ ?_
            have hsub := card_filter_perm_mapsTo_le S ((f j).1 ×ˢ (Finset.univ : Finset (Fin q)))
            have hcongr : Fintype.card (SubPerm j) =
                #(Finset.univ.filter (fun τ : Equiv.Perm (Fin m × Fin q) ↦
                  ∀ u ∈ S, τ u ∈ (f j).1 ×ˢ (Finset.univ : Finset (Fin q)))) := by
              rw [← Fintype.card_coe]
              exact Fintype.card_congr
                { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
                  invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
            have hsub' : Fintype.card (SubPerm j) ≤
                #((f j).1 ×ˢ (Finset.univ : Finset (Fin q))) ^ (#S) *
                  (Fintype.card (Fin m × Fin q) - #S).factorial :=
              hcongr.le.trans hsub
            have hB : #((f j).1 ×ˢ (Finset.univ : Finset (Fin q))) = t * q := by
              rw [Finset.card_product, (Finset.mem_powersetCard.mp (f j).2).2,
                Finset.card_univ, Fintype.card_fin]
            rwa [hB, hcard_L] at hsub'
      _ = ((t * q) ^ s * (m * q - s).factorial) ^ 8 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hJ_card]
  have hpi₂ : Fintype.card (∀ _ : {j : Fin 16 // j ∉ J}, Equiv.Perm (Fin m × Fin q)) =
      ((m * q).factorial) ^ 8 := by
    rw [Fintype.card_pi, Finset.prod_const, Fintype.card_perm, hcard_L,
      Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hJ_card]
  rw [Fintype.card_prod] at hle
  rw [hcard_P, ← hpi₂]
  exact hle.trans (Nat.mul_le_mul_right _ hpi₁)

private noncomputable def biregBadConfigs (m q : ℕ) (δ : ℝ) : Finset (BiregConfig m q) := by
  classical
  exact Finset.univ.filter (fun σ ↦ ¬ (biregGraphOf σ).IsCombinatorialExpander 16 δ (1 / 8))

private lemma card_biregBadConfigs_le {m q : ℕ} {δ : ℝ} (hq : 1 ≤ q)
    (hδ_le : δ ≤ 1 / (q : ℝ)) :
    #(biregBadConfigs m q δ) ≤
      ∑ s ∈ Finset.Icc 2 ⌊δ * ((m * q : ℕ) : ℝ)⌋₊,
        Nat.choose (m * q) s * Nat.choose 16 8 *
          (Nat.choose m (s / 2) * ((s / 2) * q) ^ s * (m * q - s).factorial) ^ 8 *
          ((m * q).factorial) ^ 8 := by
  classical
  let K : ℕ := ⌊δ * ((m * q : ℕ) : ℝ)⌋₊
  let boundSet : Finset (BiregConfig m q) :=
    (Finset.Icc 2 K).biUnion fun s ↦
      ((Finset.univ : Finset (Fin m × Fin q)).powersetCard s).biUnion fun S ↦
        ((Finset.univ : Finset (Fin 16)).powersetCard 8).attach.biUnion fun J ↦
          (Finset.univ : Finset (J.1 → (Finset.univ : Finset (Fin m)).powersetCard (s / 2))).biUnion
            fun f ↦ badForSJF (s / 2) S J.1 f
  have hsub : biregBadConfigs m q δ ⊆ boundSet := by
    intro σ hσ
    have hnot : ¬ (biregGraphOf σ).IsCombinatorialExpander 16 δ (1 / 8) :=
      (Finset.mem_filter.mp hσ).2
    rw [BipartiteGraph.isCombinatorialExpander_iff] at hnot
    push Not at hnot
    obtain ⟨S, hSne, hSlt, hNlt⟩ := hnot (biregGraphOf_isBiregular σ).isLeftRegular
    have hcard_L : Fintype.card (Fin m × Fin q) = m * q := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hcard_L] at hSlt
    have hne1 : #S ≠ 1 := by
      intro h1
      have h16 := card_rightNeighbors_biregGraphOf_of_card_eq_one σ h1
      rw [h16, h1] at hNlt
      norm_num at hNlt
    have hS2 : 2 ≤ #S := by
      have hpos := hSne.card_pos
      omega
    have hSK : #S ≤ K := Nat.le_floor (le_of_lt hSlt)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hSm : #S ≤ m := by
      have hSm_real : (#S : ℝ) < (m : ℝ) := by
        calc
          (#S : ℝ) < δ * ((m * q : ℕ) : ℝ) := hSlt
          _ ≤ (1 / (q : ℝ)) * ((m : ℝ) * (q : ℝ)) := by
              rw [Nat.cast_mul]
              exact mul_le_mul_of_nonneg_right hδ_le (by positivity)
          _ = (m : ℝ) := by field_simp
      exact le_of_lt (Nat.cast_lt.mp hSm_real)
    have hNlt_nat : #((biregGraphOf σ).rightNeighbors S) < 2 * #S := by
      have hNlt' : (#((biregGraphOf σ).rightNeighbors S) : ℝ) < 2 * (#S : ℝ) := by
        linarith [show (1 / 8 : ℝ) * ((16 : ℕ) : ℝ) * (#S : ℝ) = 2 * (#S : ℝ) by norm_num]
      exact_mod_cast hNlt'
    obtain ⟨J, hJ, f, hf⟩ := exists_eight_bad_coords σ hSm hNlt_nat
    rw [Finset.mem_biUnion]
    refine ⟨#S, Finset.mem_Icc.mpr ⟨hS2, hSK⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨⟨J, hJ⟩, Finset.mem_attach _ _, ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨f, Finset.mem_univ f, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hf⟩⟩
  have hcard_le : #(biregBadConfigs m q δ) ≤ #boundSet := Finset.card_le_card hsub
  refine hcard_le.trans ?_
  refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  refine (Finset.card_biUnion_le).trans ?_
  have hS_term :
      ∀ S ∈ (Finset.univ : Finset (Fin m × Fin q)).powersetCard s,
        #(((Finset.univ : Finset (Fin 16)).powersetCard 8).attach.biUnion fun J ↦
          (Finset.univ : Finset (J.1 → (Finset.univ : Finset (Fin m)).powersetCard (s / 2))).biUnion
            fun f ↦ badForSJF (s / 2) S J.1 f) ≤
          Nat.choose 16 8 *
            (Nat.choose m (s / 2) * ((s / 2) * q) ^ s * (m * q - s).factorial) ^ 8 *
            ((m * q).factorial) ^ 8 := by
    intro S hS
    have hs_eq : #S = s := (Finset.mem_powersetCard.mp hS).2
    refine (Finset.card_biUnion_le).trans ?_
    have hJ_term :
        ∀ J ∈ ((Finset.univ : Finset (Fin 16)).powersetCard 8).attach,
          #((Finset.univ :
              Finset (J.1 → (Finset.univ : Finset (Fin m)).powersetCard (s / 2))).biUnion
            fun f ↦ badForSJF (s / 2) S J.1 f) ≤
            (Nat.choose m (s / 2) * ((s / 2) * q) ^ s * (m * q - s).factorial) ^ 8 *
              ((m * q).factorial) ^ 8 := by
      intro J _
      refine (Finset.card_biUnion_le).trans ?_
      calc
        ∑ f : J.1 → (Finset.univ : Finset (Fin m)).powersetCard (s / 2),
            #(badForSJF (s / 2) S J.1 f)
            ≤ ∑ _ : J.1 → (Finset.univ : Finset (Fin m)).powersetCard (s / 2),
                ((((s / 2) * q) ^ s * (m * q - s).factorial) ^ 8 *
                  ((m * q).factorial) ^ 8) := by
              refine Finset.sum_le_sum fun f _ ↦ ?_
              have hle := card_badForSJF_le (s / 2) S J.1 J.2 f
              rwa [hs_eq] at hle
        _ = (Nat.choose m (s / 2)) ^ 8 *
              ((((s / 2) * q) ^ s * (m * q - s).factorial) ^ 8 *
                ((m * q).factorial) ^ 8) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
                Fintype.card_coe, (Finset.mem_powersetCard.mp J.2).2,
                Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = (Nat.choose m (s / 2) * ((s / 2) * q) ^ s * (m * q - s).factorial) ^ 8 *
              ((m * q).factorial) ^ 8 := by ring
    calc
      ∑ J ∈ ((Finset.univ : Finset (Fin 16)).powersetCard 8).attach,
          #((Finset.univ :
              Finset (J.1 → (Finset.univ : Finset (Fin m)).powersetCard (s / 2))).biUnion
            fun f ↦ badForSJF (s / 2) S J.1 f)
          ≤ ∑ _ ∈ ((Finset.univ : Finset (Fin 16)).powersetCard 8).attach,
              ((Nat.choose m (s / 2) * ((s / 2) * q) ^ s * (m * q - s).factorial) ^ 8 *
                ((m * q).factorial) ^ 8) :=
            Finset.sum_le_sum hJ_term
      _ = Nat.choose 16 8 *
            (Nat.choose m (s / 2) * ((s / 2) * q) ^ s * (m * q - s).factorial) ^ 8 *
            ((m * q).factorial) ^ 8 := by
            rw [Finset.sum_const, Finset.card_attach, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
  calc
    ∑ S ∈ (Finset.univ : Finset (Fin m × Fin q)).powersetCard s,
        #(((Finset.univ : Finset (Fin 16)).powersetCard 8).attach.biUnion fun J ↦
          (Finset.univ : Finset (J.1 → (Finset.univ : Finset (Fin m)).powersetCard (s / 2))).biUnion
            fun f ↦ badForSJF (s / 2) S J.1 f)
        ≤ ∑ _ ∈ (Finset.univ : Finset (Fin m × Fin q)).powersetCard s,
            (Nat.choose 16 8 *
              (Nat.choose m (s / 2) * ((s / 2) * q) ^ s * (m * q - s).factorial) ^ 8 *
              ((m * q).factorial) ^ 8) :=
          Finset.sum_le_sum hS_term
    _ = Nat.choose (m * q) s * Nat.choose 16 8 *
          (Nat.choose m (s / 2) * ((s / 2) * q) ^ s * (m * q - s).factorial) ^ 8 *
          ((m * q).factorial) ^ 8 := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
          ring

private lemma biregBadTerm_le_half_pow {m q s : ℕ} {δ : ℝ} (hq : 1 ≤ q)
    (hs2 : 2 ≤ s) (hδ_eq : δ = 1 / ((2 : ℝ) ^ 10 * (6 : ℝ) ^ 8 * (q : ℝ) ^ 2))
    (hs_delta : (s : ℝ) ≤ δ * ((m * q : ℕ) : ℝ)) :
    ((Nat.choose (m * q) s * Nat.choose 16 8 *
        (Nat.choose m (s / 2) * ((s / 2) * q) ^ s * (m * q - s).factorial) ^ 8 *
        ((m * q).factorial) ^ 8 : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) ^ s * (((m * q).factorial : ℝ) ^ 16) := by
  let t : ℕ := s / 2
  have ht1 : 1 ≤ t := by omega
  have hts : t ≤ s := Nat.div_le_self s 2
  have h2ts : s ≤ 2 * (s - t) := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hsm_bound : (s : ℝ) * ((2 : ℝ) ^ 10 * (6 : ℝ) ^ 8 * (q : ℝ)) ≤ (m : ℝ) := by
    have h1 : (s : ℝ) * ((2 : ℝ) ^ 10 * (6 : ℝ) ^ 8 * (q : ℝ) ^ 2) ≤ (m : ℝ) * (q : ℝ) := by
      rw [hδ_eq, Nat.cast_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hs_delta
      linarith
    have h2 :
        ((s : ℝ) * ((2 : ℝ) ^ 10 * (6 : ℝ) ^ 8 * (q : ℝ))) * (q : ℝ) ≤ (m : ℝ) * (q : ℝ) := by
      calc
        ((s : ℝ) * ((2 : ℝ) ^ 10 * (6 : ℝ) ^ 8 * (q : ℝ))) * (q : ℝ)
            = (s : ℝ) * ((2 : ℝ) ^ 10 * (6 : ℝ) ^ 8 * (q : ℝ) ^ 2) := by ring
        _ ≤ (m : ℝ) * (q : ℝ) := h1
    exact le_of_mul_le_mul_right h2 hq_pos
  have hsm : s ≤ m := by
    have h1 : (s : ℝ) ≤ (m : ℝ) := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ 10 * (6 : ℝ) ^ 8 * (q : ℝ) := by nlinarith
      nlinarith
    exact Nat.cast_le.mp h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hsm)
  have h2sm : 2 * s ≤ m := by
    have h1 : (2 : ℝ) * (s : ℝ) ≤ (m : ℝ) := by
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ 10 * (6 : ℝ) ^ 8 * (q : ℝ) := by nlinarith
      nlinarith
    exact_mod_cast h1
  have h2s_mq : 2 * s ≤ m * q := by
    calc
      2 * s ≤ m := h2sm
      _ = m * 1 := (Nat.mul_one m).symm
      _ ≤ m * q := Nat.mul_le_mul_left m hq
  have hfac_sub :
      (((m * q - s).factorial : ℝ) / ((m * q).factorial : ℝ)) ≤
        (2 / ((m : ℝ) * (q : ℝ))) ^ s := by
    have hnat1 : (m * q - s) ^ s * (m * q - s).factorial ≤ (m * q).factorial := by
      calc
        (m * q - s) ^ s * (m * q - s).factorial
            ≤ (m * q).descFactorial s * (m * q - s).factorial :=
              Nat.mul_le_mul_right _ (sub_pow_le_descFactorial (m * q) s)
        _ = (s.factorial * (m * q).choose s) * (m * q - s).factorial := by
              rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ = (m * q).choose s * s.factorial * (m * q - s).factorial := by ring
        _ = (m * q).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
    have hreal1 :
        (((m * q - s : ℕ) : ℝ) ^ s) * ((m * q - s).factorial : ℝ) ≤ ((m * q).factorial : ℝ) := by
      exact_mod_cast hnat1
    have hsub_ge : (m : ℝ) * (q : ℝ) / 2 ≤ ((m * q - s : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]
      have : (2 : ℝ) * (s : ℝ) ≤ (m : ℝ) * (q : ℝ) := by exact_mod_cast h2s_mq
      linarith
    have hpow_ge : ((m : ℝ) * (q : ℝ) / 2) ^ s ≤ ((m * q - s : ℕ) : ℝ) ^ s :=
      pow_le_pow_left₀ (by positivity) hsub_ge s
    have hfac_pos : (0 : ℝ) < ((m * q).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmul2 :
        ((m * q - s).factorial : ℝ) * ((m : ℝ) * (q : ℝ) / 2) ^ s ≤ ((m * q).factorial : ℝ) := by
      calc
        ((m * q - s).factorial : ℝ) * ((m : ℝ) * (q : ℝ) / 2) ^ s
            ≤ ((m * q - s).factorial : ℝ) * ((m * q - s : ℕ) : ℝ) ^ s :=
              mul_le_mul_of_nonneg_left hpow_ge (Nat.cast_nonneg _)
        _ ≤ ((m * q).factorial : ℝ) := by linarith
    rw [div_le_iff₀ hfac_pos]
    calc
      ((m * q - s).factorial : ℝ)
          = (2 / ((m : ℝ) * (q : ℝ))) ^ s *
              (((m * q - s).factorial : ℝ) * ((m : ℝ) * (q : ℝ) / 2) ^ s) := by
            have hinv :
                (2 / ((m : ℝ) * (q : ℝ))) ^ s * ((m : ℝ) * (q : ℝ) / 2) ^ s = 1 := by
              rw [← mul_pow]
              have : (2 / ((m : ℝ) * (q : ℝ))) * ((m : ℝ) * (q : ℝ) / 2) = 1 := by field_simp
              rw [this, one_pow]
            calc
              ((m * q - s).factorial : ℝ)
                  = 1 * ((m * q - s).factorial : ℝ) := (one_mul _).symm
              _ = ((2 / ((m : ℝ) * (q : ℝ))) ^ s * ((m : ℝ) * (q : ℝ) / 2) ^ s) *
                    ((m * q - s).factorial : ℝ) := by rw [hinv]
              _ = (2 / ((m : ℝ) * (q : ℝ))) ^ s *
                    (((m * q - s).factorial : ℝ) * ((m : ℝ) * (q : ℝ) / 2) ^ s) := by ring
      _ ≤ (2 / ((m : ℝ) * (q : ℝ))) ^ s * ((m * q).factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hmul2 (by positivity)
  have hinner_ratio :
      (Nat.choose m t : ℝ) * ((((t * q : ℕ) : ℝ) ^ s) * ((m * q - s).factorial : ℝ)) /
          ((m * q).factorial : ℝ) ≤
        (6 : ℝ) ^ s * ((t : ℝ) / (m : ℝ)) ^ (s - t) := by
    have hch : (Nat.choose m t : ℝ) ≤ (3 * (m : ℝ) / (t : ℝ)) ^ t :=
      choose_le_three_mul_div_pow m t ht1
    have hprod_fac :
        ((((t * q : ℕ) : ℝ) ^ s) * ((m * q - s).factorial : ℝ)) / ((m * q).factorial : ℝ) ≤
          (2 * (t : ℝ) / (m : ℝ)) ^ s := by
      rw [mul_div_assoc]
      calc
        (((t * q : ℕ) : ℝ) ^ s) * (((m * q - s).factorial : ℝ) / ((m * q).factorial : ℝ))
            ≤ (((t * q : ℕ) : ℝ) ^ s) * (2 / ((m : ℝ) * (q : ℝ))) ^ s :=
              mul_le_mul_of_nonneg_left hfac_sub (by positivity)
        _ = (2 * (t : ℝ) / (m : ℝ)) ^ s := by
              rw [← mul_pow, Nat.cast_mul]
              congr 1
              field_simp
    have hsplit :
        (3 * (m : ℝ) / (t : ℝ)) ^ t * (2 * (t : ℝ) / (m : ℝ)) ^ s =
          ((3 : ℝ) ^ t * (2 : ℝ) ^ s) * ((t : ℝ) / (m : ℝ)) ^ (s - t) := by
      have ht_add : t + (s - t) = s := Nat.add_sub_of_le hts
      have hpow_2 :
          (2 * (t : ℝ) / (m : ℝ)) ^ s =
            (2 * (t : ℝ) / (m : ℝ)) ^ t * (2 * (t : ℝ) / (m : ℝ)) ^ (s - t) := by
        rw [← pow_add, ht_add]
      have hpow_2s : (2 : ℝ) ^ s = (2 : ℝ) ^ t * (2 : ℝ) ^ (s - t) := by
        rw [← pow_add, ht_add]
      have hcancel :
          (3 * (m : ℝ) / (t : ℝ)) ^ t * (2 * (t : ℝ) / (m : ℝ)) ^ t =
            (3 : ℝ) ^ t * (2 : ℝ) ^ t := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        field_simp
      calc
        (3 * (m : ℝ) / (t : ℝ)) ^ t * (2 * (t : ℝ) / (m : ℝ)) ^ s
            = (3 * (m : ℝ) / (t : ℝ)) ^ t *
                ((2 * (t : ℝ) / (m : ℝ)) ^ t * (2 * (t : ℝ) / (m : ℝ)) ^ (s - t)) := by
              rw [hpow_2]
        _ = ((3 * (m : ℝ) / (t : ℝ)) ^ t * (2 * (t : ℝ) / (m : ℝ)) ^ t) *
              (2 * (t : ℝ) / (m : ℝ)) ^ (s - t) := by ring
        _ = ((3 : ℝ) ^ t * (2 : ℝ) ^ t) * (2 * (t : ℝ) / (m : ℝ)) ^ (s - t) := by rw [hcancel]
        _ = ((3 : ℝ) ^ t * ((2 : ℝ) ^ t * (2 : ℝ) ^ (s - t))) *
              ((t : ℝ) / (m : ℝ)) ^ (s - t) := by
              rw [show 2 * (t : ℝ) / (m : ℝ) = 2 * ((t : ℝ) / (m : ℝ)) by ring, mul_pow]
              ring
        _ = ((3 : ℝ) ^ t * (2 : ℝ) ^ s) * ((t : ℝ) / (m : ℝ)) ^ (s - t) := by
              rw [← hpow_2s]
    have h32 : (3 : ℝ) ^ t * (2 : ℝ) ^ s ≤ (6 : ℝ) ^ s := by
      calc
        (3 : ℝ) ^ t * (2 : ℝ) ^ s ≤ (3 : ℝ) ^ s * (2 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hts) (by positivity)
        _ = (6 : ℝ) ^ s := by
          rw [← mul_pow]
          norm_num
    calc
      (Nat.choose m t : ℝ) * ((((t * q : ℕ) : ℝ) ^ s) * ((m * q - s).factorial : ℝ)) /
          ((m * q).factorial : ℝ)
          = (Nat.choose m t : ℝ) *
              (((((t * q : ℕ) : ℝ) ^ s) * ((m * q - s).factorial : ℝ)) /
                ((m * q).factorial : ℝ)) := by ring
      _ ≤ (3 * (m : ℝ) / (t : ℝ)) ^ t * (2 * (t : ℝ) / (m : ℝ)) ^ s :=
            mul_le_mul hch hprod_fac (by positivity) (by positivity)
      _ = ((3 : ℝ) ^ t * (2 : ℝ) ^ s) * ((t : ℝ) / (m : ℝ)) ^ (s - t) := hsplit
      _ ≤ (6 : ℝ) ^ s * ((t : ℝ) / (m : ℝ)) ^ (s - t) :=
            mul_le_mul_of_nonneg_right h32 (by positivity)
  have hinner_pow8 :
      ((Nat.choose m t : ℝ) * ((((t * q : ℕ) : ℝ) ^ s) * ((m * q - s).factorial : ℝ)) /
          ((m * q).factorial : ℝ)) ^ 8 ≤
        ((6 : ℝ) ^ 8) ^ s * ((s : ℝ) / (2 * (m : ℝ))) ^ (4 * s) := by
    have htm_le_one : (t : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]
      exact Nat.cast_le.mpr (hts.trans hsm)
    have htm_le_half : (t : ℝ) / (m : ℝ) ≤ (s : ℝ) / (2 * (m : ℝ)) := by
      have ht_le_s2 : (t : ℝ) ≤ (s : ℝ) / 2 := by
        have : (2 : ℝ) * (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.mul_div_le s 2
        linarith
      calc
        (t : ℝ) / (m : ℝ) ≤ ((s : ℝ) / 2) / (m : ℝ) :=
          div_le_div_of_nonneg_right ht_le_s2 (le_of_lt hm_pos)
        _ = (s : ℝ) / (2 * (m : ℝ)) := by ring
    have hpow_tm :
        (((t : ℝ) / (m : ℝ)) ^ (s - t)) ^ 8 ≤ ((s : ℝ) / (2 * (m : ℝ))) ^ (4 * s) := by
      calc
        (((t : ℝ) / (m : ℝ)) ^ (s - t)) ^ 8
            = (((t : ℝ) / (m : ℝ)) ^ (2 * (s - t))) ^ 4 := by ring
        _ ≤ (((t : ℝ) / (m : ℝ)) ^ s) ^ 4 :=
            pow_le_pow_left₀ (by positivity)
              (pow_le_pow_of_le_one (by positivity) htm_le_one h2ts) 4
        _ = ((t : ℝ) / (m : ℝ)) ^ (4 * s) := by ring
        _ ≤ ((s : ℝ) / (2 * (m : ℝ))) ^ (4 * s) :=
            pow_le_pow_left₀ (by positivity) htm_le_half (4 * s)
    have h68 : ((6 : ℝ) ^ s) ^ 8 = ((6 : ℝ) ^ 8) ^ s := by
      rw [← pow_mul, ← pow_mul, mul_comm s 8]
    calc
      ((Nat.choose m t : ℝ) * ((((t * q : ℕ) : ℝ) ^ s) * ((m * q - s).factorial : ℝ)) /
          ((m * q).factorial : ℝ)) ^ 8
          ≤ ((6 : ℝ) ^ s * ((t : ℝ) / (m : ℝ)) ^ (s - t)) ^ 8 :=
            pow_le_pow_left₀ (by positivity) hinner_ratio 8
      _ = ((6 : ℝ) ^ 8) ^ s * (((t : ℝ) / (m : ℝ)) ^ (s - t)) ^ 8 := by
            rw [mul_pow, h68]
      _ ≤ ((6 : ℝ) ^ 8) ^ s * ((s : ℝ) / (2 * (m : ℝ))) ^ (4 * s) :=
            mul_le_mul_of_nonneg_left hpow_tm (by positivity)
  have hbase_le :
      (3 * ((m * q : ℕ) : ℝ) / (s : ℝ)) * (6 : ℝ) ^ 8 * ((s : ℝ) / (2 * (m : ℝ))) ^ 4 ≤
        1 / (2 : ℝ) ^ 10 := by
    have hsm_le1 : (s : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hsm)
    have hcube : ((s : ℝ) / (m : ℝ)) ^ 3 ≤ (s : ℝ) / (m : ℝ) := by
      calc
        ((s : ℝ) / (m : ℝ)) ^ 3 = ((s : ℝ) / (m : ℝ)) ^ 2 * ((s : ℝ) / (m : ℝ)) := by ring
        _ ≤ 1 ^ 2 * ((s : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsm_le1 2) (by positivity)
        _ = (s : ℝ) / (m : ℝ) := by ring
    have hrew :
        (3 * ((m * q : ℕ) : ℝ) / (s : ℝ)) * (6 : ℝ) ^ 8 * ((s : ℝ) / (2 * (m : ℝ))) ^ 4 =
          (3 * (6 : ℝ) ^ 8 * (q : ℝ) / 16) * ((s : ℝ) / (m : ℝ)) ^ 3 := by
      rw [Nat.cast_mul]
      field_simp
      ring
    rw [hrew]
    calc
      (3 * (6 : ℝ) ^ 8 * (q : ℝ) / 16) * ((s : ℝ) / (m : ℝ)) ^ 3
          ≤ (3 * (6 : ℝ) ^ 8 * (q : ℝ) / 16) * ((s : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = (3 / 16 : ℝ) * (((s : ℝ) * ((6 : ℝ) ^ 8 * (q : ℝ))) / (m : ℝ)) := by ring
      _ ≤ (3 / 16 : ℝ) * (1 / (2 : ℝ) ^ 10) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [div_le_div_iff₀ hm_pos (by positivity)]
            linarith
      _ ≤ 1 / (2 : ℝ) ^ 10 := by norm_num
  have hpow_half : (2 : ℝ) ^ 16 * (1 / (2 : ℝ) ^ 10) ^ s ≤ (1 / 2 : ℝ) ^ s := by
    have hs_split : 2 + (s - 2) = s := Nat.add_sub_of_le hs2
    have hsub_le : (1 / (2 : ℝ) ^ 10) ^ (s - 2) ≤ (1 / 2 : ℝ) ^ (s - 2) :=
      pow_le_pow_left₀ (by positivity) (by norm_num) (s - 2)
    calc
      (2 : ℝ) ^ 16 * (1 / (2 : ℝ) ^ 10) ^ s
          = (2 : ℝ) ^ 16 * ((1 / (2 : ℝ) ^ 10) ^ 2 * (1 / (2 : ℝ) ^ 10) ^ (s - 2)) := by
            conv_lhs => rw [← hs_split, pow_add]
      _ ≤ (2 : ℝ) ^ 16 * ((1 / (2 : ℝ) ^ 10) ^ 2 * (1 / 2 : ℝ) ^ (s - 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_le (by positivity))
              (by positivity)
      _ = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (s - 2)) := by ring
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ s := by
            rw [← pow_add, hs_split]
      _ ≤ 1 * (1 / 2 : ℝ) ^ s := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (1 / 2 : ℝ) ^ s := one_mul _
  have hch_mq : (Nat.choose (m * q) s : ℝ) ≤ (3 * ((m * q : ℕ) : ℝ) / (s : ℝ)) ^ s :=
    choose_le_three_mul_div_pow (m * q) s (by omega)
  have hch_16 : (Nat.choose 16 8 : ℝ) ≤ (2 : ℝ) ^ 16 := by
    exact_mod_cast (by decide : Nat.choose 16 8 ≤ 2 ^ 16)
  have hfac_pos : (0 : ℝ) < ((m * q).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hmain_div :
      (Nat.choose (m * q) s : ℝ) * (Nat.choose 16 8 : ℝ) *
          ((Nat.choose m t : ℝ) * ((((t * q : ℕ) : ℝ) ^ s) * ((m * q - s).factorial : ℝ)) /
            ((m * q).factorial : ℝ)) ^ 8 ≤
        (1 / 2 : ℝ) ^ s := by
    calc
      (Nat.choose (m * q) s : ℝ) * (Nat.choose 16 8 : ℝ) *
          ((Nat.choose m t : ℝ) * ((((t * q : ℕ) : ℝ) ^ s) * ((m * q - s).factorial : ℝ)) /
            ((m * q).factorial : ℝ)) ^ 8
          ≤ (3 * ((m * q : ℕ) : ℝ) / (s : ℝ)) ^ s * (2 : ℝ) ^ 16 *
              (((6 : ℝ) ^ 8) ^ s * ((s : ℝ) / (2 * (m : ℝ))) ^ (4 * s)) := by
            refine mul_le_mul (mul_le_mul hch_mq hch_16 (by positivity) (by positivity))
              hinner_pow8 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ 16 *
            ((3 * ((m * q : ℕ) : ℝ) / (s : ℝ)) *
              ((6 : ℝ) ^ 8 * ((s : ℝ) / (2 * (m : ℝ))) ^ 4)) ^ s := by
            have h4s :
                ((s : ℝ) / (2 * (m : ℝ))) ^ (4 * s) = (((s : ℝ) / (2 * (m : ℝ))) ^ 4) ^ s := by
              rw [pow_mul]
            rw [h4s, ← mul_pow]
            have hcomm :
                (3 * ((m * q : ℕ) : ℝ) / (s : ℝ)) ^ s * (2 : ℝ) ^ 16 *
                  ((6 : ℝ) ^ 8 * ((s : ℝ) / (2 * (m : ℝ))) ^ 4) ^ s =
                (2 : ℝ) ^ 16 * ((3 * ((m * q : ℕ) : ℝ) / (s : ℝ)) ^ s *
                  ((6 : ℝ) ^ 8 * ((s : ℝ) / (2 * (m : ℝ))) ^ 4) ^ s) := by ring
            rw [hcomm, ← mul_pow]
      _ = (2 : ℝ) ^ 16 *
            ((3 * ((m * q : ℕ) : ℝ) / (s : ℝ)) * (6 : ℝ) ^ 8 *
              ((s : ℝ) / (2 * (m : ℝ))) ^ 4) ^ s := by
            congr 2
            ring
      _ ≤ (2 : ℝ) ^ 16 * (1 / (2 : ℝ) ^ 10) ^ s :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le s) (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ s := hpow_half
  have h_id :
      ((Nat.choose (m * q) s * Nat.choose 16 8 *
          (Nat.choose m t * (t * q) ^ s * (m * q - s).factorial) ^ 8 *
          ((m * q).factorial) ^ 8 : ℕ) : ℝ) =
        ((Nat.choose (m * q) s : ℝ) * (Nat.choose 16 8 : ℝ) *
          ((Nat.choose m t : ℝ) * ((((t * q : ℕ) : ℝ) ^ s) * ((m * q - s).factorial : ℝ)) /
            ((m * q).factorial : ℝ)) ^ 8) *
          (((m * q).factorial : ℝ) ^ 16) := by
    push_cast
    field_simp
  calc
    ((Nat.choose (m * q) s * Nat.choose 16 8 *
        (Nat.choose m (s / 2) * ((s / 2) * q) ^ s * (m * q - s).factorial) ^ 8 *
        ((m * q).factorial) ^ 8 : ℕ) : ℝ)
        = ((Nat.choose (m * q) s : ℝ) * (Nat.choose 16 8 : ℝ) *
            ((Nat.choose m t : ℝ) * ((((t * q : ℕ) : ℝ) ^ s) * ((m * q - s).factorial : ℝ)) /
              ((m * q).factorial : ℝ)) ^ 8) *
            (((m * q).factorial : ℝ) ^ 16) := h_id
    _ ≤ (1 / 2 : ℝ) ^ s * (((m * q).factorial : ℝ) ^ 16) :=
        mul_le_mul_of_nonneg_right hmain_div (by positivity)

private lemma sum_Icc_two_half_pow_lt_one (K : ℕ) :
    ∑ s ∈ Finset.Icc 2 K, (1 / 2 : ℝ) ^ s < 1 := by
  have h1 : ∀ N : ℕ, ∑ s ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ s ≤ 1 - (1 / 2 : ℝ) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hpow : (1 / 2 : ℝ) ^ (N + 1) = (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) := pow_succ _ N
      linarith
  have hsub : Finset.Icc 2 K ⊆ Finset.Icc 1 K := by
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun s ↦ (1 / 2 : ℝ) ^ s) (fun _ _ _ ↦ by positivity)
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ K := by positivity
  linarith [h1 K]

private lemma exists_biregular_combinatorialExpander {q : ℕ} (hq : 1 ≤ q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ G : BipartiteGraph (Fin (m * q)) (Fin m × Fin 16),
        G.IsBiregular 16 q ∧ G.IsCombinatorialExpander 16 δ (1 / 8) := by
  classical
  let δ : ℝ := 1 / ((2 : ℝ) ^ 10 * (6 : ℝ) ^ 8 * (q : ℝ) ^ 2)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / (q : ℝ) := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) hq_pos]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ 10 * (6 : ℝ) ^ 8 := by norm_num
    nlinarith
  refine ⟨δ, hδ_pos, fun m hm ↦ ?_⟩
  have hex : ∃ σ : BiregConfig m q, (biregGraphOf σ).IsCombinatorialExpander 16 δ (1 / 8) := by
    by_contra hno
    push Not at hno
    have hbad_univ : biregBadConfigs m q δ = Finset.univ := by
      ext σ
      exact ⟨fun _ ↦ Finset.mem_univ σ, fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hno σ⟩⟩
    have hcard_univ : #(biregBadConfigs m q δ) = ((m * q).factorial) ^ 16 := by
      rw [hbad_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    let K : ℕ := ⌊δ * ((m * q : ℕ) : ℝ)⌋₊
    have hnat0 : ((m * q).factorial) ^ 16 ≤
        ∑ s ∈ Finset.Icc 2 K,
          Nat.choose (m * q) s * Nat.choose 16 8 *
            (Nat.choose m (s / 2) * ((s / 2) * q) ^ s * (m * q - s).factorial) ^ 8 *
            ((m * q).factorial) ^ 8 := by
      rw [← hcard_univ]
      exact card_biregBadConfigs_le hq hδ_le
    have hsum_le :
        (((m * q).factorial : ℝ) ^ 16) ≤
          ∑ s ∈ Finset.Icc 2 K, (1 / 2 : ℝ) ^ s * (((m * q).factorial : ℝ) ^ 16) := by
      have hnat :
          (((m * q).factorial : ℝ) ^ 16) ≤
            ((∑ s ∈ Finset.Icc 2 K,
              Nat.choose (m * q) s * Nat.choose 16 8 *
                (Nat.choose m (s / 2) * ((s / 2) * q) ^ s * (m * q - s).factorial) ^ 8 *
                ((m * q).factorial) ^ 8 : ℕ) : ℝ) := by
        exact_mod_cast hnat0
      rw [Nat.cast_sum] at hnat
      refine hnat.trans (Finset.sum_le_sum fun s hs ↦ ?_)
      have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
      have hsK : s ≤ K := (Finset.mem_Icc.mp hs).2
      have hs_delta : (s : ℝ) ≤ δ * ((m * q : ℕ) : ℝ) :=
        (Nat.cast_le.mpr hsK).trans (Nat.floor_le (by positivity))
      exact biregBadTerm_le_half_pow hq hs2 rfl hs_delta
    have hΩ_pos : (0 : ℝ) < ((m * q).factorial : ℝ) ^ 16 :=
      pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) 16
    have hlt : (((m * q).factorial : ℝ) ^ 16) < ((m * q).factorial : ℝ) ^ 16 := by
      calc
        ((m * q).factorial : ℝ) ^ 16
            ≤ ∑ s ∈ Finset.Icc 2 K, (1 / 2 : ℝ) ^ s * (((m * q).factorial : ℝ) ^ 16) := hsum_le
        _ = (∑ s ∈ Finset.Icc 2 K, (1 / 2 : ℝ) ^ s) * (((m * q).factorial : ℝ) ^ 16) := by
              rw [← Finset.sum_mul]
        _ < 1 * (((m * q).factorial : ℝ) ^ 16) :=
              mul_lt_mul_of_pos_right (sum_Icc_two_half_pow_lt_one K) hΩ_pos
        _ = ((m * q).factorial : ℝ) ^ 16 := one_mul _
    exact lt_irrefl _ hlt
  obtain ⟨σ, hexp⟩ := hex
  let G : BipartiteGraph (Fin (m * q)) (Fin m × Fin 16) :=
    BipartiteGraph.ofAdj (fun u v ↦ (biregGraphOf σ).Adj (finProdFinEquiv.symm u) v)
  let e : G.Iso (biregGraphOf σ) :=
    { topEquiv := finProdFinEquiv.symm
      botEquiv := Equiv.refl _
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hbireg : G.IsBiregular 16 q :=
    (e.isBiregular_iff 16 q).mpr (biregGraphOf_isBiregular σ)
  exact ⟨G, hbireg, (e.isCombinatorialExpander_iff 16 δ (1 / 8)).mpr hexp⟩

/-- Concrete intended-domain non-vacuity witness instantiating `comb_UN_single` on a
$(16, q)$-biregular $(16, \delta, 1/8)$-combinatorial expander with $16 / \mu \le q$ and
$1 \le c$. -/
theorem comb_UN_single_witness :
    ∃ (δ : ℝ) (c n : ℕ) (R' : Type) (_ : Fintype R') (H : BipartiteGraph (Fin n) R'),
      0 < δ ∧ 1 ≤ c ∧ 1 ≤ n ∧
      H.IsLeftRegular c ∧
      H.IsUnbalanced (1 / 2) ∧
      H.IsStrongUniqueNeighborExpander c δ ((1 - 1 / 2) * (1 / 8)) := by
  obtain ⟨μ, c, hμ, hc, hsingle⟩ := comb_UN_single
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) 16
  let q : ℕ := max 1 ⌈(16 : ℝ) / μ⌉₊
  have hq1 : 1 ≤ q := le_max_left 1 _
  have hd₂_ge : (16 : ℝ) / μ ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  obtain ⟨δ, hδ, hex⟩ := exists_biregular_combinatorialExpander hq1
  obtain ⟨G, hbireg, hexp⟩ := hex 1 (le_refl 1)
  obtain ⟨R', instR', H, hreg, hunb, hstrong⟩ := hsingle δ (1 * q) G q hd₂_ge hbireg hexp
  exact ⟨δ, c, 1 * q, R', instR', H, hδ, hc (by omega), by omega, hreg, hunb, hstrong⟩

/-- Concrete intended-domain non-vacuity witness instantiating `thm_comb_UN` on an unbounded
infinite family of $(16, q)$-biregular $(16, \delta, 1/8)$-combinatorial expanders on
$n_k = (k + 1) q$ left vertices with $16 / \mu \le q$ and $1 \le c$. -/
theorem thm_comb_UN_witness :
    ∃ (δ : ℝ) (c : ℕ) (n : ℕ → ℕ) (R' : ℕ → Type) (_ : ∀ k, Fintype (R' k))
      (H : ∀ k : ℕ, BipartiteGraph (Fin (n k)) (R' k)),
      0 < δ ∧ 1 ≤ c ∧ StrictMono n ∧ (∀ N : ℕ, ∃ k : ℕ, N ≤ n k) ∧
      (∀ k, (H k).IsLeftRegular c) ∧
      (∀ k, (H k).IsUnbalanced (1 / 2)) ∧
      (∀ k, (H k).IsStrongUniqueNeighborExpander c δ ((1 - 1 / 2) * (1 / 8))) := by
  obtain ⟨μ, c, hμ, hc, hfam⟩ := thm_comb_UN
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) 16
  let q : ℕ := max 1 ⌈(16 : ℝ) / μ⌉₊
  have hq1 : 1 ≤ q := le_max_left 1 _
  have hd₂_ge : (16 : ℝ) / μ ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  obtain ⟨δ, hδ, hex⟩ := exists_biregular_combinatorialExpander hq1
  let n : ℕ → ℕ := fun k ↦ (k + 1) * q
  have hn_mono : StrictMono n := fun a b hab ↦
    Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hab 1) hq1
  have hn_unb : ∀ N : ℕ, ∃ k : ℕ, N ≤ n k := fun N ↦ ⟨N, by
    calc
      N ≤ N + 1 := Nat.le_succ N
      _ = (N + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (N + 1) * q := Nat.mul_le_mul_left (N + 1) hq1⟩
  have hG_ex : ∀ k : ℕ, ∃ G : BipartiteGraph (Fin (n k)) (Fin (k + 1) × Fin 16),
      G.IsBiregular 16 q ∧ G.IsCombinatorialExpander 16 δ (1 / 8) :=
    fun k ↦ hex (k + 1) (Nat.le_add_left 1 k)
  obtain ⟨R', instR', H, hreg, hunb, hstrong⟩ := hfam δ n (fun k ↦ Fin (k + 1) × Fin 16)
    (fun k ↦ (hG_ex k).choose) (fun _ ↦ q) (fun _ ↦ hd₂_ge)
    (fun k ↦ (hG_ex k).choose_spec.1) (fun k ↦ (hG_ex k).choose_spec.2)
  exact ⟨δ, c, n, R', instR', H, hδ, hc (by omega), hn_mono, hn_unb, hreg, hunb, hstrong⟩

end BiregularWitnesses

end Papers.arxiv_2310_19149
