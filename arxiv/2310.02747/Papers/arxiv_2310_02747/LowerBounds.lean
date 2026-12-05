module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Arras, Felix Joos, "Independent
   Sets in Discrete Tori of Odd Sidelength", arXiv:2310.02747, https://arxiv.org/abs/2310.02747,
   DOI: https://doi.org/10.1137/24m1703288. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02747.MaxIndepSets
public import Papers.arxiv_2310_02747.ProbabilisticBounds

/-!
# Asymptotic Lower Bounds on Independent Sets in Odd Discrete Tori

This module formalizes the two asymptotic lower bounds on $|\mathcal{I}(\mathbb{Z}_m^n)|$ from
Sections 1 and 3 of Patrick Arras and Felix Joos, *Independent Sets in Discrete Tori of Odd
Sidelength* (`arXiv:2310.02747`), proved under standard Lean axioms.

## Main declarations

- **Tight lower bound for $\mathbb{Z}_3^n$**: `discreteTorus_three_indep_lower_bound`,
  `discreteTorus_three_indep_lower_bound_littleO`, showing $|\mathcal{I}(\mathbb{Z}_3^n)| \ge
  (1 - o(1)) \cdot 3 \cdot 2^{n-1} \cdot 2^{3^{n-1}} \exp((3/2)^{n-1})$.
- **General odd-sidelength lower bound for $\mathbb{Z}_m^n$**:
  `discreteTorus_odd_indep_lower_bound`, `discreteTorus_odd_indep_lower_bound_littleO`, showing
  $|\mathcal{I}(\mathbb{Z}_m^n)| \ge 2^{\lfloor m/2 \rfloor m^{n-1}}
  \exp((1 - o(1)) (m/2)^{n-1})$ for all odd $m \ge 3$.

## Source correspondence

Corresponds to `indepsets_odd_tori.tex` (`arXiv:2310.02747`):
- `\label{thm: lowerboundK3}` (`L226–228`, proof `L482–504`):
  `discreteTorus_three_indep_lower_bound`, `discreteTorus_three_indep_lower_bound_littleO`.
- `\label{thm: lowerboundKm}` (`L239–241`, proof `L570–588`):
  `discreteTorus_odd_indep_lower_bound`, `discreteTorus_odd_indep_lower_bound_littleO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_02747

/-! ### 1. Neighbors Between Vertex Classes and Induced Degree Lemmas -/

section ClassNeighborhoods

private lemma fin_one_ne_zero {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (1 : Fin m) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 1 % m = 0 % m at hv
  rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hv
  omega

private lemma update_step_injective {m n : ℕ} (f : Fin m → Fin m)
    (hf : ∀ a : Fin m, f a ≠ a) (v : Fin n → Fin m) :
    Function.Injective fun j : Fin n ↦ Function.update v j (f (v j)) := by
  intro j₁ j₂ heq
  by_contra hne
  have hval := congrFun heq j₁
  dsimp only at hval
  rw [Function.update_self, Function.update_of_ne hne] at hval
  exact hf (v j₁) hval

private lemma update_add_one_injective {m n : ℕ} [NeZero m] (hm : 2 ≤ m) (v : Fin n → Fin m) :
    Function.Injective fun j : Fin n ↦ Function.update v j (v j + 1) :=
  update_step_injective (· + 1) (fun a h ↦ fin_one_ne_zero hm (by
    calc (1 : Fin m) = (a + 1) - a := (add_sub_cancel_left a 1).symm
      _ = a - a := by rw [h]
      _ = 0 := sub_self a)) v

private lemma update_sub_one_injective {m n : ℕ} [NeZero m] (hm : 2 ≤ m) (v : Fin n → Fin m) :
    Function.Injective fun j : Fin n ↦ Function.update v j (v j - 1) :=
  update_step_injective (· - 1) (fun a h ↦ fin_one_ne_zero hm (by
    calc (1 : Fin m) = a - (a - 1) := (sub_sub_cancel a 1).symm
      _ = a - a := by rw [h]
      _ = 0 := sub_self a)) v

private lemma card_neighborFinset_inter_eq_of_classSet_add {m n : ℕ} [NeZero m] (hm : 3 ≤ m)
    (v : Fin n → Fin m) (S : Finset (Fin n → Fin m))
    [Fintype ((discreteTorus m n).neighborSet v)]
    (hsub : classSet m n (vertexClass v + 1) ⊆ S)
    (hdisj : Disjoint (classSet m n (vertexClass v - 1)) S) :
    ((discreteTorus m n).neighborFinset v ∩ S).card = n := by
  have heq : (discreteTorus m n).neighborFinset v ∩ S =
      Finset.univ.image fun j : Fin n ↦ Function.update v j (v j + 1) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hwN, hwS⟩
      have hwN' := hwN
      rw [discreteTorus_neighborFinset_eq hm v] at hwN'
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hwN'
      rcases hwN' with ⟨j, rfl | rfl⟩
      · exfalso
        exact Finset.disjoint_left.mp hdisj
          (mem_classSet.mpr (by rw [vertexClass_update]; abel)) hwS
      · exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      have hwN : Function.update v j (v j + 1) ∈ (discreteTorus m n).neighborFinset v := by
        rw [discreteTorus_neighborFinset_eq hm v]
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      exact ⟨hwN, hsub (mem_classSet.mpr (by rw [vertexClass_update]; abel))⟩
  rw [heq, Finset.card_image_of_injective _ (update_add_one_injective (by omega) v),
    Finset.card_univ, Fintype.card_fin]

private lemma card_neighborFinset_inter_eq_of_classSet_sub {m n : ℕ} [NeZero m] (hm : 3 ≤ m)
    (v : Fin n → Fin m) (S : Finset (Fin n → Fin m))
    [Fintype ((discreteTorus m n).neighborSet v)]
    (hsub : classSet m n (vertexClass v - 1) ⊆ S)
    (hdisj : Disjoint (classSet m n (vertexClass v + 1)) S) :
    ((discreteTorus m n).neighborFinset v ∩ S).card = n := by
  have heq : (discreteTorus m n).neighborFinset v ∩ S =
      Finset.univ.image fun j : Fin n ↦ Function.update v j (v j - 1) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hwN, hwS⟩
      have hwN' := hwN
      rw [discreteTorus_neighborFinset_eq hm v] at hwN'
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hwN'
      rcases hwN' with ⟨j, rfl | rfl⟩
      · exact ⟨j, rfl⟩
      · exfalso
        exact Finset.disjoint_left.mp hdisj
          (mem_classSet.mpr (by rw [vertexClass_update]; abel)) hwS
    · rintro ⟨j, rfl⟩
      have hwN : Function.update v j (v j - 1) ∈ (discreteTorus m n).neighborFinset v := by
        rw [discreteTorus_neighborFinset_eq hm v]
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
      exact ⟨hwN, hsub (mem_classSet.mpr (by rw [vertexClass_update]; abel))⟩
  rw [heq, Finset.card_image_of_injective _ (update_sub_one_injective (by omega) v),
    Finset.card_univ, Fintype.card_fin]

private lemma degree_induce_eq_card_neighborFinset_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] (v : ↥(S : Set V)) :
    (G.induce (S : Set V)).degree v = (G.neighborFinset v.1 ∩ S).card := by
  rw [SimpleGraph.degree]
  refine Finset.card_bij (fun u _ ↦ u.1)
    (fun u hu ↦ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      (((G.induce (S : Set V)).mem_neighborFinset v u).mp hu), Finset.mem_coe.mp u.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, Finset.mem_coe.mpr (Finset.mem_inter.mp hw).2⟩,
      ((G.induce (S : Set V)).mem_neighborFinset v _).mpr
        ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1), rfl⟩)

private lemma degree_induce_compl_eq_card_neighborFinset_inter {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V)
    [DecidableRel (G.induce (I : Set V)ᶜ).Adj] (v : ↥(I : Set V)ᶜ) :
    (G.induce (I : Set V)ᶜ).degree v = (G.neighborFinset v.1 ∩ (Finset.univ \ I)).card := by
  rw [SimpleGraph.degree]
  refine Finset.card_bij (fun u _ ↦ u.1)
    (fun u hu ↦ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      (((G.induce (I : Set V)ᶜ).mem_neighborFinset v u).mp hu),
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.2⟩⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).2).2⟩,
      ((G.induce (I : Set V)ᶜ).mem_neighborFinset v _).mpr
        ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1), rfl⟩)

end ClassNeighborhoods

/-! ### 2. Asymptotic Helper Lemmas -/

section AsymptoticsHelpers

private lemma tendsto_add_pow_mul_pow_zero (c d : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Filter.Tendsto (fun n : ℕ ↦ ((n + c : ℕ) : ℝ) ^ d * r ^ n) Filter.atTop (nhds 0) := by
  have hcomp := (tendsto_pow_const_mul_const_pow_of_lt_one d hr0.le hr1).comp
    (Filter.tendsto_add_atTop_nat c)
  have hconst := hcomp.const_mul (r ^ c)⁻¹
  rw [mul_zero] at hconst
  refine hconst.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  have hrpow : r ^ c ≠ 0 := pow_ne_zero c hr0.ne'
  rw [pow_add]
  field_simp [hrpow]

private lemma tendsto_max_zero_one_sub_div_atTop {f g : ℕ → ℝ} (hg_pos : ∀ n : ℕ, 0 < g n)
    (hbound : ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, (1 - ε) * g n ≤ f n) :
    Filter.Tendsto (fun n ↦ max 0 (1 - f n / g n)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, -, hN⟩ := hbound (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hfg : 1 - ε / 2 ≤ f n / g n := (le_div_iff₀ (hg_pos n)).mpr (hN n hn)
  have hmax_le : max 0 (1 - f n / g n) ≤ ε / 2 := max_le (half_pos hε).le (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
  linarith

end AsymptoticsHelpers

/-! ### 3. Tight Lower Bound for $\mathbb{Z}_3^n$ -/

section LowerBoundThree

private lemma classSet_three_zero_eq_iota {n : ℕ} (hn : 1 ≤ n) :
    classSet 3 n 0 = iotaFinset 3 n hn (0, fun _ ↦ 1) := by
  rw [iotaFinset_zero_ones_eq_biUnion_classSet hn]
  have h32 : (3 / 2 : ℕ) = 1 := by norm_num
  rw [h32]
  simp

private lemma card_compl_classSet_three (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card ↥((classSet 3 n 0 : Set (Fin n → Fin 3))ᶜ) = 2 * 3 ^ (n - 1) := by
  have hset : ((classSet 3 n 0 : Set (Fin n → Fin 3))ᶜ) =
      ((Finset.univ \ classSet 3 n 0 : Finset (Fin n → Fin 3)) : Set (Fin n → Fin 3)) := by
    ext x; simp
  rw [← Nat.card_eq_fintype_card, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, card_classSet hn]
  have hpow : 3 ^ n = 3 * 3 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  omega

private lemma card_neighborFinset_inter_classSet_three (n : ℕ) {v : Fin n → Fin 3}
    (hv : v ∈ Finset.univ \ classSet 3 n 0) [Fintype ((discreteTorus 3 n).neighborSet v)] :
    ((discreteTorus 3 n).neighborFinset v ∩ (Finset.univ \ classSet 3 n 0)).card = n ∧
      ((discreteTorus 3 n).neighborFinset v ∩ classSet 3 n 0).card = n := by
  have hm : 3 ≤ 3 := le_refl 3
  have hv_ne : vertexClass v ≠ 0 := by
    intro h0
    exact (Finset.mem_sdiff.mp hv).2 (mem_classSet.mpr h0)
  have hU_sub : ∀ p : Fin 3, p ≠ 0 → classSet 3 n p ⊆ Finset.univ \ classSet 3 n 0 :=
    fun p hp w hw ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hw0 ↦
      hp ((mem_classSet.mp hw).symm.trans (mem_classSet.mp hw0))⟩
  have hdisj_I : ∀ p : Fin 3, p ≠ 0 → Disjoint (classSet 3 n p) (classSet 3 n 0) :=
    fun p hp ↦ pairwiseDisjoint_classSet 3 n (Set.mem_univ p) (Set.mem_univ 0) hp
  have hdisj_U : Disjoint (classSet 3 n 0) (Finset.univ \ classSet 3 n 0) :=
    disjoint_sdiff_self_right
  rcases (by omega : (vertexClass v).val = 0 ∨ (vertexClass v).val = 1 ∨
      (vertexClass v).val = 2) with h0 | h1 | h2
  · exact False.elim (hv_ne (Fin.ext h0))
  · have hv1 : vertexClass v = 1 := Fin.ext h1
    have hp1 : vertexClass v + 1 = 2 := by rw [hv1]; decide
    have hm1 : vertexClass v - 1 = 0 := by rw [hv1]; decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    refine ⟨card_neighborFinset_inter_eq_of_classSet_add hm v _
      (by rw [hp1]; exact hU_sub 2 h20) (by rw [hm1]; exact hdisj_U),
      card_neighborFinset_inter_eq_of_classSet_sub hm v _
      (by rw [hm1]) (by rw [hp1]; exact hdisj_I 2 h20)⟩
  · have hv2 : vertexClass v = 2 := Fin.ext h2
    have hp1 : vertexClass v + 1 = 0 := by rw [hv2]; decide
    have hm1 : vertexClass v - 1 = 1 := by rw [hv2]; decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    refine ⟨card_neighborFinset_inter_eq_of_classSet_sub hm v _
      (by rw [hm1]; exact hU_sub 1 h10) (by rw [hp1]; exact hdisj_U),
      card_neighborFinset_inter_eq_of_classSet_add hm v _
      (by rw [hp1]) (by rw [hm1]; exact hdisj_I 1 h10)⟩

private lemma classSet_three_compl_isRegularOfDegree (n : ℕ) :
    ((discreteTorus 3 n).induce (classSet 3 n 0 : Set (Fin n → Fin 3))ᶜ).IsRegularOfDegree
      n := by
  classical
  intro v
  rw [degree_induce_compl_eq_card_neighborFinset_inter]
  exact (card_neighborFinset_inter_classSet_three n
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩)).1

private lemma transport_maxIndep_three (n : ℕ) (hn : 1 ≤ n)
    {I : Finset (Fin n → Fin 3)} (hI : I ∈ (discreteTorus 3 n).maxIndepFinsets) :
    (∀ k : ℕ, ((discreteTorus 3 n).induce (I : Set (Fin n → Fin 3))ᶜ).indepSetCount k =
      ((discreteTorus 3 n).induce (classSet 3 n 0 : Set (Fin n → Fin 3))ᶜ).indepSetCount k) ∧
    (∀ A' : Finset (Fin n → Fin 3), A' ⊆ Finset.univ \ I →
      (relNeighborFinset (discreteTorus 3 n) A' I).card ≤ n * A'.card) := by
  classical
  have hI₀ : classSet 3 n 0 ∈ (discreteTorus 3 n).maxIndepFinsets := by
    rw [classSet_three_zero_eq_iota hn]
    exact iotaFinset_mem_maxIndepFinsets (le_refl 3) ⟨1, rfl⟩ hn (0, fun _ ↦ 1)
  obtain ⟨e, he⟩ := exists_torusIso_image_iota_eq (le_refl 3) ⟨1, rfl⟩ hn hI₀ hI
  have hmem_I : ∀ w : Fin n → Fin 3, w ∈ I ↔ e.symm w ∈ classSet 3 n 0 := fun w ↦ by
    rw [← he, Finset.mem_map]
    simp only [RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨u, hu, huw⟩ ↦ by rwa [← huw, e.symm_apply_apply],
      fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩⟩
  have hcompl : ∀ v : Fin n → Fin 3,
      v ∈ (classSet 3 n 0 : Set (Fin n → Fin 3))ᶜ ↔ e v ∈ (I : Set (Fin n → Fin 3))ᶜ := fun v ↦ by
    simp only [Set.mem_compl_iff, Finset.mem_coe, ← he, Finset.mem_map, RelIso.coe_fn_toEquiv,
      Equiv.coe_toEmbedding]
    exact ⟨fun hv ⟨u, hu, huv⟩ ↦ hv (e.injective huv ▸ hu), fun hev hv ↦ hev ⟨v, hv, rfl⟩⟩
  let eU : (discreteTorus 3 n).induce (classSet 3 n 0 : Set (Fin n → Fin 3))ᶜ ≃g
      (discreteTorus 3 n).induce (I : Set (Fin n → Fin 3))ᶜ :=
    { toFun := fun v ↦ ⟨e v.1, (hcompl v.1).mp v.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, (hcompl (e.symm w.1)).mpr (by
        simp only [Set.mem_compl_iff, Finset.mem_coe, RelIso.apply_symm_apply]
        exact w.2)⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      map_rel_iff' := fun {_ _} ↦ e.map_rel_iff }
  refine ⟨fun k ↦ (SimpleGraph.Iso.indepSetCount_eq eU k).symm, fun A' hA' ↦ ?_⟩
  refine card_relNeighborFinset_le_mul (discreteTorus 3 n) fun v hv ↦ ?_
  have hvU₀ : e.symm v ∈ Finset.univ \ classSet 3 n 0 := Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, fun hm ↦ (Finset.mem_sdiff.mp (hA' hv)).2 ((hmem_I v).mpr hm)⟩
  have hbij : ((discreteTorus 3 n).neighborFinset v ∩ I).card =
      ((discreteTorus 3 n).neighborFinset (e.symm v) ∩ classSet 3 n 0).card :=
    Finset.card_bij (fun w _ ↦ e.symm w)
      (fun w hw ↦ Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
        (e.symm.map_adj_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp
          (Finset.mem_inter.mp hw).1)), (hmem_I w).mp (Finset.mem_inter.mp hw).2⟩)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun u hu ↦ ⟨e u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (by
        simpa using e.map_adj_iff.mpr
          ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hu).1)),
        (hmem_I (e u)).mpr (by simpa using (Finset.mem_inter.mp hu).2)⟩,
        e.symm_apply_apply u⟩)
  rw [hbij, (card_neighborFinset_inter_classSet_three n hvU₀).2]

private lemma defect_selection_classSet_three :
    ∀ δ > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ k : ℕ,
      k ≤ Nat.floor ((3 / 2 : ℝ) ^ (n - 1) + (n : ℝ) * Real.sqrt ((3 / 2 : ℝ) ^ (n - 1))) →
        (1 - δ) * ((2 * (3 : ℝ) ^ (n - 1)) ^ k / (k.factorial : ℝ)) ≤
          (((discreteTorus 3 n).induce
            (classSet 3 n 0 : Set (Fin n → Fin 3))ᶜ).indepSetCount k : ℝ) := by
  classical
  let V : ℕ → Type := fun j ↦ ↥(classSet 3 (j + 1) 0 : Set (Fin (j + 1) → Fin 3))ᶜ
  let H : ∀ j : ℕ, SimpleGraph (V j) := fun j ↦
    (discreteTorus 3 (j + 1)).induce (classSet 3 (j + 1) 0 : Set _)ᶜ
  let M : ℕ → ℕ := fun j ↦ 2 * 3 ^ j
  let K : ℕ → ℕ := fun j ↦
    Nat.floor ((3 / 2 : ℝ) ^ j + ((j + 1 : ℕ) : ℝ) * Real.sqrt ((3 / 2 : ℝ) ^ j))
  have hcard : ∀ j : ℕ, Fintype.card (V j) = M j := fun j ↦
    card_compl_classSet_three (j + 1) (Nat.succ_pos j)
  have hMK : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N,
      (((H j).maxDegree + 1 : ℕ) : ℝ) * (K j : ℝ) ^ 2 ≤ ε * (M j : ℝ) := by
    intro ε hε
    have htend := tendsto_add_pow_mul_pow_zero 2 3 (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (2 * ε) (by positivity)
    refine ⟨N, fun j hj ↦ ?_⟩
    have hdist := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hdeg_le : (H j).maxDegree ≤ j + 1 :=
      SimpleGraph.maxDegree_le_of_forall_degree_le (H j) (j + 1) fun v ↦
        ((classSet_three_compl_isRegularOfDegree (j + 1)).degree_eq v).le
    have hL1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hsqrt_le : Real.sqrt ((3 / 2 : ℝ) ^ j) ≤ (3 / 2 : ℝ) ^ j :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hK_le : (K j : ℝ) ≤ ((j + 2 : ℕ) : ℝ) * (3 / 2 : ℝ) ^ j := by
      have hfl := Nat.floor_le (by positivity :
        0 ≤ (3 / 2 : ℝ) ^ j + ((j + 1 : ℕ) : ℝ) * Real.sqrt ((3 / 2 : ℝ) ^ j))
      have hsqrt' : ((j + 1 : ℕ) : ℝ) * Real.sqrt ((3 / 2 : ℝ) ^ j) ≤
          ((j + 1 : ℕ) : ℝ) * (3 / 2 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg _)
      have hadd : (3 / 2 : ℝ) ^ j + ((j + 1 : ℕ) : ℝ) * (3 / 2 : ℝ) ^ j =
          ((j + 2 : ℕ) : ℝ) * (3 / 2 : ℝ) ^ j := by push_cast; ring
      exact hfl.trans (by linarith)
    have hdeg_r : (((H j).maxDegree + 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hdeg_le 1
    have h94 : ((3 / 2 : ℝ) ^ j) ^ 2 = (3 / 4 : ℝ) ^ j * (3 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]; ring_nf
    calc (((H j).maxDegree + 1 : ℕ) : ℝ) * (K j : ℝ) ^ 2
        ≤ ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) * (3 / 2 : ℝ) ^ j) ^ 2 :=
          mul_le_mul hdeg_r (pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 2) (by positivity)
            (by positivity)
      _ = (((j + 2 : ℕ) : ℝ) ^ 3 * (3 / 4 : ℝ) ^ j) * (3 : ℝ) ^ j := by
          rw [mul_pow, h94]; ring
      _ ≤ (2 * ε) * (3 : ℝ) ^ j := mul_le_mul_of_nonneg_right hdist.le (by positivity)
      _ = ε * (M j : ℝ) := by simp [M]; ring
  intro δ hδ
  obtain ⟨N, hN⟩ := defect_selection H M K hcard hMK δ hδ
  refine ⟨N + 1, Nat.le_add_left 1 N, fun n hn k hk ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  simpa [H, M, K] using hN j (by omega) k (by simpa [K] using hk)

private lemma exists_threshold_three :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n ≥ N₀,
      let lam : ℝ := (3 / 2 : ℝ) ^ (n - 1)
      let K : ℕ := Nat.floor (lam + (n : ℝ) * Real.sqrt lam)
      n * K ≤ 3 ^ (n - 1) ∧
        ((n : ℝ) / 2 + 1) * (K : ℝ) + (n : ℝ) * Real.sqrt ((3 ^ (n - 1) : ℕ) : ℝ) <
          (1 / 6 : ℝ) * (3 : ℝ) ^ (n - 1) := by
  have ht1 := tendsto_add_pow_mul_pow_zero 2 2 (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have ht2 := tendsto_add_pow_mul_pow_zero 1 2 (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at ht1 ht2
  obtain ⟨N₁, hN₁⟩ := ht1 (1 / 12 : ℝ) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := ht2 (1 / 144 : ℝ) (by norm_num)
  refine ⟨max 2 (max (N₁ + 1) (N₂ + 1)), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hm1 : n - 1 ≥ N₁ := by
    have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn; omega
  have hm2 : n - 1 ≥ N₂ := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn; omega
  have hd1 := hN₁ (n - 1) hm1
  have hd2 := hN₂ (n - 1) hm2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd1 hd2
  let m : ℕ := n - 1
  have hm_eq : m + 1 = n := by omega
  let lam : ℝ := (3 / 2 : ℝ) ^ m
  let K : ℕ := Nat.floor (lam + (n : ℝ) * Real.sqrt lam)
  have hL1 : (1 : ℝ) ≤ lam := one_le_pow₀ (by norm_num)
  have hsqrt_le : Real.sqrt lam ≤ lam := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hK_le : (K : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * lam := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ lam + (n : ℝ) * Real.sqrt lam)
    have h1 : (n : ℝ) * Real.sqrt lam ≤ ((m + 1 : ℕ) : ℝ) * lam := by
      rw [← hm_eq]; push_cast; exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    have h2 : lam + ((m + 1 : ℕ) : ℝ) * lam = ((m + 2 : ℕ) : ℝ) * lam := by push_cast; ring
    exact hfl.trans (by linarith)
  have hcoef_le : (n : ℝ) / 2 + 1 ≤ ((m + 2 : ℕ) : ℝ) := by
    rw [← hm_eq]; push_cast; linarith
  have hterm1 : ((n : ℝ) / 2 + 1) * (K : ℝ) < (1 / 12 : ℝ) * (3 : ℝ) ^ m := by
    have hhalf : lam = (1 / 2 : ℝ) ^ m * (3 : ℝ) ^ m := by
      dsimp [lam]; rw [← mul_pow]; norm_num
    calc ((n : ℝ) / 2 + 1) * (K : ℝ)
        ≤ ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) * lam) :=
          mul_le_mul hcoef_le hK_le (Nat.cast_nonneg _) (by positivity)
      _ = (((m + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m) * (3 : ℝ) ^ m := by rw [hhalf]; ring
      _ < (1 / 12 : ℝ) * (3 : ℝ) ^ m := mul_lt_mul_of_pos_right hd1 (by positivity)
  have hterm2 : (n : ℝ) * Real.sqrt ((3 ^ m : ℕ) : ℝ) < (1 / 12 : ℝ) * (3 : ℝ) ^ m := by
    have hsq : ((n : ℝ) * Real.sqrt ((3 ^ m : ℕ) : ℝ)) ^ 2 <
        ((1 / 12 : ℝ) * (3 : ℝ) ^ m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow]
      have h_eq : (n : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 2 := by rw [← hm_eq]
      have h13 : (1 / 3 : ℝ) ^ m * (3 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      have hid : (n : ℝ) ^ 2 * ((3 ^ m : ℕ) : ℝ) =
          (((m + 1 : ℕ) : ℝ) ^ 2 * (1 / 3 : ℝ) ^ m) * ((3 : ℝ) ^ m) ^ 2 := by
        rw [h_eq]; push_cast
        calc ((m : ℝ) + 1) ^ 2 * (3 : ℝ) ^ m
            = ((m : ℝ) + 1) ^ 2 * ((1 / 3 : ℝ) ^ m * (3 : ℝ) ^ m) * (3 : ℝ) ^ m := by
              rw [h13, mul_one]
          _ = ((m : ℝ) + 1) ^ 2 * (1 / 3 : ℝ) ^ m * ((3 : ℝ) ^ m) ^ 2 := by ring
      rw [hid]
      calc (((m + 1 : ℕ) : ℝ) ^ 2 * (1 / 3 : ℝ) ^ m) * ((3 : ℝ) ^ m) ^ 2
          < (1 / 144 : ℝ) * ((3 : ℝ) ^ m) ^ 2 :=
            mul_lt_mul_of_pos_right hd2 (sq_pos_of_pos (by positivity))
        _ = (1 / 12 : ℝ) ^ 2 * ((3 : ℝ) ^ m) ^ 2 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hsum_lt : ((n : ℝ) / 2 + 1) * (K : ℝ) + (n : ℝ) * Real.sqrt ((3 ^ m : ℕ) : ℝ) <
      (1 / 6 : ℝ) * (3 : ℝ) ^ m := by linarith
  have hnK_r : (n : ℝ) * (K : ℝ) ≤ (3 : ℝ) ^ m := by
    have h1 : (n : ℝ) * (K : ℝ) ≤ 2 * (((n : ℝ) / 2 + 1) * (K : ℝ)) := by nlinarith
    linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ m by positivity]
  exact ⟨by exact_mod_cast hnK_r, hsum_lt⟩

private lemma merrifieldSimmonsIndex_three_ge_sum {n : ℕ} (hn2 : 2 ≤ n)
    (hnK : n * Nat.floor ((3 / 2 : ℝ) ^ (n - 1) +
        (n : ℝ) * Real.sqrt ((3 / 2 : ℝ) ^ (n - 1))) ≤ 3 ^ (n - 1))
    (hgap : ((n : ℝ) / 2 + 1) *
        (Nat.floor ((3 / 2 : ℝ) ^ (n - 1) +
          (n : ℝ) * Real.sqrt ((3 / 2 : ℝ) ^ (n - 1))) : ℝ) +
        (n : ℝ) * Real.sqrt ((3 ^ (n - 1) : ℕ) : ℝ) < (1 / 6 : ℝ) * (3 : ℝ) ^ (n - 1)) :
    (3 * 2 ^ (n - 1) : ℝ) *
      ∑ k ∈ poissonWindow ((3 / 2 : ℝ) ^ (n - 1)) n,
        (((discreteTorus 3 n).induce
          (classSet 3 n 0 : Set (Fin n → Fin 3))ᶜ).indepSetCount k : ℝ) *
        ∑ b ∈ binomialWindow (3 ^ (n - 1) - n * k) n,
          ((3 ^ (n - 1) - n * k).choose b : ℝ) ≤
      ((discreteTorus 3 n).merrifieldSimmonsIndex : ℝ) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let lam : ℝ := (3 / 2 : ℝ) ^ (n - 1)
  let K : ℕ := Nat.floor (lam + (n : ℝ) * Real.sqrt lam)
  let H (I : Finset (Fin n → Fin 3)) := (discreteTorus 3 n).induce (I : Set (Fin n → Fin 3))ᶜ
  let Triple :=
    Σ (I : ↥((discreteTorus 3 n).maxIndepFinsets)) (k : ↥(poissonWindow lam n))
      (A : ↥((H I.1).indepSetFinset k.1)),
      {B : Finset (Fin n → Fin 3) //
        B ⊆ I.1 \ relNeighborFinset (discreteTorus 3 n)
          (A.1.map ⟨Subtype.val, Subtype.val_injective⟩) I.1 ∧
        B.card ∈ binomialWindow (3 ^ (n - 1) - n * k.1) n}
  let toIndep : Triple → ↥((discreteTorus 3 n).indepFinsets) := fun ⟨I, _, A, B⟩ ↦
    ⟨A.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ B.1, by
      have hI_ind := ((SimpleGraph.mem_maxIndepFinsets_iff _ _).mp I.2).1
      have hA_ind := (SimpleGraph.mem_indepSetFinset_iff.mp A.2).isIndepSet
      exact (indepFinsets_induce_equiv (discreteTorus 3 n) hI_ind
        ⟨⟨A.1, (SimpleGraph.mem_indepFinsets _ _).mpr hA_ind⟩, ⟨B.1, B.2.1⟩⟩).2⟩
  have hinj : Function.Injective toIndep := by
    rintro ⟨I, k, A, B⟩ ⟨I', k', A', B'⟩ heq
    have hset : A.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ B.1 =
        A'.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ B'.1 := congrArg Subtype.val heq
    have hI_eq : I = I' := by
      by_contra hne_sub
      let Alift := A'.1.map ⟨Subtype.val, Subtype.val_injective⟩
      have hB_sub : B.1 ⊆ (I.1 ∩ I'.1) ∪ Alift := fun x hxB ↦ by
        have hxI : x ∈ I.1 := (Finset.mem_sdiff.mp (B.2.1 hxB)).1
        rcases Finset.mem_union.mp (hset ▸ Finset.mem_union_right _ hxB) with hxA' | hxB'
        · exact Finset.mem_union_right _ hxA'
        · exact Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hxI, (Finset.mem_sdiff.mp (B'.2.1 hxB')).1⟩)
      have hcard_B : B.1.card ≤ (I.1 ∩ I'.1).card + Alift.card :=
        (Finset.card_le_card hB_sub).trans (Finset.card_union_le _ _)
      have hinter_le : (I.1 ∩ I'.1).card ≤ 3 ^ (n - 2) :=
        card_inter_maxIndep_three_le hn2 I.2 I'.2 (fun h ↦ hne_sub (Subtype.ext h))
      have hA'_card : Alift.card = k'.1 := by
        rw [Finset.card_map]; exact (SimpleGraph.mem_indepSetFinset_iff.mp A'.2).card_eq
      have hk_le : k.1 ≤ K := (Finset.mem_Icc.mp (poissonWindow_subset_Icc lam n k.2)).2
      have hk'_le : k'.1 ≤ K := (Finset.mem_Icc.mp (poissonWindow_subset_Icc lam n k'.2)).2
      have hnk : n * k.1 ≤ 3 ^ (n - 1) := (Nat.mul_le_mul_left n hk_le).trans hnK
      let y : ℕ := 3 ^ (n - 1) - n * k.1
      have hB_low : (y : ℝ) / 2 - (n : ℝ) * Real.sqrt ((y : ℝ) / 4) ≤ (B.1.card : ℝ) :=
        ((mem_binomialWindow y n B.1.card).mp B.2.2).2.1
      have hy_ge : (3 : ℝ) ^ (n - 1) - (n : ℝ) * (K : ℝ) ≤ (y : ℝ) := by
        rw [show (y : ℝ) = (3 : ℝ) ^ (n - 1) - (n : ℝ) * (k.1 : ℝ) by
          dsimp [y]; rw [Nat.cast_sub hnk]; push_cast; rfl]
        have : (n : ℝ) * (k.1 : ℝ) ≤ (n : ℝ) * (K : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk_le) (Nat.cast_nonneg _)
        linarith
      have hsqrt_y : Real.sqrt ((y : ℝ) / 4) ≤ Real.sqrt ((3 : ℝ) ^ (n - 1)) :=
        Real.sqrt_le_sqrt (by
          have h0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
          have hy_le : (y : ℝ) ≤ (3 : ℝ) ^ (n - 1) := by
            exact_mod_cast Nat.sub_le (3 ^ (n - 1)) (n * k.1)
          linarith)
      have h3 : (3 : ℝ) ^ (n - 2) = (1 / 3 : ℝ) * (3 : ℝ) ^ (n - 1) := by
        have hpow : (3 : ℝ) ^ (n - 1) = 3 * (3 : ℝ) ^ (n - 2) := by
          conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
        linarith
      have hreal : (B.1.card : ℝ) ≤ (3 : ℝ) ^ (n - 2) + (K : ℝ) := by
        have h1 : (B.1.card : ℝ) ≤ ((I.1 ∩ I'.1).card : ℝ) + (Alift.card : ℝ) := by
          exact_mod_cast hcard_B
        have h2 : ((I.1 ∩ I'.1).card : ℝ) ≤ (3 : ℝ) ^ (n - 2) := by exact_mod_cast hinter_le
        have h4 : (Alift.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hA'_card ▸ hk'_le
        linarith
      have hnsqrt : (n : ℝ) * Real.sqrt ((y : ℝ) / 4) ≤ (n : ℝ) * Real.sqrt ((3 : ℝ) ^ (n - 1)) :=
        mul_le_mul_of_nonneg_left hsqrt_y (Nat.cast_nonneg _)
      have hgap' : (n : ℝ) * (K : ℝ) / 2 + (K : ℝ) + (n : ℝ) * Real.sqrt ((3 : ℝ) ^ (n - 1)) <
          (1 / 6 : ℝ) * (3 : ℝ) ^ (n - 1) := by
        have hnk_split : ((n : ℝ) / 2 + 1) * (K : ℝ) = (n : ℝ) * (K : ℝ) / 2 + (K : ℝ) := by ring
        have h3cast : ((3 ^ (n - 1) : ℕ) : ℝ) = (3 : ℝ) ^ (n - 1) := by push_cast; rfl
        rw [h3cast] at hgap
        rw [← hnk_split]
        exact hgap
      linarith
    subst hI_eq
    have hdisj : ∀ (X : Finset ↥(I.1 : Set (Fin n → Fin 3))ᶜ),
        Disjoint (X.map ⟨Subtype.val, Subtype.val_injective⟩) I.1 := fun X ↦
      Finset.disjoint_left.mpr fun x hx hxI ↦ by
        rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
        exact a.2 (Finset.mem_coe.mpr hxI)
    have hBI : B.1 ⊆ I.1 := Finset.sdiff_subset.trans' B.2.1
    have hB'I : B'.1 ⊆ I.1 := Finset.sdiff_subset.trans' B'.2.1
    have hB_eq : B.1 = B'.1 := by
      simpa [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp (hdisj A.1),
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj A'.1), Finset.inter_eq_left.mpr hBI,
        Finset.inter_eq_left.mpr hB'I] using congrArg (· ∩ I.1) hset
    have hA_lift_eq : A.1.map ⟨Subtype.val, Subtype.val_injective⟩ =
        A'.1.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simpa [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint (hdisj A.1),
        Finset.sdiff_eq_self_of_disjoint (hdisj A'.1),
        Finset.sdiff_eq_empty_iff_subset.mpr hBI,
        Finset.sdiff_eq_empty_iff_subset.mpr hB'I] using congrArg (· \ I.1) hset
    have hA_eq : A.1 = A'.1 := by
      ext x
      simpa only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right,
        exists_eq_right, x.2, exists_true_left, eq_iff_iff] using congrArg (x.1 ∈ ·) hA_lift_eq
    have hk_eq : k = k' := Subtype.ext <| by
      calc k.1 = A.1.card := (SimpleGraph.mem_indepSetFinset_iff.mp A.2).card_eq.symm
        _ = A'.1.card := by rw [hA_eq]
        _ = k'.1 := (SimpleGraph.mem_indepSetFinset_iff.mp A'.2).card_eq
    subst hk_eq
    have hA_sub : A = A' := Subtype.ext hA_eq
    subst hA_sub
    have hB_sub : B = B' := Subtype.ext hB_eq
    subst hB_sub
    rfl
  have hcard_le : Fintype.card Triple ≤ (discreteTorus 3 n).merrifieldSimmonsIndex :=
    (Fintype.card_le_of_injective toIndep hinj).trans_eq (by
      rw [Fintype.card_coe, SimpleGraph.merrifieldSimmonsIndex_def])
  have hlower_nat :
      (3 * 2 ^ (n - 1)) * ∑ k ∈ poissonWindow lam n,
        ((discreteTorus 3 n).induce
          (classSet 3 n 0 : Set (Fin n → Fin 3))ᶜ).indepSetCount k *
          ∑ b ∈ binomialWindow (3 ^ (n - 1) - n * k) n, (3 ^ (n - 1) - n * k).choose b ≤
        Fintype.card Triple := by
    rw [Fintype.card_sigma]
    have hI_term : ∀ I : ↥((discreteTorus 3 n).maxIndepFinsets),
        ∑ k ∈ poissonWindow lam n,
          ((discreteTorus 3 n).induce (classSet 3 n 0 : Set (Fin n → Fin 3))ᶜ).indepSetCount k *
            ∑ b ∈ binomialWindow (3 ^ (n - 1) - n * k) n, (3 ^ (n - 1) - n * k).choose b ≤
          Fintype.card (Σ (k : ↥(poissonWindow lam n)) (A : ↥((H I.1).indepSetFinset k.1)),
            {B : Finset (Fin n → Fin 3) //
              B ⊆ I.1 \ relNeighborFinset (discreteTorus 3 n)
                (A.1.map ⟨Subtype.val, Subtype.val_injective⟩) I.1 ∧
              B.card ∈ binomialWindow (3 ^ (n - 1) - n * k.1) n}) := by
      intro I
      obtain ⟨hcnt, hrel⟩ := transport_maxIndep_three n hn1 I.2
      rw [Fintype.card_sigma, ← Finset.sum_coe_sort (poissonWindow lam n)]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Fintype.card_sigma, ← hcnt k.1, SimpleGraph.indepSetCount_eq_card_indepSetFinset,
        ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_coe_sort ((H I.1).indepSetFinset k.1)]
      refine Finset.sum_le_sum fun A _ ↦ ?_
      let S := I.1 \ relNeighborFinset (discreteTorus 3 n)
        (A.1.map ⟨Subtype.val, Subtype.val_injective⟩) I.1
      have hI_card : I.1.card = 3 ^ (n - 1) := by
        have hm := SimpleGraph.isMaximumIndepSet_iff_isNIndepSet_indepNum.mp
          ((SimpleGraph.mem_maxIndepFinsets_iff _ _).mp I.2)
        rw [hm.card_eq, indepNum_discreteTorus (le_refl 3) ⟨1, rfl⟩ hn1]; norm_num
      have hA_sub : A.1.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Finset.univ \ I.1 :=
        fun x hx ↦ by
          rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, a.2⟩
      have hS_ge : 3 ^ (n - 1) - n * k.1 ≤ S.card := by
        rw [Finset.card_sdiff_of_subset (relNeighborFinset_subset_right _ _ _), hI_card]
        have hle := hrel _ hA_sub
        rw [Finset.card_map, (SimpleGraph.mem_indepSetFinset_iff.mp A.2).card_eq] at hle
        exact Nat.sub_le_sub_left hle _
      let T := S.powerset.filter fun B ↦ B.card ∈ binomialWindow (3 ^ (n - 1) - n * k.1) n
      have hB_card : T.card = Fintype.card {B : Finset (Fin n → Fin 3) //
          B ⊆ S ∧ B.card ∈ binomialWindow (3 ^ (n - 1) - n * k.1) n} := by
        rw [← Fintype.card_coe T]
        exact Fintype.card_congr
          ⟨fun B ↦ ⟨B.1, by simpa [T] using B.2⟩, fun B ↦ ⟨B.1, by simpa [T] using B.2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hT_eq : T = (binomialWindow (3 ^ (n - 1) - n * k.1) n).biUnion
          fun b ↦ S.powersetCard b := by
        ext B
        simp only [T, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_powersetCard]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨B.card, h2, h1, rfl⟩, fun ⟨_, hb, h1, h2⟩ ↦ ⟨h1, h2 ▸ hb⟩⟩
      have hT_disj : Set.PairwiseDisjoint
          (binomialWindow (3 ^ (n - 1) - n * k.1) n : Set ℕ) (fun b ↦ S.powersetCard b) :=
        fun _ _ _ _ hb12 ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
          hb12 (((Finset.mem_powersetCard.mp h1).2).symm.trans (Finset.mem_powersetCard.mp h2).2)
      rw [← hB_card, hT_eq, Finset.card_biUnion hT_disj]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [Finset.card_powersetCard]
      exact Nat.choose_le_choose b hS_ge
    calc (3 * 2 ^ (n - 1)) * ∑ k ∈ poissonWindow lam n,
            ((discreteTorus 3 n).induce
              (classSet 3 n 0 : Set (Fin n → Fin 3))ᶜ).indepSetCount k *
              ∑ b ∈ binomialWindow (3 ^ (n - 1) - n * k) n, (3 ^ (n - 1) - n * k).choose b
        = (discreteTorus 3 n).maxIndepCount * _ := by
          rw [maxIndepCount_discreteTorus (le_refl 3) ⟨1, rfl⟩ hn1]
      _ = ∑ _I : ↥((discreteTorus 3 n).maxIndepFinsets), _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            SimpleGraph.maxIndepCount_def, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun I _ ↦ hI_term I
  dsimp only [lam] at hlower_nat
  have hcast := Nat.cast_le (α := ℝ).mpr (hlower_nat.trans hcard_le)
  push_cast at hcast
  exact hcast

/-- Tight asymptotic lower bound on the number of independent sets in $\mathbb{Z}_3^n$: for
every $\varepsilon > 0$, $|\mathcal{I}(\mathbb{Z}_3^n)| \ge (1 - \varepsilon) \cdot 3 \cdot
2^{n-1} \cdot 2^{3^{n-1}} \exp((3/2)^{n-1})$ for all sufficiently large $n$. -/
theorem discreteTorus_three_indep_lower_bound :
    ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      (1 - ε) * (3 * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (3 ^ (n - 1)) *
        Real.exp ((3 / 2 : ℝ) ^ (n - 1))) ≤
        ((discreteTorus 3 n).merrifieldSimmonsIndex : ℝ) := by
  intro ε hε
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hbern : 1 - ε ≤ (1 - δ) ^ 3 := by
    have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -δ) 3
    norm_num at hb
    rw [show 1 + (-δ) = 1 - δ by ring] at hb
    have hδ_le : δ ≤ ε / 4 := min_le_left _ _
    linarith
  obtain ⟨N₀, hN₀2, hN₀⟩ := exists_threshold_three
  obtain ⟨N₁, -, hN₁⟩ := defect_selection_classSet_three δ hδ
  obtain ⟨N₂, -, hN₂⟩ := binomial_central_window hδ
  obtain ⟨N₃, -, hN₃⟩ := poisson_central_window hδ
  refine ⟨max N₀ (max N₁ (max N₂ N₃)), by omega, fun n hn ↦ ?_⟩
  have hn0 : n ≥ N₀ := le_trans (le_max_left _ _) hn
  have hn1 : n ≥ N₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : n ≥ N₂ := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn3 : n ≥ N₃ := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn_two : 2 ≤ n := hN₀2.trans hn0
  obtain ⟨hnK, hgap⟩ := hN₀ n hn0
  let lam : ℝ := (3 / 2 : ℝ) ^ (n - 1)
  have hterm_ge : ∀ k ∈ poissonWindow lam n,
      (1 - δ) ^ 2 * (2 : ℝ) ^ (3 ^ (n - 1)) * (lam ^ k / (k.factorial : ℝ)) ≤
        (((discreteTorus 3 n).induce
          (classSet 3 n 0 : Set (Fin n → Fin 3))ᶜ).indepSetCount k : ℝ) *
          ∑ b ∈ binomialWindow (3 ^ (n - 1) - n * k) n,
            ((3 ^ (n - 1) - n * k).choose b : ℝ) := by
    intro k hk
    have hkK : k ≤ Nat.floor (lam + (n : ℝ) * Real.sqrt lam) :=
      (Finset.mem_Icc.mp (poissonWindow_subset_Icc lam n hk)).2
    have hdef_k := hN₁ n hn1 k hkK
    have hbin_k' : (1 - δ) * (2 : ℝ) ^ (3 ^ (n - 1) - n * k) ≤
        ∑ b ∈ binomialWindow (3 ^ (n - 1) - n * k) n,
          ((3 ^ (n - 1) - n * k).choose b : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left (hN₂ n hn2 (3 ^ (n - 1) - n * k))
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 ^ (n - 1) - n * k))
      rw [← mul_assoc, ← mul_pow] at hmul
      have h1 : (2 : ℝ) ^ (3 ^ (n - 1) - n * k) * (1 - δ) =
          (1 - δ) * (2 : ℝ) ^ (3 ^ (n - 1) - n * k) := mul_comm _ _
      simpa [h1] using hmul
    have hnk_le : n * k ≤ 3 ^ (n - 1) := (Nat.mul_le_mul_left n hkK).trans hnK
    have hpow_id : (2 * (3 : ℝ) ^ (n - 1)) ^ k * (2 : ℝ) ^ (3 ^ (n - 1) - n * k) =
        (2 : ℝ) ^ (3 ^ (n - 1)) * lam ^ k := by
      have hlam_eq : (2 : ℝ) ^ (n - 1) * lam = (3 : ℝ) ^ (n - 1) := by
        dsimp [lam]; rw [← mul_pow]; norm_num
      have hbase : (2 * (3 : ℝ) ^ (n - 1) : ℝ) = lam * (2 : ℝ) ^ n := by
        have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        rw [h2n, ← hlam_eq]; ring
      calc (2 * (3 : ℝ) ^ (n - 1)) ^ k * (2 : ℝ) ^ (3 ^ (n - 1) - n * k)
          = (lam * (2 : ℝ) ^ n) ^ k * (2 : ℝ) ^ (3 ^ (n - 1) - n * k) := by rw [hbase]
        _ = lam ^ k * ((2 : ℝ) ^ n) ^ k * (2 : ℝ) ^ (3 ^ (n - 1) - n * k) := by rw [mul_pow]
        _ = lam ^ k * ((2 : ℝ) ^ (n * k) * (2 : ℝ) ^ (3 ^ (n - 1) - n * k)) := by
            rw [mul_assoc (lam ^ k), ← pow_mul (2 : ℝ) n k]
        _ = lam ^ k * (2 : ℝ) ^ (n * k + (3 ^ (n - 1) - n * k)) := by rw [← pow_add]
        _ = (2 : ℝ) ^ (3 ^ (n - 1)) * lam ^ k := by rw [Nat.add_sub_of_le hnk_le, mul_comm]
    have hprod_eq : (1 - δ) ^ 2 * (2 : ℝ) ^ (3 ^ (n - 1)) * (lam ^ k / (k.factorial : ℝ)) =
        (1 - δ) * ((2 * (3 : ℝ) ^ (n - 1)) ^ k / (k.factorial : ℝ)) *
          ((1 - δ) * (2 : ℝ) ^ (3 ^ (n - 1) - n * k)) := by
      calc (1 - δ) ^ 2 * (2 : ℝ) ^ (3 ^ (n - 1)) * (lam ^ k / (k.factorial : ℝ))
          = (1 - δ) ^ 2 * ((2 : ℝ) ^ (3 ^ (n - 1)) * lam ^ k) / (k.factorial : ℝ) := by ring
        _ = (1 - δ) ^ 2 * ((2 * (3 : ℝ) ^ (n - 1)) ^ k * (2 : ℝ) ^ (3 ^ (n - 1) - n * k)) /
              (k.factorial : ℝ) := by rw [hpow_id]
        _ = _ := by ring
    rw [hprod_eq]
    have h1mδ : 0 ≤ 1 - δ := by linarith
    exact mul_le_mul hdef_k hbin_k' (mul_nonneg h1mδ (by positivity))
      (le_trans (mul_nonneg h1mδ (by positivity)) hdef_k)
  have hpois' : (1 - δ) * Real.exp lam ≤
      ∑ k ∈ poissonWindow lam n, lam ^ k / (k.factorial : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (hN₃ n hn3 lam (by positivity)) (Real.exp_pos lam).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_comm] at hmul
    exact hmul
  calc (1 - ε) * (3 * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (3 ^ (n - 1)) * Real.exp lam)
      ≤ (1 - δ) ^ 3 * (3 * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (3 ^ (n - 1)) * Real.exp lam) :=
        mul_le_mul_of_nonneg_right hbern (by positivity)
    _ = (3 * (2 : ℝ) ^ (n - 1)) * ((1 - δ) ^ 2 * (2 : ℝ) ^ (3 ^ (n - 1)) *
          ((1 - δ) * Real.exp lam)) := by ring
    _ ≤ (3 * (2 : ℝ) ^ (n - 1)) * ((1 - δ) ^ 2 * (2 : ℝ) ^ (3 ^ (n - 1)) *
          ∑ k ∈ poissonWindow lam n, lam ^ k / (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpois' (by positivity))
          (by positivity)
    _ = (3 * (2 : ℝ) ^ (n - 1)) * ∑ k ∈ poissonWindow lam n,
          (1 - δ) ^ 2 * (2 : ℝ) ^ (3 ^ (n - 1)) * (lam ^ k / (k.factorial : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ (3 * (2 : ℝ) ^ (n - 1)) * ∑ k ∈ poissonWindow lam n,
          (((discreteTorus 3 n).induce
            (classSet 3 n 0 : Set (Fin n → Fin 3))ᶜ).indepSetCount k : ℝ) *
            ∑ b ∈ binomialWindow (3 ^ (n - 1) - n * k) n,
              ((3 ^ (n - 1) - n * k).choose b : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_ge) (by positivity)
    _ ≤ ((discreteTorus 3 n).merrifieldSimmonsIndex : ℝ) :=
        merrifieldSimmonsIndex_three_ge_sum hn_two hnK hgap

/-- Explicit Landau $o(1)$ form of `discreteTorus_three_indep_lower_bound`. -/
theorem discreteTorus_three_indep_lower_bound_littleO :
    ∃ j : ℕ → ℝ, Filter.Tendsto j Filter.atTop (nhds 0) ∧ ∀ n : ℕ, 1 ≤ n →
      (1 - j n) * (3 * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (3 ^ (n - 1)) *
        Real.exp ((3 / 2 : ℝ) ^ (n - 1))) ≤
        ((discreteTorus 3 n).merrifieldSimmonsIndex : ℝ) := by
  let f : ℕ → ℝ := fun n ↦ ((discreteTorus 3 n).merrifieldSimmonsIndex : ℝ)
  let g : ℕ → ℝ := fun n ↦
    3 * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (3 ^ (n - 1)) * Real.exp ((3 / 2 : ℝ) ^ (n - 1))
  let j : ℕ → ℝ := fun n ↦ max 0 (1 - f n / g n)
  have hg_pos : ∀ n : ℕ, 0 < g n := fun n ↦ by positivity
  refine ⟨j, tendsto_max_zero_one_sub_div_atTop hg_pos discreteTorus_three_indep_lower_bound, ?_⟩
  intro n _
  have h1 : 1 - j n ≤ f n / g n := by have : 1 - f n / g n ≤ j n := le_max_right _ _; linarith
  calc (1 - j n) * g n ≤ (f n / g n) * g n := mul_le_mul_of_nonneg_right h1 (hg_pos n).le
    _ = f n := div_mul_cancel₀ _ (hg_pos n).ne'

end LowerBoundThree

/-! ### 4. General Odd-Sidelength Lower Bound -/

section LowerBoundOdd

private def twoAdjacentClasses (m n : ℕ) [NeZero m] : Finset (Fin n → Fin m) :=
  classSet m n (Fin.ofNat m (m - 2)) ∪ classSet m n (Fin.ofNat m (m - 1))

private lemma fin_ofNat_sub_add_one {m k : ℕ} [NeZero m] (hm : 2 ≤ m) (hk1 : 1 ≤ k)
    (hkm : k ≤ m) :
    Fin.ofNat m (m - k) + 1 = Fin.ofNat m (m - (k - 1)) := by
  refine Fin.ext ?_
  simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m),
    Nat.mod_eq_of_lt (by omega : m - k < m)]
  by_cases hk : k = 1
  · subst hk
    rw [show m - 1 + 1 = m by omega, show m - (1 - 1) = m by omega]
  · rw [Nat.mod_eq_of_lt (by omega : m - (k - 1) < m),
      Nat.mod_eq_of_lt (by omega : m - k + 1 < m)]
    omega

private lemma fin_ofNat_sub_two_ne_sub_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    Fin.ofNat m (m - 2) ≠ Fin.ofNat m (m - 1) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_ofNat] at hv
  rw [Nat.mod_eq_of_lt (by omega : m - 2 < m), Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hv
  omega

private lemma disjoint_twoAdjacentClasses_iota {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m)
    (hn : 1 ≤ n) :
    Disjoint (twoAdjacentClasses m n) (iotaFinset m n hn (0, fun _ ↦ 1)) := by
  rw [Finset.disjoint_left]
  intro v hv hvI
  rw [mem_iotaFinset_iff, iotaCoordSum_ones_eq_vertexClass, mem_gapSet_iff_val hodd,
    sub_zero] at hvI
  rcases Finset.mem_union.mp hv with hv2 | hv1
  · rw [mem_classSet] at hv2
    rw [hv2, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : m - 2 < m)] at hvI
    rcases hodd with ⟨r, rfl⟩
    rcases hvI.2 with ⟨k, hk⟩
    omega
  · rw [mem_classSet] at hv1
    rw [hv1, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hvI
    omega

private lemma classSet_sub_three_subset_iota {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m)
    (hn : 1 ≤ n) :
    classSet m n (Fin.ofNat m (m - 3)) ⊆ iotaFinset m n hn (0, fun _ ↦ 1) := by
  intro v hv
  rw [mem_classSet] at hv
  rw [iotaFinset_zero_ones_eq_biUnion_classSet hn, Finset.mem_biUnion]
  rcases hodd with ⟨r, rfl⟩
  have hr : 1 ≤ r := by omega
  refine ⟨r - 1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [mem_classSet, hv]
  congr 1
  omega

private lemma classSet_zero_subset_iota {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hn : 1 ≤ n) :
    classSet m n 0 ⊆ iotaFinset m n hn (0, fun _ ↦ 1) := by
  intro v hv
  rw [mem_classSet] at hv
  rw [iotaFinset_zero_ones_eq_biUnion_classSet hn, Finset.mem_biUnion]
  refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  rw [mem_classSet, hv]
  simp

private lemma card_twoAdjacentClasses {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (twoAdjacentClasses m n).card = 2 * m ^ (n - 1) := by
  have hdisj := pairwiseDisjoint_classSet m n (Set.mem_univ (Fin.ofNat m (m - 2)))
    (Set.mem_univ (Fin.ofNat m (m - 1))) (fin_ofNat_sub_two_ne_sub_one hm)
  rw [twoAdjacentClasses, Finset.card_union_of_disjoint hdisj, card_classSet hn, card_classSet hn]
  ring

private lemma card_neighborFinset_twoAdjacentClasses {m n : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hodd : Odd m) (hn : 1 ≤ n) {v : Fin n → Fin m} (hv : v ∈ twoAdjacentClasses m n)
    [Fintype ((discreteTorus m n).neighborSet v)] :
    ((discreteTorus m n).neighborFinset v ∩ twoAdjacentClasses m n).card = n ∧
      ((discreteTorus m n).neighborFinset v ∩ iotaFinset m n hn (0, fun _ ↦ 1)).card = n := by
  have hdisj := disjoint_twoAdjacentClasses_iota hm hodd hn
  have hsub3 := classSet_sub_three_subset_iota hm hodd hn
  have hsub0 := classSet_zero_subset_iota hm hn
  rcases Finset.mem_union.mp hv with hv2 | hv1
  · have hcls : vertexClass v = Fin.ofNat m (m - 2) := mem_classSet.mp hv2
    have hp1 : vertexClass v + 1 = Fin.ofNat m (m - 1) := by
      rw [hcls]; exact fin_ofNat_sub_add_one (by omega) (by omega) (by omega)
    have hm1 : vertexClass v - 1 = Fin.ofNat m (m - 3) := by
      rw [hcls, ← fin_ofNat_sub_add_one (by omega) (k := 3) (by omega) hm, add_sub_cancel_right]
    exact ⟨card_neighborFinset_inter_eq_of_classSet_add hm v _
        (by rw [hp1]; exact Finset.subset_union_right)
        (by rw [hm1]; exact Finset.disjoint_of_subset_left hsub3 hdisj.symm),
      card_neighborFinset_inter_eq_of_classSet_sub hm v _
        (by rw [hm1]; exact hsub3)
        (by rw [hp1]; exact Finset.disjoint_of_subset_left Finset.subset_union_right hdisj)⟩
  · have hcls : vertexClass v = Fin.ofNat m (m - 1) := mem_classSet.mp hv1
    have hp1 : vertexClass v + 1 = 0 := by
      rw [hcls]; simpa using fin_ofNat_sub_add_one (m := m) (by omega) (k := 1) (le_refl 1)
        (by omega)
    have hm1 : vertexClass v - 1 = Fin.ofNat m (m - 2) := by
      rw [hcls, ← fin_ofNat_sub_add_one (m := m) (by omega) (k := 2) (by omega) (by omega),
        add_sub_cancel_right]
    exact ⟨card_neighborFinset_inter_eq_of_classSet_sub hm v _
        (by rw [hm1]; exact Finset.subset_union_left)
        (by rw [hp1]; exact Finset.disjoint_of_subset_left hsub0 hdisj.symm),
      card_neighborFinset_inter_eq_of_classSet_add hm v _
        (by rw [hp1]; exact hsub0)
        (by rw [hm1]; exact Finset.disjoint_of_subset_left Finset.subset_union_left hdisj)⟩

/-- General asymptotic lower bound on the number of independent sets in $\mathbb{Z}_m^n$ for any
odd $m \ge 3$: for every $\varepsilon > 0$, $|\mathcal{I}(\mathbb{Z}_m^n)| \ge
2^{\lfloor m/2 \rfloor m^{n-1}} \exp((1 - \varepsilon)(m/2)^{n-1})$ for all sufficiently
large $n$. -/
theorem discreteTorus_odd_indep_lower_bound {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      (2 : ℝ) ^ ((m / 2) * m ^ (n - 1)) * Real.exp ((1 - ε) * (m / 2 : ℝ) ^ (n - 1)) ≤
        ((discreteTorus m n).merrifieldSimmonsIndex : ℝ) := by
  classical
  have : NeZero m := ⟨by omega⟩
  intro ε hε
  have htend := tendsto_add_pow_mul_pow_zero 1 1 (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ε hε
  refine ⟨max 1 N, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hdist := hN n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  let I₀ : Finset (Fin n → Fin m) := iotaFinset m n hn1 (0, fun _ ↦ 1)
  have hI₀_ind := isIndepSet_iotaFinset hm hodd hn1 (0, fun _ ↦ 1)
  have hI₀_card : I₀.card = (m / 2) * m ^ (n - 1) := by rw [card_iotaFinset hn1, mul_comm]
  let V_H := twoAdjacentClasses m n
  let H := (discreteTorus m n).induce (V_H : Set (Fin n → Fin m))
  have hVH_card : Fintype.card ↥(V_H : Set (Fin n → Fin m)) = 2 * m ^ (n - 1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact card_twoAdjacentClasses hm hn1
  have hH_reg : H.IsRegularOfDegree n := fun v ↦ by
    rw [degree_induce_eq_card_neighborFinset_inter]
    exact (card_neighborFinset_twoAdjacentClasses hm hodd hn1 (Finset.mem_coe.mp v.2)).1
  have hH_edges : H.edgeFinset.card = n * m ^ (n - 1) := by
    have hsum := H.sum_degrees_eq_twice_card_edges
    have hdeg : ∑ v : ↥(V_H : Set (Fin n → Fin m)), H.degree v = 2 * (n * m ^ (n - 1)) := by
      simp_rw [hH_reg.degree_eq]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hVH_card]
      ring
    rw [hdeg] at hsum
    omega
  have hdisj := disjoint_twoAdjacentClasses_iota hm hodd hn1
  let lift : Finset ↥(V_H : Set (Fin n → Fin m)) → Finset ↥(I₀ᶜ : Set (Fin n → Fin m)) :=
    fun A ↦ (A.map ⟨Subtype.val, Subtype.val_injective⟩).subtype (· ∈ (I₀ᶜ : Set _))
  have hlift_inj : Function.Injective lift := fun A₁ A₂ heq ↦ by
    ext v
    simpa [lift, Finset.mem_subtype, Finset.mem_map] using
      congrArg (fun S : Finset ↥(I₀ᶜ : Set _) ↦
        (⟨v.1, Finset.disjoint_left.mp hdisj (Finset.mem_coe.mp v.2)⟩ : ↥(I₀ᶜ : Set _)) ∈ S) heq
  have hlift_mem : ∀ A ∈ H.indepFinsets,
      lift A ∈ ((discreteTorus m n).induce (I₀ᶜ : Set (Fin n → Fin m))).indepFinsets := by
    intro A hA
    rw [SimpleGraph.mem_indepFinsets] at hA ⊢
    intro x hx y hy hxy hadj
    rw [Finset.mem_coe, Finset.mem_subtype, Finset.mem_map] at hx hy
    rcases hx with ⟨a, ha, hax⟩
    rcases hy with ⟨b, hb, hby⟩
    change a.1 = x.1 at hax
    change b.1 = y.1 at hby
    have hadj' : H.Adj a b := by change (discreteTorus m n).Adj a.1 b.1; rw [hax, hby]; exact hadj
    exact hA ha hb (fun h ↦ hxy (Subtype.ext (hax.symm.trans (h ▸ hby)))) hadj'
  have hlift_map : ∀ A : Finset ↥(V_H : Set (Fin n → Fin m)),
      (lift A).map ⟨Subtype.val, Subtype.val_injective⟩ =
        A.map ⟨Subtype.val, Subtype.val_injective⟩ := fun A ↦ by
    ext w
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_subtype, lift]
    constructor
    · rintro ⟨_, ⟨a, haA, ha_val⟩, rfl⟩
      exact ⟨a, haA, ha_val⟩
    · rintro ⟨a, haA, rfl⟩
      exact ⟨⟨a.1, Finset.disjoint_left.mp hdisj (Finset.mem_coe.mp a.2)⟩, ⟨a, haA, rfl⟩, rfl⟩
  let lam : ℝ := (2 : ℝ)⁻¹ ^ n
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn1).trans_eq (by norm_num)
  have hsum_ge :
      (2 : ℝ) ^ ((m / 2) * m ^ (n - 1)) * ∑ A ∈ H.indepFinsets, lam ^ A.card ≤
        ((discreteTorus m n).merrifieldSimmonsIndex : ℝ) := by
    rw [merrifieldSimmonsIndex_eq_sum_indep_compl_real (discreteTorus m n) hI₀_ind,
      Finset.mul_sum]
    have hsub := Finset.image_subset_iff.mpr hlift_mem
    calc ∑ A ∈ H.indepFinsets, (2 : ℝ) ^ ((m / 2) * m ^ (n - 1)) * lam ^ A.card
        ≤ ∑ A ∈ H.indepFinsets, (2 : ℝ) ^ ((I₀.card : ℤ) -
            ((relNeighborFinset (discreteTorus m n)
              ((lift A).map ⟨Subtype.val, Subtype.val_injective⟩) I₀).card : ℤ)) := by
          refine Finset.sum_le_sum fun A _ ↦ ?_
          rw [hlift_map]
          have hdeg_v : ∀ v ∈ A.map ⟨Subtype.val, Subtype.val_injective⟩,
              ((discreteTorus m n).neighborFinset v ∩ I₀).card ≤ n := by
            intro v hv
            rcases Finset.mem_map.mp hv with ⟨a, _, rfl⟩
            exact (card_neighborFinset_twoAdjacentClasses hm hodd hn1
              (Finset.mem_coe.mp a.2)).2.le
          have hrel_le : (relNeighborFinset (discreteTorus m n)
              (A.map ⟨Subtype.val, Subtype.val_injective⟩) I₀).card ≤ n * A.card := by
            simpa [Finset.card_map] using card_relNeighborFinset_le_mul (discreteTorus m n) hdeg_v
          have hpow_le : (2 : ℝ) ^ ((I₀.card : ℤ) - ((n * A.card : ℕ) : ℤ)) ≤
              (2 : ℝ) ^ ((I₀.card : ℤ) -
                ((relNeighborFinset (discreteTorus m n)
                  (A.map ⟨Subtype.val, Subtype.val_injective⟩) I₀).card : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          have hpow_eq : (2 : ℝ) ^ ((m / 2) * m ^ (n - 1)) * lam ^ A.card =
              (2 : ℝ) ^ ((I₀.card : ℤ) - ((n * A.card : ℕ) : ℤ)) := by
            rw [hI₀_card, sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast, zpow_neg,
              zpow_natCast]
            simp only [lam, ← inv_pow, ← pow_mul, mul_comm n A.card]
          exact hpow_eq.symm ▸ hpow_le
      _ = ∑ B ∈ H.indepFinsets.image lift, (2 : ℝ) ^ ((I₀.card : ℤ) -
            ((relNeighborFinset (discreteTorus m n)
              (B.map ⟨Subtype.val, Subtype.val_injective⟩) I₀).card : ℤ)) := by
          rw [Finset.sum_image (fun a _ b _ hab ↦ hlift_inj hab)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  let p : ℝ := lam / (1 + lam)
  have h1lam : 0 < 1 + lam := by positivity
  have hexp_le : (1 - ε) * (m / 2 : ℝ) ^ (n - 1) ≤
      p * (Fintype.card ↥(V_H : Set (Fin n → Fin m)) : ℝ) -
        2 * p ^ 2 * (H.edgeFinset.card : ℝ) := by
    have hV_r : (Fintype.card ↥(V_H : Set (Fin n → Fin m)) : ℝ) = 2 * (m : ℝ) ^ (n - 1) := by
      exact_mod_cast hVH_card
    have hE_r : (H.edgeFinset.card : ℝ) = (n : ℝ) * (m : ℝ) ^ (n - 1) := by
      exact_mod_cast hH_edges
    have hlam_m : 2 * lam * (m : ℝ) ^ (n - 1) = (m / 2 : ℝ) ^ (n - 1) := by
      have h2n : lam = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1) := by
        dsimp [lam]; conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      rw [h2n, ← mul_assoc, show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, one_mul, ← mul_pow]
      ring_nf
    have hrhs_eq : p * (Fintype.card ↥(V_H : Set (Fin n → Fin m)) : ℝ) -
        2 * p ^ 2 * (H.edgeFinset.card : ℝ) =
        (m / 2 : ℝ) ^ (n - 1) * ((1 - p * (n : ℝ)) / (1 + lam)) := by
      rw [hV_r, hE_r, ← hlam_m]
      dsimp [p]; field_simp [h1lam.ne']
    have hp_le : p ≤ lam := div_le_self hlam0.le (by linarith)
    have hratio : 1 - ε ≤ (1 - p * (n : ℝ)) / (1 + lam) := by
      rw [le_div_iff₀ h1lam]
      have h1 : p * (n : ℝ) ≤ lam * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hp_le (Nat.cast_nonneg _)
      have h2 : (1 - ε) * lam ≤ 1 * lam := mul_le_mul_of_nonneg_right (by linarith) hlam0.le
      have h3 : ((n + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n = lam * (n : ℝ) + 1 * lam := by
        dsimp [lam]; push_cast; ring
      linarith [hdist]
    rw [hrhs_eq, mul_comm (1 - ε)]
    exact mul_le_mul_of_nonneg_left hratio (by positivity)
  have hpart := (estimate_partition_function H hlam0 hlam1).1.trans
    (estimate_partition_function H hlam0 hlam1).2
  calc (2 : ℝ) ^ ((m / 2) * m ^ (n - 1)) * Real.exp ((1 - ε) * (m / 2 : ℝ) ^ (n - 1))
      ≤ (2 : ℝ) ^ ((m / 2) * m ^ (n - 1)) *
          Real.exp (p * (Fintype.card ↥(V_H : Set (Fin n → Fin m)) : ℝ) -
            2 * p ^ 2 * (H.edgeFinset.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
    _ ≤ (2 : ℝ) ^ ((m / 2) * m ^ (n - 1)) * ∑ A ∈ H.indepFinsets, lam ^ A.card :=
        mul_le_mul_of_nonneg_left hpart (by positivity)
    _ ≤ ((discreteTorus m n).merrifieldSimmonsIndex : ℝ) := hsum_ge

/-- Explicit Landau $o(1)$ form of `discreteTorus_odd_indep_lower_bound`. -/
theorem discreteTorus_odd_indep_lower_bound_littleO {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    ∃ j : ℕ → ℝ, Filter.Tendsto j Filter.atTop (nhds 0) ∧ ∀ n : ℕ, 1 ≤ n →
      (2 : ℝ) ^ ((m / 2) * m ^ (n - 1)) * Real.exp ((1 - j n) * (m / 2 : ℝ) ^ (n - 1)) ≤
        ((discreteTorus m n).merrifieldSimmonsIndex : ℝ) := by
  let A : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ ((m / 2) * m ^ (n - 1))
  let B : ℕ → ℝ := fun n ↦ (m / 2 : ℝ) ^ (n - 1)
  let F : ℕ → ℝ := fun n ↦ ((discreteTorus m n).merrifieldSimmonsIndex : ℝ)
  let j : ℕ → ℝ := fun n ↦ max 0 (1 - Real.log (F n / A n) / B n)
  have hA_pos : ∀ n : ℕ, 0 < A n := fun n ↦ by positivity
  have hB_pos : ∀ n : ℕ, 0 < B n := fun n ↦ pow_pos (by positivity) _
  have hF_pos : ∀ n : ℕ, 0 < F n := fun n ↦ by
    have h1 : (1 : ℝ) ≤ F n := by
      dsimp [F]; exact_mod_cast (discreteTorus m n).one_le_merrifieldSimmonsIndex
    linarith
  have htend : Filter.Tendsto j Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, -, hN⟩ := discreteTorus_odd_indep_lower_bound hm hodd (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlog_ge : (1 - ε / 2) * B n ≤ Real.log (F n / A n) := by
      have h1 : Real.exp ((1 - ε / 2) * B n) ≤ F n / A n :=
        (le_div_iff₀ (hA_pos n)).mpr (by rw [mul_comm]; exact hN n hn)
      calc (1 - ε / 2) * B n = Real.log (Real.exp ((1 - ε / 2) * B n)) := (Real.log_exp _).symm
        _ ≤ Real.log (F n / A n) := Real.log_le_log (Real.exp_pos _) h1
    have hdiv_ge : 1 - ε / 2 ≤ Real.log (F n / A n) / B n := (le_div_iff₀ (hB_pos n)).mpr hlog_ge
    have hj_le : j n ≤ ε / 2 := max_le (half_pos hε).le (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
    linarith
  refine ⟨j, htend, fun n _ ↦ ?_⟩
  have h1 : 1 - j n ≤ Real.log (F n / A n) / B n := by
    have : 1 - Real.log (F n / A n) / B n ≤ j n := le_max_right _ _; linarith
  have h3 : Real.exp ((1 - j n) * B n) ≤ F n / A n :=
    (Real.exp_le_exp.mpr ((le_div_iff₀ (hB_pos n)).mp h1)).trans_eq
      (Real.exp_log (div_pos (hF_pos n) (hA_pos n)))
  calc A n * Real.exp ((1 - j n) * B n) ≤ A n * (F n / A n) :=
        mul_le_mul_of_nonneg_left h3 (hA_pos n).le
    _ = F n := mul_div_cancel₀ _ (hA_pos n).ne'

end LowerBoundOdd

end Papers.arxiv_2310_02747
