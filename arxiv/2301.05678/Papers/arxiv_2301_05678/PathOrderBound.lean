module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Kirsch, JD Nir, "A Localized
   Approach to Generalized Turán Problems", arXiv:2301.05678 (v2),
   https://arxiv.org/abs/2301.05678v2, DOI: https://doi.org/10.37236/12132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05678.LongestPath

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques

/-!
# Localized Path-Order Clique Weights and Upper Bound

This module formalizes the localized path-order weight $p_G(T) = 1 / \binom{\beta_G(T)}{t - 1}$,
its well-definedness and strict monotonicity in $\beta_G(T)$, connected-component sum
decomposition, the localized fixed-order path-length clique inequality, and the strict-loss
elimination of the non-cycle longest-path case for both $t = 2$ and $t \ge 3$ from Section 4.1
of Kirsch and Nir, *A Localized Approach to Generalized Turán Problems* (`arXiv:2301.05678v2`),
proved under standard Lean axioms.

## Main declarations

* Localized path-order weight $p_G(T)$: `pathOrderAuxWeight`, `pathOrderAuxWeight_def`,
  `pathOrderAuxWeight_zero_left`, `pathOrderAuxWeight_one_left`, `pathOrderWeight`,
  `pathOrderWeight_def`, `pathOrderWeight_eq_one_div`, `pathOrderWeight_top`,
  `choose_cliqueMaxPathLength_pos`, `pathOrderWeight_pos`, `strictAntiOn_pathOrderAuxWeight`.
* Component sum decomposition and localized path-order upper bound:
  `sum_pathOrderWeight_eq_sum_connectedComponent`, `sum_pathOrderWeight_le`.
* Elimination of the non-cycle longest-path case in equality:
  `not_sum_pathOrderWeight_eq_case_two_two`, `not_sum_pathOrderWeight_eq_case_two_three_le`.

## Source correspondence

From `version2.tex`, §4.1 (`subsec:pathorder`, lines 302–372):
* `thm:local_luo_path` weight definition, well-definedness, and monotonicity (lines 306–318):
  `pathOrderAuxWeight`, `pathOrderWeight`, `choose_cliqueMaxPathLength_pos`,
  `pathOrderWeight_pos`, `strictAntiOn_pathOrderAuxWeight`.
* `thm:local_luo_path` component reduction and upper bound via `case:cycle` and `case:nocycle`
  (lines 319–364): `sum_pathOrderWeight_eq_sum_connectedComponent`, `sum_pathOrderWeight_le`.
* `thm:local_luo_path` strict loss in `case:nocycle` for $t \ge 3$ and $t = 2$ (lines 365–371):
  `not_sum_pathOrderWeight_eq_case_two_three_le`, `not_sum_pathOrderWeight_eq_case_two_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05678

open Finset SimpleGraph

/-! ### 1. Localized Path-Order Weight $p_G(T)$ -/

section PathOrderWeight

variable {V : Type*}

/-- Auxiliary weight $1 / \binom{k}{t - 1}$ for localized path-order clique weighting. -/
noncomputable def pathOrderAuxWeight (t k : ℕ) : ℝ :=
  1 / (k.choose (t - 1) : ℝ)

/-- Definitional unfolding of `pathOrderAuxWeight`. -/
theorem pathOrderAuxWeight_def (t k : ℕ) :
    pathOrderAuxWeight t k = 1 / (k.choose (t - 1) : ℝ) := by rfl

/-- At `t = 0`, `pathOrderAuxWeight 0 k = 1`. -/
@[simp, grind =]
theorem pathOrderAuxWeight_zero_left (k : ℕ) : pathOrderAuxWeight 0 k = 1 := by
  simp [pathOrderAuxWeight_def]

/-- At `t = 1`, `pathOrderAuxWeight 1 k = 1`. -/
@[simp, grind =]
theorem pathOrderAuxWeight_one_left (k : ℕ) : pathOrderAuxWeight 1 k = 1 := by
  simp [pathOrderAuxWeight_def]

/-- Localized path-order weight $p_G(T) = 1 / \binom{\beta_G(T)}{t - 1}$ assigned to a vertex
finset `T` in a simple graph `G`. -/
noncomputable def pathOrderWeight (G : SimpleGraph V) (t : ℕ) (T : Finset V) : ℝ :=
  pathOrderAuxWeight t (cliqueMaxPathLength G T)

/-- Definitional unfolding of `pathOrderWeight`. -/
theorem pathOrderWeight_def (G : SimpleGraph V) (t : ℕ) (T : Finset V) :
    pathOrderWeight G t T = pathOrderAuxWeight t (cliqueMaxPathLength G T) := by rfl

/-- Explicit reciprocal-binomial form of `pathOrderWeight`. -/
theorem pathOrderWeight_eq_one_div (G : SimpleGraph V) (t : ℕ) (T : Finset V) :
    pathOrderWeight G t T = 1 / ((cliqueMaxPathLength G T).choose (t - 1) : ℝ) := by rfl

/-- On the complete graph `⊤ : SimpleGraph V`, `pathOrderWeight` has constant value
`pathOrderAuxWeight t (Fintype.card V - 1)`. -/
@[simp, grind =]
theorem pathOrderWeight_top [Fintype V] (t : ℕ) (T : Finset V) :
    pathOrderWeight (⊤ : SimpleGraph V) t T = pathOrderAuxWeight t (Fintype.card V - 1) := by
  rw [pathOrderWeight_def, cliqueMaxPathLength_top]

/-- Well-definedness of `pathOrderWeight`: for every `t`-clique `T` in a finite graph `G`, the
denominator `(cliqueMaxPathLength G T).choose (t - 1)` is strictly positive. -/
theorem choose_cliqueMaxPathLength_pos [Finite V] {G : SimpleGraph V} {t : ℕ} {T : Finset V}
    (hT : G.IsNClique t T) :
    0 < (cliqueMaxPathLength G T).choose (t - 1) :=
  Nat.choose_pos (sub_one_le_cliqueMaxPathLength hT)

/-- Every `t`-clique `T` in a finite graph `G` has strictly positive `pathOrderWeight`. -/
theorem pathOrderWeight_pos [Finite V] {G : SimpleGraph V} {t : ℕ} {T : Finset V}
    (hT : G.IsNClique t T) :
    0 < pathOrderWeight G t T := by
  rw [pathOrderWeight_eq_one_div]
  have hpos : (0 : ℝ) < ((cliqueMaxPathLength G T).choose (t - 1) : ℝ) :=
    Nat.cast_pos.mpr (choose_cliqueMaxPathLength_pos hT)
  positivity

/-- For `2 ≤ t`, `k ↦ pathOrderAuxWeight t k = 1 / k.choose (t - 1)` is strictly decreasing on
`Set.Ici (t - 1)`. -/
theorem strictAntiOn_pathOrderAuxWeight {t : ℕ} (ht : 2 ≤ t) :
    StrictAntiOn (pathOrderAuxWeight t) (Set.Ici (t - 1)) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  rw [pathOrderAuxWeight_def, pathOrderAuxWeight_def]
  have ha_pos : (0 : ℝ) < (a.choose (t - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ha)
  have hlt_gen : genChoose (a : ℝ) (t - 1) < genChoose (b : ℝ) (t - 1) := by
    refine strictMonoOn_genChoose (by omega : 1 ≤ t - 1) ?_ ?_ (by exact_mod_cast hab)
    · rw [Set.mem_Ici]
      have : ((t - 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    · rw [Set.mem_Ici]
      have : ((t - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      linarith
  rw [genChoose_natCast, genChoose_natCast] at hlt_gen
  exact one_div_lt_one_div_of_lt ha_pos hlt_gen

end PathOrderWeight

/-! ### 2. Component Decomposition and Localized Path-Order Bound -/

section LocalPathOrderBound

variable {V : Type*}

private lemma choose_div_choose_pred_eq {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    (n.choose t : ℝ) / ((n - 1).choose (t - 1) : ℝ) = (n : ℝ) / (t : ℝ) := by
  have hn1 : 1 ≤ n := ht.trans htn
  have habs := genChoose_mul_genChoose_sub (n : ℝ) (i := 1) (t := t) ht
  have hn_sub : (n : ℝ) - ((1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn1]
  rw [genChoose_natCast, hn_sub, genChoose_natCast, genChoose_natCast,
    Nat.choose_one_right, Nat.choose_one_right] at habs
  have hch_ne : ((n - 1).choose (t - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hch_ne ht_ne]
  linarith

private lemma nat_le_two_pow_pred : ∀ {t : ℕ}, 2 ≤ t → t ≤ 2 ^ (t - 1)
  | 2, _ => by norm_num
  | t + 3, _ => by
    have hih := nat_le_two_pow_pred (t := t + 2) (by omega)
    have hpow : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [pow_succ']
    change t + 3 ≤ 2 ^ (t + 2)
    change t + 2 ≤ 2 ^ (t + 1) at hih
    omega

private lemma nat_lt_two_pow_pred : ∀ {t : ℕ}, 3 ≤ t → t < 2 ^ (t - 1)
  | 3, _ => by norm_num
  | t + 4, _ => by
    have hih := nat_lt_two_pow_pred (t := t + 3) (by omega)
    have hpow : 2 ^ (t + 3) = 2 * 2 ^ (t + 2) := by rw [pow_succ']
    change t + 4 < 2 ^ (t + 3)
    change t + 3 < 2 ^ (t + 2) at hih
    omega

private lemma map_subtype_subtype_eq {p : V → Prop} [DecidablePred p] {u : Finset V}
    (hu : ∀ x ∈ u, p x) :
    (u.subtype p).map (Function.Embedding.subtype p) = u := by
  ext x
  simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hu x hx, hx⟩⟩

private lemma sum_card_connectedComponent_supp_eq [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C.supp] :
    ∑ C : G.ConnectedComponent, Fintype.card C.supp = Fintype.card V := by
  simpa [Fintype.card_sigma] using
    (Fintype.card_congr G.verticesEquivSigmaConnectedComponent).symm

/-- Connected-component decomposition of the localized path-order weight sum: for `1 ≤ t`, the sum
of `pathOrderWeight G t T` over `t`-cliques of `G` equals the sum over connected components `C` of
the corresponding weight sums in `G.induce C.supp`. -/
theorem sum_pathOrderWeight_eq_sum_connectedComponent [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ C : G.ConnectedComponent, Fintype C.supp] {t : ℕ} (ht : 1 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T =
      ∑ C : G.ConnectedComponent,
        ∑ T' ∈ (G.induce C.supp).cliqueFinset t, pathOrderWeight (G.induce C.supp) t T' := by
  classical
  rw [Finset.sum_sigma' (univ : Finset G.ConnectedComponent)
    (fun C ↦ (G.induce C.supp).cliqueFinset t)
    (fun C T' ↦ pathOrderWeight (G.induce C.supp) t T')]
  refine (sum_bij (fun p _ ↦ p.2.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_).symm
  · rintro ⟨C, T'⟩ hCT'
    simpa only [mem_sigma, mem_univ, true_and, mem_cliqueFinset_iff, isNClique_induce_iff]
      using hCT'
  · rintro ⟨C₁, T₁⟩ h₁ ⟨C₂, T₂⟩ h₂ heq
    simp only [mem_sigma, mem_univ, true_and, mem_cliqueFinset_iff] at h₁ h₂
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [h₁.card_eq]; omega : 0 < #T₁)
    have hx₂ : x.1 ∈ T₂.map (Function.Embedding.subtype _) := heq ▸ mem_map_of_mem _ hx
    rcases mem_map.mp hx₂ with ⟨y, _, hyx⟩
    have hC : C₁ = C₂ := ConnectedComponent.eq_of_common_vertex x.2 (hyx ▸ y.2)
    subst hC
    exact Sigma.ext rfl (heq_of_eq (Finset.map_injective _ heq))
  · intro T hT
    rw [mem_cliqueFinset_iff] at hT
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [hT.card_eq]; omega : 0 < #T)
    let C : G.ConnectedComponent := G.connectedComponentMk v
    have hTC : ∀ w ∈ T, w ∈ C.supp := fun w hw ↦
      if hvw : v = w then hvw ▸ rfl else (C.mem_supp_congr_adj (hT.isClique hv hw hvw)).mp rfl
    have hmap := map_subtype_subtype_eq (p := (· ∈ C.supp)) hTC
    refine ⟨⟨C, T.subtype (· ∈ C.supp)⟩, ?_, hmap⟩
    simp only [mem_sigma, mem_univ, true_and, mem_cliqueFinset_iff, isNClique_induce_iff, hmap]
    exact hT
  · rintro ⟨C, T'⟩ hCT'
    simp only [mem_sigma, mem_univ, true_and, mem_cliqueFinset_iff] at hCT'
    have hne : T'.Nonempty := card_pos.mp (by rw [hCT'.card_eq]; omega)
    rw [pathOrderWeight_def, pathOrderWeight_def,
      cliqueMaxPathLength_induce_connectedComponent_supp G C hne]

private lemma sum_filter_notMem_pathOrderWeight_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) [Fintype ↥({v}ᶜ : Set V)] (t : ℕ) :
    ∑ T ∈ (G.cliqueFinset t).filter (v ∉ ·), pathOrderWeight G t T =
      ∑ T' ∈ (G.induce ({v}ᶜ : Set V)).cliqueFinset t,
        pathOrderWeight G t (T'.map (Function.Embedding.subtype _)) := by
  classical
  refine (sum_bij (fun T' _ ↦ T'.map (Function.Embedding.subtype _)) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective _ h) ?_ fun _ _ ↦ rfl).symm
  · intro T' hT'
    rw [mem_cliqueFinset_iff, isNClique_induce_iff] at hT'
    rw [mem_filter, mem_cliqueFinset_iff]
    refine ⟨hT', fun hv ↦ ?_⟩
    rcases mem_map.mp hv with ⟨x, _, hxv⟩
    exact x.2 hxv
  · intro T hT
    rw [mem_filter, mem_cliqueFinset_iff] at hT
    have hsub : ∀ x ∈ T, x ∈ ({v}ᶜ : Set V) := fun x hx hxv ↦ hT.2 (hxv ▸ hx)
    have hmap := map_subtype_subtype_eq (p := (· ∈ ({v}ᶜ : Set V))) hsub
    refine ⟨T.subtype _, ?_, hmap⟩
    rw [mem_cliqueFinset_iff, isNClique_induce_iff, hmap]
    exact hT.1

private lemma choose_degree_div_choose_le_inv_two_pow {d r t : ℕ} (ht : 2 ≤ t)
    (hdr : 2 * d ≤ r) (htr : t - 1 ≤ r) :
    (d.choose (t - 1) : ℝ) / (r.choose (t - 1) : ℝ) ≤ 1 / (2 : ℝ) ^ (t - 1) := by
  have hr_pos : (0 : ℝ) < (r.choose (t - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htr)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (t - 1) := by positivity
  have hstep1 := two_pow_mul_genChoose_le (x := (d : ℝ)) (n := t - 1) (by omega)
  have hstep2 : genChoose (2 * (d : ℝ)) (t - 1) ≤ genChoose (r : ℝ) (t - 1) :=
    monotone_genChoose (t - 1) (by exact_mod_cast hdr)
  rw [genChoose_natCast] at hstep1
  rw [genChoose_natCast] at hstep2
  have hmul : (2 : ℝ) ^ (t - 1) * (d.choose (t - 1) : ℝ) ≤ (r.choose (t - 1) : ℝ) :=
    hstep1.trans hstep2
  rw [div_le_div_iff₀ hr_pos h2_pos]
  linarith

private lemma card_compl_singleton [Fintype V] (v : V) [Fintype ↥({v}ᶜ : Set V)] :
    Fintype.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  rw [Fintype.card_of_subtype (univ.erase v) fun x ↦ by simp [Set.mem_compl_iff],
    card_erase_of_mem (mem_univ v), card_univ]

private lemma exists_not_reachable_of_not_connected {G : SimpleGraph V} [Nonempty V]
    (hconn : ¬G.Connected) : ∃ x y : V, ¬G.Reachable x y := by
  by_contra! hall
  exact hconn ⟨hall⟩

private lemma sum_pathOrderWeight_le_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ},
      Fintype.card V = n → 2 ≤ t →
        ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T ≤ (Fintype.card V : ℝ) / (t : ℝ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ G _ t hn ht
    classical
    by_cases htn : t ≤ Fintype.card V
    · by_cases hconn : G.Connected
      · rcases exists_spanning_isPath_or_longest_isPath hconn (by omega) with
          ⟨_, _, p, hp, hplen, hpsupp, _⟩ | ⟨v, _, p, hp, hmax, _, hdeg2, hnb⟩
        · have hw : ∀ T ∈ G.cliqueFinset t,
              pathOrderWeight G t T =
                1 / ((Fintype.card V - 1).choose (t - 1) : ℝ) := fun T _ ↦ by
            rw [pathOrderWeight_eq_one_div,
              cliqueMaxPathLength_eq_card_sub_one_of_spanning_isPath hp hplen hpsupp T]
          have hcard_le : #(G.cliqueFinset t) ≤ (Fintype.card V).choose t := by
            have hsub : G.cliqueFinset t ⊆ univ.powersetCard t := fun T hT ↦
              mem_powersetCard.mpr ⟨subset_univ T, (mem_cliqueFinset_iff.mp hT).card_eq⟩
            exact (card_le_card hsub).trans_eq (by rw [card_powersetCard, card_univ])
          calc ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T
              = ∑ _T ∈ G.cliqueFinset t, (1 / ((Fintype.card V - 1).choose (t - 1) : ℝ)) :=
                sum_congr rfl hw
            _ = (#(G.cliqueFinset t) : ℝ) / ((Fintype.card V - 1).choose (t - 1) : ℝ) := by
                rw [sum_const, nsmul_eq_mul, mul_one_div]
            _ ≤ ((Fintype.card V).choose t : ℝ) / ((Fintype.card V - 1).choose (t - 1) : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg _)
            _ = (Fintype.card V : ℝ) / (t : ℝ) := choose_div_choose_pred_eq (by omega) htn
        · by_cases htr : t - 1 ≤ p.length
          · let G' := G.induce ({v}ᶜ : Set V)
            have hcardG' : Fintype.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 :=
              card_compl_singleton v
            have hsplit : ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T =
                (∑ T ∈ (G.cliqueFinset t).filter (v ∉ ·), pathOrderWeight G t T) +
                  ∑ T ∈ (G.cliqueFinset t).filter (v ∈ ·), pathOrderWeight G t T := by
              rw [add_comm, sum_filter_add_sum_filter_not]
            have hout_le : ∑ T ∈ (G.cliqueFinset t).filter (v ∉ ·), pathOrderWeight G t T ≤
                ((Fintype.card V - 1 : ℕ) : ℝ) / (t : ℝ) := by
              rw [sum_filter_notMem_pathOrderWeight_eq G v t]
              refine (sum_le_sum fun T' hT' ↦ ?_).trans
                (hcardG' ▸ ih (Fintype.card ↥({v}ᶜ : Set V)) (by omega) G' rfl ht)
              have hclT' : G'.IsNClique t T' := mem_cliqueFinset_iff.mp hT'
              rw [pathOrderWeight_def, pathOrderWeight_def]
              exact (strictAntiOn_pathOrderAuxWeight ht).antitoneOn
                (sub_one_le_cliqueMaxPathLength hclT')
                ((sub_one_le_cliqueMaxPathLength hclT').trans
                  (cliqueMaxPathLength_induce_le G ({v}ᶜ : Set V) T'))
                (cliqueMaxPathLength_induce_le G ({v}ᶜ : Set V) T')
            have hin_eq : ∀ T ∈ (G.cliqueFinset t).filter (v ∈ ·),
                pathOrderWeight G t T = 1 / (p.length.choose (t - 1) : ℝ) := fun T hT ↦ by
              rw [mem_filter, mem_cliqueFinset_iff] at hT
              rw [pathOrderWeight_eq_one_div,
                cliqueMaxPathLength_eq_of_longest_isPath_of_mem hp hmax hnb hT.1.isClique hT.2]
            have hin_le : ∑ T ∈ (G.cliqueFinset t).filter (v ∈ ·), pathOrderWeight G t T ≤
                1 / (t : ℝ) := by
              calc ∑ T ∈ (G.cliqueFinset t).filter (v ∈ ·), pathOrderWeight G t T
                  = (#((G.cliqueFinset t).filter (v ∈ ·)) : ℝ) /
                      (p.length.choose (t - 1) : ℝ) := by
                    rw [sum_congr rfl hin_eq, sum_const, nsmul_eq_mul, mul_one_div]
                _ ≤ ((G.degree v).choose (t - 1) : ℝ) / (p.length.choose (t - 1) : ℝ) :=
                    div_le_div_of_nonneg_right
                      (by exact_mod_cast card_filter_mem_cliqueFinset_le_choose_degree G v t)
                      (Nat.cast_nonneg _)
                _ ≤ 1 / (2 : ℝ) ^ (t - 1) := choose_degree_div_choose_le_inv_two_pow ht hdeg2 htr
                _ ≤ 1 / (t : ℝ) := one_div_le_one_div_of_le (by positivity) <| by
                    have hpow := nat_le_two_pow_pred ht
                    exact_mod_cast hpow
            have hcast_sub : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
            rw [hsplit]
            calc (∑ T ∈ (G.cliqueFinset t).filter (v ∉ ·), pathOrderWeight G t T) +
                  ∑ T ∈ (G.cliqueFinset t).filter (v ∈ ·), pathOrderWeight G t T
                ≤ ((Fintype.card V - 1 : ℕ) : ℝ) / (t : ℝ) + 1 / (t : ℝ) :=
                  add_le_add hout_le hin_le
              _ = (Fintype.card V : ℝ) / (t : ℝ) := by rw [hcast_sub]; ring
          · have hemp : G.cliqueFinset t = ∅ := by
              ext T
              simp only [mem_cliqueFinset_iff, notMem_empty, iff_false]
              intro hT
              have h1 := sub_one_le_cliqueMaxPathLength hT
              have h2 := cliqueMaxPathLength_le_of_forall_isPath_length_le hmax T
              omega
            rw [hemp, sum_empty]; positivity
      · have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        have _ : Finite G.ConnectedComponent :=
          Finite.of_surjective G.connectedComponentMk fun C ↦ ConnectedComponent.ind (⟨·, rfl⟩) C
        let _ := Fintype.ofFinite G.ConnectedComponent
        obtain ⟨x, y, hxy⟩ := exists_not_reachable_of_not_connected hconn
        have hcomp_lt : ∀ C : G.ConnectedComponent, Fintype.card C.supp < n := fun C ↦ by
          obtain ⟨z, hz⟩ : ∃ z : V, z ∉ C.supp :=
            if hxC : x ∈ C.supp then ⟨y, fun hyC ↦ hxy (C.reachable_of_mem_supp hxC hyC)⟩
            else ⟨x, hxC⟩
          exact hn ▸ Fintype.card_subtype_lt hz
        calc ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T
            = ∑ C : G.ConnectedComponent,
                ∑ T' ∈ (G.induce C.supp).cliqueFinset t,
                  pathOrderWeight (G.induce C.supp) t T' :=
              sum_pathOrderWeight_eq_sum_connectedComponent G (by omega)
          _ ≤ ∑ C : G.ConnectedComponent, (Fintype.card C.supp : ℝ) / (t : ℝ) :=
              sum_le_sum fun C _ ↦ ih _ (hcomp_lt C) (G.induce C.supp) rfl ht
          _ = (∑ C : G.ConnectedComponent, (Fintype.card C.supp : ℝ)) / (t : ℝ) := by
              simp_rw [div_eq_mul_inv, ← sum_mul]
          _ = (Fintype.card V : ℝ) / (t : ℝ) := by
              rw [← Nat.cast_sum, sum_card_connectedComponent_supp_eq G]
    · have hemp : G.cliqueFinset t = ∅ := by
        ext T
        simp only [mem_cliqueFinset_iff, notMem_empty, iff_false]
        intro hT
        have hle : #T ≤ Fintype.card V := card_le_univ T
        rw [hT.card_eq] at hle; omega
      rw [hemp, sum_empty]; positivity

/-- **Localized Path-Order Clique Inequality**: for `2 ≤ t` and any finite simple graph `G`, the
sum of `pathOrderWeight G t T` over all `t`-cliques `T` of `G` is at most
`Fintype.card V / t`. -/
theorem sum_pathOrderWeight_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T ≤ (Fintype.card V : ℝ) / (t : ℝ) :=
  sum_pathOrderWeight_le_aux (Fintype.card V) G rfl ht

/-! ### 3. Strict-Loss Lemmas in the Non-Cycle Longest-Path Case -/

private lemma le_cliqueMaxPathLength_of_adj_clique_component [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {v u₁ u₂ : V} (hu₁v : u₁ ∈ ({v}ᶜ : Set V))
    (hu₂v : u₂ ∈ ({v}ᶜ : Set V)) (hadj₀₁ : G.Adj v u₁)
    {C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent}
    (hx₁C : (⟨u₁, hu₁v⟩ : ↥({v}ᶜ : Set V)) ∈ C.supp)
    (hx₂C : (⟨u₂, hu₂v⟩ : ↥({v}ᶜ : Set V)) ∈ C.supp)
    (hclC : (G.induce ({v}ᶜ : Set V)).IsClique C.supp) [Fintype C.supp]
    (hs2 : 2 ≤ Fintype.card C.supp) :
    Fintype.card C.supp ≤
      cliqueMaxPathLength G
        (({⟨u₁, hu₁v⟩, ⟨u₂, hu₂v⟩} : Finset ↥({v}ᶜ : Set V)).map
          (Function.Embedding.subtype _)) := by
  let _ := Fintype.ofFinite V
  let s := Fintype.card C.supp
  let x₁ : ↥({v}ᶜ : Set V) := ⟨u₁, hu₁v⟩
  let x₂ : ↥({v}ᶜ : Set V) := ⟨u₂, hu₂v⟩
  let T' : Finset ↥({v}ᶜ : Set V) := {x₁, x₂}
  let z₀ : C.supp := ⟨x₁, hx₁C⟩
  let e₀ : Fin s ≃ C.supp := (Fintype.equivFin C.supp).symm
  let i₀ : Fin s := ⟨0, by omega⟩
  let eC : Fin s ≃ C.supp := (Equiv.swap i₀ (e₀.symm z₀)).trans e₀
  have heC0 : eC i₀ = z₀ := by simp [eC, Equiv.swap_apply_left]
  let fFun : Fin (s + 1) → V := Fin.cases v fun j : Fin s ↦ ((eC j).1 : ↥({v}ᶜ : Set V)).1
  have hf_inj : Function.Injective fFun := by
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ jb => exact (((eC jb).1).2 hab.symm).elim
    | succ ja =>
      induction b using Fin.cases with
      | zero => exact (((eC ja).1).2 hab).elim
      | succ jb => exact congrArg Fin.succ (eC.injective (Subtype.ext (Subtype.ext hab)))
  have hf_step : ∀ a b : Fin (s + 1), a.val + 1 = b.val → G.Adj (fFun a) (fFun b) := by
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => simp at hab
      | succ jb =>
        have hjb0 : jb = i₀ := Fin.ext (by simp [Fin.val_succ] at hab; simp [i₀, ← hab])
        subst hjb0; simpa [fFun, heC0, z₀, x₁] using hadj₀₁
    | succ ja =>
      induction b using Fin.cases with
      | zero => simp at hab
      | succ jb =>
        have hjne : ja ≠ jb := fun h ↦ by subst h; simp at hab
        exact hclC (eC ja).2 (eC jb).2 (Subtype.coe_ne_coe.mpr (eC.injective.ne hjne))
  let fCopy : Copy (pathGraph (s + 1)) G :=
    { toHom :=
        { toFun := fFun
          map_rel' := fun {a b} h ↦ by
            rw [pathGraph_adj] at h
            exact h.elim (hf_step a b) fun hba ↦ (hf_step b a hba).symm }
      injective' := hf_inj }
  let T₀ : Finset V := T'.map (Function.Embedding.subtype _)
  have hT₀_sub : (T₀ : Set V) ⊆ Set.range fCopy := by
    intro y hy
    rcases mem_map.mp (Finset.mem_coe.mp hy) with ⟨z, hz, rfl⟩
    have hzC : z ∈ C.supp := by
      simp only [T', mem_insert, mem_singleton] at hz
      exact hz.elim (fun h ↦ h ▸ hx₁C) (fun h ↦ h ▸ hx₂C)
    exact ⟨(eC.symm ⟨z, hzC⟩).succ, by simp [fCopy, fFun]⟩
  rw [cliqueMaxPathLength_eq_sSup_copy]
  have hbdd : BddAbove {k : ℕ | ∃ f : Copy (pathGraph (k + 1)) G,
      (T₀ : Set V) ⊆ Set.range f} := by
    refine ⟨Fintype.card V - 1, fun k ⟨f, _⟩ ↦ ?_⟩
    have hle := Fintype.card_le_of_embedding f.toEmbedding
    rw [Fintype.card_fin] at hle; omega
  exact le_csSup hbdd ⟨fCopy, hT₀_sub⟩

/-- Strict-loss lemma for the non-cycle longest-path case at `t = 2`: if `p` is a longest path in
`G` from `v` to `w` with `1 ≤ G.degree v`, `2 * G.degree v ≤ p.length`, all neighbors of `v` in
`p.support`, and the inductive equality characterization holds on `G.induce {v}ᶜ`, then the
`t = 2` localized path-order sum cannot equal `Fintype.card V / 2`. -/
theorem not_sum_pathOrderWeight_eq_case_two_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} {p : G.Walk v w}
    (hp : p.IsPath) (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length)
    (hdeg1 : 1 ≤ G.degree v) (hdeg2 : 2 * G.degree v ≤ p.length)
    (hnb : ∀ x : V, G.Adj v x → x ∈ p.support)
    (hihG' : ∑ T' ∈ (G.induce ({v}ᶜ : Set V)).cliqueFinset 2,
        pathOrderWeight (G.induce ({v}ᶜ : Set V)) 2 T' =
          (Fintype.card ↥({v}ᶜ : Set V) : ℝ) / (2 : ℝ) →
      ∀ C : (G.induce ({v}ᶜ : Set V)).ConnectedComponent,
        (G.induce ({v}ᶜ : Set V)).IsClique C.supp ∧ 2 ≤ C.supp.ncard) :
    ∑ T ∈ G.cliqueFinset 2, pathOrderWeight G 2 T ≠ (Fintype.card V : ℝ) / (2 : ℝ) := by
  classical
  intro heq
  have hr2 : 2 ≤ p.length := by omega
  let G' := G.induce ({v}ᶜ : Set V)
  have hcardG' : Fintype.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 := card_compl_singleton v
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hcastG' : (Fintype.card ↥({v}ᶜ : Set V) : ℝ) / (2 : ℝ) =
      (Fintype.card V : ℝ) / (2 : ℝ) - 1 / 2 := by
    rw [hcardG', Nat.cast_sub hn1, Nat.cast_one]; ring
  have hsplit : ∑ T ∈ G.cliqueFinset 2, pathOrderWeight G 2 T =
      (∑ T' ∈ G'.cliqueFinset 2, pathOrderWeight G 2 (T'.map (Function.Embedding.subtype _))) +
        ∑ T ∈ (G.cliqueFinset 2).filter (v ∈ ·), pathOrderWeight G 2 T := by
    rw [← sum_filter_notMem_pathOrderWeight_eq G v 2, add_comm, sum_filter_add_sum_filter_not]
  have hterm_le : ∀ T' ∈ G'.cliqueFinset 2,
      pathOrderWeight G 2 (T'.map (Function.Embedding.subtype _)) ≤
        pathOrderWeight G' 2 T' := by
    intro T' hT'
    have hclT' : G'.IsNClique 2 T' := mem_cliqueFinset_iff.mp hT'
    rw [pathOrderWeight_def, pathOrderWeight_def]
    exact (strictAntiOn_pathOrderAuxWeight (by omega : 2 ≤ 2)).antitoneOn
      (sub_one_le_cliqueMaxPathLength hclT')
      ((sub_one_le_cliqueMaxPathLength hclT').trans
        (cliqueMaxPathLength_induce_le G ({v}ᶜ : Set V) T'))
      (cliqueMaxPathLength_induce_le G ({v}ᶜ : Set V) T')
  have hin_le : ∑ T ∈ (G.cliqueFinset 2).filter (v ∈ ·), pathOrderWeight G 2 T ≤ 1 / 2 := by
    have hin_eq : ∀ T ∈ (G.cliqueFinset 2).filter (v ∈ ·),
        pathOrderWeight G 2 T = 1 / (p.length : ℝ) := fun T hT ↦ by
      rw [mem_filter, mem_cliqueFinset_iff] at hT
      rw [pathOrderWeight_eq_one_div,
        cliqueMaxPathLength_eq_of_longest_isPath_of_mem hp hmax hnb hT.1.isClique hT.2,
        show (2 - 1 : ℕ) = 1 by rfl, Nat.choose_one_right]
    have hlen_pos : (0 : ℝ) < (p.length : ℝ) := Nat.cast_pos.mpr (by omega)
    calc ∑ T ∈ (G.cliqueFinset 2).filter (v ∈ ·), pathOrderWeight G 2 T
        = (#((G.cliqueFinset 2).filter (v ∈ ·)) : ℝ) / (p.length : ℝ) := by
          rw [sum_congr rfl hin_eq, sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (G.degree v : ℝ) / (p.length : ℝ) := by
          have hcl_deg := card_filter_mem_cliqueFinset_le_choose_degree G v 2
          rw [show (2 - 1 : ℕ) = 1 by rfl, Nat.choose_one_right] at hcl_deg
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcl_deg) hlen_pos.le
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hlen_pos (by positivity : (0 : ℝ) < 2)]
          have : (2 * G.degree v : ℝ) ≤ (p.length : ℝ) := by exact_mod_cast hdeg2
          linarith
  have hG'_bound : ∑ T' ∈ G'.cliqueFinset 2, pathOrderWeight G' 2 T' ≤
      (Fintype.card ↥({v}ᶜ : Set V) : ℝ) / (2 : ℝ) := sum_pathOrderWeight_le G' (by omega)
  have hsum_le1 : ∑ T' ∈ G'.cliqueFinset 2,
      pathOrderWeight G 2 (T'.map (Function.Embedding.subtype _)) ≤
        ∑ T' ∈ G'.cliqueFinset 2, pathOrderWeight G' 2 T' := sum_le_sum hterm_le
  have hsum_eq1 : ∑ T' ∈ G'.cliqueFinset 2,
      pathOrderWeight G 2 (T'.map (Function.Embedding.subtype _)) =
        ∑ T' ∈ G'.cliqueFinset 2, pathOrderWeight G' 2 T' := by linarith
  have hsum_eq2 : ∑ T' ∈ G'.cliqueFinset 2, pathOrderWeight G' 2 T' =
      (Fintype.card ↥({v}ᶜ : Set V) : ℝ) / (2 : ℝ) := by linarith
  have hcompG' := hihG' hsum_eq2
  have hterm_eq : ∀ T' ∈ G'.cliqueFinset 2,
      cliqueMaxPathLength G' T' =
        cliqueMaxPathLength G (T'.map (Function.Embedding.subtype _)) := by
    intro T' hT'
    have hw_eq := (sum_eq_sum_iff_of_le hterm_le).mp hsum_eq1 T' hT'
    rw [pathOrderWeight_def, pathOrderWeight_def] at hw_eq
    have hclT' : G'.IsNClique 2 T' := mem_cliqueFinset_iff.mp hT'
    exact ((strictAntiOn_pathOrderAuxWeight (by omega : 2 ≤ 2)).injOn
      ((sub_one_le_cliqueMaxPathLength hclT').trans
        (cliqueMaxPathLength_induce_le G ({v}ᶜ : Set V) T'))
      (sub_one_le_cliqueMaxPathLength hclT') hw_eq).symm
  cases p with
  | nil => simp at hr2
  | @cons _ u₁ _ hadj₀₁ p₁ =>
    cases p₁ with
    | nil => simp at hr2
    | @cons _ u₂ _ hadj₁₂ p₂ =>
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      have hu₁v : u₁ ∈ ({v}ᶜ : Set V) := fun h : u₁ = v ↦ hnd.1.1 h.symm
      have hu₂v : u₂ ∈ ({v}ᶜ : Set V) := fun h : u₂ = v ↦ hnd.1.2 (h ▸ p₂.start_mem_support)
      let x₁ : ↥({v}ᶜ : Set V) := ⟨u₁, hu₁v⟩
      let x₂ : ↥({v}ᶜ : Set V) := ⟨u₂, hu₂v⟩
      have hx₁₂_ne : x₁ ≠ x₂ := Subtype.coe_ne_coe.mp hadj₁₂.ne
      have hx₁₂_adj : G'.Adj x₁ x₂ := hadj₁₂
      let T' : Finset ↥({v}ᶜ : Set V) := {x₁, x₂}
      have hT'_mem : T' ∈ G'.cliqueFinset 2 := by
        rw [mem_cliqueFinset_iff, G'.isNClique_iff]
        refine ⟨?_, card_pair hx₁₂_ne⟩
        intro a ha b hb hab
        simp only [T', mem_coe, mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hx₁₂_adj
        · exact hx₁₂_adj.symm
        · exact (hab rfl).elim
      let C : G'.ConnectedComponent := G'.connectedComponentMk x₁
      have hx₁C : x₁ ∈ C.supp := by rw [ConnectedComponent.mem_supp_iff]
      have hx₂C : x₂ ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff]
        exact ConnectedComponent.eq.mpr hx₁₂_adj.symm.reachable
      have hclC : G'.IsClique C.supp := (hcompG' C).1
      let s := Fintype.card C.supp
      have hs2 : 2 ≤ s := by
        have : 2 ≤ C.supp.ncard := (hcompG' C).2
        rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at this
      let T'' : Finset C.supp := {⟨x₁, hx₁C⟩, ⟨x₂, hx₂C⟩}
      have hT''_map : T''.map (Function.Embedding.subtype _) = T' := by
        ext z; simp [T'', T']
      have hG'_le : cliqueMaxPathLength G' T' ≤ s - 1 := by
        rw [← hT''_map, ← cliqueMaxPathLength_induce_connectedComponent_supp G' C ⟨⟨x₁, hx₁C⟩,
          by simp [T'']⟩]
        exact cliqueMaxPathLength_le_card_sub_one (G'.induce C.supp) T''
      let T₀ : Finset V := T'.map (Function.Embedding.subtype _)
      have hG_ge : s ≤ cliqueMaxPathLength G T₀ :=
        le_cliqueMaxPathLength_of_adj_clique_component hu₁v hu₂v hadj₀₁ hx₁C hx₂C hclC hs2
      have heqT' : cliqueMaxPathLength G' T' = cliqueMaxPathLength G T₀ := hterm_eq T' hT'_mem
      have hlt_s : s - 1 < s := by dsimp only [s]; omega
      omega

/-- Strict-loss lemma for the non-cycle longest-path case when `3 ≤ t`: since `t < 2 ^ (t - 1)`,
if `p` is a longest path in `G` from `v` to `w` with `2 * G.degree v ≤ p.length` and all neighbors
of `v` in `p.support`, then the localized path-order weight sum is strictly less than
`Fintype.card V / t` (and in particular never equals `Fintype.card V / t`). -/
theorem not_sum_pathOrderWeight_eq_case_two_three_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht3 : 3 ≤ t) {v w : V} {p : G.Walk v w}
    (hp : p.IsPath) (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length)
    (hdeg2 : 2 * G.degree v ≤ p.length) (hnb : ∀ x : V, G.Adj v x → x ∈ p.support) :
    ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T ≠ (Fintype.card V : ℝ) / (t : ℝ) := by
  classical
  intro heq
  have ht : 2 ≤ t := by omega
  have hposV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  by_cases htr : t - 1 ≤ p.length
  · let G' := G.induce ({v}ᶜ : Set V)
    have hcardG' : Fintype.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 := card_compl_singleton v
    have hsplit : ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T =
        (∑ T ∈ (G.cliqueFinset t).filter (v ∉ ·), pathOrderWeight G t T) +
          ∑ T ∈ (G.cliqueFinset t).filter (v ∈ ·), pathOrderWeight G t T := by
      rw [add_comm, sum_filter_add_sum_filter_not]
    have hout_le : ∑ T ∈ (G.cliqueFinset t).filter (v ∉ ·), pathOrderWeight G t T ≤
        ((Fintype.card V - 1 : ℕ) : ℝ) / (t : ℝ) := by
      rw [sum_filter_notMem_pathOrderWeight_eq G v t]
      refine (sum_le_sum fun T' hT' ↦ ?_).trans (hcardG' ▸ sum_pathOrderWeight_le G' ht)
      have hclT' : G'.IsNClique t T' := mem_cliqueFinset_iff.mp hT'
      rw [pathOrderWeight_def, pathOrderWeight_def]
      exact (strictAntiOn_pathOrderAuxWeight ht).antitoneOn
        (sub_one_le_cliqueMaxPathLength hclT')
        ((sub_one_le_cliqueMaxPathLength hclT').trans
          (cliqueMaxPathLength_induce_le G ({v}ᶜ : Set V) T'))
        (cliqueMaxPathLength_induce_le G ({v}ᶜ : Set V) T')
    have hin_eq : ∀ T ∈ (G.cliqueFinset t).filter (v ∈ ·),
        pathOrderWeight G t T = 1 / (p.length.choose (t - 1) : ℝ) := fun T hT ↦ by
      rw [mem_filter, mem_cliqueFinset_iff] at hT
      rw [pathOrderWeight_eq_one_div,
        cliqueMaxPathLength_eq_of_longest_isPath_of_mem hp hmax hnb hT.1.isClique hT.2]
    have hin_lt : ∑ T ∈ (G.cliqueFinset t).filter (v ∈ ·), pathOrderWeight G t T <
        1 / (t : ℝ) := by
      calc ∑ T ∈ (G.cliqueFinset t).filter (v ∈ ·), pathOrderWeight G t T
          = (#((G.cliqueFinset t).filter (v ∈ ·)) : ℝ) / (p.length.choose (t - 1) : ℝ) := by
            rw [sum_congr rfl hin_eq, sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ((G.degree v).choose (t - 1) : ℝ) / (p.length.choose (t - 1) : ℝ) :=
            div_le_div_of_nonneg_right
              (by exact_mod_cast card_filter_mem_cliqueFinset_le_choose_degree G v t)
              (Nat.cast_nonneg _)
        _ ≤ 1 / (2 : ℝ) ^ (t - 1) := choose_degree_div_choose_le_inv_two_pow ht hdeg2 htr
        _ < 1 / (t : ℝ) := one_div_lt_one_div_of_lt (by positivity) <| by
            have hpow := nat_lt_two_pow_pred ht3
            exact_mod_cast hpow
    have hcast_sub : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Nat.cast_sub hposV, Nat.cast_one]
    have htot_lt : ∑ T ∈ G.cliqueFinset t, pathOrderWeight G t T <
        (Fintype.card V : ℝ) / (t : ℝ) := by
      rw [hsplit]
      calc (∑ T ∈ (G.cliqueFinset t).filter (v ∉ ·), pathOrderWeight G t T) +
            ∑ T ∈ (G.cliqueFinset t).filter (v ∈ ·), pathOrderWeight G t T
          < ((Fintype.card V - 1 : ℕ) : ℝ) / (t : ℝ) + 1 / (t : ℝ) :=
            add_lt_add_of_le_of_lt hout_le hin_lt
        _ = (Fintype.card V : ℝ) / (t : ℝ) := by rw [hcast_sub]; ring
    linarith
  · have hemp : G.cliqueFinset t = ∅ := by
      ext T
      simp only [mem_cliqueFinset_iff, notMem_empty, iff_false]
      intro hT
      have h1 := sub_one_le_cliqueMaxPathLength hT
      have h2 := cliqueMaxPathLength_le_of_forall_isPath_length_le hmax T
      omega
    rw [hemp, sum_empty] at heq
    have hpos : (0 : ℝ) < (Fintype.card V : ℝ) / (t : ℝ) := by positivity
    linarith

end LocalPathOrderBound

end Papers.arxiv_2301_05678
