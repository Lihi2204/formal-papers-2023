module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Manoussakis, "Efficient maximal
   cliques enumeration in weakly closed graphs", arXiv:2303.02390,
   https://arxiv.org/abs/2303.02390. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2303_02390.MoonMoserFox

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tsukiyama–Ide–Ariyoshi–Shirakawa (1977) Output-Sensitive Maximal Clique Enumerator in `TimeM ℕ`

Implements and verifies the Tsukiyama–Ide–Ariyoshi–Shirakawa output-sensitive maximal clique
enumeration algorithm inside `Cslib.Algorithms.Lean.TimeM ℕ` (used for the repaired Lemma 7
bound in `DoubleScanComplexity.lean`):

- `tsukiyamaEnum`: executable cost-tracked output-sensitive enumerator on `SimpleGraph (Fin m)`.
- `tsukiyamaEnum_correct`: duplicate-free exactness
  `(tsukiyamaEnum G).ret.toFinset = G.maximalCliquesFinset`.
- `tsukiyamaEnum_time_le`: output-sensitive bound
  `(tsukiyamaEnum G).time ≤ 1 + (m + 1) ^ 3 * G.maximalCliquesFinset.card`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_02390

open Cslib.Algorithms.Lean

section Tsukiyama

/-- Prefix vertex set `{v : Fin m | v.val < t}`. -/
def prefixVerts (m t : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun v : Fin m ↦ v.val < t

/-- Predicate characterizing maximal cliques of the prefix subgraph `G[prefixVerts m t]`. -/
def IsPrefixMaximalClique {m : ℕ} (G : SimpleGraph (Fin m)) (t : ℕ) (K : Finset (Fin m)) : Prop :=
  K ⊆ prefixVerts m t ∧ G.IsClique (K : Set (Fin m)) ∧
    ∀ w ∈ prefixVerts m t, w ∉ K → ∃ y ∈ K, ¬ G.Adj w y

/-- Greedy lexicographic extension of a clique `S ⊆ prefixVerts m t` to a canonical maximal
clique inside `prefixVerts m t`. -/
def lexExtend {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (t : ℕ)
    (S : Finset (Fin m)) : Finset (Fin m) :=
  ((prefixVerts m t).sort (· ≤ ·)).foldl
    (fun acc w ↦ if ∀ x ∈ acc, G.Adj w x then insert w acc else acc) S

/-- Specification of `lexExtend`: extends any clique in `prefixVerts m t` to a prefix-maximal
clique. -/
private lemma lexExtend_spec {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (t : ℕ)
    {S : Finset (Fin m)} (hSsub : S ⊆ prefixVerts m t) (hScl : G.IsClique (S : Set (Fin m))) :
    S ⊆ lexExtend G t S ∧ IsPrefixMaximalClique G t (lexExtend G t S) := by
  let step : Finset (Fin m) → Fin m → Finset (Fin m) :=
    fun acc w ↦ if ∀ x ∈ acc, G.Adj w x then insert w acc else acc
  have hfold : ∀ (l : List (Fin m)) (acc : Finset (Fin m)),
      (∀ w ∈ l, w ∈ prefixVerts m t) →
      acc ⊆ prefixVerts m t →
      G.IsClique (acc : Set (Fin m)) →
      acc ⊆ l.foldl step acc ∧
      l.foldl step acc ⊆ prefixVerts m t ∧
      G.IsClique ((l.foldl step acc : Finset (Fin m)) : Set (Fin m)) ∧
      ∀ w ∈ l, w ∉ l.foldl step acc → ∃ y ∈ l.foldl step acc, ¬ G.Adj w y := by
    intro l
    induction l with
    | nil =>
      intro acc _ hsub hcl
      exact ⟨Finset.Subset.rfl, hsub, hcl, fun _ hw ↦ absurd hw List.not_mem_nil⟩
    | cons a tl ih =>
      intro acc hall hsub hcl
      simp only [List.foldl_cons]
      have haP : a ∈ prefixVerts m t := hall a List.mem_cons_self
      have htlP : ∀ w ∈ tl, w ∈ prefixVerts m t := fun w hw ↦ hall w (List.mem_cons_of_mem a hw)
      have hacc_sub_step : acc ⊆ step acc a := by
        simp only [step]
        split_ifs
        · exact Finset.subset_insert a acc
        · exact Finset.Subset.rfl
      have hstep_sub : step acc a ⊆ prefixVerts m t := by
        simp only [step]
        split_ifs
        · exact Finset.insert_subset haP hsub
        · exact hsub
      have hstep_cl : G.IsClique ((step acc a : Finset (Fin m)) : Set (Fin m)) := by
        simp only [step]
        split_ifs with hadj
        · rw [Finset.coe_insert, SimpleGraph.isClique_insert]
          exact ⟨hcl, fun x hx _ ↦ hadj x hx⟩
        · exact hcl
      obtain ⟨hsub1, hsub2, hcl2, hmax2⟩ := ih (step acc a) htlP hstep_sub hstep_cl
      refine ⟨hacc_sub_step.trans hsub1, hsub2, hcl2, ?_⟩
      intro w hw hw_not
      rcases List.mem_cons.mp hw with rfl | hwtl
      · by_cases hadj : ∀ x ∈ acc, G.Adj w x
        · exfalso
          have hw_in : w ∈ step acc w := by
            simp only [step]
            split_ifs
            exact Finset.mem_insert_self w acc
          exact hw_not (hsub1 hw_in)
        · push Not at hadj
          obtain ⟨y, hy, hna⟩ := hadj
          exact ⟨y, hsub1 (hacc_sub_step hy), hna⟩
      · exact hmax2 w hwtl hw_not
  unfold lexExtend
  obtain ⟨h1, h2, h3, h4⟩ := hfold ((prefixVerts m t).sort (· ≤ ·)) S
    (fun w hw ↦ (Finset.mem_sort _).mp hw) hSsub hScl
  exact ⟨h1, h2, h3, fun w hw ↦ h4 w ((Finset.mem_sort _).mpr hw)⟩

/-- `lexExtend G t K = K` whenever `K` is already prefix-maximal in `prefixVerts m t`. -/
private lemma lexExtend_eq_self {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (t : ℕ)
    {K : Finset (Fin m)} (hK : IsPrefixMaximalClique G t K) :
    lexExtend G t K = K := by
  have ⟨hsub, hEsub, hEcl, _⟩ := lexExtend_spec G t hK.1 hK.2.1
  refine Finset.Subset.antisymm ?_ hsub
  intro w hw
  by_contra hwK
  obtain ⟨y, hyK, hna⟩ := hK.2.2 w (hEsub hw) hwK
  exact hna (hEcl hw (hsub hyK) (fun h ↦ hwK (h ▸ hyK)))

/-- Single vertex-addition step of Tsukiyama–Ide–Ariyoshi–Shirakawa (1977) in `TimeM ℕ`. -/
def tsukiyamaStep {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (i : Fin m) :
    List (Finset (Fin m)) → TimeM ℕ (List (Finset (Fin m)))
  | [] => pure []
  | K :: Ks => do
    TimeM.tick ((m + 1) ^ 2)
    let rest ← tsukiyamaStep G i Ks
    if ∀ x ∈ K, G.Adj i x then
      pure (insert i K :: rest)
    else
      let KN := K ∩ G.neighborFinset i
      let isMaxInNi : Bool :=
        decide (∀ w ∈ prefixVerts m i.val, G.Adj i w → w ∉ KN → ∃ y ∈ KN, ¬ G.Adj w y)
      if isMaxInNi && decide (lexExtend G i.val KN = K) then
        pure (K :: insert i KN :: rest)
      else
        pure (K :: rest)

/-- Run `tsukiyamaStep` iteratively for `t = 0, 1, ..., m - 1`. -/
def tsukiyamaLoop {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    (t : ℕ) → t ≤ m → TimeM ℕ (List (Finset (Fin m)))
  | 0, _ => do
    TimeM.tick 1
    pure [∅]
  | t + 1, ht => do
    let prev ← tsukiyamaLoop G t (Nat.le_of_succ_le ht)
    tsukiyamaStep G ⟨t, ht⟩ prev

/-- **Tsukiyama–Ide–Ariyoshi–Shirakawa (1977) output-sensitive maximal clique enumerator** on
`SimpleGraph (Fin m)` in `Cslib.Algorithms.Lean.TimeM ℕ`. -/
def tsukiyamaEnum {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    TimeM ℕ (List (Finset (Fin m))) :=
  tsukiyamaLoop G m le_rfl

/-- Exactness and time bound of one `tsukiyamaStep`. -/
private lemma tsukiyamaStep_spec {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (i : Fin m) (Ks : List (Finset (Fin m)))
    (hnd : Ks.Nodup)
    (hKs : ∀ K, K ∈ Ks ↔ IsPrefixMaximalClique G i.val K) :
    (tsukiyamaStep G i Ks).ret.Nodup ∧
    (∀ C, C ∈ (tsukiyamaStep G i Ks).ret ↔ IsPrefixMaximalClique G (i.val + 1) C) ∧
    (tsukiyamaStep G i Ks).time = Ks.length * (m + 1) ^ 2 ∧
    Ks.length ≤ (tsukiyamaStep G i Ks).ret.length := by
  let children : Finset (Fin m) → List (Finset (Fin m)) := fun K ↦
    if ∀ x ∈ K, G.Adj i x then [insert i K]
    else
      let KN := K ∩ G.neighborFinset i
      if decide (∀ w ∈ prefixVerts m i.val, G.Adj i w → w ∉ KN → ∃ y ∈ KN, ¬ G.Adj w y) &&
          decide (lexExtend G i.val KN = K) then
        [K, insert i KN]
      else [K]
  have hret_eq : ∀ L : List (Finset (Fin m)),
      (tsukiyamaStep G i L).ret = L.flatMap children ∧
      (tsukiyamaStep G i L).time = L.length * (m + 1) ^ 2 := by
    intro L
    induction L with
    | nil => simp [tsukiyamaStep]
    | cons K tl ih =>
      simp only [tsukiyamaStep, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
        List.flatMap_cons, List.length_cons]
      split_ifs with h1 h2
      · simp only [TimeM.ret_pure, TimeM.time_pure, add_zero, ih.1, ih.2, children]
        split_ifs
        exact ⟨rfl, by ring⟩
      · simp only [TimeM.ret_pure, TimeM.time_pure, add_zero, ih.1, ih.2, children]
        split_ifs
        exact ⟨rfl, by ring⟩
      · simp only [TimeM.ret_pure, TimeM.time_pure, add_zero, ih.1, ih.2, children]
        split_ifs
        exact ⟨rfl, by ring⟩
  have hchild_len : ∀ K, 1 ≤ (children K).length := by
    intro K
    simp only [children]
    split_ifs <;> simp
  have hchild_nd : ∀ K, IsPrefixMaximalClique G i.val K → (children K).Nodup := by
    intro K hK
    have hiK : i ∉ K := fun h ↦ (lt_irrefl i.val) (Finset.mem_filter.mp (hK.1 h)).2
    simp only [children]
    split_ifs
    · exact List.nodup_singleton _
    · rw [List.nodup_cons, List.mem_singleton]
      exact ⟨fun h ↦ hiK (h ▸ Finset.mem_insert_self _ _), List.nodup_singleton _⟩
    · exact List.nodup_singleton _
  have hparent : ∀ K, IsPrefixMaximalClique G i.val K → ∀ C ∈ children K,
      (i ∉ C → C = K) ∧ (i ∈ C → lexExtend G i.val (C.erase i) = K) := by
    intro K hK C hC
    have hiK : i ∉ K := fun h ↦ (lt_irrefl i.val) (Finset.mem_filter.mp (hK.1 h)).2
    simp only [children] at hC
    split_ifs at hC with h1 h2
    · rw [List.mem_singleton] at hC
      subst hC
      refine ⟨fun h ↦ absurd (Finset.mem_insert_self i K) h, fun _ ↦ ?_⟩
      rw [Finset.erase_insert hiK]
      exact lexExtend_eq_self G i.val hK
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rcases List.mem_cons.mp hC with rfl | hC'
      · exact ⟨fun _ ↦ rfl, fun h ↦ absurd h hiK⟩
      · rw [List.mem_singleton] at hC'
        subst hC'
        have hiKN : i ∉ K ∩ G.neighborFinset i := fun h ↦ hiK (Finset.mem_inter.mp h).1
        refine ⟨fun h ↦ absurd (Finset.mem_insert_self i _) h, fun _ ↦ ?_⟩
        rw [Finset.erase_insert hiKN]
        exact h2.2
    · rw [List.mem_singleton] at hC
      subst hC
      exact ⟨fun _ ↦ rfl, fun h ↦ absurd h hiK⟩
  have hdisj : ∀ K₁ ∈ Ks, ∀ K₂ ∈ Ks, K₁ ≠ K₂ → List.Disjoint (children K₁) (children K₂) := by
    intro K₁ hK₁ K₂ hK₂ hne C hC1 hC2
    have hp1 := hparent K₁ ((hKs K₁).mp hK₁) C hC1
    have hp2 := hparent K₂ ((hKs K₂).mp hK₂) C hC2
    by_cases hiC : i ∈ C
    · exact hne ((hp1.2 hiC).symm.trans (hp2.2 hiC))
    · exact hne ((hp1.1 hiC).symm.trans (hp2.1 hiC))
  have hmem_prefix_succ : ∀ w : Fin m,
      w ∈ prefixVerts m (i.val + 1) ↔ w = i ∨ w ∈ prefixVerts m i.val := by
    intro w
    simp only [prefixVerts, Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff,
      le_iff_lt_or_eq]
    constructor
    · rintro (hlt | heq)
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | hlt)
      · exact Or.inr rfl
      · exact Or.inl hlt
  have hret := hret_eq Ks
  refine ⟨?_, ?_, hret.2, ?_⟩
  · rw [hret.1, List.nodup_flatMap]
    refine ⟨fun K hK ↦ hchild_nd K ((hKs K).mp hK), ?_⟩
    exact hnd.pairwise_of_forall_ne (fun K₁ hK₁ K₂ hK₂ hne ↦ hdisj K₁ hK₁ K₂ hK₂ hne)
  · intro C
    rw [hret.1, List.mem_flatMap]
    constructor
    · rintro ⟨K, hK, hCK⟩
      have hKm := (hKs K).mp hK
      have hKsub_succ : K ⊆ prefixVerts m (i.val + 1) :=
        fun x hx ↦ (hmem_prefix_succ x).mpr (Or.inr (hKm.1 hx))
      have hi_mem_succ : i ∈ prefixVerts m (i.val + 1) := (hmem_prefix_succ i).mpr (Or.inl rfl)
      simp only [children] at hCK
      split_ifs at hCK with h1 h2
      · rw [List.mem_singleton] at hCK
        subst hCK
        refine ⟨Finset.insert_subset hi_mem_succ hKsub_succ, ?_, ?_⟩
        · rw [Finset.coe_insert, SimpleGraph.isClique_insert]
          exact ⟨hKm.2.1, fun x hx _ ↦ h1 x hx⟩
        · intro w hw hwC
          rcases (hmem_prefix_succ w).mp hw with rfl | hwi
          · exact absurd (Finset.mem_insert_self w K) hwC
          · have hwK : w ∉ K := fun h ↦ hwC (Finset.mem_insert_of_mem h)
            obtain ⟨y, hyK, hna⟩ := hKm.2.2 w hwi hwK
            exact ⟨y, Finset.mem_insert_of_mem hyK, hna⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        rcases List.mem_cons.mp hCK with rfl | hCK'
        · refine ⟨hKsub_succ, hKm.2.1, ?_⟩
          intro w hw hwK
          rcases (hmem_prefix_succ w).mp hw with rfl | hwi
          · push Not at h1
            exact h1
          · exact hKm.2.2 w hwi hwK
        · rw [List.mem_singleton] at hCK'
          subst hCK'
          refine ⟨Finset.insert_subset hi_mem_succ
              (Finset.inter_subset_left.trans hKsub_succ), ?_, ?_⟩
          · rw [Finset.coe_insert, SimpleGraph.isClique_insert]
            refine ⟨hKm.2.1.subset (by intro x hx; exact (Finset.mem_inter.mp hx).1),
              fun x hx _ ↦ (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx).2⟩
          · intro w hw hwC
            rcases (hmem_prefix_succ w).mp hw with rfl | hwi
            · exact absurd (Finset.mem_insert_self w _) hwC
            · by_cases hadj : G.Adj i w
              · have hwKN : w ∉ K ∩ G.neighborFinset i := fun h ↦ hwC (Finset.mem_insert_of_mem h)
                obtain ⟨y, hyKN, hna⟩ := h2.1 w hwi hadj hwKN
                exact ⟨y, Finset.mem_insert_of_mem hyKN, hna⟩
              · exact ⟨i, Finset.mem_insert_self i _, fun h ↦ hadj h.symm⟩
      · rw [List.mem_singleton] at hCK
        subst hCK
        refine ⟨hKsub_succ, hKm.2.1, ?_⟩
        intro w hw hwK
        rcases (hmem_prefix_succ w).mp hw with rfl | hwi
        · push Not at h1
          exact h1
        · exact hKm.2.2 w hwi hwK
    · rintro ⟨hCsub, hCcl, hCmax⟩
      by_cases hiC : i ∈ C
      · let S := C.erase i
        have hSsub : S ⊆ prefixVerts m i.val := by
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxi, hxC⟩
          rcases (hmem_prefix_succ x).mp (hCsub hxC) with rfl | hxi'
          · exact absurd rfl hxi
          · exact hxi'
        have hScl : G.IsClique (S : Set (Fin m)) :=
          hCcl.subset (by intro x hx; exact (Finset.mem_erase.mp hx).2)
        have hS_adj_i : ∀ x ∈ S, G.Adj i x := by
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxi, hxC⟩
          exact hCcl hiC hxC hxi.symm
        let K := lexExtend G i.val S
        have ⟨hSK, hKm⟩ := lexExtend_spec G i.val hSsub hScl
        have hKN_eq : K ∩ G.neighborFinset i = S := by
          refine Finset.Subset.antisymm ?_ ?_
          · intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxK, hxN⟩
            by_contra hxS
            have hxi : x ≠ i :=
              (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp hxN)).symm
            have hxC : x ∉ C := fun h ↦ hxS (Finset.mem_erase.mpr ⟨hxi, h⟩)
            have hx_succ : x ∈ prefixVerts m (i.val + 1) :=
              (hmem_prefix_succ x).mpr (Or.inr (hKm.1 hxK))
            obtain ⟨y, hyC, hna⟩ := hCmax x hx_succ hxC
            by_cases hyi : y = i
            · subst hyi
              exact hna ((SimpleGraph.mem_neighborFinset G _ _).mp hxN).symm
            · have hyK : y ∈ K := hSK (Finset.mem_erase.mpr ⟨hyi, hyC⟩)
              exact hna (hKm.2.1 hxK hyK (fun h ↦ hxC (h ▸ hyC)))
          · intro x hx
            exact Finset.mem_inter.mpr
              ⟨hSK hx, (SimpleGraph.mem_neighborFinset G _ _).mpr (hS_adj_i x hx)⟩
        refine ⟨K, (hKs K).mpr hKm, ?_⟩
        simp only [children]
        split_ifs with hK_adj hcond
        · rw [List.mem_singleton]
          have hKS : K = S := by
            rw [← hKN_eq]
            ext x
            simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
            exact ⟨fun hx ↦ ⟨hx, hK_adj x hx⟩, fun hx ↦ hx.1⟩
          rw [hKS]
          exact (Finset.insert_erase hiC).symm
        · rw [List.mem_cons, List.mem_singleton]
          right
          rw [hKN_eq, Finset.insert_erase hiC]
        · exfalso
          apply hcond
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          refine ⟨?_, by rw [hKN_eq]⟩
          rw [hKN_eq]
          intro w hwi hadj hwS
          have hwi_ne : w ≠ i := (G.ne_of_adj hadj).symm
          have hwC : w ∉ C := fun h ↦ hwS (Finset.mem_erase.mpr ⟨hwi_ne, h⟩)
          obtain ⟨y, hyC, hna⟩ := hCmax w ((hmem_prefix_succ w).mpr (Or.inr hwi)) hwC
          have hyi : y ≠ i := by
            intro rfl
            exact hna hadj.symm
          exact ⟨y, Finset.mem_erase.mpr ⟨hyi, hyC⟩, hna⟩
      · have hCsub_i : C ⊆ prefixVerts m i.val := by
          intro x hx
          rcases (hmem_prefix_succ x).mp (hCsub hx) with rfl | hxi
          · exact absurd hx hiC
          · exact hxi
        have hCm : IsPrefixMaximalClique G i.val C :=
          ⟨hCsub_i, hCcl, fun w hw ↦ hCmax w ((hmem_prefix_succ w).mpr (Or.inr hw))⟩
        have hnot_all : ¬ ∀ x ∈ C, G.Adj i x := by
          intro hall
          obtain ⟨y, hyC, hna⟩ := hCmax i ((hmem_prefix_succ i).mpr (Or.inl rfl)) hiC
          exact hna (hall y hyC)
        refine ⟨C, (hKs C).mpr hCm, ?_⟩
        simp only [children, hnot_all, ↓reduceIte]
        split_ifs <;> simp
  · rw [hret.1]
    clear hret hnd hKs hdisj hparent hchild_nd hmem_prefix_succ
    induction Ks with
    | nil => simp
    | cons K tl ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      have h1 := hchild_len K
      omega

/-- Inductive invariant for `tsukiyamaLoop G t ht`. -/
private lemma tsukiyamaLoop_spec {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    ∀ (t : ℕ) (ht : t ≤ m),
      (tsukiyamaLoop G t ht).ret.Nodup ∧
      (∀ C, C ∈ (tsukiyamaLoop G t ht).ret ↔ IsPrefixMaximalClique G t C) ∧
      (tsukiyamaLoop G t ht).time ≤
        1 + t * (m + 1) ^ 2 * (tsukiyamaLoop G t ht).ret.length := by
  intro t
  induction t with
  | zero =>
    intro ht
    simp only [tsukiyamaLoop, bind_pure_comp, TimeM.ret_map, TimeM.time_map,
      TimeM.time_tick, zero_mul, add_zero]
    refine ⟨List.nodup_singleton ∅, ?_, le_rfl⟩
    intro C
    simp only [List.mem_singleton, IsPrefixMaximalClique, prefixVerts]
    constructor
    · rintro rfl
      refine ⟨Finset.empty_subset _, by simp, fun w hw _ ↦ ?_⟩
      simp at hw
    · rintro ⟨hsub, -, -⟩
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have := hsub hx
      simp at this
  | succ k ih =>
    intro ht
    have hprev := ih (Nat.le_of_succ_le ht)
    have hstep := tsukiyamaStep_spec G ⟨k, ht⟩ (tsukiyamaLoop G k (Nat.le_of_succ_le ht)).ret
      hprev.1 hprev.2.1
    simp only [tsukiyamaLoop, TimeM.ret_bind, TimeM.time_bind]
    refine ⟨hstep.1, hstep.2.1, ?_⟩
    rw [hstep.2.2.1]
    have hlen_le := hstep.2.2.2
    have hprev_t := hprev.2.2
    calc (tsukiyamaLoop G k (Nat.le_of_succ_le ht)).time +
          (tsukiyamaLoop G k (Nat.le_of_succ_le ht)).ret.length * (m + 1) ^ 2
        ≤ (1 + k * (m + 1) ^ 2 * (tsukiyamaLoop G k (Nat.le_of_succ_le ht)).ret.length) +
          (tsukiyamaLoop G k (Nat.le_of_succ_le ht)).ret.length * (m + 1) ^ 2 := by
          omega
      _ = 1 + (k + 1) * (m + 1) ^ 2 * (tsukiyamaLoop G k (Nat.le_of_succ_le ht)).ret.length := by
          ring
      _ ≤ 1 + (k + 1) * (m + 1) ^ 2 *
          (tsukiyamaStep G ⟨k, ht⟩ (tsukiyamaLoop G k (Nat.le_of_succ_le ht)).ret).ret.length := by
          gcongr

/-- **Tsukiyama–Ide–Ariyoshi–Shirakawa exactness**: `tsukiyamaEnum G` returns a duplicate-free
list of precisely all maximal cliques of `G`. -/
theorem tsukiyamaEnum_correct {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    (tsukiyamaEnum G).ret.Nodup ∧ (tsukiyamaEnum G).ret.toFinset = G.maximalCliquesFinset := by
  have hspec := tsukiyamaLoop_spec G m le_rfl
  refine ⟨hspec.1, ?_⟩
  ext C
  rw [tsukiyamaEnum, List.mem_toFinset, hspec.2.1, SimpleGraph.mem_maximalCliquesFinset_iff,
    SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
  have hp_univ : prefixVerts m m = Finset.univ := by
    ext x
    simp [prefixVerts]
  simp [IsPrefixMaximalClique, hp_univ]

/-- **Tsukiyama–Ide–Ariyoshi–Shirakawa output-sensitive time bound**: on any `m`-vertex graph,
`(tsukiyamaEnum G).time ≤ 1 + (m + 1) ^ 3 * |M(G)|`. -/
theorem tsukiyamaEnum_time_le {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    (tsukiyamaEnum G).time ≤ 1 + (m + 1) ^ 3 * G.maximalCliquesFinset.card := by
  have hspec := tsukiyamaLoop_spec G m le_rfl
  have hcorr := tsukiyamaEnum_correct G
  have hlen : (tsukiyamaEnum G).ret.length = G.maximalCliquesFinset.card := by
    rw [← hcorr.2, List.toFinset_card_of_nodup hcorr.1]
  have h1 : (tsukiyamaEnum G).time ≤ 1 + m * (m + 1) ^ 2 * G.maximalCliquesFinset.card := by
    rw [tsukiyamaEnum] at hlen ⊢
    rw [← hlen]
    exact hspec.2.2
  have h2 : m * (m + 1) ^ 2 ≤ (m + 1) ^ 3 := by
    calc m * (m + 1) ^ 2 ≤ (m + 1) * (m + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.le_succ m)
      _ = (m + 1) ^ 3 := by ring
  calc (tsukiyamaEnum G).time
      ≤ 1 + m * (m + 1) ^ 2 * G.maximalCliquesFinset.card := h1
    _ ≤ 1 + (m + 1) ^ 3 * G.maximalCliquesFinset.card := by gcongr

end Tsukiyama

end Papers.arxiv_2303_02390
