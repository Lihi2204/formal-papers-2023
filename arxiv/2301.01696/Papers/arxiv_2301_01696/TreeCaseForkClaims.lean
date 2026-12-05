module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.TreeCaseForkChain
import Papers.arxiv_2301_01696.TreeCaseForkDefAPI

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.3 (`TreeCaseForkClaims`): Rays `R_b`, `R_a`, Claims 1–6 & `E_v^a` Unbrokenness

This module establishes the complete structural analysis of any valid (`¬ForkInvalid`) rainbow
`T`-copy `S` in `quotientHost` up through Claim 6 and unbrokenness of `E_v^a`:
1. `fork_sym_chain_rays`: unified midpoint split for any of the three symmetric `forkQ` chain
   families (`c = 0` length `2a`, `c = 1` length `2b`, `c = 2` length `2b`), with injectivity of
   the resulting `N` even leaves.
2. `fork_R_b_rays`: instantiates `fork_sym_chain_rays` at `c = 1` (`M`-rays) and `c = 2` (`L`-rays)
   using `lem_longRays`.
3. `fork_claims_1_2` & `fork_gt_a_external`: when `a < b`, Claim 1 (`ExcB` at `t = b`) and
   Claim 2 (`a < t < b`) via `fork_external_step`, plus unified externalness for all lengths `> a`.
4. `fork_R_a_rays`: instantiates `fork_sym_chain_rays` at `c = 0` (`S`-rays) for both `a = b` and
   `a < b`.
5. `fork_valid_claims`: Claims 3–5 (`V(S) ∩ V_{idx} ⊆ {z idx, x idx}`, `3 ≤ deg (z idx)`),
   exact identification of all `2N` even sources of `S` (`uS v = uM v = z (2v)`,
   `uL v = z (2v + 1)`), universal attachment of all non-core rays to `z idx`, Claim 6 (every
   length-`t < a` ray is external), and unbrokenness of `E_v^a` for every `v < N`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 1. General Tree-Ray Escape & Unified Symmetric Chain Splitting -/

section TreeRayEscape

/-- In a finite tree `G`, if `R` is a path of length `m ≥ 1` from `y` to a leaf `ℓ` whose internal
vertices have degree `2`, then for any `target ≠ y` outside `{R.getVert d | 1 ≤ d ≤ m}`, the
unique path `hG.uniquePath y target` cannot take `R.getVert 1` as its first step. -/
theorem tree_uniquePath_getVert_one_ne_of_ray {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.IsTree) {y ℓ target : V} (R : G.Walk y ℓ)
    (hRp : R.IsPath) (hRlen : 1 ≤ R.length)
    (hRint : ∀ d, 0 < d → d < R.length → G.degree (R.getVert d) = 2)
    (hRleaf : G.degree ℓ = 1) (ht_ne : target ≠ y)
    (ht_out : ∀ d, 1 ≤ d → d ≤ R.length → target ≠ R.getVert d) :
    (hG.uniquePath y target).getVert 1 ≠ R.getVert 1 := by
  classical
  let K : Set V := {v | ∃ d, 1 ≤ d ∧ d ≤ R.length ∧ v = R.getVert d}
  have hK_closed : ∀ u ∈ K, ∀ w, G.Adj u w → w ≠ y → w ∈ K := by
    intro u hu w huw hwy
    rcases hu with ⟨d, hd1, hdL, rfl⟩
    have hprev_adj : G.Adj (R.getVert d) (R.getVert (d - 1)) := by
      have h := (R.adj_getVert_succ (i := d - 1) (by omega)).symm
      rwa [show d - 1 + 1 = d by omega] at h
    by_cases hlast : d = R.length
    · subst hlast
      have hdeg1 : G.degree (R.getVert R.length) = 1 := by rwa [R.getVert_length]
      have hsub : ({R.getVert (R.length - 1)} : Finset V) ⊆
          G.neighborFinset (R.getVert R.length) :=
        Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr hprev_adj)
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree, hdeg1])
      have hw_eq : w = R.getVert (R.length - 1) :=
        Finset.mem_singleton.mp (heq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr huw)
      by_cases h1 : R.length = 1
      · rw [h1, Nat.sub_self, R.getVert_zero] at hw_eq
        exact absurd hw_eq hwy
      · exact ⟨R.length - 1, by omega, by omega, hw_eq⟩
    · have hd_lt : d < R.length := by omega
      have hnext_adj : G.Adj (R.getVert d) (R.getVert (d + 1)) := R.adj_getVert_succ hd_lt
      have hne_pn : R.getVert (d - 1) ≠ R.getVert (d + 1) := fun h => by
        rw [SimpleGraph.Walk.getVert_eq_support_getElem R (by omega),
          SimpleGraph.Walk.getVert_eq_support_getElem R (by omega)] at h
        have := hRp.support_nodup.getElem_inj_iff.mp h; omega
      have hsub : ({R.getVert (d - 1), R.getVert (d + 1)} : Finset V) ⊆
          G.neighborFinset (R.getVert d) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl <;> assumption
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair hne_pn, SimpleGraph.card_neighborFinset_eq_degree,
          hRint d (by omega) hd_lt])
      have hw_mem : w ∈ ({R.getVert (d - 1), R.getVert (d + 1)} : Finset V) :=
        heq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr huw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
      rcases hw_mem with h1 | h2
      · by_cases hd1' : d = 1
        · rw [hd1', Nat.sub_self, R.getVert_zero] at h1
          exact absurd h1 hwy
        · exact ⟨d - 1, by omega, by omega, h1⟩
      · exact ⟨d + 1, by omega, by omega, h2⟩
  intro hstep1
  set P := hG.uniquePath y target
  have hPp := hG.uniquePath_isPath y target
  have hPlen : 1 ≤ P.length := by
    rw [hG.uniquePath_length_eq_dist]
    exact hG.1.pos_dist_of_ne ht_ne.symm
  have hP_inK : ∀ i, 1 ≤ i → i ≤ P.length → P.getVert i ∈ K := by
    intro i hi1
    induction i with
    | zero => omega
    | succ m ih =>
      intro hm
      by_cases hm0 : m = 0
      · subst hm0; exact ⟨1, le_rfl, hRlen, hstep1⟩
      · have hcur := ih (by omega) (by omega)
        have hadj := P.adj_getVert_succ (i := m) (by omega)
        have hne_y : P.getVert (m + 1) ≠ y := fun h => by
          have h0 := P.getVert_zero
          have hp0 := SimpleGraph.Walk.getVert_eq_support_getElem P (Nat.zero_le _)
          have hpm := SimpleGraph.Walk.getVert_eq_support_getElem P (by omega : m + 1 ≤ P.length)
          have heq : P.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
              P.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
            hpm.symm.trans (h.trans (h0.symm.trans hp0))
          have := hPp.support_nodup.getElem_inj_iff.mp heq; omega
        exact hK_closed _ hcur _ hadj hne_y
  rcases hP_inK P.length hPlen le_rfl with ⟨d, hd1, hdL, heq⟩
  rw [P.getVert_length] at heq
  exact ht_out d hd1 hdL heq

/-- Unified symmetric chain split for any of the three `forkQ k a b` midpoint families (`c : Fin 3`,
half-length `m ≥ 1`): produces `N = (2k)^2` even length-`m` rays with pairwise distinct leaves. -/
theorem fork_sym_chain_rays {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S)
    {c : Fin 3} {m : ℕ} (hm : 1 ≤ m)
    (srcCol : ℕ → ℕ) (intCol : ℕ → ℕ → ℕ)
    (hsrc_lt : ∀ v < 2 * k * (2 * k), srcCol v < 2 * (2 * k * (2 * k)))
    (hsrc_inj : Function.Injective srcCol)
    (hint_bounds : ∀ v < 2 * k * (2 * k), ∀ t, 1 ≤ t → t < m →
      2 * (2 * k * (2 * k)) ≤ intCol v t ∧ intCol v t < forkMid k a b c.1 v)
    (hint_inj : ∀ v₁ v₂ t₁ t₂, 1 ≤ t₁ → t₁ < m → 1 ≤ t₂ → t₂ < m →
      intCol v₁ t₁ = intCol v₂ t₂ → v₁ = v₂ ∧ t₁ = t₂)
    (hint_mem : ∀ v < 2 * k * (2 * k), ∀ t, 1 ≤ t → t < m → intCol v t ∈ (forkQ k a b).vertices)
    (hpath_mem : ∀ v < 2 * k * (2 * k), ∀ e ∈
      forkPathEdges (srcCol v) (forkMid k a b c.1 v) m (intCol v), e ∈ (forkQ k a b).edges)
    (hint_adj : ∀ v < 2 * k * (2 * k), ∀ t, 1 ≤ t → t < m → ∀ q',
      (forkQ k a b).toSimpleGraph.Adj (intCol v t) q' →
      q' = (if t = 1 then srcCol v else intCol v (t - 1)) ∨
      q' = (if t + 1 < m then intCol v (t + 1) else forkMid k a b c.1 v))
    (hmid_adj : ∀ v < 2 * k * (2 * k), ∀ q',
      (forkQ k a b).toSimpleGraph.Adj (forkMid k a b c.1 v) q' →
      q' = (if m = 1 then srcCol v else intCol v (m - 1)) ∨
      q' = (if m = 1 then srcCol (hexWallNbr k v c) else intCol (hexWallNbr k v c) (m - 1)))
    (hno_long : have : S.coe.LocallyFinite := by classical infer_instance
      ∀ (u' v' : S.verts) (W : S.coe.Walk u' v'),
        IsTwoPath S.coe W.length W → m < W.length →
        (∃ z ∈ W.support, z.1.1 % 2 = 0 ∧
          ∃ v < 2 * k * (2 * k),
            (∃ t, 1 ≤ t ∧ t < m ∧ lookupCol x.host x.colList (z.1.1 / 2) = intCol v t) ∨
            lookupCol x.host x.colList (z.1.1 / 2) = forkMid k a b c.1 v) →
        IsExternalS W) :
    have : S.coe.LocallyFinite := by classical infer_instance
    let N := 2 * k * (2 * k)
    let col (u : S.verts) := lookupCol x.host x.colList (u.1.1 / 2)
    ∃ (uRay leafRay : Fin N → S.verts),
      (∀ v : Fin N, (uRay v).1.1 % 2 = 0 ∧ col (uRay v) = srcCol v.1 ∧
        3 ≤ S.coe.degree (uRay v) ∧
        (leafRay v).1.1 % 2 = 0 ∧ col (leafRay v) = forkMid k a b c.1 v.1 ∧
        S.coe.degree (leafRay v) = 1) ∧
      Function.Injective leafRay ∧
      ∀ v : Fin N, ∃ R : S.coe.Walk (uRay v) (leafRay v), IsRay S.coe m R ∧
        ∀ d ≤ m, (R.getVert d).1.1 % 2 = 0 ∧
          col (R.getVert d) = (if d = 0 then srcCol v.1
            else if d < m then intCol v.1 d else forkMid k a b c.1 v.1) := by
  classical
  let N := 2 * k * (2 * k)
  let Q := forkQ k a b
  let col (u : S.verts) := lookupCol x.host x.colList (u.1.1 / 2)
  have hk := hw.hk
  have hsrc_mem : ∀ w < 2 * N, w ∈ Q.vertices := fun w hw =>
    (forkQ_mem_vertices_iff hk).mpr
      (Or.inl ⟨w / 2, by omega, by simp only [forkV1_def, forkV2_def]; omega⟩)
  have hchain : ∀ v : Fin N,
      let v' := hexWallNbr k v.1 c
      ∃ (u₀ ℓ₀ ℓ₁ : S.verts) (R : S.coe.Walk u₀ ℓ₀),
        u₀.1.1 % 2 = 0 ∧ col u₀ = srcCol v.1 ∧ 3 ≤ S.coe.degree u₀ ∧
        ℓ₀.1.1 % 2 = 0 ∧ col ℓ₀ = forkMid k a b c.1 v.1 ∧ S.coe.degree ℓ₀ = 1 ∧
        ℓ₁.1.1 % 2 = 0 ∧ col ℓ₁ = forkMid k a b c.1 v.1 ∧ ℓ₀ ≠ ℓ₁ ∧
        IsRay S.coe m R ∧
        (∀ d ≤ m, (R.getVert d).1.1 % 2 = 0 ∧
          col (R.getVert d) = (if d = 0 then srcCol v.1
            else if d < m then intCol v.1 d else forkMid k a b c.1 v.1)) ∧
        (∃ p₁ : S.verts, p₁.1.1 % 2 = 0 ∧
          col p₁ = (if m = 1 then srcCol v' else intCol v' (m - 1)) ∧ S.coe.Adj ℓ₁ p₁) := by
    intro v
    set v' := hexWallNbr k v.1 c
    have hv' : v' < N := ((hexWall_adj_iff hk).mp (hexWallNbr_adj hk v.2 c)).2.1
    have hvv' : v' ≠ v.1 := ((hexWall k).toSimpleGraph.ne_of_adj (hexWallNbr_adj hk v.2 c)).symm
    have hmid_eq : forkMid k a b c.1 v' = forkMid k a b c.1 v.1 :=
      (forkMid_eq_iff hk hv' v.2 c.2 c.2).mpr ⟨rfl, Or.inr rfl⟩
    let q : Fin (2 * m + 1) → ℕ := fun i =>
      if i.1 = 0 then srcCol v.1
      else if i.1 < m then intCol v.1 i.1
      else if i.1 = m then forkMid k a b c.1 v.1
      else if i.1 < 2 * m then intCol v' (2 * m - i.1)
      else srcCol v'
    have hq_mem : ∀ i, q i ∈ Q.vertices := fun i => by
      dsimp only [q]
      split_ifs with h0 h1 h2 h3
      · exact hsrc_mem _ (hsrc_lt v.1 v.2)
      · exact hint_mem v.1 v.2 i.1 (by omega) h1
      · exact (forkQ_mem_vertices_iff hk).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v.1, v.2, c.1, c.2, rfl⟩)))))
      · exact hint_mem v' hv' (2 * m - i.1) (by omega) (by omega)
      · exact hsrc_mem _ (hsrc_lt v' hv')
    have hq_inj : Function.Injective q := fun i₁ i₂ heq => by
      have hS1 := hsrc_lt v.1 v.2
      have hS2 := hsrc_lt v' hv'
      have hMd := forkMid_ge (k := k) (a := a) (b := b) (c := c.1) (v := v.1)
      have hmid_b : ∀ t, 1 ≤ t → t < m →
          2 * N ≤ intCol v.1 t ∧ intCol v.1 t < forkMid k a b c.1 v.1 :=
        hint_bounds v.1 v.2
      have hmid_b' : ∀ t, 1 ≤ t → t < m →
          2 * N ≤ intCol v' t ∧ intCol v' t < forkMid k a b c.1 v.1 :=
        fun t h1 h2 => by have := hint_bounds v' hv' t h1 h2; rw [hmid_eq] at this; exact this
      have h11 : ∀ t₁ t₂, 1 ≤ t₁ → t₁ < m → 1 ≤ t₂ → t₂ < m →
          intCol v.1 t₁ = intCol v.1 t₂ → t₁ = t₂ :=
        fun t₁ t₂ a b c d h => (hint_inj v.1 v.1 t₁ t₂ a b c d h).2
      have h12 : ∀ t₁ t₂, 1 ≤ t₁ → t₁ < m → 1 ≤ t₂ → t₂ < m →
          intCol v.1 t₁ ≠ intCol v' t₂ :=
        fun t₁ t₂ a b c d h => hvv' (hint_inj v.1 v' t₁ t₂ a b c d h).1.symm
      dsimp only [q] at heq
      split_ifs at heq
      all_goals try exact Fin.ext (by omega)
      all_goals try (have := hmid_b i₁.1 (by omega) (by omega); omega)
      all_goals try (have := hmid_b i₂.1 (by omega) (by omega); omega)
      all_goals try (have := hmid_b' (2 * m - i₁.1) (by omega) (by omega); omega)
      all_goals try (have := hmid_b' (2 * m - i₂.1) (by omega) (by omega); omega)
      all_goals try exact absurd (hsrc_inj heq) hvv'.symm
      all_goals try exact absurd (hsrc_inj heq) hvv'
      all_goals try exact Fin.ext (h11 _ _ (by omega) (by omega) (by omega) (by omega) heq)
      all_goals try exact absurd heq (h12 _ _ (by omega) (by omega) (by omega) (by omega))
      all_goals try exact absurd heq.symm (h12 _ _ (by omega) (by omega) (by omega) (by omega))
      have ht := (hint_inj v' v' (2 * m - i₁.1) (2 * m - i₂.1) (by omega) (by omega) (by omega)
        (by omega) heq).2
      exact Fin.ext (by omega)
    have hq_adj : ∀ i : Fin (2 * m), Q.toSimpleGraph.Adj (q i.castSucc) (q i.succ) := fun i => by
      have hne : q i.castSucc ≠ q i.succ := fun h => by
        have := congrArg Fin.val (hq_inj h); simp at this
      dsimp only [q] at hne ⊢
      simp only [Fin.val_castSucc, Fin.val_succ] at hne ⊢
      by_cases hi0 : i.1 = 0
      · by_cases hm1 : m = 1
        · simp only [hi0, hm1, ↓reduceIte, show ¬(0 + 1 = 0) by omega, lt_irrefl] at hne ⊢
          exact forkQ_adj_of_mem_edges hne
            (hpath_mem v.1 v.2 _ ((mem_forkPathEdges_iff hm).mpr (Or.inl ⟨hm1, rfl⟩)))
        · simp only [hi0, ↓reduceIte, show ¬(0 + 1 = 0) by omega, show 0 + 1 < m by omega] at hne ⊢
          exact forkQ_adj_of_mem_edges hne
            (hpath_mem v.1 v.2 _ ((mem_forkPathEdges_iff hm).mpr (Or.inr ⟨by omega, Or.inl rfl⟩)))
      · by_cases him : i.1 + 1 < m
        · simp only [hi0, show i.1 < m by omega, show ¬(i.1 + 1 = 0) by omega, him,
            ↓reduceIte] at hne ⊢
          exact forkQ_adj_of_mem_edges hne
            (hpath_mem v.1 v.2 _ ((mem_forkPathEdges_iff hm).mpr
              (Or.inr ⟨by omega, Or.inr (Or.inl ⟨i.1, by omega, him, rfl⟩)⟩)))
        · by_cases him' : i.1 + 1 = m
          · simp only [hi0, show i.1 < m by omega, him', show ¬(m = 0) by omega, lt_irrefl,
              ↓reduceIte] at hne ⊢
            have hmi : i.1 = m - 1 := by omega
            rw [hmi] at hne ⊢
            exact forkQ_adj_of_mem_edges hne
              (hpath_mem v.1 v.2 _ ((mem_forkPathEdges_iff hm).mpr
                (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩)))
          · by_cases him0 : i.1 = m
            · by_cases hm1 : m = 1
              · simp only [him0, hm1, ↓reduceIte, lt_irrefl,
                  show ¬(1 + 1 = 0) by omega, show ¬(1 + 1 < 1) by omega,
                  show ¬(1 + 1 = 1) by omega] at hne ⊢
                rw [← hmid_eq] at hne ⊢
                exact (forkQ_adj_of_mem_edges hne.symm
                  (hpath_mem v' hv' _ ((mem_forkPathEdges_iff hm).mpr (Or.inl ⟨hm1, rfl⟩)))).symm
              · simp only [him0, ↓reduceIte, lt_irrefl, show ¬(m = 0) by omega,
                  show ¬(m + 1 = 0) by omega, show ¬(m + 1 < m) by omega,
                  show ¬(m + 1 = m) by omega, show m + 1 < 2 * m by omega] at hne ⊢
                rw [← hmid_eq, show 2 * m - (m + 1) = m - 1 by omega] at hne ⊢
                exact (forkQ_adj_of_mem_edges hne.symm
                  (hpath_mem v' hv' _ ((mem_forkPathEdges_iff hm).mpr
                    (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩)))).symm
            · by_cases hilast : i.1 + 1 < 2 * m
              · simp only [hi0, show ¬(i.1 < m) by omega, him0, show i.1 < 2 * m by omega,
                  show ¬(i.1 + 1 = 0) by omega, show ¬(i.1 + 1 < m) by omega,
                  show ¬(i.1 + 1 = m) by omega, hilast, ↓reduceIte] at hne ⊢
                have hs : 2 * m - i.1 = (2 * m - (i.1 + 1)) + 1 := by omega
                rw [hs] at hne ⊢
                exact (forkQ_adj_of_mem_edges hne.symm
                  (hpath_mem v' hv' _ ((mem_forkPathEdges_iff hm).mpr
                    (Or.inr ⟨by omega, Or.inr (Or.inl ⟨2 * m - (i.1 + 1), by omega, by omega,
                      rfl⟩)⟩)))).symm
              · simp only [hi0, show ¬(i.1 < m) by omega, him0, show i.1 < 2 * m by omega,
                  show ¬(i.1 + 1 = 0) by omega, show ¬(i.1 + 1 < m) by omega,
                  show ¬(i.1 + 1 = m) by omega, hilast, ↓reduceIte] at hne ⊢
                have hs : 2 * m - i.1 = 1 := by omega
                rw [hs] at hne ⊢
                exact (forkQ_adj_of_mem_edges hne.symm
                  (hpath_mem v' hv' _ ((mem_forkPathEdges_iff hm).mpr
                    (Or.inr ⟨by omega, Or.inl rfl⟩)))).symm
    have hq_ge : ∀ i : Fin (2 * m + 1), 0 < i.1 → i.1 < 2 * m → 2 * N ≤ q i := fun i h0 h1 => by
      dsimp only [q]
      split_ifs with a0 a1 a2
      · omega
      · exact (hint_bounds v.1 v.2 i.1 (by omega) a1).1
      · have := forkMid_ge (k := k) (a := a) (b := b) (c := c.1) (v := v.1); omega
      · exact (hint_bounds v' hv' (2 * m - i.1) (by omega) (by omega)).1
    have hq_nbr : ∀ (i : Fin (2 * m + 1)) (h0 : 0 < i.1) (h1 : i.1 < 2 * m) (q' : ℕ),
        Q.toSimpleGraph.Adj (q i) q' →
        q' = q ⟨i.1 - 1, by omega⟩ ∨ q' = q ⟨i.1 + 1, by omega⟩ := by
      intro i h0 h1 q' hadj
      dsimp only [q] at hadj ⊢
      split_ifs at hadj with a0 a1 a2
      · omega
      · rcases hint_adj v.1 v.2 i.1 (by omega) a1 q' hadj with rfl | rfl
        · left; split_ifs
          all_goals dsimp only at *
          all_goals omega
        · right; split_ifs
          all_goals dsimp only at *
          all_goals omega
      · rcases hmid_adj v.1 v.2 q' hadj with rfl | rfl
        · left; split_ifs
          all_goals dsimp only at *
          all_goals first | omega | (congr 1; omega)
        · right; split_ifs
          all_goals dsimp only at *
          all_goals first | omega | (congr 1; omega)
      · rcases hint_adj v' hv' (2 * m - i.1) (by omega) (by omega) q' hadj with rfl | rfl
        · right; split_ifs
          all_goals dsimp only at *
          all_goals first | rfl | omega
        · left; split_ifs
          all_goals first | exact hmid_eq | omega | (congr 1; omega)
    have hno_long_q : ∀ (u' w' : S.verts) (W : S.coe.Walk u' w'),
        IsTwoPath S.coe W.length W → m < W.length →
        (∃ z ∈ W.support, z.1.1 % 2 = 0 ∧
          ∃ i : Fin (2 * m + 1), 0 < i.1 ∧ i.1 < 2 * m ∧
            lookupCol x.host x.colList (z.1.1 / 2) = q i) → IsExternalS W := by
      intro u' w' W hW2 hWgt ⟨z, hzW, hzev, i, hi0, hiL, hzc⟩
      refine hno_long u' w' W hW2 hWgt ⟨z, hzW, hzev, ?_⟩
      dsimp only [q] at hzc
      split_ifs at hzc with a0 a1 a2
      · omega
      · exact ⟨v.1, v.2, Or.inl ⟨i.1, by omega, a1, hzc⟩⟩
      · exact ⟨v.1, v.2, Or.inr hzc⟩
      · exact ⟨v', hv', Or.inl ⟨2 * m - i.1, by omega, by omega, hzc⟩⟩
    obtain ⟨u, vS, huv_sp, hbrk, _, hdu0, _, hdvm1, _, ⟨RL, hRL, hRLcol⟩, _⟩ :=
      fork_sym_path_split hT hw hspec hcross_src hx hpat hIso hRain hm q hq_mem hq_inj hq_adj
        hq_ge hq_nbr hno_long_q
    refine ⟨u ⟨0, by omega⟩, vS ⟨m - 1, by omega⟩, u ⟨m, by omega⟩, RL,
      (huv_sp ⟨0, by omega⟩).1, by
        have hc := (huv_sp ⟨0, by omega⟩).2.2.1
        dsimp only [q, Fin.val_castSucc] at hc; simpa [col] using hc, hdu0,
      (huv_sp ⟨m - 1, by omega⟩).2.1, by
        have hc := (huv_sp ⟨m - 1, by omega⟩).2.2.2.1
        dsimp only [q, Fin.val_succ] at hc
        simpa [col, show m - 1 + 1 = m by omega, show m ≠ 0 by omega] using hc, hdvm1,
      (huv_sp ⟨m, by omega⟩).1, by
        have hc := (huv_sp ⟨m, by omega⟩).2.2.1
        dsimp only [q, Fin.val_castSucc] at hc
        simpa [col, show m ≠ 0 by omega] using hc, hbrk, hRL, fun d hd => ?_,
      ⟨vS ⟨m, by omega⟩, (huv_sp ⟨m, by omega⟩).2.1, ?_, (huv_sp ⟨m, by omega⟩).2.2.2.2⟩⟩
    · refine ⟨(hRLcol d hd).1, ?_⟩
      dsimp only [col]
      rw [(hRLcol d hd).2]; dsimp only [q]
      by_cases hd0 : d = 0
      · simp [hd0]
      · by_cases hdm : d < m
        · simp [hd0, hdm]
        · have hde : d = m := by omega
          simp [hde]
    · have hc := (huv_sp ⟨m, by omega⟩).2.2.2.1
      dsimp only [q, Fin.val_succ] at hc
      dsimp only [col]
      by_cases hm1 : m = 1
      · simp only [hm1, show ¬(1 + 1 = 0) by omega, show ¬(1 + 1 < 1) by omega,
          show ¬(1 + 1 = 1) by omega, show ¬(1 + 1 < 2 * 1) by omega, ↓reduceIte] at hc ⊢
        exact hc
      · simp only [hm1, show ¬(m + 1 = 0) by omega, show ¬(m + 1 < m) by omega,
          show ¬(m + 1 = m) by omega, show m + 1 < 2 * m by omega, ↓reduceIte,
          show 2 * m - (m + 1) = m - 1 by omega] at hc ⊢
        exact hc
  let uRay : Fin N → S.verts := fun v => (hchain v).choose
  let leafRay : Fin N → S.verts := fun v => (hchain v).choose_spec.choose
  refine ⟨uRay, leafRay, fun v => ?_, ?_, fun v => ?_⟩
  · have hsp := (hchain v).choose_spec.choose_spec.choose_spec.choose_spec
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1⟩
  · intro v₁ v₂ heq
    have hsp1 := (hchain v₁).choose_spec.choose_spec.choose_spec.choose_spec
    have hsp2 := (hchain v₂).choose_spec.choose_spec.choose_spec.choose_spec
    have hcm : forkMid k a b c.1 v₁.1 = forkMid k a b c.1 v₂.1 := by
      have := congrArg col heq
      rw [hsp1.2.2.2.2.1, hsp2.2.2.2.2.1] at this; exact this
    rcases ((forkMid_eq_iff hk v₁.2 v₂.2 c.2 c.2).mp hcm).2 with hveq | hv_nbr
    · exact Fin.ext hveq
    · exfalso
      -- `leafRay v₁` and `ℓ₁` (from `v₁`) are distinct, yet `leafRay v₂` is adjacent to a vertex of
      -- colour `if m = 1 then srcCol v₂ else intCol v₂ (m - 1)` — the SAME `Q`-edge as `(ℓ₁, p₁)`!
      let ℓ₁ := (hchain v₁).choose_spec.choose_spec.choose
      let R₂ := (hchain v₂).choose_spec.choose_spec.choose_spec.choose
      have hne1 : leafRay v₁ ≠ ℓ₁ := hsp1.2.2.2.2.2.2.2.2.1
      obtain ⟨p₁, hp1_ev, hp1_col, hℓ1_p1⟩ := hsp1.2.2.2.2.2.2.2.2.2.2.2
      have hR2_len : R₂.length = m := hsp2.2.2.2.2.2.2.2.2.2.1.1.2.1
      let p₂ := R₂.getVert (m - 1)
      have hp2_ev : p₂.1.1 % 2 = 0 := (hsp2.2.2.2.2.2.2.2.2.2.2.1 (m - 1) (by omega)).1
      have hp2_col : col p₂ = (if m = 1 then srcCol v₂.1 else intCol v₂.1 (m - 1)) := by
        have hc := (hsp2.2.2.2.2.2.2.2.2.2.2.1 (m - 1) (by omega)).2
        dsimp only [p₂, R₂]
        by_cases hm1 : m = 1
        · simp only [hm1, Nat.sub_self, ↓reduceIte] at hc ⊢; exact hc
        · simp only [hm1, show m - 1 ≠ 0 by omega, show m - 1 < m by omega, ↓reduceIte] at hc ⊢
          exact hc
      have hℓ2_p2 : S.coe.Adj (leafRay v₂) p₂ := by
        have h := (R₂.adj_getVert_succ (i := m - 1) (by omega)).symm
        rwa [show m - 1 + 1 = R₂.length by omega, R₂.getVert_length] at h
      have hq_edge : Q.toSimpleGraph.Adj (forkMid k a b c.1 v₁.1)
          (if m = 1 then srcCol v₂.1 else intCol v₂.1 (m - 1)) := by
        have hne_q : forkMid k a b c.1 v₁.1 ≠
            (if m = 1 then srcCol v₂.1 else intCol v₂.1 (m - 1)) := by
          have hMd := forkMid_ge (k := k) (a := a) (b := b) (c := c.1) (v := v₁.1)
          split_ifs with hm1
          · have := hsrc_lt v₂.1 v₂.2; omega
          · have := (hint_bounds v₂.1 v₂.2 (m - 1) (by omega) (by omega)).2
            rw [hcm]; omega
        have hmid_v2 : forkMid k a b c.1 v₂.1 = forkMid k a b c.1 v₁.1 := hcm.symm
        by_cases hm1 : m = 1
        · simp only [hm1, ↓reduceIte] at hne_q ⊢
          exact (forkQ_adj_of_mem_edges hne_q.symm (by
            rw [← hmid_v2]; exact hpath_mem v₂.1 v₂.2 _
              ((mem_forkPathEdges_iff hm).mpr (Or.inl ⟨hm1, rfl⟩)))).symm
        · simp only [hm1, ↓reduceIte] at hne_q ⊢
          exact (forkQ_adj_of_mem_edges hne_q.symm (by
            rw [← hmid_v2]; exact hpath_mem v₂.1 v₂.2 _
              ((mem_forkPathEdges_iff hm).mpr (Or.inr ⟨by omega, Or.inr (Or.inr rfl)⟩)))).symm
      have hq1_mem : forkMid k a b c.1 v₁.1 ∈ Q.vertices :=
        (forkQ_mem_vertices_iff hk).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v₁.1, v₁.2, c.1, c.2, rfl⟩)))))
      have hq2_mem : (if m = 1 then srcCol v₂.1 else intCol v₂.1 (m - 1)) ∈ Q.vertices := by
        split_ifs with hm1
        · exact hsrc_mem _ (hsrc_lt v₂.1 v₂.2)
        · exact hint_mem v₂.1 v₂.2 (m - 1) (by omega) (by omega)
      obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec hIso hRain
        hq1_mem hq2_mem hq_edge
      have hpair1 := huniq (ℓ₁, p₁) ⟨hsp1.2.2.2.2.2.2.1, hp1_ev, hsp1.2.2.2.2.2.2.2.1,
        by
          dsimp only [col] at hp1_col
          dsimp only
          rw [hp1_col, hv_nbr, hexWallNbr_invol hk v₂.2 c], hℓ1_p1⟩
      have hpair2 := huniq (leafRay v₂, p₂) ⟨hsp2.2.2.2.1, hp2_ev, hsp2.2.2.2.2.1.trans hcm.symm,
        hp2_col, hℓ2_p2⟩
      have hℓ_eq : ℓ₁ = leafRay v₂ := congrArg Prod.fst (hpair1.trans hpair2.symm)
      exact hne1 (heq.trans hℓ_eq.symm)
  · have hsp := (hchain v).choose_spec.choose_spec.choose_spec.choose_spec
    exact ⟨(hchain v).choose_spec.choose_spec.choose_spec.choose,
      hsp.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.1⟩

end TreeRayEscape

/-! ### 2. Length-`b` Even Rays `RM`, `RL`, Claims 1 & 2, and Length-`a` Even Rays `RS` -/

section ForkRaysAndClaims12

/-- Exact midpoint split of all `M`- and `L`-chains (length `2b`) into `2 * (2k)^2` even
length-`b` rays `RM v` (`V_v^1` to `forkMid 1 v`) and `RL v` (`V_v^2` to `forkMid 2 v`). -/
theorem fork_R_b_rays {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S) :
    have : S.coe.LocallyFinite := by classical infer_instance
    let N := 2 * k * (2 * k)
    let col (u : S.verts) := lookupCol x.host x.colList (u.1.1 / 2)
    (∃ (uM leafM : Fin N → S.verts),
      (∀ v : Fin N, (uM v).1.1 % 2 = 0 ∧ col (uM v) = forkV1 v.1 ∧ 3 ≤ S.coe.degree (uM v) ∧
        (leafM v).1.1 % 2 = 0 ∧ col (leafM v) = forkMid k a b 1 v.1 ∧
        S.coe.degree (leafM v) = 1) ∧
      Function.Injective leafM ∧
      ∀ v : Fin N, ∃ R : S.coe.Walk (uM v) (leafM v), IsRay S.coe b R ∧
        ∀ d ≤ b, (R.getVert d).1.1 % 2 = 0 ∧
          col (R.getVert d) = (if d = 0 then forkV1 v.1
            else if d < b then forkMInt k a b v.1 d else forkMid k a b 1 v.1)) ∧
    (∃ (uL leafL : Fin N → S.verts),
      (∀ v : Fin N, (uL v).1.1 % 2 = 0 ∧ col (uL v) = forkV2 v.1 ∧ 3 ≤ S.coe.degree (uL v) ∧
        (leafL v).1.1 % 2 = 0 ∧ col (leafL v) = forkMid k a b 2 v.1 ∧
        S.coe.degree (leafL v) = 1) ∧
      Function.Injective leafL ∧
      ∀ v : Fin N, ∃ R : S.coe.Walk (uL v) (leafL v), IsRay S.coe b R ∧
        ∀ d ≤ b, (R.getVert d).1.1 % 2 = 0 ∧
          col (R.getVert d) = (if d = 0 then forkV2 v.1
            else if d < b then forkLInt k a b v.1 d else forkMid k a b 2 v.1)) := by
  classical
  have hk := hw.hk
  have ha := hw.ha
  have hab := hw.hab
  have hb : 1 ≤ b := by omega
  have hlong := lem_longRays hT hw hspec hcross_src hIso hRain
  have hno_long_b : ∀ (u' v' : S.verts) (W : S.coe.Walk u' v'),
      IsTwoPath S.coe W.length W → b < W.length → IsExternalS W := by
    intro u' v' W hW2 hWgt
    have hlt := hlong W.length hWgt
    have hu_pos : 1 ≤ S.coe.degree u' := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨W.getVert 1,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (by
          have h := W.adj_getVert_succ (i := 0) (by omega); rwa [W.getVert_zero] at h)⟩
    have hv_pos : 1 ≤ S.coe.degree v' := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨W.getVert (W.length - 1),
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (by
          have h := (W.adj_getVert_succ (i := W.length - 1) (by omega)).symm
          rwa [show W.length - 1 + 1 = W.length by omega, W.getVert_length] at h)⟩
    have hu_ne2 : S.coe.degree u' ≠ 2 := hW2.2.2.2.1
    have hv_ne2 : S.coe.degree v' ≠ 2 := hW2.2.2.2.2.1
    by_cases hu1 : S.coe.degree u' = 1
    · by_cases hv1 : S.coe.degree v' = 1
      · exfalso
        obtain ⟨e⟩ := hIso
        have hS_tree := iso_isTree e hT
        have hS_src : ∃ z : S.verts, 3 ≤ S.coe.degree z := by
          have hs0 : sources.getD 0 0 ∈ T.vertices := forkSource_mem_T hw (by nlinarith)
          have hm0 : sources.getD 0 0 ∈ sources := by
            rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; nlinarith)]
            exact List.getElem_mem _
          refine ⟨e.symm ⟨sources.getD 0 0, hs0⟩, ?_⟩
          have hd := e.degree_eq (e.symm ⟨sources.getD 0 0, hs0⟩)
          rw [e.apply_symm_apply] at hd
          have hsrc := (hw.hsrc_fork _ hm0).2.2.1
          simp only [IsSource_def] at hsrc
          omega
        exact tree_path_not_both_leaves hS_tree.1 hS_src W hW2.1 (by omega)
          hW2.2.2.2.2.2 hu1 hv1
      · have hv3 : 3 ≤ S.coe.degree v' := by omega
        have hrev : IsRay S.coe W.length W.reverse :=
          ⟨⟨hW2.1.reverse, by rw [SimpleGraph.Walk.length_reverse], hW2.2.2.1,
            by omega, by omega, fun i hi1 hi2 => by
              rw [congrArg (fun z => S.coe.degree z) (SimpleGraph.Walk.getVert_reverse W i)]
              exact hW2.2.2.2.2.2 (W.length - i) (by omega) (by omega)⟩, hv3, hu1⟩
        simpa using (hlt.1 v' u' W.reverse hrev).1.reverse
    · have hu3 : 3 ≤ S.coe.degree u' := by omega
      by_cases hv1 : S.coe.degree v' = 1
      · exact (hlt.1 u' v' W ⟨hW2, hu3, hv1⟩).1
      · exact hlt.2 u' v' W hW2 hu3 (by omega)
  constructor
  · exact fork_sym_chain_rays hT hw hspec hcross_src hx hpat hIso hRain (c := ⟨1, by omega⟩) hb
      forkV1 (forkMInt k a b)
      (fun v hv => forkV1_lt hv)
      (fun v₁ v₂ h => by simp only [forkV1_def] at h; omega)
      (fun v hv t ht1 ht2 => ⟨by have := (forkMInt_bounds (a := a) hv ht1 ht2).1; omega, by
        dsimp only
        have h1 := (forkMInt_bounds (a := a) hv ht1 ht2).2
        have h2 := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v)
        have hNa : 2 * (2 * k * (2 * k)) * (a - 1) =
            2 * k * (2 * k) * (a - 1) + 2 * k * (2 * k) * (a - 1) := by ring
        have hNb : 2 * (2 * k * (2 * k)) * (b - 1) =
            2 * k * (2 * k) * (b - 1) + 2 * k * (2 * k) * (b - 1) := by ring
        omega⟩)
      (fun _ _ _ _ h1 h2 h3 h4 heq => forkMInt_inj h1 h2 h3 h4 heq)
      (fun v hv t ht1 ht2 => (forkQ_mem_vertices_iff hk).mpr
        (Or.inr (Or.inr (Or.inl ⟨v, hv, t, ht1, ht2, rfl⟩))))
      (fun v hv e he => forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inl he)⟩)
      (fun v hv t ht1 ht2 q' hadj => forkQ_adj_forkMInt hv ha ht1 ht2 hadj)
      (fun v hv q' hadj => (forkQ_adj_forkMid hk ha hb hv (by omega) hadj).2.1 rfl)
      (fun u' v' W hW2 hWgt _ => hno_long_b u' v' W hW2 hWgt)
  · exact fork_sym_chain_rays hT hw hspec hcross_src hx hpat hIso hRain (c := ⟨2, by omega⟩) hb
      forkV2 (forkLInt k a b)
      (fun v hv => forkV2_lt hv)
      (fun v₁ v₂ h => by simp only [forkV2_def] at h; omega)
      (fun v hv t ht1 ht2 => ⟨by have := (forkLInt_bounds (a := a) hv ht1 ht2).1; omega, by
        dsimp only
        have h1 := (forkLInt_bounds (a := a) hv ht1 ht2).2
        have h2 := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v)
        have hNa : 2 * (2 * k * (2 * k)) * (a - 1) =
            2 * k * (2 * k) * (a - 1) + 2 * k * (2 * k) * (a - 1) := by ring
        have hNb : 2 * (2 * k * (2 * k)) * (b - 1) =
            2 * k * (2 * k) * (b - 1) + 2 * k * (2 * k) * (b - 1) := by ring
        omega⟩)
      (fun _ _ _ _ h1 h2 h3 h4 heq => forkLInt_inj h1 h2 h3 h4 heq)
      (fun v hv t ht1 ht2 => (forkQ_mem_vertices_iff hk).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hv, t, ht1, ht2, rfl⟩))))))
      (fun v hv e he => forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inr (Or.inr (Or.inr he))⟩)
      (fun v hv t ht1 ht2 q' hadj => forkQ_adj_forkLInt hv ha ht1 ht2 hadj)
      (fun v hv q' hadj => (forkQ_adj_forkMid hk ha hb hv (by omega) hadj).2.2 rfl)
      (fun u' v' W hW2 hWgt _ => hno_long_b u' v' W hW2 hWgt)

/-- **Claims 1 & 2** (`arXiv:2301.01696`, Section 4.3, `main.tex:2056-2096`) unified with
`lem_longRays`: for EVERY `t > a`, every non-ray `2`-path of length `t` in `S` is external,
and every ray of length `t` in `S` that either contains an odd vertex OR hits a vertex of colour
`forkSInt k a v j` / `forkMid k a b 0 v` is external (with an odd leaf)! -/
theorem fork_gt_a_external {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S) :
    have : S.coe.LocallyFinite := by classical infer_instance
    ∀ t > a,
      (∀ (u v : S.verts) (q : S.coe.Walk u v),
        IsTwoPath S.coe t q → 3 ≤ S.coe.degree u → 3 ≤ S.coe.degree v → IsExternalS q) ∧
      (∀ (s ℓ : S.verts) (q : S.coe.Walk s ℓ), IsRay S.coe t q →
        ((∃ i ≤ q.length, (q.getVert i).1.1 % 2 = 1) ∨
          (∃ z ∈ q.support, z.1.1 % 2 = 0 ∧
            ∃ v < 2 * k * (2 * k),
              (∃ j, 1 ≤ j ∧ j < a ∧
                lookupCol x.host x.colList (z.1.1 / 2) = forkSInt k a v j) ∨
              lookupCol x.host x.colList (z.1.1 / 2) = forkMid k a b 0 v)) →
        IsExternalS q ∧ ℓ.1.1 % 2 = 1) := by
  classical
  dsimp only
  let N := 2 * k * (2 * k)
  let col (u : S.verts) := lookupCol x.host x.colList (u.1.1 / 2)
  have hk := hw.hk
  have ha := hw.ha
  have hab := hw.hab
  have hlong := lem_longRays hT hw hspec hcross_src hIso hRain
  by_cases haeq : a = b
  · subst haeq
    intro t ht
    exact ⟨(hlong t ht).2, fun s ℓ q hq _ => (hlong t ht).1 s ℓ q hq⟩
  · have hlt_ab : a < b := by omega
    obtain ⟨⟨uM, leafM, hM_sp, hM_inj, hM_ray⟩, ⟨uL, leafL, hL_sp, hL_inj, hL_ray⟩⟩ :=
      fork_R_b_rays hT hw hspec hcross_src hx hpat hIso hRain
    obtain ⟨eIso⟩ := hIso
    have hS_tree := iso_isTree eIso hT
    -- Build `ExcB` of cardinality `2 * N = (forkChosenLeaves hw b).card`.
    let ExcM : Finset S.verts := Finset.univ.image leafM
    let ExcL : Finset S.verts := Finset.univ.image leafL
    let ExcB : Finset S.verts := ExcM ∪ ExcL
    have hML_disj : Disjoint ExcM ExcL := by
      rw [Finset.disjoint_left]
      intro z hzM hzL
      rcases Finset.mem_image.mp hzM with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp hzL with ⟨v₂, _, heq⟩
      have hc : forkMid k a b 1 v₁.1 = forkMid k a b 2 v₂.1 := by
        rw [← (hM_sp v₁).2.2.2.2.1, ← (hL_sp v₂).2.2.2.2.1, heq]
      have := ((forkMid_eq_iff hk v₁.2 v₂.2 (by omega) (by omega)).mp hc).1
      omega
    have hExcB_card : ExcB.card = 2 * N := by
      rw [Finset.card_union_of_disjoint hML_disj, Finset.card_image_of_injective _ hM_inj,
        Finset.card_image_of_injective _ hL_inj, Finset.card_fin]
      dsimp only [N]; omega
    -- Compute `(forkChosenLeaves hw b).card = 2 * N` (since `a < b`).
    have hch_card : (forkChosenLeaves hw b).card = 2 * N := by
      let f : Fin (2 * N) → {v // v ∈ T.vertices} := fun idx =>
        ⟨(raysB.getD idx.1 []).getD b 0, by
          obtain ⟨w, hwn, hr, hlen, _⟩ := hw.hrayB_at idx.1 idx.2
          have hp := rayEndLen_eq_some_props hT (forkSource_mem_T hw idx.2)
            ((mem_treeNbrs_iff T _ _).mp hwn).1 hr
          rw [List.getD_eq_getElem _ 0 (by omega)]
          exact hp.2.2.2.1 _ (List.getElem_mem _)⟩
      have hf_inj : Function.Injective f := fun i₁ i₂ heq => by
        have hv : (raysB.getD i₁.1 []).getD b 0 = (raysB.getD i₂.1 []).getD b 0 :=
          congrArg Subtype.val heq
        obtain ⟨w₁, hwn₁, hr₁, hlen₁, _⟩ := hw.hrayB_at i₁.1 i₁.2
        obtain ⟨w₂, hwn₂, hr₂, hlen₂, _⟩ := hw.hrayB_at i₂.1 i₂.2
        have hpr1 := rayEndLen_eq_some_props hT (forkSource_mem_T hw i₁.2)
          ((mem_treeNbrs_iff T _ _).mp hwn₁).1 hr₁
        have hpr2 := rayEndLen_eq_some_props hT (forkSource_mem_T hw i₂.2)
          ((mem_treeNbrs_iff T _ _).mp hwn₂).1 hr₂
        rcases hpr1.1.2 with ⟨ℓ₁, q₁, hq₁, hq1_1⟩
        rcases hpr2.1.2 with ⟨ℓ₂, q₂, hq₂, hq2_1⟩
        -- The last element of `raysB[i]` is the leaf `ℓ_i` of the ray `q_i`!
        have hlast_eq : ∀ {s w : ℕ} (hs : s ∈ T.vertices) (hwV : w ∈ T.vertices) {r : List ℕ}
            (hr : rayEndLen T s w = some r) (hlen : r.length = b + 1)
            {ℓ : {v // v ∈ T.vertices}} (q : T.induced.Walk ⟨s, hs⟩ ℓ)
            (hq : IsRay T.induced (r.length - 1) q) (hq1 : q.getVert 1 = ⟨w, hwV⟩),
            ℓ.1 = r.getD b 0 := by
          intro s w hs hwV r hr hlen ℓ q hq hq1
          have hpr := rayEndLen_eq_some_props hT hs hwV hr
          have hwalk : ∀ m (hm : m ≤ b), (q.getVert m).1 = r[m]'(by omega) := by
            intro m
            induction m using Nat.strongRecOn with
            | ind m ihm =>
              intro hm
              match m with
              | 0 =>
                rw [q.getVert_zero]
                have h0 := hpr.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h0
                exact (Option.some.inj h0).symm
              | 1 =>
                rw [hq1]
                have h1 := hpr.2.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h1
                exact (Option.some.inj h1).symm
              | m' + 2 =>
                have hcur := ihm (m' + 1) (by omega) (by omega)
                have hprv := ihm m' (by omega) (by omega)
                have hadj : T.toSimpleGraph.Adj (r[m' + 1]'(by omega)) (q.getVert (m' + 2)).1 := by
                  rw [← hcur]; exact q.adj_getVert_succ (by have := hq.1.2.1; omega)
                rcases rayEndLen_tail_nbr_cases hT hs hwV hr (t := m' + 1) (by omega) (by omega)
                    (q.getVert (m' + 2)).2 hadj with hback | ⟨_, hfwd⟩
                · exfalso
                  have hne : q.getVert m' ≠ q.getVert (m' + 2) := fun h => by
                    have hqlen := hq.1.2.1
                    rw [SimpleGraph.Walk.getVert_eq_support_getElem q (by omega),
                      SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)] at h
                    have := hq.1.1.support_nodup.getElem_inj_iff.mp h; omega
                  exact hne (Subtype.ext (hprv.trans hback.symm))
                · exact hfwd
          have hlb := hwalk b le_rfl
          have hqlen : q.length = b := by have := hq.1.2.1; omega
          have hq_end : (q.getVert b).1 = ℓ.1 := by rw [← hqlen, q.getVert_length]
          rw [← hq_end, hlb, List.getD_eq_getElem r 0 (by omega)]
        have hℓ1_eq := hlast_eq (forkSource_mem_T hw i₁.2) ((mem_treeNbrs_iff T _ _).mp hwn₁).1
          hr₁ hlen₁ q₁ hq₁ hq1_1
        have hℓ2_eq := hlast_eq (forkSource_mem_T hw i₂.2) ((mem_treeNbrs_iff T _ _).mp hwn₂).1
          hr₂ hlen₂ q₂ hq₂ hq2_1
        have hℓ_same : ℓ₁ = ℓ₂ := Subtype.ext (hℓ1_eq.trans (hv.trans hℓ2_eq.symm))
        subst hℓ_same
        have hq₁' : IsRay T.induced b q₁ := by rwa [hlen₁, Nat.add_sub_cancel] at hq₁
        have hq₂' : IsRay T.induced b q₂ := by rwa [hlen₂, Nat.add_sub_cancel] at hq₂
        obtain ⟨_, hs_eq⟩ := tree_ray_unique_of_leaf hq₁' hq₂'
        have hval := congrArg Subtype.val hs_eq
        dsimp only at hval
        rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; exact i₁.2),
          List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; exact i₂.2)] at hval
        exact Fin.ext (hw.hsrc_nodup.getElem_inj_iff.mp hval)
      have heq_set : forkChosenLeaves hw b = Finset.univ.image f := by
        ext ℓ
        simp only [forkChosenLeaves_def, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, show b ≠ a by omega, false_and, false_or]
        constructor
        · rintro ⟨idx, hidx, hℓe⟩
          exact ⟨⟨idx, hidx⟩, Subtype.ext hℓe.symm⟩
        · rintro ⟨idx, rfl⟩
          exact ⟨idx.1, idx.2, rfl⟩
      rw [heq_set, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    have hExcB_sub : ExcB ⊆ rayLeaves S.coe b := by
      intro ℓ hℓ
      rw [rayLeaves_def, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hℓ with hM | hL
      · rcases Finset.mem_image.mp hM with ⟨v, _, rfl⟩
        obtain ⟨R, hR, _⟩ := hM_ray v
        exact ⟨uM v, R, hR⟩
      · rcases Finset.mem_image.mp hL with ⟨v, _, rfl⟩
        obtain ⟨R, hR, _⟩ := hL_ray v
        exact ⟨uL v, R, hR⟩
    have hExcB_even : ∀ ℓ ∈ ExcB, ℓ.1.1 % 2 = 0 := by
      intro ℓ hℓ
      rcases Finset.mem_union.mp hℓ with hM | hL
      · rcases Finset.mem_image.mp hM with ⟨v, _, rfl⟩; exact (hM_sp v).2.2.2.1
      · rcases Finset.mem_image.mp hL with ⟨v, _, rfl⟩; exact (hL_sp v).2.2.2.1
    have hExcB_char : ∀ (s ℓ : S.verts) (q : S.coe.Walk s ℓ), IsRay S.coe b q → ℓ ∈ ExcB →
        (∀ i ≤ q.length, (q.getVert i).1.1 % 2 = 0) ∧
        (∀ z ∈ q.support, ∀ v < N,
          (∀ j, 1 ≤ j → j < a → col z ≠ forkSInt k a v j) ∧ col z ≠ forkMid k a b 0 v) := by
      intro s ℓ q hq hℓ
      have hlen_q : q.length = b := hq.1.2.1
      have hNa : 2 * (2 * k * (2 * k)) * (a - 1) =
          2 * k * (2 * k) * (a - 1) + 2 * k * (2 * k) * (a - 1) := by ring
      have hNb : 2 * (2 * k * (2 * k)) * (b - 1) =
          2 * k * (2 * k) * (b - 1) + 2 * k * (2 * k) * (b - 1) := by ring
      rcases Finset.mem_union.mp hℓ with hM | hL
      · rcases Finset.mem_image.mp hM with ⟨v₀, _, rfl⟩
        obtain ⟨R, hR, hRcol⟩ := hM_ray v₀
        obtain ⟨_, rfl⟩ := tree_ray_unique_of_leaf hq hR
        have hqR_eq : q = R :=
          (hS_tree.uniquePath_eq_of_isPath hq.1.1).trans
            (hS_tree.uniquePath_eq_of_isPath hR.1.1).symm
        subst hqR_eq
        refine ⟨fun i hi => (hRcol i (by omega)).1, fun z hz v hv => ?_⟩
        obtain ⟨d, hd_eq, hd_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
        rw [← hd_eq]
        have hc := (hRcol d (by omega)).2
        dsimp only [col] at hc ⊢
        have hMd0 := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v)
        have hV1 := forkV1_lt v₀.2
        refine ⟨fun j hj1 hj2 heq => ?_, fun heq => ?_⟩
        · have hSb := forkSInt_bounds hv hj1 hj2
          split_ifs at hc with h0 h1
          · omega
          · have hMb := forkMInt_bounds (a := a) v₀.2 (by omega) h1; omega
          · have hMd1 := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v₀.1); omega
        · split_ifs at hc with h0 h1
          · omega
          · have hMb := forkMInt_bounds (a := a) v₀.2 (by omega) h1; omega
          · have := ((forkMid_eq_iff hk v₀.2 hv (by omega) (by omega)).mp (hc.symm.trans heq)).1
            omega
      · rcases Finset.mem_image.mp hL with ⟨v₀, _, rfl⟩
        obtain ⟨R, hR, hRcol⟩ := hL_ray v₀
        obtain ⟨_, rfl⟩ := tree_ray_unique_of_leaf hq hR
        have hqR_eq : q = R :=
          (hS_tree.uniquePath_eq_of_isPath hq.1.1).trans
            (hS_tree.uniquePath_eq_of_isPath hR.1.1).symm
        subst hqR_eq
        refine ⟨fun i hi => (hRcol i (by omega)).1, fun z hz v hv => ?_⟩
        obtain ⟨d, hd_eq, hd_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
        rw [← hd_eq]
        have hc := (hRcol d (by omega)).2
        dsimp only [col] at hc ⊢
        have hMd0 := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v)
        have hV2 := forkV2_lt v₀.2
        refine ⟨fun j hj1 hj2 heq => ?_, fun heq => ?_⟩
        · have hSb := forkSInt_bounds hv hj1 hj2
          split_ifs at hc with h0 h1
          · omega
          · have hLb := forkLInt_bounds (a := a) v₀.2 (by omega) h1; omega
          · have hMd2 := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v₀.1); omega
        · split_ifs at hc with h0 h1
          · omega
          · have hLb := forkLInt_bounds (a := a) v₀.2 (by omega) h1; omega
          · have := ((forkMid_eq_iff hk v₀.2 hv (by omega) (by omega)).mp (hc.symm.trans heq)).1
            omega
    -- Claim 1 (`t = b`): invoke `fork_external_step` with `ExcRays = ExcB`!
    have hClaim1 := fork_external_step hT hw hspec hcross_src ⟨eIso⟩ hRain b (by omega)
      ExcB hExcB_sub hExcB_even (hExcB_card.trans hch_card.symm)
      (fun s ℓ q hq hℓ => (hExcB_char s ℓ q hq hℓ).1)
      (fun t' ht' s ℓ q hq _ => (hlong t' ht').1 s ℓ q hq |>.1)
      (fun t' ht' u v q hq hu hv => (hlong t' ht').2 u v q hq hu hv)
    -- Claim 2 (`a < t < b`): downward strong induction on `b - t`!
    have hClaim2 : ∀ n t, a < t → t < b → b - t ≤ n →
        (∀ (s ℓ : S.verts) (q : S.coe.Walk s ℓ), IsRay S.coe t q →
          IsExternalS q ∧ ℓ.1.1 % 2 = 1) ∧
        (∀ (u v : S.verts) (q : S.coe.Walk u v),
          IsTwoPath S.coe t q → 3 ≤ S.coe.degree u → 3 ≤ S.coe.degree v → IsExternalS q) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro t hat htb hle
        have hch_empty : forkChosenLeaves hw t = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ℓ hℓ; rw [forkChosenLeaves_def, Finset.mem_filter] at hℓ
          rcases hℓ.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        have hstep := fork_external_step hT hw hspec hcross_src ⟨eIso⟩ hRain t (by omega)
          ∅ (Finset.empty_subset _) (fun _ h => absurd h (Finset.notMem_empty _))
          (by rw [hch_empty]; rfl) (fun _ _ _ _ h => absurd h (Finset.notMem_empty _))
          (fun t' ht' s ℓ q hq hodd => by
            rcases lt_trichotomy t' b with hlt | rfl | hgt
            · exact (ih (b - t') (by omega) t' (by omega) hlt le_rfl).1 s ℓ q hq |>.1
            · have hnotExc : ℓ ∉ ExcB := fun hmem => by
                rcases hodd with ⟨i, hi, hio⟩
                have := (hExcB_char s ℓ q hq hmem).1 i hi; omega
              exact (hClaim1.1 s ℓ q hq hnotExc).1
            · exact (hlong t' hgt).1 s ℓ q hq |>.1)
          (fun t' ht' u v q hq hu hv => by
            rcases lt_trichotomy t' b with hlt | rfl | hgt
            · exact (ih (b - t') (by omega) t' (by omega) hlt le_rfl).2 u v q hq hu hv
            · exact hClaim1.2 u v q hq hu hv
            · exact (hlong t' hgt).2 u v q hq hu hv)
        exact ⟨fun s ℓ q hq => hstep.1 s ℓ q hq (Finset.notMem_empty _), hstep.2⟩
    intro t hat
    rcases lt_trichotomy t b with hlt | rfl | hgt
    · have hc2 := hClaim2 (b - t) t hat hlt le_rfl
      exact ⟨hc2.2, fun s ℓ q hq _ => hc2.1 s ℓ q hq⟩
    · refine ⟨hClaim1.2, fun s ℓ q hq hcond => ?_⟩
      have hnotExc : ℓ ∉ ExcB := fun hmem => by
        have hc := hExcB_char s ℓ q hq hmem
        rcases hcond with ⟨i, hi, hio⟩ | ⟨z, hz, _, v, hv, ⟨j, hj1, hj2, hzc⟩ | hzc⟩
        · have := hc.1 i hi; omega
        · exact (hc.2 z hz v hv).1 j hj1 hj2 hzc
        · exact (hc.2 z hz v hv).2 hzc
      exact hClaim1.1 s ℓ q hq hnotExc
    · exact ⟨(hlong t hgt).2, fun s ℓ q hq _ => (hlong t hgt).1 s ℓ q hq⟩

/-- Exact midpoint split of all `S`-chains (length `2a`) into `N = (2k)^2` even length-`a` rays
`RS v` (`V_v^1` to `forkMid 0 v`) with pairwise distinct leaves, valid for both `a = b` and
`a < b`. -/
theorem fork_R_a_rays {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S) :
    have : S.coe.LocallyFinite := by classical infer_instance
    let N := 2 * k * (2 * k)
    let col (u : S.verts) := lookupCol x.host x.colList (u.1.1 / 2)
    ∃ (uS leafS : Fin N → S.verts),
      (∀ v : Fin N, (uS v).1.1 % 2 = 0 ∧ col (uS v) = forkV1 v.1 ∧ 3 ≤ S.coe.degree (uS v) ∧
        (leafS v).1.1 % 2 = 0 ∧ col (leafS v) = forkMid k a b 0 v.1 ∧
        S.coe.degree (leafS v) = 1) ∧
      Function.Injective leafS ∧
      ∀ v : Fin N, ∃ R : S.coe.Walk (uS v) (leafS v), IsRay S.coe a R ∧
        ∀ d ≤ a, (R.getVert d).1.1 % 2 = 0 ∧
          col (R.getVert d) = (if d = 0 then forkV1 v.1
            else if d < a then forkSInt k a v.1 d else forkMid k a b 0 v.1) := by
  classical
  have hk := hw.hk
  have ha := hw.ha
  have hab := hw.hab
  have hb : 1 ≤ b := by omega
  have hgt_a := fork_gt_a_external hT hw hspec hcross_src hx hpat hIso hRain
  refine fork_sym_chain_rays hT hw hspec hcross_src hx hpat hIso hRain (c := ⟨0, by omega⟩) ha
    forkV1 (forkSInt k a)
    (fun v hv => forkV1_lt hv)
    (fun v₁ v₂ h => by simp only [forkV1_def] at h; omega)
    (fun v hv t ht1 ht2 => ⟨(forkSInt_bounds hv ht1 ht2).1, by
      dsimp only
      have h1 := (forkSInt_bounds hv ht1 ht2).2
      have h2 := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v)
      have hNa : 2 * (2 * k * (2 * k)) * (a - 1) =
          2 * k * (2 * k) * (a - 1) + 2 * k * (2 * k) * (a - 1) := by ring
      omega⟩)
    (fun _ _ _ _ h1 h2 h3 h4 heq => forkSInt_inj h1 h2 h3 h4 heq)
    (fun v hv t ht1 ht2 => (forkQ_mem_vertices_iff hk).mpr
      (Or.inr (Or.inl ⟨v, hv, t, ht1, ht2, rfl⟩)))
    (fun v hv e he => forkQ_mem_edges_iff.mpr ⟨v, hv, Or.inl he⟩)
    (fun v hv t ht1 ht2 q' hadj => forkQ_adj_forkSInt hv ht1 ht2 hb hadj)
    (fun v hv q' hadj => (forkQ_adj_forkMid hk ha hb hv (by omega) hadj).1 rfl)
    (fun u' v' W hW2 hWgt hhit => by
      have hlt := hgt_a W.length hWgt
      have hu_pos : 1 ≤ S.coe.degree u' := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨W.getVert 1,
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (by
            have h := W.adj_getVert_succ (i := 0) (by omega); rwa [W.getVert_zero] at h)⟩
      have hv_pos : 1 ≤ S.coe.degree v' := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨W.getVert (W.length - 1),
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (by
            have h := (W.adj_getVert_succ (i := W.length - 1) (by omega)).symm
            rwa [show W.length - 1 + 1 = W.length by omega, W.getVert_length] at h)⟩
      have hu_ne2 : S.coe.degree u' ≠ 2 := hW2.2.2.2.1
      have hv_ne2 : S.coe.degree v' ≠ 2 := hW2.2.2.2.2.1
      by_cases hu1 : S.coe.degree u' = 1
      · by_cases hv1 : S.coe.degree v' = 1
        · exfalso
          obtain ⟨e⟩ := hIso
          have hS_tree := iso_isTree e hT
          have hS_src : ∃ z : S.verts, 3 ≤ S.coe.degree z := by
            have hs0 : sources.getD 0 0 ∈ T.vertices := forkSource_mem_T hw (by nlinarith)
            have hm0 : sources.getD 0 0 ∈ sources := by
              rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; nlinarith)]
              exact List.getElem_mem _
            refine ⟨e.symm ⟨sources.getD 0 0, hs0⟩, ?_⟩
            have hd := e.degree_eq (e.symm ⟨sources.getD 0 0, hs0⟩)
            rw [e.apply_symm_apply] at hd
            have hsrc := (hw.hsrc_fork _ hm0).2.2.1
            simp only [IsSource_def] at hsrc
            omega
          exact tree_path_not_both_leaves hS_tree.1 hS_src W hW2.1 (by omega)
            hW2.2.2.2.2.2 hu1 hv1
        · have hv3 : 3 ≤ S.coe.degree v' := by omega
          have hrev : IsRay S.coe W.length W.reverse :=
            ⟨⟨hW2.1.reverse, by rw [SimpleGraph.Walk.length_reverse], hW2.2.2.1,
              by omega, by omega, fun i hi1 hi2 => by
                rw [congrArg (fun z => S.coe.degree z) (SimpleGraph.Walk.getVert_reverse W i)]
                exact hW2.2.2.2.2.2 (W.length - i) (by omega) (by omega)⟩, hv3, hu1⟩
          have hhit_rev : ∃ z ∈ W.reverse.support, z.1.1 % 2 = 0 ∧
              ∃ v < 2 * k * (2 * k),
                (∃ t, 1 ≤ t ∧ t < a ∧
                  lookupCol x.host x.colList (z.1.1 / 2) = forkSInt k a v t) ∨
                lookupCol x.host x.colList (z.1.1 / 2) = forkMid k a b 0 v := by
            rcases hhit with ⟨z, hz, hrest⟩
            exact ⟨z, by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse], hrest⟩
          simpa using (hlt.2 v' u' W.reverse hrev (Or.inr hhit_rev)).1.reverse
      · have hu3 : 3 ≤ S.coe.degree u' := by omega
        by_cases hv1 : S.coe.degree v' = 1
        · exact (hlt.2 u' v' W ⟨hW2, hu3, hv1⟩ (Or.inr hhit)).1
        · exact hlt.1 u' v' W hW2 hu3 (by omega))

end ForkRaysAndClaims12

end Papers.arxiv_2301_01696
