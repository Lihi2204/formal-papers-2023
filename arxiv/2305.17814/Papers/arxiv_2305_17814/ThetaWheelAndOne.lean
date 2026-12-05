module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Brewster, Kieka Mynhardt, Laura
   Teshima, "The Realizability of Theta Graphs as Reconfiguration Graphs of Minimum Independent
   Dominating Sets", arXiv:2305.17814, https://arxiv.org/abs/2305.17814. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Papers.arxiv_2305_17814.Defs
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Wheel, Fan, and $\Theta\langle 1, k, \ell\rangle$ Reconfiguration Constructions

This module formalizes the base complement-triangle constructions from Section 5 of the paper:
- Wheel and fan complement reconfiguration lemmas (`lem_c_wheel`, `lem_c_fan`);
- Construction 5.5 and Lemma 5.6 for $\Theta\langle 1, k, \ell\rangle$ with $3 \le k \le \ell$
  (`seedCompl1kl`, `lem_c_thet1kl`, `isIGraph_theta3_one_of_three_le`,
  `isAlphaGraph_theta3_one_of_three_le`).

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2305_17814

open PaperLib PaperLib.SimpleGraph SimpleGraph

public section

variable {V α β : Type*}

/-! ## Private Arithmetic, Clique, and Triple-Intersection Helpers -/

private lemma fin_val_one_of_two_le {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ((1 : Fin k) : ℕ) = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_eq_add_one_iff {k : ℕ} [NeZero k] (hk : 2 ≤ k) {a b : Fin k} :
    a = b + 1 ↔ a.val = b.val + 1 ∨ (b.val + 1 = k ∧ a.val = 0) := by
  rw [Fin.ext_iff, Fin.val_add, fin_val_one_of_two_le hk]
  by_cases hlt : b.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hbk : b.val + 1 = k := by omega
    rw [hbk, Nat.mod_self]; omega

private lemma cycleGraph_adj_iff_add_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) {i j : Fin k} :
    (cycleGraph k).Adj i j ↔ j = i + 1 ∨ i = j + 1 :=
  ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, by
    rintro (rfl | rfl)
    · exact TauCeti.cycleGraph_adj_add_one hk i
    · exact (TauCeti.cycleGraph_adj_add_one hk j).symm⟩

private lemma cycleGraph_cliqueFree_three {k : ℕ} (hk : 4 ≤ k) : (cycleGraph k).CliqueFree 3 := by
  have : NeZero k := ⟨by omega⟩
  intro S ⟨hcl, hcard⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have h1 := (cycleGraph_adj_iff_add_one (by omega)).mp (hcl (by simp) (by simp) hab)
  have h2 := (cycleGraph_adj_iff_add_one (by omega)).mp (hcl (by simp) (by simp) hac)
  have h3 := (cycleGraph_adj_iff_add_one (by omega)).mp (hcl (by simp) (by simp) hbc)
  rw [fin_eq_add_one_iff (by omega), fin_eq_add_one_iff (by omega)] at h1 h2 h3
  have : a.val ≠ b.val ∧ a.val ≠ c.val ∧ b.val ≠ c.val :=
    ⟨fun h ↦ hab (Fin.ext h), fun h ↦ hac (Fin.ext h), fun h ↦ hbc (Fin.ext h)⟩
  omega

private lemma pathGraph_cliqueFree_three (k : ℕ) : (pathGraph k).CliqueFree 3 := by
  intro S ⟨hcl, hcard⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have h1 := pathGraph_adj.mp (hcl (by simp) (by simp) hab)
  have h2 := pathGraph_adj.mp (hcl (by simp) (by simp) hac)
  have h3 := pathGraph_adj.mp (hcl (by simp) (by simp) hbc)
  omega

private lemma apexGraph_cliqueFree_four {k : ℕ} {G : SimpleGraph (Option (Fin k))}
    {H : SimpleGraph (Fin k)} (hH : H.CliqueFree 3)
    (hmap : ∀ i j : Fin k, G.Adj (some i) (some j) → H.Adj i j) : G.CliqueFree 4 := by
  intro S ⟨hcl, hcard⟩
  let R : Finset (Fin k) := S.preimage some (Option.some_injective _).injOn
  have hRcard : 3 ≤ R.card := by
    have hsub : S.erase none ⊆ R.image some := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hne, hxS⟩
      cases x with
      | none => exact (hne rfl).elim
      | some i => exact Finset.mem_image.mpr ⟨i, Finset.mem_preimage.mpr hxS, rfl⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (Option.some_injective _)] at h1
    have h2 : S.card - 1 ≤ (S.erase none).card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨T, hTR, hT3⟩ := Finset.exists_subset_card_eq hRcard
  refine hH T ⟨fun i hi j hj hij ↦ ?_, hT3⟩
  exact hmap i j (hcl (Finset.mem_preimage.mp (hTR hi)) (Finset.mem_preimage.mp (hTR hj))
    (fun h ↦ hij (Option.some.inj h)))

private lemma maximal_isClique_of_card_three_of_cliqueFree_four
    {C : SimpleGraph V} (hk4 : C.CliqueFree 4) {S : Finset V}
    (hcl : C.IsClique (S : Set V)) (hcard : S.card = 3) :
    Maximal C.IsClique (S : Set V) := by
  classical
  rw [maximal_isClique_iff]; refine ⟨hcl, fun v hv ↦ ?_⟩
  by_contra hall; push Not at hall
  refine hk4 (insert v S) ⟨?_, by rw [Finset.card_insert_of_notMem hv, hcard]⟩
  rw [Finset.coe_insert, SimpleGraph.isClique_insert]; exact ⟨hcl, fun u hu _ ↦ hall u hu⟩

private lemma card_triple_eq_three [DecidableEq V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma isClique_triple_iff [DecidableEq V] {C : SimpleGraph V} {a b c : V} :
    C.IsClique (({a, b, c} : Finset V) : Set V) ↔
      (a ≠ b → C.Adj a b) ∧ (a ≠ c → C.Adj a c) ∧ (b ≠ c → C.Adj b c) := by
  simp only [SimpleGraph.isClique_iff, Set.Pairwise, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ ⟨fun hab ↦ h (Or.inl rfl) (Or.inr (Or.inl rfl)) hab,
      fun hac ↦ h (Or.inl rfl) (Or.inr (Or.inr rfl)) hac,
      fun hbc ↦ h (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hbc⟩, ?_⟩
  rintro ⟨hab, hac, hbc⟩ x hx y hy hxy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (hxy rfl).elim | exact hab hxy | exact hac hxy | exact hbc hxy
          | exact (hab hxy.symm).symm | exact (hac hxy.symm).symm | exact (hbc hxy.symm).symm

private lemma card_eq_three_of_maximal_isClique_le_three [Nonempty V] {C : SimpleGraph V}
    (h1 : ∀ x : V, ∃ y : V, C.Adj x y)
    (h2 : ∀ x y : V, C.Adj x y → ∃ z : V, C.Adj x z ∧ C.Adj y z)
    {T : Finset V} (hT : Maximal C.IsClique (T : Set V)) (hTle : T.card ≤ 3) : T.card = 3 := by
  classical
  by_contra hne3
  rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega) with h0 | h1c | h2c
  · rw [Finset.card_eq_zero.mp h0] at hT; obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨u, hu, _⟩ := (maximal_isClique_iff.mp hT).2 v₀ (by simp); exact Finset.notMem_empty u hu
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1c; obtain ⟨y, hxy⟩ := h1 x
    obtain ⟨u, hu, hnu⟩ := (maximal_isClique_iff.mp hT).2 y (by simp [hxy.ne.symm])
    simp only [Finset.mem_coe, Finset.mem_singleton] at hu; exact hnu (hu ▸ hxy.symm)
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2c
    obtain ⟨z, hxz, hyz⟩ := h2 x y (hT.prop (by simp) (by simp) hxy)
    obtain ⟨u, hu, hnu⟩ := (maximal_isClique_iff.mp hT).2 z (by simp [hxz.ne.symm, hyz.ne.symm])
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl; exacts [hnu hxz.symm, hnu hyz.symm]

private lemma apex_maximal_triangle {k : ℕ} {G : SimpleGraph (Option (Fin k))}
    (huniv : ∀ i : Fin k, G.Adj none (some i))
    {T : Finset (Option (Fin k))} (hT : Maximal G.IsClique (T : Set (Option (Fin k))))
    (hT3 : T.card = 3) :
    ∃ i j : Fin k, G.Adj (some i) (some j) ∧ T = {none, some i, some j} := by
  have hnone : none ∈ T := by
    by_contra hnot
    obtain ⟨u, huT, hnu⟩ := (maximal_isClique_iff.mp hT).2 none hnot
    cases u with
    | none => exact hnot huT
    | some j => exact hnu (huniv j)
  obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hnone, hT3])
  rcases Finset.mem_erase.mp (hxy_eq ▸ by simp : x ∈ T.erase none) with ⟨hxne, hxT⟩
  rcases Finset.mem_erase.mp (hxy_eq ▸ by simp : y ∈ T.erase none) with ⟨hyne, hyT⟩
  cases x with
  | none => exact (hxne rfl).elim
  | some i =>
    cases y with
    | none => exact (hyne rfl).elim
    | some j =>
      refine ⟨i, j, hT.prop hxT hyT hxy, ?_⟩
      have := Finset.insert_erase hnone; rw [hxy_eq] at this; exact this.symm

private lemma card_inter_apex_triple_eq_two [DecidableEq V] {c a₁ a₂ b₁ b₂ : V}
    (ha₁ : c ≠ a₁) (ha₂ : c ≠ a₂) (ha12 : a₁ ≠ a₂)
    (hb₁ : c ≠ b₁) (hb₂ : c ≠ b₂) (hb12 : b₁ ≠ b₂) :
    (({c, a₁, a₂} : Finset V) ∩ {c, b₁, b₂}).card = 2 ↔
      (a₁ = b₁ ∧ a₂ ≠ b₂) ∨ (a₁ = b₂ ∧ a₂ ≠ b₁) ∨
      (a₂ = b₁ ∧ a₁ ≠ b₂) ∨ (a₂ = b₂ ∧ a₁ ≠ b₁) := by
  have hinter : ({c, a₁, a₂} : Finset V) ∩ {c, b₁, b₂} =
      insert c (({a₁, a₂} : Finset V) ∩ {b₁, b₂}) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; rcases h1 with rfl | rfl | rfl <;> rcases h2 with h2 | h2 | h2 <;> tauto
    · rintro (rfl | ⟨h1, h2⟩) <;> tauto
  rw [hinter, Finset.card_insert_of_notMem (by simp [ha₁, ha₂])]
  have hfilter : (({a₁, a₂} : Finset V) ∩ {b₁, b₂}).card =
      (if a₁ = b₁ ∨ a₁ = b₂ then 1 else 0) + (if a₂ = b₁ ∨ a₂ = b₂ then 1 else 0) := by
    have hstep : ({a₁, a₂} : Finset V) ∩ {b₁, b₂} =
        ({a₁, a₂} : Finset V).filter (fun x ↦ x = b₁ ∨ x = b₂) := by ext x; simp
    rw [hstep, Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp [Finset.card_insert_of_notMem, ha12]
  rw [hfilter]
  by_cases h11 : a₁ = b₁ <;> by_cases h12 : a₁ = b₂ <;>
    by_cases h21 : a₂ = b₁ <;> by_cases h22 : a₂ = b₂ <;>
    simp_all [hb12.symm]

private lemma fin_cycle_adj_of_pair {k : ℕ} [NeZero k] (hk : 4 ≤ k) (i j : Fin k) :
    ((i = j ∧ i + 1 ≠ j + 1) ∨ (i = j + 1 ∧ i + 1 ≠ j) ∨
      (i + 1 = j ∧ i ≠ j + 1) ∨ (i + 1 = j + 1 ∧ i ≠ j)) ↔ (j = i + 1 ∨ i = j + 1) := by
  have hne2 : ∀ a b : Fin k, a = b + 1 → b = a + 1 → False := fun a b h1 h2 ↦ by
    rw [fin_eq_add_one_iff (by omega)] at h1 h2; omega
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩)
    · exact (h rfl).elim
    · exact Or.inr h1
    · exact Or.inl h1.symm
    · exact (h2 (add_right_cancel h1)).elim
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, fun h ↦ hne2 i (i + 1) h rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, fun h ↦ hne2 (j + 1) j rfl h.symm⟩)

/-! ## Wheel and Fan Reconfiguration Lemmas -/

/-- Lemma 5.6 (`lem:c:wheel`): for $k \ge 4$, both the $i$-graph and the $\alpha$-graph of the
complement of the wheel $W_{k+1} = C_k \vee K_1$ are isomorphic to $C_k$. -/
theorem lem_c_wheel {k : ℕ} (hk : 4 ≤ k) :
    Nonempty (iGraph (wheelGraph k)ᶜ ≃g cycleGraph k) ∧
      Nonempty (alphaGraph (wheelGraph k)ᶜ ≃g cycleGraph k) := by
  have : NeZero k := ⟨by omega⟩
  have : Nonempty (Fin k) := ⟨0⟩
  have hne_succ : ∀ i : Fin k, i ≠ i + 1 := fun i h ↦ by
    have := (fin_eq_add_one_iff (by omega)).mp h; omega
  let f : Fin k → Finset (Option (Fin k)) := fun i ↦ {none, some i, some (i + 1)}
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi : some i ∈ f j := hij ▸ by simp [f]
    have hi1 : some (i + 1) ∈ f j := hij ▸ by simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
      reduceCtorEq, false_or] at hi hi1
    rcases hi with rfl | h1
    · rfl
    · rw [fin_eq_add_one_iff (by omega)] at h1
      rcases hi1 with h2 | h2
      · rw [eq_comm, fin_eq_add_one_iff (by omega)] at h2; omega
      · have h3 := (fin_eq_add_one_iff (by omega)).mp (rfl : i + 1 = i + 1)
        have h4 := (fin_eq_add_one_iff (by omega)).mp h2; omega
  let φ : Fin k ↪ Finset (Option (Fin k)) := ⟨f, hf_inj⟩
  have hcard : ∀ i : Fin k, (φ i).card = 3 := fun i ↦
    card_triple_eq_three (by simp) (by simp) (fun h ↦ hne_succ i (Option.some.inj h))
  have hk4 : (wheelGraph k).CliqueFree 4 :=
    apexGraph_cliqueFree_four (cycleGraph_cliqueFree_three hk) (fun _ _ h ↦ h)
  have hmax : ∀ i : Fin k, Maximal (wheelGraph k).IsClique (φ i : Set (Option (Fin k))) := fun i ↦
    maximal_isClique_of_card_three_of_cliqueFree_four hk4
      (isClique_triple_iff.mpr ⟨fun _ ↦ wheelGraph_adj_none_some k i,
        fun _ ↦ wheelGraph_adj_none_some k (i + 1),
        fun _ ↦ (wheelGraph_adj_some_some k i (i + 1)).mpr
          (TauCeti.cycleGraph_adj_add_one (by omega) i)⟩) (hcard i)
  have hcomp : ∀ T : Finset (Option (Fin k)),
      Maximal (wheelGraph k).IsClique (T : Set (Option (Fin k))) → T.card ≤ 3 →
      ∃ i : Fin k, φ i = T := by
    intro T hT hTle
    have hT3 : T.card = 3 := card_eq_three_of_maximal_isClique_le_three
      (fun x ↦ match x with
        | none => ⟨some 0, wheelGraph_adj_none_some k 0⟩
        | some i => ⟨none, wheelGraph_adj_some_none k i⟩)
      (fun x y hxy ↦ match x, y with
        | none, none => (wheelGraph_adj_none_none k hxy).elim
        | none, some i => ⟨some (i + 1), wheelGraph_adj_none_some k _,
            (wheelGraph_adj_some_some k _ _).mpr (TauCeti.cycleGraph_adj_add_one (by omega) i)⟩
        | some i, none => ⟨some (i + 1),
            (wheelGraph_adj_some_some k _ _).mpr (TauCeti.cycleGraph_adj_add_one (by omega) i),
            wheelGraph_adj_none_some k _⟩
        | some i, some j => ⟨none, wheelGraph_adj_some_none k i, wheelGraph_adj_some_none k j⟩)
      hT hTle
    obtain ⟨i, j, hij, hTeq⟩ := apex_maximal_triangle (wheelGraph_adj_none_some k) hT hT3
    rcases (cycleGraph_adj_iff_add_one (by omega)).mp
        ((wheelGraph_adj_some_some k i j).mp hij) with rfl | rfl
    · exact ⟨i, by simp [φ, f, hTeq]⟩
    · exact ⟨j, by rw [hTeq]; ext x; simp [φ, f]; tauto⟩
  have hadj : ∀ i j : Fin k, (cycleGraph k).Adj i j ↔ (φ i ∩ φ j).card = 2 := by
    intro i j
    simp only [φ, f, Function.Embedding.coeFn_mk]
    rw [card_inter_apex_triple_eq_two (by simp) (by simp)
      (fun h ↦ hne_succ i (Option.some.inj h)) (by simp) (by simp)
      (fun h ↦ hne_succ j (Option.some.inj h)), cycleGraph_adj_iff_add_one (by omega)]
    simp only [ne_eq, Option.some.injEq]
    exact (fin_cycle_adj_of_pair hk i j).symm
  exact ⟨⟨(iGraphComplIsoOfMaxTriangles (wheelGraph k) (cycleGraph k) φ hmax hcard hcomp
      hadj).symm⟩,
    ⟨(alphaGraphComplIsoOfMaxTriangles (wheelGraph k) (cycleGraph k) φ hmax hcard hcomp
      hadj hk4).symm⟩⟩

/-- Lemma 5.7 (`lem:c:fan`): for $k \ge 2$, both the $i$-graph and the $\alpha$-graph of the
complement of the $k$-fan $K_1 \vee P_k$ are isomorphic to $P_{k-1}$. -/
theorem lem_c_fan {k : ℕ} (hk : 2 ≤ k) :
    Nonempty (iGraph (fanGraph k)ᶜ ≃g pathGraph (k - 1)) ∧
      Nonempty (alphaGraph (fanGraph k)ᶜ ≃g pathGraph (k - 1)) := by
  have : Nonempty (Fin (k - 1)) := ⟨⟨0, by omega⟩⟩
  let f : Fin (k - 1) → Finset (Option (Fin k)) := fun i ↦
    {none, some ⟨i.1, by omega⟩, some ⟨i.1 + 1, by omega⟩}
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi : some ⟨i.1, by omega⟩ ∈ f j := hij ▸ by simp [f]
    have hi1 : some ⟨i.1 + 1, by omega⟩ ∈ f j := hij ▸ by simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
      Fin.mk.injEq, reduceCtorEq, false_or] at hi hi1
    exact Fin.ext (by omega)
  let φ : Fin (k - 1) ↪ Finset (Option (Fin k)) := ⟨f, hf_inj⟩
  have hcard : ∀ i : Fin (k - 1), (φ i).card = 3 := fun i ↦
    card_triple_eq_three (by simp) (by simp) (by simp)
  have hk4 : (fanGraph k).CliqueFree 4 :=
    apexGraph_cliqueFree_four (pathGraph_cliqueFree_three k)
      (fun _ _ h ↦ (fanGraph_adj_some_some _ _).mp h)
  have hmax : ∀ i : Fin (k - 1),
      Maximal (fanGraph k).IsClique (φ i : Set (Option (Fin k))) := fun i ↦
    maximal_isClique_of_card_three_of_cliqueFree_four hk4
      (isClique_triple_iff.mpr ⟨fun _ ↦ fanGraph_adj_none_some _, fun _ ↦ fanGraph_adj_none_some _,
        fun _ ↦ (fanGraph_adj_some_some _ _).mpr (pathGraph_adj.mpr (Or.inl rfl))⟩) (hcard i)
  have hcomp : ∀ T : Finset (Option (Fin k)),
      Maximal (fanGraph k).IsClique (T : Set (Option (Fin k))) → T.card ≤ 3 →
      ∃ i : Fin (k - 1), φ i = T := by
    intro T hT hTle
    have hna : ∀ a : Fin k, ∃ z, (fanGraph k).Adj none z ∧ (fanGraph k).Adj (some a) z := fun a ↦
      if ha : a.1 + 1 < k then
        ⟨some ⟨a.1 + 1, ha⟩, fanGraph_adj_none_some _,
          (fanGraph_adj_some_some _ _).mpr (pathGraph_adj.mpr (Or.inl rfl))⟩
      else
        ⟨some ⟨a.1 - 1, by omega⟩, fanGraph_adj_none_some _,
          (fanGraph_adj_some_some _ _).mpr (pathGraph_adj.mpr (Or.inr (by dsimp; omega)))⟩
    have hT3 : T.card = 3 := card_eq_three_of_maximal_isClique_le_three
      (fun x ↦ match x with
        | none => ⟨some ⟨0, by omega⟩, fanGraph_adj_none_some _⟩
        | some i => ⟨none, fanGraph_adj_some_none i⟩)
      (fun x y hxy ↦ match x, y with
        | none, none => (fanGraph_adj_none_none hxy).elim
        | none, some a => hna a
        | some a, none => let ⟨z, h1, h2⟩ := hna a; ⟨z, h2, h1⟩
        | some a, some b => ⟨none, fanGraph_adj_some_none a, fanGraph_adj_some_none b⟩) hT hTle
    obtain ⟨a, b, hab, hTeq⟩ := apex_maximal_triangle fanGraph_adj_none_some hT hT3
    rcases pathGraph_adj.mp ((fanGraph_adj_some_some a b).mp hab) with h | h
    · exact ⟨⟨a.1, by omega⟩,
        by simp [φ, f, hTeq, show b = ⟨a.1 + 1, by omega⟩ from Fin.ext h.symm]⟩
    · refine ⟨⟨b.1, by omega⟩, ?_⟩
      have ha : a = ⟨b.1 + 1, by omega⟩ := Fin.ext h.symm
      rw [hTeq]; simp only [φ, f, Function.Embedding.coeFn_mk, ha]; ext x; simp; tauto
  have hadj : ∀ i j : Fin (k - 1), (pathGraph (k - 1)).Adj i j ↔ (φ i ∩ φ j).card = 2 := by
    intro i j; simp only [φ, f, Function.Embedding.coeFn_mk]
    rw [card_inter_apex_triple_eq_two (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      pathGraph_adj]
    simp only [ne_eq, Option.some.injEq, Fin.mk.injEq]; omega
  exact ⟨⟨(iGraphComplIsoOfMaxTriangles (fanGraph k) (pathGraph (k - 1)) φ hmax hcard hcomp
      hadj).symm⟩,
    ⟨(alphaGraphComplIsoOfMaxTriangles (fanGraph k) (pathGraph (k - 1)) φ hmax hcard hcomp
      hadj hk4).symm⟩⟩

/-! ## Construction 5.5 and Lemma 5.6: $\Theta\langle 1, k, \ell\rangle$ -/

/-- The complement seed graph $\overline{G}$ of Construction 5.5 (`cons:c:thet1kl`) for
$\Theta\langle 1, k, \ell\rangle$ ($3 \le k \le \ell$).
The left summand is the wheel $W_{k+2}$ (`inl none` is $w_0$ and `inl (some i)` is $w_{i+1}$);
the right summand is the path $P_{\ell-2}$ (`inr j` is $v_{j+1}$), with every $v_j$ joined to
$w_2 = \mathrm{inl}\,(\mathrm{some}\,1)$, $v_1$ joined to $w_1$, and $v_{\ell-2}$ joined to
$w_3$. -/
def seedCompl1kl (k l : ℕ) : SimpleGraph (Option (Fin (k + 1)) ⊕ Fin (l - 2)) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => (wheelGraph (k + 1)).Adj x y
    | Sum.inr a, Sum.inr b => (pathGraph (l - 2)).Adj a b
    | Sum.inl (some i), Sum.inr j =>
        i.1 = 1 ∨ (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 + 1 = l - 2)
    | Sum.inr j, Sum.inl (some i) =>
        i.1 = 1 ∨ (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 + 1 = l - 2)
    | _, _ => False
  symm := ⟨by
    rintro (x | a) (y | b) h
    · exact h.symm
    · cases x <;> exact h
    · cases y <;> exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | a) h
    · exact (wheelGraph (k + 1)).loopless.irrefl x h
    · exact (pathGraph (l - 2)).loopless.irrefl a h⟩

lemma seedCompl1kl_def (k l : ℕ) :
    (seedCompl1kl k l).Adj = fun u v ↦
      match u, v with
      | Sum.inl x, Sum.inl y => (wheelGraph (k + 1)).Adj x y
      | Sum.inr a, Sum.inr b => (pathGraph (l - 2)).Adj a b
      | Sum.inl (some i), Sum.inr j =>
          i.1 = 1 ∨ (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 + 1 = l - 2)
      | Sum.inr j, Sum.inl (some i) =>
          i.1 = 1 ∨ (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 + 1 = l - 2)
      | _, _ => False := by
  rfl

@[simp]
lemma seedCompl1kl_adj_inl_inl {k l : ℕ} (x y : Option (Fin (k + 1))) :
    (seedCompl1kl k l).Adj (Sum.inl x) (Sum.inl y) ↔ (wheelGraph (k + 1)).Adj x y := Iff.rfl

@[simp]
lemma seedCompl1kl_adj_inr_inr {k l : ℕ} (a b : Fin (l - 2)) :
    (seedCompl1kl k l).Adj (Sum.inr a) (Sum.inr b) ↔ (pathGraph (l - 2)).Adj a b := Iff.rfl

@[simp]
lemma seedCompl1kl_adj_inl_none_inr {k l : ℕ} (j : Fin (l - 2)) :
    ¬ (seedCompl1kl k l).Adj (Sum.inl none) (Sum.inr j) := id

@[simp]
lemma seedCompl1kl_adj_inr_inl_none {k l : ℕ} (j : Fin (l - 2)) :
    ¬ (seedCompl1kl k l).Adj (Sum.inr j) (Sum.inl none) := id

@[simp]
lemma seedCompl1kl_adj_inl_some_inr {k l : ℕ} (i : Fin (k + 1)) (j : Fin (l - 2)) :
    (seedCompl1kl k l).Adj (Sum.inl (some i)) (Sum.inr j) ↔
      i.1 = 1 ∨ (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 + 1 = l - 2) := Iff.rfl

@[simp]
lemma seedCompl1kl_adj_inr_inl_some {k l : ℕ} (j : Fin (l - 2)) (i : Fin (k + 1)) :
    (seedCompl1kl k l).Adj (Sum.inr j) (Sum.inl (some i)) ↔
      i.1 = 1 ∨ (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 + 1 = l - 2) := Iff.rfl

private lemma seedCompl1kl_not_adj_w1_w3 {k l : ℕ} (hk : 3 ≤ k) :
    ¬ (seedCompl1kl k l).Adj (Sum.inl (some ⟨0, by omega⟩)) (Sum.inl (some ⟨2, by omega⟩)) := by
  have : NeZero (k + 1) := ⟨by omega⟩
  rw [seedCompl1kl_adj_inl_inl, wheelGraph_adj_some_some, cycleGraph_adj_iff_add_one (by omega),
    fin_eq_add_one_iff (by omega), fin_eq_add_one_iff (by omega)]
  dsimp; omega

private lemma sum_preimage_card_add (S : Finset (α ⊕ β)) :
    (S.preimage Sum.inl Sum.inl_injective.injOn).card +
      (S.preimage Sum.inr Sum.inr_injective.injOn).card = S.card := by
  classical
  let L := S.preimage Sum.inl Sum.inl_injective.injOn
  let R := S.preimage Sum.inr Sum.inr_injective.injOn
  have hunion : L.image Sum.inl ∪ R.image Sum.inr = S := by
    ext u; cases u with | inl a => simp [L] | inr b => simp [R]
  have hdisj : Disjoint (L.image Sum.inl) (R.image Sum.inr) := by
    rw [Finset.disjoint_left]; intro u huL huR
    rcases Finset.mem_image.mp huL with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp huR with ⟨_, _, h⟩; exact Sum.inl_ne_inr h.symm
  rw [← Finset.card_image_of_injective L (Sum.inl_injective (β := β)),
    ← Finset.card_image_of_injective R (Sum.inr_injective (α := α)),
    ← Finset.card_union_of_disjoint hdisj, hunion]

private lemma seedCompl1kl_cliqueFree_four {k l : ℕ} (hk : 3 ≤ k) :
    (seedCompl1kl k l).CliqueFree 4 := by
  intro S ⟨hcl, hcard⟩
  let L := S.preimage Sum.inl Sum.inl_injective.injOn
  let R := S.preimage Sum.inr Sum.inr_injective.injOn
  have hLR : L.card + R.card = S.card := sum_preimage_card_add S
  have hR_lt : R.card < 3 := by
    by_contra hge; push Not at hge
    obtain ⟨T, hTR, hT3⟩ := Finset.exists_subset_card_eq hge
    refine pathGraph_cliqueFree_three (l - 2) T ⟨fun a ha b hb hab ↦ ?_, hT3⟩
    exact (seedCompl1kl_adj_inr_inr a b).mp
      (hcl (Finset.mem_preimage.mp (hTR ha)) (Finset.mem_preimage.mp (hTR hb))
        (fun h ↦ hab (Sum.inr.inj h)))
  have hL_lt : L.card < 4 := by
    by_contra hge; push Not at hge
    obtain ⟨T, hTL, hT4⟩ := Finset.exists_subset_card_eq hge
    refine apexGraph_cliqueFree_four (G := wheelGraph (k + 1))
      (cycleGraph_cliqueFree_three (by omega : 4 ≤ k + 1))
      (fun _ _ h ↦ h) T ⟨fun x hx y hy hxy ↦ ?_, hT4⟩
    exact (seedCompl1kl_adj_inl_inl x y).mp
      (hcl (Finset.mem_preimage.mp (hTL hx)) (Finset.mem_preimage.mp (hTL hy))
        (fun h ↦ hxy (Sum.inl.inj h)))
  have hcases : (L.card = 3 ∧ R.card = 1) ∨ (L.card = 2 ∧ R.card = 2) := by omega
  rcases hcases with ⟨hL3, hR1⟩ | ⟨hL2, hR2⟩
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hR1
    have hjS : Sum.inr j ∈ S := Finset.mem_preimage.mp (hj ▸ Finset.mem_singleton_self j)
    have hLsub : L ⊆ {some ⟨0, by omega⟩, some ⟨1, by omega⟩, some ⟨2, by omega⟩} := by
      intro x hxL
      have hadj := hcl (Finset.mem_preimage.mp hxL) hjS Sum.inl_ne_inr
      cases x with
      | none => exact (seedCompl1kl_adj_inl_none_inr j hadj).elim
      | some i =>
        rw [seedCompl1kl_adj_inl_some_inr] at hadj
        simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, Fin.ext_iff]; omega
    have hLeq : L = {some ⟨0, by omega⟩, some ⟨1, by omega⟩, some ⟨2, by omega⟩} :=
      Finset.eq_of_subset_of_card_le hLsub
        (by rw [hL3, card_triple_eq_three (by simp) (by simp) (by simp)])
    have hw0 : some ⟨0, by omega⟩ ∈ L := hLeq ▸ by simp
    have hw2 : some ⟨2, by omega⟩ ∈ L := hLeq ▸ by simp
    exact seedCompl1kl_not_adj_w1_w3 hk
      (hcl (Finset.mem_preimage.mp hw0) (Finset.mem_preimage.mp hw2) (by simp))
  · obtain ⟨x, y, hxy, hLeq⟩ := Finset.card_eq_two.mp hL2
    obtain ⟨a, b, hab, hReq⟩ := Finset.card_eq_two.mp hR2
    have haR : a ∈ R := hReq ▸ by simp
    have hbR : b ∈ R := hReq ▸ by simp
    have haS : Sum.inr a ∈ S := Finset.mem_preimage.mp haR
    have hbS : Sum.inr b ∈ S := Finset.mem_preimage.mp hbR
    have hab_adj := pathGraph_adj.mp
      ((seedCompl1kl_adj_inr_inr a b).mp (hcl haS hbS (fun h ↦ hab (Sum.inr.inj h))))
    have hmem_one : ∀ u ∈ L, u = some ⟨1, by omega⟩ := by
      intro u hu
      have hua := hcl (Finset.mem_preimage.mp hu) haS Sum.inl_ne_inr
      have hub := hcl (Finset.mem_preimage.mp hu) hbS Sum.inl_ne_inr
      cases u with
      | none => exact (seedCompl1kl_adj_inl_none_inr a hua).elim
      | some i =>
        rw [seedCompl1kl_adj_inl_some_inr] at hua hub
        exact congrArg some (Fin.ext (by dsimp; omega))
    have hxL : x ∈ L := hLeq ▸ by simp
    have hyL : y ∈ L := hLeq ▸ by simp
    exact hxy ((hmem_one x hxL).trans (hmem_one y hyL).symm)

private def seedCompl1klFanPath {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l) (m : Fin l) :
    Option (Fin (k + 1)) ⊕ Fin (l - 2) :=
  if h0 : m.1 = 0 then Sum.inl (some ⟨0, by omega⟩)
  else if hlast : m.1 + 1 = l then Sum.inl (some ⟨2, by omega⟩)
  else Sum.inr ⟨m.1 - 1, by omega⟩

private lemma seedCompl1klFanPath_zero {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l) :
    seedCompl1klFanPath hk hl ⟨0, by omega⟩ = Sum.inl (some ⟨0, by omega⟩) := by
  simp [seedCompl1klFanPath]

private lemma seedCompl1klFanPath_last {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l) :
    seedCompl1klFanPath hk hl ⟨l - 1, by omega⟩ = Sum.inl (some ⟨2, by omega⟩) := by
  simp [seedCompl1klFanPath, (show l - 1 ≠ 0 by omega), (show l - 1 + 1 = l by omega)]

private lemma seedCompl1klFanPath_mid {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l) (j : Fin (l - 2)) :
    seedCompl1klFanPath hk hl ⟨j.1 + 1, by omega⟩ = Sum.inr j := by
  simp [seedCompl1klFanPath, (show j.1 + 1 + 1 ≠ l by omega)]

private lemma seedCompl1klFanPath_injective {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l) :
    Function.Injective (seedCompl1klFanPath hk hl) := by
  intro a b hab
  simp only [seedCompl1klFanPath] at hab
  split_ifs at hab <;> simp at hab <;> exact Fin.ext (by omega)

private lemma seedCompl1klFanPath_ne_w2 {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l) (m : Fin l) :
    seedCompl1klFanPath hk hl m ≠ Sum.inl (some ⟨1, by omega⟩) := by
  simp only [seedCompl1klFanPath]; split_ifs <;> simp

private lemma seedCompl1klFanPath_adj_w2 {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l) (m : Fin l) :
    (seedCompl1kl k l).Adj (Sum.inl (some ⟨1, by omega⟩)) (seedCompl1klFanPath hk hl m) := by
  have : NeZero (k + 1) := ⟨by omega⟩
  simp only [seedCompl1klFanPath]; split_ifs
  · exact (wheelGraph_adj_some_some _ _ _).mpr ((cycleGraph_adj_iff_add_one (by omega)).mpr
      (Or.inr ((fin_eq_add_one_iff (by omega)).mpr (Or.inl rfl))))
  · exact (wheelGraph_adj_some_some _ _ _).mpr ((cycleGraph_adj_iff_add_one (by omega)).mpr
      (Or.inl ((fin_eq_add_one_iff (by omega)).mpr (Or.inl rfl))))
  · exact Or.inl rfl

private lemma seedCompl1klFanPath_adj_succ {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l) (j : Fin (l - 1)) :
    (seedCompl1kl k l).Adj (seedCompl1klFanPath hk hl ⟨j.1, by omega⟩)
      (seedCompl1klFanPath hk hl ⟨j.1 + 1, by omega⟩) := by
  have hj : j.1 < l - 1 := j.2
  simp only [seedCompl1klFanPath]; split_ifs
  all_goals try dsimp at *
  all_goals first
    | omega
    | (rw [seedCompl1kl_adj_inl_some_inr]; exact Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩))
    | (rw [seedCompl1kl_adj_inr_inl_some]; exact Or.inr (Or.inr ⟨rfl, by dsimp; omega⟩))
    | (rw [seedCompl1kl_adj_inr_inr, pathGraph_adj]; exact Or.inl (by dsimp; omega))

private lemma seedCompl1kl_exists_common_nbr {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
    {x y : Option (Fin (k + 1)) ⊕ Fin (l - 2)} (hadj : (seedCompl1kl k l).Adj x y) :
    ∃ z, (seedCompl1kl k l).Adj x z ∧ (seedCompl1kl k l).Adj y z := by
  have : NeZero (k + 1) := ⟨by omega⟩
  have hmix : ∀ (a : Option (Fin (k + 1))) (j : Fin (l - 2)),
      (seedCompl1kl k l).Adj (Sum.inl a) (Sum.inr j) →
      ∃ z, (seedCompl1kl k l).Adj (Sum.inl a) z ∧ (seedCompl1kl k l).Adj (Sum.inr j) z := by
    rintro (none | i) j h
    · exact (seedCompl1kl_adj_inl_none_inr j h).elim
    · rw [seedCompl1kl_adj_inl_some_inr] at h
      rcases h with hi1 | ⟨hi0, hj0⟩ | ⟨hi2, hjlast⟩
      · by_cases hj0 : j.1 = 0
        · exact ⟨Sum.inl (some ⟨0, by omega⟩), (wheelGraph_adj_some_some _ _ _).mpr
            ((cycleGraph_adj_iff_add_one (by omega)).mpr
              (Or.inr ((fin_eq_add_one_iff (by omega)).mpr (Or.inl (by dsimp; omega))))),
            Or.inr (Or.inl ⟨rfl, hj0⟩)⟩
        · exact ⟨Sum.inr ⟨j.1 - 1, by omega⟩, Or.inl hi1,
            (seedCompl1kl_adj_inr_inr _ _).mpr (pathGraph_adj.mpr (Or.inr (by dsimp; omega)))⟩
      · exact ⟨Sum.inl (some ⟨1, by omega⟩), (wheelGraph_adj_some_some _ _ _).mpr
          ((cycleGraph_adj_iff_add_one (by omega)).mpr
            (Or.inl ((fin_eq_add_one_iff (by omega)).mpr (Or.inl (by dsimp; omega))))), by simp⟩
      · exact ⟨Sum.inl (some ⟨1, by omega⟩), (wheelGraph_adj_some_some _ _ _).mpr
          ((cycleGraph_adj_iff_add_one (by omega)).mpr
            (Or.inr ((fin_eq_add_one_iff (by omega)).mpr (Or.inl (by dsimp; omega))))), by simp⟩
  match x, y with
  | Sum.inl none, Sum.inl none => exact (wheelGraph_adj_none_none (k + 1) hadj).elim
  | Sum.inl none, Sum.inl (some i) =>
    exact ⟨Sum.inl (some (i + 1)), by simp,
      (wheelGraph_adj_some_some _ _ _).mpr (TauCeti.cycleGraph_adj_add_one (by omega) i)⟩
  | Sum.inl (some i), Sum.inl none =>
    exact ⟨Sum.inl (some (i + 1)),
      (wheelGraph_adj_some_some _ _ _).mpr (TauCeti.cycleGraph_adj_add_one (by omega) i), by simp⟩
  | Sum.inl (some _), Sum.inl (some _) => exact ⟨Sum.inl none, by simp, by simp⟩
  | Sum.inl a, Sum.inr j => exact hmix a j hadj
  | Sum.inr j, Sum.inl b => let ⟨z, h1, h2⟩ := hmix b j hadj.symm; exact ⟨z, h2, h1⟩
  | Sum.inr _, Sum.inr _ => exact ⟨Sum.inl (some ⟨1, by omega⟩), by simp, by simp⟩

private def seedCompl1klWTri (k l : ℕ) (r : Fin (k + 1)) :
    Finset (Option (Fin (k + 1)) ⊕ Fin (l - 2)) :=
  {Sum.inl none, Sum.inl (some r), Sum.inl (some (r + 1))}

private def seedCompl1klBTri {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l) (j : Fin (l - 1)) :
    Finset (Option (Fin (k + 1)) ⊕ Fin (l - 2)) :=
  {Sum.inl (some ⟨1, by omega⟩),
    seedCompl1klFanPath hk hl ⟨j.1, by omega⟩,
    seedCompl1klFanPath hk hl ⟨j.1 + 1, by omega⟩}

private lemma seedCompl1kl_maximal_triangle_eq {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
    {T : Finset (Option (Fin (k + 1)) ⊕ Fin (l - 2))}
    (hT : Maximal (seedCompl1kl k l).IsClique (T : Set _)) (hTle : T.card ≤ 3) :
    (∃ r : Fin (k + 1), seedCompl1klWTri k l r = T) ∨
      (∃ j : Fin (l - 1), seedCompl1klBTri hk hl j = T) := by
  have : NeZero (k + 1) := ⟨by omega⟩
  have hT3 : T.card = 3 := card_eq_three_of_maximal_isClique_le_three
    (fun x ↦ match x with
      | Sum.inl none => ⟨Sum.inl (some 0), by simp⟩
      | Sum.inl (some _) => ⟨Sum.inl none, by simp⟩
      | Sum.inr _ => ⟨Sum.inl (some ⟨1, by omega⟩), by simp⟩)
    (fun _ _ h ↦ seedCompl1kl_exists_common_nbr hk hl h) hT hTle
  let L := T.preimage Sum.inl Sum.inl_injective.injOn
  let R := T.preimage Sum.inr Sum.inr_injective.injOn
  have hLR : L.card + R.card = 3 := (sum_preimage_card_add T).trans hT3
  have hTeq_union : L.image Sum.inl ∪ R.image Sum.inr = T := by
    ext u; cases u with | inl a => simp [L] | inr b => simp [R]
  have hcases : (L.card = 3 ∧ R.card = 0) ∨ (L.card = 2 ∧ R.card = 1) ∨
      (L.card = 1 ∧ R.card = 2) ∨ (L.card = 0 ∧ R.card = 3) := by omega
  rcases hcases with ⟨hL3, hR0⟩ | ⟨hL2, hR1⟩ | ⟨hL1, hR2⟩ | ⟨hL0, hR3⟩
  · left
    have hTeq : T = L.image Sum.inl := by rw [← hTeq_union, Finset.card_eq_zero.mp hR0]; simp
    have hLcl : (wheelGraph (k + 1)).IsClique (L : Set _) := fun a ha b hb hab ↦
      (seedCompl1kl_adj_inl_inl a b).mp (hT.prop (Finset.mem_preimage.mp ha)
        (Finset.mem_preimage.mp hb) (fun h ↦ hab (Sum.inl.inj h)))
    have hLmax : Maximal (wheelGraph (k + 1)).IsClique (L : Set _) :=
      maximal_isClique_of_card_three_of_cliqueFree_four
        (apexGraph_cliqueFree_four (G := wheelGraph (k + 1))
          (cycleGraph_cliqueFree_three (by omega : 4 ≤ k + 1)) (fun _ _ h ↦ h)) hLcl hL3
    obtain ⟨p, q, hpq, hLeq⟩ := apex_maximal_triangle (wheelGraph_adj_none_some (k + 1)) hLmax hL3
    rcases (cycleGraph_adj_iff_add_one (by omega)).mp
        ((wheelGraph_adj_some_some _ p q).mp hpq) with rfl | rfl
    · exact ⟨p, by rw [hTeq, hLeq]; simp [seedCompl1klWTri]⟩
    · exact ⟨q, by rw [hTeq, hLeq]; ext x; simp [seedCompl1klWTri]; tauto⟩
  · right
    obtain ⟨a, b, hab, hLeq⟩ := Finset.card_eq_two.mp hL2
    obtain ⟨j, hReq⟩ := Finset.card_eq_one.mp hR1
    have hTeq : T = {Sum.inl a, Sum.inl b, Sum.inr j} := by
      rw [← hTeq_union, hLeq, hReq]; ext u; simp
    have hab' := hT.prop (show Sum.inl a ∈ T from hTeq ▸ by simp)
      (show Sum.inl b ∈ T from hTeq ▸ by simp) (fun h ↦ hab (Sum.inl.inj h))
    have haj := hT.prop (show Sum.inl a ∈ T from hTeq ▸ by simp)
      (show Sum.inr j ∈ T from hTeq ▸ by simp) Sum.inl_ne_inr
    have hbj := hT.prop (show Sum.inl b ∈ T from hTeq ▸ by simp)
      (show Sum.inr j ∈ T from hTeq ▸ by simp) Sum.inl_ne_inr
    cases a with
    | none => exact (seedCompl1kl_adj_inl_none_inr j haj).elim
    | some p =>
      cases b with
      | none => exact (seedCompl1kl_adj_inl_none_inr j hbj).elim
      | some q =>
        have hord : ∀ p q : Fin (k + 1), p.1 < q.1 →
            (seedCompl1kl k l).Adj (Sum.inl (some p)) (Sum.inl (some q)) →
            (seedCompl1kl k l).Adj (Sum.inl (some p)) (Sum.inr j) →
            (seedCompl1kl k l).Adj (Sum.inl (some q)) (Sum.inr j) →
            ∃ m : Fin (l - 1),
              seedCompl1klBTri hk hl m = {Sum.inl (some p), Sum.inl (some q), Sum.inr j} := by
          intro p q hlt h1 h2 h3
          rw [seedCompl1kl_adj_inl_some_inr] at h2 h3
          have hnot02 : ¬ (p.1 = 0 ∧ q.1 = 2) := by
            rintro ⟨hp0, hq2⟩
            rw [show p = ⟨0, by omega⟩ from Fin.ext hp0,
              show q = ⟨2, by omega⟩ from Fin.ext hq2] at h1
            exact seedCompl1kl_not_adj_w1_w3 hk h1
          have hpq : (p.1 = 0 ∧ q.1 = 1 ∧ j.1 = 0) ∨
              (p.1 = 1 ∧ q.1 = 2 ∧ j.1 + 1 = l - 2) := by omega
          rcases hpq with ⟨hp0, hq1, hj0⟩ | ⟨hp1, hq2, hjl⟩
          · refine ⟨⟨0, by omega⟩, ?_⟩
            rw [show p = ⟨0, by omega⟩ from Fin.ext hp0, show q = ⟨1, by omega⟩ from Fin.ext hq1,
              show j = ⟨0, by omega⟩ from Fin.ext hj0]
            simp only [seedCompl1klBTri]
            rw [seedCompl1klFanPath_zero, seedCompl1klFanPath_mid hk hl ⟨0, by omega⟩]
            exact Finset.insert_comm _ _ _
          · refine ⟨⟨l - 2, by omega⟩, ?_⟩
            rw [show p = ⟨1, by omega⟩ from Fin.ext hp1, show q = ⟨2, by omega⟩ from Fin.ext hq2,
              show j = ⟨l - 3, by omega⟩ from Fin.ext (by dsimp; omega)]
            simp only [seedCompl1klBTri]
            have e1 : (⟨l - 2, by omega⟩ : Fin l) =
                ⟨(⟨l - 3, by omega⟩ : Fin (l - 2)).1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have e2 : (⟨l - 2 + 1, by omega⟩ : Fin l) = ⟨l - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [e1, seedCompl1klFanPath_mid hk hl ⟨l - 3, by omega⟩, e2,
              seedCompl1klFanPath_last, Finset.pair_comm]
        rcases Nat.lt_or_gt_of_ne (fun h ↦ hab (congrArg some (Fin.ext h))) with hlt | hgt
        · obtain ⟨m, hm⟩ := hord p q hlt hab' haj hbj; exact ⟨m, hm.trans hTeq.symm⟩
        · obtain ⟨m, hm⟩ := hord q p hgt hab'.symm hbj haj
          exact ⟨m, hm.trans ((Finset.insert_comm _ _ _).trans hTeq.symm)⟩
  · right
    obtain ⟨a, hLeq⟩ := Finset.card_eq_one.mp hL1
    obtain ⟨j₁, j₂, hjne, hReq⟩ := Finset.card_eq_two.mp hR2
    have hTeq : T = {Sum.inl a, Sum.inr j₁, Sum.inr j₂} := by
      rw [← hTeq_union, hLeq, hReq]; ext u; simp; tauto
    have ha1 := hT.prop (show Sum.inl a ∈ T from hTeq ▸ by simp)
      (show Sum.inr j₁ ∈ T from hTeq ▸ by simp) Sum.inl_ne_inr
    have ha2 := hT.prop (show Sum.inl a ∈ T from hTeq ▸ by simp)
      (show Sum.inr j₂ ∈ T from hTeq ▸ by simp) Sum.inl_ne_inr
    have h12 := hT.prop (show Sum.inr j₁ ∈ T from hTeq ▸ by simp)
      (show Sum.inr j₂ ∈ T from hTeq ▸ by simp) (fun h ↦ hjne (Sum.inr.inj h))
    cases a with
    | none => exact (seedCompl1kl_adj_inl_none_inr j₁ ha1).elim
    | some p =>
      rw [seedCompl1kl_adj_inl_some_inr] at ha1 ha2
      have hj12 := pathGraph_adj.mp ((seedCompl1kl_adj_inr_inr j₁ j₂).mp h12)
      rw [show p = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega)] at hTeq
      have hstep : ∀ x y : Fin (l - 2), x.1 + 1 = y.1 →
          seedCompl1klBTri hk hl ⟨x.1 + 1, by omega⟩ =
            {Sum.inl (some ⟨1, by omega⟩), Sum.inr x, Sum.inr y} := by
        intro x y hxy; rw [show y = ⟨x.1 + 1, by omega⟩ from Fin.ext hxy.symm]
        simp only [seedCompl1klBTri]
        rw [seedCompl1klFanPath_mid hk hl x,
          show (⟨x.1 + 1 + 1, by omega⟩ : Fin l) =
            ⟨(⟨x.1 + 1, by omega⟩ : Fin (l - 2)).1 + 1, by omega⟩ from rfl,
          seedCompl1klFanPath_mid hk hl ⟨x.1 + 1, by omega⟩]
      rcases hj12 with h | h
      · exact ⟨⟨j₁.1 + 1, by omega⟩, (hstep j₁ j₂ h).trans hTeq.symm⟩
      · exact ⟨⟨j₂.1 + 1, by omega⟩,
          (hstep j₂ j₁ h).trans (by rw [hTeq]; ext u; simp; tauto)⟩
  · exfalso
    refine pathGraph_cliqueFree_three (l - 2) R ⟨fun a ha b hb hab ↦ ?_, hR3⟩
    exact (seedCompl1kl_adj_inr_inr a b).mp (hT.prop (Finset.mem_preimage.mp ha)
      (Finset.mem_preimage.mp hb) (fun h ↦ hab (Sum.inr.inj h)))

/-- Lemma 5.6 (`lem:c:thet1kl`): for $3 \le k \le \ell$, the complement seed graph of Construction
5.5 satisfies $\mathscr{I}(G) \cong \mathscr{A}(G) \cong \Theta\langle 1, k, \ell\rangle$. -/
theorem lem_c_thet1kl {k l : ℕ} (hk : 3 ≤ k) (hkl : k ≤ l) :
    Nonempty (iGraph (seedCompl1kl k l)ᶜ ≃g theta3 1 k l) ∧
      Nonempty (alphaGraph (seedCompl1kl k l)ᶜ ≃g theta3 1 k l) := by
  have hl : 3 ≤ l := by omega
  have : NeZero (k + 1) := ⟨by omega⟩
  have : Nonempty (Fin 2 ⊕ Σ e : Fin 3, Fin ((![1, k, l] : Fin 3 → ℕ) e - 1)) := ⟨Sum.inl 0⟩
  let wTri := seedCompl1klWTri k l
  let bTri := seedCompl1klBTri hk hl
  let idx : (Fin 2 ⊕ Σ e : Fin 3, Fin ((![1, k, l] : Fin 3 → ℕ) e - 1)) →
      Fin (k + 1) ⊕ Fin (l - 1) := fun u ↦
    match u with
    | Sum.inl 0 => Sum.inl ⟨0, by omega⟩
    | Sum.inl 1 => Sum.inl ⟨1, by omega⟩
    | Sum.inr ⟨0, i⟩ => Fin.elim0 i
    | Sum.inr ⟨1, i⟩ => Sum.inl ⟨k - i.1, by omega⟩
    | Sum.inr ⟨2, j⟩ => Sum.inr j
  let f := Sum.elim wTri bTri ∘ idx
  have hne_succ : ∀ r : Fin (k + 1), r ≠ r + 1 := fun r h ↦ by
    have := (fin_eq_add_one_iff (by omega)).mp h; omega
  have hwTri_inj : Function.Injective wTri := by
    intro r s hrs
    have hr : Sum.inl (some r) ∈ wTri s := hrs ▸ by simp [wTri, seedCompl1klWTri]
    have hr1 : Sum.inl (some (r + 1)) ∈ wTri s := hrs ▸ by simp [wTri, seedCompl1klWTri]
    simp only [wTri, seedCompl1klWTri, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      Option.some.injEq, reduceCtorEq, false_or] at hr hr1
    rcases hr with rfl | h1
    · rfl
    · rw [fin_eq_add_one_iff (by omega)] at h1
      rcases hr1 with h2 | h2
      · rw [eq_comm, fin_eq_add_one_iff (by omega)] at h2; omega
      · have h3 := (fin_eq_add_one_iff (by omega)).mp (rfl : r + 1 = r + 1)
        have h4 := (fin_eq_add_one_iff (by omega)).mp h2; omega
  have hbTri_inj : Function.Injective bTri := by
    intro a b hab
    have h1 : seedCompl1klFanPath hk hl ⟨a.1, by omega⟩ ∈ bTri b :=
      hab ▸ by simp [bTri, seedCompl1klBTri]
    have h2 : seedCompl1klFanPath hk hl ⟨a.1 + 1, by omega⟩ ∈ bTri b :=
      hab ▸ by simp [bTri, seedCompl1klBTri]
    simp only [bTri, seedCompl1klBTri, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h | h | h
    · exact (seedCompl1klFanPath_ne_w2 hk hl _ h).elim
    · exact Fin.ext (Fin.mk.inj (seedCompl1klFanPath_injective hk hl h))
    · have e1 := Fin.mk.inj (seedCompl1klFanPath_injective hk hl h)
      rcases h2 with h2 | h2 | h2
      · exact (seedCompl1klFanPath_ne_w2 hk hl _ h2).elim
      · have e2 := Fin.mk.inj (seedCompl1klFanPath_injective hk hl h2); omega
      · have e2 := Fin.mk.inj (seedCompl1klFanPath_injective hk hl h2); omega
  have hidx_inj : Function.Injective idx := by
    intro u v huv
    rcases u with u | ⟨e₁, i₁⟩ <;> rcases v with v | ⟨e₂, i₂⟩
    · fin_cases u <;> fin_cases v <;> simp [idx] at huv ⊢
    · fin_cases u <;> fin_cases e₂ <;>
        first
        | exact Fin.elim0 i₂
        | (have : i₂.1 < k - 1 := i₂.2; simp [idx] at huv; omega)
        | simp [idx] at huv
    · fin_cases e₁ <;> fin_cases v <;>
        first
        | exact Fin.elim0 i₁
        | (have : i₁.1 < k - 1 := i₁.2; simp [idx] at huv; omega)
        | simp [idx] at huv
    · fin_cases e₁ <;> fin_cases e₂ <;>
        first
        | exact Fin.elim0 i₁
        | exact Fin.elim0 i₂
        | (simp [idx] at huv; done)
        | (have : i₁.1 < k - 1 := i₁.2; have : i₂.1 < k - 1 := i₂.2; simp [idx] at huv;
           exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))))
        | (simp only [idx] at huv; exact congrArg Sum.inr
            (Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg Fin.val (Sum.inr.inj huv))))))
  have hnone_not_b : ∀ j : Fin (l - 1), Sum.inl none ∉ bTri j := fun j ↦ by
    simp only [bTri, seedCompl1klBTri, Finset.mem_insert, Finset.mem_singleton, seedCompl1klFanPath]
    split_ifs <;> simp
  have helim_inj : Function.Injective (Sum.elim wTri bTri) := by
    rintro (r | a) (s | b) h
    · exact congrArg Sum.inl (hwTri_inj h)
    · have h' : wTri r = bTri b := h
      exact (hnone_not_b b (h' ▸ by simp [wTri, seedCompl1klWTri])).elim
    · have h' : bTri a = wTri s := h
      exact (hnone_not_b a (h'.symm ▸ by simp [wTri, seedCompl1klWTri])).elim
    · exact congrArg Sum.inr (hbTri_inj h)
  let φ : (Fin 2 ⊕ Σ e : Fin 3, Fin ((![1, k, l] : Fin 3 → ℕ) e - 1)) ↪
      Finset (Option (Fin (k + 1)) ⊕ Fin (l - 2)) := ⟨f, helim_inj.comp hidx_inj⟩
  have hwCard : ∀ r : Fin (k + 1), (wTri r).card = 3 := fun r ↦
    card_triple_eq_three (fun h ↦ by cases Sum.inl.inj h) (fun h ↦ by cases Sum.inl.inj h)
      (fun h ↦ hne_succ r (Option.some.inj (Sum.inl.inj h)))
  have hbCard : ∀ j : Fin (l - 1), (bTri j).card = 3 := fun j ↦
    card_triple_eq_three (seedCompl1klFanPath_ne_w2 hk hl _).symm
      (seedCompl1klFanPath_ne_w2 hk hl _).symm
      (fun h ↦ by have := Fin.mk.inj (seedCompl1klFanPath_injective hk hl h); omega)
  have hcard : ∀ u, (φ u).card = 3 := fun u ↦ by
    cases h : idx u with | inl r => simp [φ, f, h, hwCard] | inr j => simp [φ, f, h, hbCard]
  have hk4 : (seedCompl1kl k l).CliqueFree 4 := seedCompl1kl_cliqueFree_four hk
  have hwClique : ∀ r : Fin (k + 1), (seedCompl1kl k l).IsClique (wTri r : Set _) := fun r ↦
    isClique_triple_iff.mpr ⟨fun _ ↦ wheelGraph_adj_none_some (k + 1) r,
      fun _ ↦ wheelGraph_adj_none_some (k + 1) (r + 1),
      fun _ ↦ (wheelGraph_adj_some_some (k + 1) r (r + 1)).mpr
        (TauCeti.cycleGraph_adj_add_one (by omega) r)⟩
  have hbClique : ∀ j : Fin (l - 1), (seedCompl1kl k l).IsClique (bTri j : Set _) := fun j ↦
    isClique_triple_iff.mpr ⟨fun _ ↦ seedCompl1klFanPath_adj_w2 hk hl _,
      fun _ ↦ seedCompl1klFanPath_adj_w2 hk hl _,
      fun _ ↦ seedCompl1klFanPath_adj_succ hk hl j⟩
  have hmax : ∀ u, Maximal (seedCompl1kl k l).IsClique (φ u : Set _) := fun u ↦
    maximal_isClique_of_card_three_of_cliqueFree_four hk4 (by
      cases h : idx u with
      | inl r => simpa [φ, f, h] using hwClique r
      | inr j => simpa [φ, f, h] using hbClique j) (hcard u)
  have hw_in_range : ∀ r : Fin (k + 1), ∃ u, φ u = wTri r := fun r ↦ by
    by_cases h0 : r.1 = 0
    · exact ⟨Sum.inl 0, congrArg wTri (Fin.ext (by dsimp; omega))⟩
    · by_cases h1 : r.1 = 1
      · exact ⟨Sum.inl 1, congrArg wTri (Fin.ext (by dsimp; omega))⟩
      · exact ⟨Sum.inr ⟨1, ⟨k - r.1, by change k - r.1 < k - 1; omega⟩⟩,
          congrArg wTri (Fin.ext (by dsimp; omega))⟩
  have hcomp : ∀ T : Finset (Option (Fin (k + 1)) ⊕ Fin (l - 2)),
      Maximal (seedCompl1kl k l).IsClique (T : Set _) → T.card ≤ 3 → ∃ u, φ u = T := by
    intro T hT hTle
    rcases seedCompl1kl_maximal_triangle_eq hk hl hT hTle with ⟨r, hr⟩ | ⟨j, hj⟩
    · obtain ⟨u, hu⟩ := hw_in_range r; exact ⟨u, hu.trans hr⟩
    · exact ⟨Sum.inr ⟨2, j⟩, hj⟩
  have hwTri_inter_iff : ∀ r s : Fin (k + 1),
      (wTri r ∩ wTri s).card = 2 ↔ (cycleGraph (k + 1)).Adj r s := by
    intro r s; simp only [wTri, seedCompl1klWTri]
    rw [card_inter_apex_triple_eq_two (fun h ↦ by cases Sum.inl.inj h)
      (fun h ↦ by cases Sum.inl.inj h) (fun h ↦ hne_succ r (Option.some.inj (Sum.inl.inj h)))
      (fun h ↦ by cases Sum.inl.inj h) (fun h ↦ by cases Sum.inl.inj h)
      (fun h ↦ hne_succ s (Option.some.inj (Sum.inl.inj h))),
      cycleGraph_adj_iff_add_one (by omega)]
    simp only [ne_eq, Sum.inl.injEq, Option.some.injEq]
    exact fin_cycle_adj_of_pair (by omega) r s
  have hbTri_inter_iff : ∀ a b : Fin (l - 1),
      (bTri a ∩ bTri b).card = 2 ↔ (pathGraph (l - 1)).Adj a b := by
    intro a b; simp only [bTri, seedCompl1klBTri]
    rw [card_inter_apex_triple_eq_two
      (seedCompl1klFanPath_ne_w2 hk hl _).symm (seedCompl1klFanPath_ne_w2 hk hl _).symm
      (fun h ↦ by have := Fin.mk.inj (seedCompl1klFanPath_injective hk hl h); omega)
      (seedCompl1klFanPath_ne_w2 hk hl _).symm (seedCompl1klFanPath_ne_w2 hk hl _).symm
      (fun h ↦ by have := Fin.mk.inj (seedCompl1klFanPath_injective hk hl h); omega),
      pathGraph_adj]
    simp only [ne_eq, (seedCompl1klFanPath_injective hk hl).eq_iff, Fin.mk.injEq]; omega
  have hwb_inter_iff : ∀ (r : Fin (k + 1)) (j : Fin (l - 1)),
      (wTri r ∩ bTri j).card = 2 ↔ (r.1 = 0 ∧ j.1 = 0) ∨ (r.1 = 1 ∧ j.1 + 1 = l - 1) := by
    intro r j
    have hsub : wTri r ∩ bTri j ⊆ {Sum.inl (some r), Sum.inl (some (r + 1))} := by
      intro x hx; rcases Finset.mem_inter.mp hx with ⟨hxw, hxb⟩
      simp only [wTri, seedCompl1klWTri, Finset.mem_insert, Finset.mem_singleton] at hxw
      rcases hxw with rfl | rfl | rfl
      · exact (hnone_not_b j hxb).elim
      · simp
      · simp
    have hpair_card : ({Sum.inl (some r), Sum.inl (some (r + 1))} :
        Finset (Option (Fin (k + 1)) ⊕ Fin (l - 2))).card = 2 :=
      Finset.card_pair (fun h ↦ hne_succ r (Option.some.inj (Sum.inl.inj h)))
    have hiff : (wTri r ∩ bTri j).card = 2 ↔
        Sum.inl (some r) ∈ bTri j ∧ Sum.inl (some (r + 1)) ∈ bTri j := by
      refine ⟨fun h2 ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hpair_card, h2])
        have h1 : Sum.inl (some r) ∈ wTri r ∩ bTri j := by rw [heq]; simp
        have h2' : Sum.inl (some (r + 1)) ∈ wTri r ∩ bTri j := by rw [heq]; simp
        exact ⟨(Finset.mem_inter.mp h1).2, (Finset.mem_inter.mp h2').2⟩
      · have heq : wTri r ∩ bTri j = {Sum.inl (some r), Sum.inl (some (r + 1))} :=
          Finset.Subset.antisymm hsub (fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;>
              exact Finset.mem_inter.mpr ⟨by simp [wTri, seedCompl1klWTri], ‹_›⟩)
        rw [heq, hpair_card]
    rw [hiff]
    have hmem_b : ∀ s : Fin (k + 1), Sum.inl (some s) ∈ bTri j ↔
        s.1 = 1 ∨ (s.1 = 0 ∧ j.1 = 0) ∨ (s.1 = 2 ∧ j.1 + 1 = l - 1) := fun s ↦ by
      have hj : j.1 < l - 1 := j.2
      simp only [bTri, seedCompl1klBTri, Finset.mem_insert, Finset.mem_singleton,
        seedCompl1klFanPath]
      split_ifs <;> simp only [Sum.inl.injEq, Option.some.injEq, false_or,
        or_false, Fin.ext_iff] <;> grind
    rw [hmem_b r, hmem_b (r + 1)]
    have hr1 := (fin_eq_add_one_iff (by omega)).mp (rfl : r + 1 = r + 1)
    omega
  have hadj_inl_inr : ∀ (u : Fin 2) (q : Σ e : Fin 3, Fin ((![1, k, l] : Fin 3 → ℕ) e - 1)),
      (theta3 1 k l).Adj (Sum.inl u) (Sum.inr q) ↔ (φ (Sum.inl u) ∩ φ (Sum.inr q)).card = 2 := by
    intro u ⟨e, i⟩; rw [thetaGraph_adj_inl_inr]
    fin_cases u <;> fin_cases e
    · exact Fin.elim0 i
    · have : i.1 < k - 1 := i.2
      rw [show φ (Sum.inl _) = wTri ⟨0, by omega⟩ from rfl,
        show φ (Sum.inr ⟨_, i⟩) = wTri ⟨k - i.1, by omega⟩ from rfl,
        hwTri_inter_iff, cycleGraph_adj_iff_add_one (by omega),
        fin_eq_add_one_iff (by omega), fin_eq_add_one_iff (by omega)]
      change (0 = 0 ∧ i.1 = 0) ∨ (0 = 1 ∧ i.1 + 1 = k - 1) ↔ _; dsimp; omega
    · have : i.1 < l - 1 := i.2
      rw [show φ (Sum.inl _) = wTri ⟨0, by omega⟩ from rfl,
        show φ (Sum.inr ⟨_, i⟩) = bTri ⟨i.1, i.2⟩ from rfl, hwb_inter_iff]
      change (0 = 0 ∧ i.1 = 0) ∨ (0 = 1 ∧ i.1 + 1 = l - 1) ↔ _; dsimp; omega
    · exact Fin.elim0 i
    · have : i.1 < k - 1 := i.2
      rw [show φ (Sum.inl _) = wTri ⟨1, by omega⟩ from rfl,
        show φ (Sum.inr ⟨_, i⟩) = wTri ⟨k - i.1, by omega⟩ from rfl,
        hwTri_inter_iff, cycleGraph_adj_iff_add_one (by omega),
        fin_eq_add_one_iff (by omega), fin_eq_add_one_iff (by omega)]
      change ((1 : Fin 2) = 0 ∧ i.1 = 0) ∨ ((1 : Fin 2) = 1 ∧ i.1 + 1 = k - 1) ↔ _
      simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, false_and, true_and, false_or,
        and_false, or_false]
      dsimp
      exact ⟨fun h ↦ Or.inl (Or.inl (by omega)), by rintro ((h | ⟨h, _⟩) | h) <;> omega⟩
    · have : i.1 < l - 1 := i.2
      rw [show φ (Sum.inl _) = wTri ⟨1, by omega⟩ from rfl,
        show φ (Sum.inr ⟨_, i⟩) = bTri ⟨i.1, i.2⟩ from rfl, hwb_inter_iff]
      change ((1 : Fin 2) = 0 ∧ i.1 = 0) ∨ ((1 : Fin 2) = 1 ∧ i.1 + 1 = l - 1) ↔ _
      simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, false_and, true_and, false_or]
  have hadj : ∀ u v, (theta3 1 k l).Adj u v ↔ (φ u ∩ φ v).card = 2 := by
    intro u v
    rcases u with u | ⟨e₁, i₁⟩ <;> rcases v with v | ⟨e₂, i₂⟩
    · rw [thetaGraph_adj_inl_inl]
      fin_cases u <;> fin_cases v
      · simp [φ, f, idx, hwCard]
      · rw [show φ (Sum.inl _) = wTri ⟨0, by omega⟩ from rfl,
          show φ (Sum.inl _) = wTri ⟨1, by omega⟩ from rfl,
          hwTri_inter_iff, cycleGraph_adj_iff_add_one (by omega)]
        exact ⟨fun _ ↦ Or.inl ((fin_eq_add_one_iff (by omega)).mpr (Or.inl rfl)),
          fun _ ↦ ⟨by decide, ⟨0, rfl⟩⟩⟩
      · rw [show φ (Sum.inl _) = wTri ⟨1, by omega⟩ from rfl,
          show φ (Sum.inl _) = wTri ⟨0, by omega⟩ from rfl,
          hwTri_inter_iff, cycleGraph_adj_iff_add_one (by omega)]
        exact ⟨fun _ ↦ Or.inr ((fin_eq_add_one_iff (by omega)).mpr (Or.inl rfl)),
          fun _ ↦ ⟨by decide, ⟨0, rfl⟩⟩⟩
      · simp [φ, f, idx, hwCard]
    · exact hadj_inl_inr u ⟨e₂, i₂⟩
    · rw [SimpleGraph.adj_comm, Finset.inter_comm]; exact hadj_inl_inr v ⟨e₁, i₁⟩
    · rw [thetaGraph_adj_inr_inr]
      fin_cases e₁ <;> fin_cases e₂ <;> try (first | exact Fin.elim0 i₁ | exact Fin.elim0 i₂)
      · have : i₁.1 < k - 1 := i₁.2; have : i₂.1 < k - 1 := i₂.2
        rw [show φ (Sum.inr ⟨_, i₁⟩) = wTri ⟨k - i₁.1, by omega⟩ from rfl,
          show φ (Sum.inr ⟨_, i₂⟩) = wTri ⟨k - i₂.1, by omega⟩ from rfl,
          hwTri_inter_iff, cycleGraph_adj_iff_add_one (by omega),
          fin_eq_add_one_iff (by omega), fin_eq_add_one_iff (by omega)]
        simp only [true_and]; dsimp; omega
      · have : i₁.1 < k - 1 := i₁.2; have : i₂.1 < l - 1 := i₂.2
        rw [show φ (Sum.inr ⟨_, i₁⟩) = wTri ⟨k - i₁.1, by omega⟩ from rfl,
          show φ (Sum.inr ⟨_, i₂⟩) = bTri ⟨i₂.1, i₂.2⟩ from rfl, hwb_inter_iff]
        change ((1 : Fin 3) = 2 ∧ _) ↔ _
        simp only [Fin.reduceEq, false_and, false_iff]; dsimp; omega
      · have : i₁.1 < l - 1 := i₁.2; have : i₂.1 < k - 1 := i₂.2
        rw [show φ (Sum.inr ⟨_, i₁⟩) = bTri ⟨i₁.1, i₁.2⟩ from rfl,
          show φ (Sum.inr ⟨_, i₂⟩) = wTri ⟨k - i₂.1, by omega⟩ from rfl,
          Finset.inter_comm, hwb_inter_iff]
        change ((2 : Fin 3) = 1 ∧ _) ↔ _
        simp only [Fin.reduceEq, false_and, false_iff]; dsimp; omega
      · rw [show φ (Sum.inr ⟨_, i₁⟩) = bTri ⟨i₁.1, i₁.2⟩ from rfl,
          show φ (Sum.inr ⟨_, i₂⟩) = bTri ⟨i₂.1, i₂.2⟩ from rfl,
          hbTri_inter_iff, pathGraph_adj]; simp only [true_and]
  exact ⟨⟨(iGraphComplIsoOfMaxTriangles (seedCompl1kl k l) (theta3 1 k l) φ hmax hcard hcomp
      hadj).symm⟩,
    ⟨(alphaGraphComplIsoOfMaxTriangles (seedCompl1kl k l) (theta3 1 k l) φ hmax hcard hcomp
      hadj hk4).symm⟩⟩

/-- Corollary of Lemma 5.6: $\Theta\langle 1, k, \ell\rangle$ is an $i$-graph for
$3 \le k \le \ell$. -/
theorem isIGraph_theta3_one_of_three_le {k l : ℕ} (hk : 3 ≤ k) (hkl : k ≤ l) :
    IsIGraph (theta3 1 k l) :=
  let ⟨⟨e⟩, _⟩ := lem_c_thet1kl hk hkl; isIGraph_of_finite_seed (seedCompl1kl k l)ᶜ e.symm

/-- Corollary of Lemma 5.6: $\Theta\langle 1, k, \ell\rangle$ is an $\alpha$-graph for
$3 \le k \le \ell$. -/
theorem isAlphaGraph_theta3_one_of_three_le {k l : ℕ} (hk : 3 ≤ k) (hkl : k ≤ l) :
    IsAlphaGraph (theta3 1 k l) :=
  let ⟨_, ⟨e⟩⟩ := lem_c_thet1kl hk hkl; isAlphaGraph_of_finite_seed (seedCompl1kl k l)ᶜ e.symm

end

end Papers.arxiv_2305_17814
