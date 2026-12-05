module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi V, M S Sunitha, "k-Power Graphs of
   Finite Groups", arXiv:2301.10425 (v1), https://arxiv.org/abs/2301.10425v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10425.Cyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Component Classification and Even–Odd Decompositions of Cyclic $k$-Power Graphs

This module formalizes the second half of Section 3 of Swathi V V and M S Sunitha,
*"$k$-Power Graphs of Finite Groups"* (`arXiv:2301.10425v1`), under standard Lean axioms
(Section 3, Proposition 14, Theorem 15 repair and counterexample/refutation, and Theorem 16).
Linear congruences, vertex degrees, prime-divisor connectedness, and coprime cycle-component
counts reside in `Papers.arxiv_2301_10425.Cyclic`, and directed $k$-power graphs and the
Shifting Chair Problem reside in `Papers.arxiv_2301_10425.Application`:

1. **Component classification (`connectedComponent_cyclicKPowerGraph_of_coprime`,
   `forall_connectedComponent_cyclicKPowerGraph_iff`)**: when `Nat.Coprime n k` (`n ≠ 0`), every
   connected component of `cyclicKPowerGraph n k` is isomorphic to an isolated vertex
   (`⊥ : SimpleGraph (Fin 1)`), `SimpleGraph.completeGraph (Fin 2)`, or `SimpleGraph.cycleGraph m`
   with `3 ≤ m` (Proposition 14). More generally, for any `n ≠ 0` and `k : ℕ`, every connected
   component has one of these three types if and only if
   `Nat.Coprime n k ∨ (Nat.gcd n k = 2 ∧ k ^ 2 ≡ k [MOD n])` (repaired Theorem 15), together with
   the explicit counterexample `counterexample_connectedComponent_cyclicKPowerGraph_six_four` at
   `n = 6, k = 4` and the formal refutation
   `not_forall_connectedComponent_cyclicKPowerGraph_iff_coprime` of the printed biconditional.
2. **Even–odd decompositions (`cyclicKPowerGraphHalfIso`, `cyclicKPowerGraphHalfAddOneIso`)**:
   when `Even n` and `Odd (n / 2)`, `cyclicKPowerGraph n (n / 2)` is isomorphic to
   `2 K_{1, n / 2 - 1}` (built via two disjoint star graphs `SimpleGraph.starGraph 0`) and
   `cyclicKPowerGraph n (n / 2 + 1)` is isomorphic to `(n / 2) P_2` (Theorem 16), illustrated
   on `ZMod 6` by `cyclicKPowerGraph_six_parity_benchmark`.

## Main declarations (in `Papers.arxiv_2301_10425`)

- `connectedComponent_cyclicKPowerGraph_of_coprime`,
  `forall_connectedComponent_cyclicKPowerGraph_iff`,
  `counterexample_connectedComponent_cyclicKPowerGraph_six_four`,
  `not_forall_connectedComponent_cyclicKPowerGraph_iff_coprime`
- `cyclicKPowerGraphHalfStarEquiv`, `cyclicKPowerGraphHalfStarEquiv_symm_inl`,
  `cyclicKPowerGraphHalfStarEquiv_symm_inr`, `cyclicKPowerGraphHalfIsoStar`,
  `starGraphZeroIsoCompleteBipartite`, `cyclicKPowerGraphHalfIso`,
  `cyclicKPowerGraphHalfAddOneEquiv`, `cyclicKPowerGraphHalfAddOneEquiv_symm_zero`,
  `cyclicKPowerGraphHalfAddOneEquiv_symm_one`, `cyclicKPowerGraphHalfAddOneIso`,
  `cyclicKPowerGraph_six_parity_benchmark`

## Source correspondence

- `main.tex`:
  - Section 3, Proposition 14 (`lines 477–479`):
    `connectedComponent_cyclicKPowerGraph_of_coprime`.
  - Section 3, Theorem 15 (`lines 482–488`):
    `forall_connectedComponent_cyclicKPowerGraph_iff`,
    `counterexample_connectedComponent_cyclicKPowerGraph_six_four`, and
    `not_forall_connectedComponent_cyclicKPowerGraph_iff_coprime`.
  - Section 3, Theorem 16 (`lines 490–498`):
    `cyclicKPowerGraphHalfStarEquiv`, `cyclicKPowerGraphHalfStarEquiv_symm_inl`,
    `cyclicKPowerGraphHalfStarEquiv_symm_inr`, `cyclicKPowerGraphHalfIsoStar`,
    `starGraphZeroIsoCompleteBipartite`, `cyclicKPowerGraphHalfIso`,
    `cyclicKPowerGraphHalfAddOneEquiv`, `cyclicKPowerGraphHalfAddOneEquiv_symm_zero`,
    `cyclicKPowerGraphHalfAddOneEquiv_symm_one`, `cyclicKPowerGraphHalfAddOneIso`, and
    `cyclicKPowerGraph_six_parity_benchmark`.

## Formalization Notes

1. `main.tex` (`arXiv:2301.10425v1`), Section 3, Theorem 15
   (`lines 482–488`): the printed necessity proof assumes $\gcd(n, k) = d > 1$, counts the $d$
   solutions to $k x \equiv k \pmod n$, and concludes $\deg(k) \ge 2$. When $k^2 \equiv k \pmod n$,
   $x = k$ is itself one of those $d$ solutions (and induces no self-loop in the simple graph), so
   $\deg(k) = d - 1$. In particular, when $\gcd(n, k) = 2$ and $k^2 \equiv k \pmod n$, every
   connected component is isomorphic to $K_2$ (as seen in Theorem 16 for $k = n / 2 + 1$ with
   $n$ even and $n / 2$ odd). Counterexample under standing assumptions ($2 \le n$,
   $2 \le k \le n$): $n = 6$, $k = 4$
   (`counterexample_connectedComponent_cyclicKPowerGraph_six_four`), yielding the formal
   refutation `not_forall_connectedComponent_cyclicKPowerGraph_iff_coprime` and the sharp
   characterization `forall_connectedComponent_cyclicKPowerGraph_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2301_10425

open Finset

section ClassificationAndParity

/-- When `Nat.Coprime n k` (`n ≠ 0`), every connected component of `cyclicKPowerGraph n k` is
isomorphic to an isolated vertex (`⊥ : SimpleGraph (Fin 1)`), the complete graph
`SimpleGraph.completeGraph (Fin 2)`, or a cycle graph `cycleGraph m` with `3 ≤ m`. -/
theorem connectedComponent_cyclicKPowerGraph_of_coprime {n k : ℕ} [NeZero n]
    (hcop : Nat.Coprime n k) (C : (cyclicKPowerGraph n k).ConnectedComponent) :
    Nonempty (C.toSimpleGraph ≃g (⊥ : SimpleGraph (Fin 1))) ∨
      Nonempty (C.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 2)) ∨
      ∃ m : ℕ, 3 ≤ m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph m) := by
  obtain ⟨x, rfl⟩ := C.exists_rep
  obtain ⟨m, hm_eq⟩ : ∃ m, m = mulOrderMod (addOrderOf x) k := ⟨_, rfl⟩
  have hiso : ((cyclicKPowerGraph n k).connectedComponentMk x).toSimpleGraph ≃g
      SimpleGraph.cycleGraph m :=
    hm_eq ▸ connectedComponent_cyclicKPowerGraph_iso_cycleGraph hcop x
  rcases Nat.lt_trichotomy m 2 with hm_lt | rfl | hm_gt
  · have hm_pos : 0 < m :=
      hm_eq ▸ mulOrderMod_pos (hcop.symm.coprime_dvd_right (addOrderOf_dvd_mod x))
    obtain rfl : m = 1 := by omega
    let e1 : SimpleGraph.cycleGraph 1 ≃g (⊥ : SimpleGraph (Fin 1)) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := by intro a b; simp [SimpleGraph.cycleGraph_one_eq_bot] }
    exact .inl ⟨hiso.trans e1⟩
  · let e2 : SimpleGraph.cycleGraph 2 ≃g SimpleGraph.completeGraph (Fin 2) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := by intro a b; simp [SimpleGraph.cycleGraph_two_eq_top] }
    exact .inr (.inl ⟨hiso.trans e2⟩)
  · exact .inr (.inr ⟨m, hm_gt, ⟨hiso⟩⟩)

private lemma degree_of_component_classification {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : G.ConnectedComponent}
    (hclass : Nonempty (C.toSimpleGraph ≃g (⊥ : SimpleGraph (Fin 1))) ∨
      Nonempty (C.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 2)) ∨
      ∃ m : ℕ, 3 ≤ m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph m))
    {v : V} (hv : v ∈ C) :
    (G.degree v = 0 ∧ Nonempty (C.toSimpleGraph ≃g (⊥ : SimpleGraph (Fin 1)))) ∨
      (G.degree v = 1 ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 2))) ∨
      (G.degree v = 2 ∧
        ∃ m : ℕ, 3 ≤ m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph m)) := by
  classical
  have hncard : (G.neighborSet v).ncard = (C.toSimpleGraph.neighborSet ⟨v, hv⟩).ncard := by
    let eqv : C.toSimpleGraph.neighborSet ⟨v, hv⟩ ≃ G.neighborSet v :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨w.1, (C.toSimpleGraph_adj hv w.2).mp hw⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨⟨w, C.mem_supp_of_adj_mem_supp hv hw⟩,
          (C.toSimpleGraph_adj hv _).mpr hw⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact (Nat.card_congr eqv).symm
  have hdegC : ∀ {W : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
      (e : C.toSimpleGraph ≃g H), G.degree v = H.degree (e ⟨v, hv⟩) := by
    intro W _ H _ e
    rw [← SimpleGraph.ncard_neighborSet, hncard, ← SimpleGraph.ncard_neighborSet]
    let eqvN : C.toSimpleGraph.neighborSet ⟨v, hv⟩ ≃ H.neighborSet (e ⟨v, hv⟩) :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨e w, e.map_rel_iff.mpr hw⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
          rw [SimpleGraph.mem_neighborSet, ← e.map_rel_iff, e.apply_symm_apply]
          exact hw⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _) }
    exact Nat.card_congr eqvN
  rcases hclass with h1 | h2 | ⟨m, hm, h3⟩
  · obtain ⟨e⟩ := h1
    exact .inl ⟨by rw [hdegC e]; simp, ⟨e⟩⟩
  · obtain ⟨e⟩ := h2
    have hK2_deg : ∀ z : Fin 2, (SimpleGraph.completeGraph (Fin 2)).degree z = 1 := by
      intro z; fin_cases z <;> decide
    exact .inr (.inl ⟨by rw [hdegC e, hK2_deg], ⟨e⟩⟩)
  · obtain ⟨e⟩ := h3
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact .inr (.inr ⟨by rw [hdegC e]; exact SimpleGraph.cycleGraph_degree_three_le,
      m' + 3, hm, ⟨e⟩⟩)

private lemma forall_connectedComponent_iso_completeGraph_two_of_forall_existsUnique_adj
    {V : Type*} (G : SimpleGraph V) (huniq : ∀ a : V, ∃! b : V, G.Adj a b)
    (C : G.ConnectedComponent) :
    Nonempty (C.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 2)) := by
  classical
  obtain ⟨a, rfl⟩ := C.exists_rep
  obtain ⟨b, hab, hb_uniq⟩ := huniq a
  obtain ⟨a', hba', ha'_uniq⟩ := huniq b
  have ha'_eq : a' = a := (ha'_uniq a hab.symm).symm
  have hba : G.Adj b a := ha'_eq ▸ hba'
  have hwalk_sub : ∀ {u v : V}, G.Walk u v → u = a ∨ u = b → v = a ∨ v = b := by
    intro u v w hu
    induction w with
    | nil => exact hu
    | @cons u₁ u₂ v' hu₁₂ _ ih =>
      exact ih (hu.elim (fun h ↦ .inr (hb_uniq u₂ (h ▸ hu₁₂)))
        (fun h ↦ .inl (ha'_eq ▸ ha'_uniq u₂ (h ▸ hu₁₂))))
  have ha_mem : a ∈ (G.connectedComponentMk a).supp :=
    SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have hb_mem : b ∈ (G.connectedComponentMk a).supp :=
    (G.connectedComponentMk a).mem_supp_of_adj_mem_supp ha_mem hab
  have hsupp_sub : ∀ x ∈ (G.connectedComponentMk a).supp, x = a ∨ x = b := by
    intro x hx
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hx
    obtain ⟨w⟩ := hx.symm
    exact hwalk_sub w (.inl rfl)
  let toFun : Fin 2 → G.connectedComponentMk a := fun i ↦
    if i = 0 then ⟨a, ha_mem⟩ else ⟨b, hb_mem⟩
  let invFun : G.connectedComponentMk a → Fin 2 := fun x ↦ if x.1 = a then 0 else 1
  have hne : a ≠ b := hab.ne
  let eqv : Fin 2 ≃ G.connectedComponentMk a :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun i ↦ by fin_cases i <;> simp [toFun, invFun, hne.symm]
      right_inv := by
        rintro ⟨x, hx⟩
        rcases hsupp_sub x hx with rfl | rfl <;>
          exact Subtype.ext (by simp [toFun, invFun, hne.symm]) }
  refine ⟨SimpleGraph.Iso.symm
    { toEquiv := eqv
      map_rel_iff' := by
        intro i j
        fin_cases i <;> fin_cases j
        · simp [eqv, toFun]
        · change (G.connectedComponentMk a).toSimpleGraph.Adj ⟨a, ha_mem⟩ ⟨b, hb_mem⟩ ↔
            (SimpleGraph.completeGraph (Fin 2)).Adj 0 1
          rw [(G.connectedComponentMk a).toSimpleGraph_adj ha_mem hb_mem]
          exact ⟨fun _ ↦ by decide, fun _ ↦ hab⟩
        · change (G.connectedComponentMk a).toSimpleGraph.Adj ⟨b, hb_mem⟩ ⟨a, ha_mem⟩ ↔
            (SimpleGraph.completeGraph (Fin 2)).Adj 1 0
          rw [(G.connectedComponentMk a).toSimpleGraph_adj hb_mem ha_mem]
          exact ⟨fun _ ↦ by decide, fun _ ↦ hba⟩
        · simp [eqv, toFun] }⟩

private lemma forall_connectedComponent_iso_completeGraph_two_of_gcd_two_of_sq_modEq {n k : ℕ}
    [NeZero n] (hgcd : Nat.gcd n k = 2) (hsq : k ^ 2 ≡ k [MOD n])
    (C : (cyclicKPowerGraph n k).ConnectedComponent) :
    Nonempty (C.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 2)) := by
  classical
  have hsq_cast : ((k ^ 2 : ℕ) : ZMod n) = (k : ZMod n) :=
    (ZMod.natCast_eq_natCast_iff (k ^ 2) k n).mpr hsq
  have hk_idem : ∀ x : ZMod n, k • (k • x) = k • x := fun x ↦ by
    rw [← mul_nsmul, ← sq, nsmul_eq_mul, nsmul_eq_mul, hsq_cast]
  refine forall_connectedComponent_iso_completeGraph_two_of_forall_existsUnique_adj
    (cyclicKPowerGraph n k) (fun a ↦ ?_) C
  by_cases hka : k • a = a
  · have hdvd : Nat.gcd n k ∣ a.val := exists_nsmul_eq_zmod_iff.mp ⟨a, hka⟩
    have hcard : #{x : ZMod n | k • x = a} = 2 := by
      rw [card_filter_nsmul_eq, ite_eq_left hdvd, hgcd]
    have ha_mem : a ∈ (Finset.univ.filter fun x : ZMod n ↦ k • x = a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hka⟩
    have herase_card : #((Finset.univ.filter fun x : ZMod n ↦ k • x = a).erase a) = 1 := by
      rw [Finset.card_erase_of_mem ha_mem, hcard]
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp herase_card
    have hb_mem : b ∈ ((Finset.univ.filter fun x : ZMod n ↦ k • x = a).erase a) :=
      hb_eq ▸ Finset.mem_singleton_self b
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hb_mem
    refine ⟨b, ⟨hb_mem.1.symm, .inr hb_mem.2⟩, fun y hy ↦ ?_⟩
    rcases cyclicKPowerGraph_adj.mp hy with ⟨hyne, hya | hya⟩
    · exact absurd (hka.symm.trans hya) hyne
    · have hy_mem : y ∈ ((Finset.univ.filter fun x : ZMod n ↦ k • x = a).erase a) :=
        Finset.mem_erase.mpr ⟨hyne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hya⟩⟩
      rw [hb_eq, Finset.mem_singleton] at hy_mem
      exact hy_mem
  · refine ⟨k • a, ⟨Ne.symm hka, .inl rfl⟩, fun y hy ↦ ?_⟩
    rcases cyclicKPowerGraph_adj.mp hy with ⟨_, rfl | hya⟩
    · rfl
    · exfalso; exact hka (by rw [← hya, hk_idem y])

/-- **Repaired component-classification characterization**: for `n ≠ 0` and any `k : ℕ`, every
connected component of `cyclicKPowerGraph n k` is isomorphic to `K_1`, `K_2`, or a cycle
`cycleGraph m` (`3 ≤ m`) if and only if `Nat.Coprime n k` or
`Nat.gcd n k = 2 ∧ k ^ 2 ≡ k [MOD n]`. -/
theorem forall_connectedComponent_cyclicKPowerGraph_iff {n k : ℕ} [NeZero n] :
    (∀ C : (cyclicKPowerGraph n k).ConnectedComponent,
      Nonempty (C.toSimpleGraph ≃g (⊥ : SimpleGraph (Fin 1))) ∨
        Nonempty (C.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 2)) ∨
        ∃ m : ℕ, 3 ≤ m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph m)) ↔
      Nat.Coprime n k ∨ (Nat.gcd n k = 2 ∧ k ^ 2 ≡ k [MOD n]) := by
  classical
  constructor
  · intro hall
    by_cases hcop : Nat.Coprime n k
    · exact .inl hcop
    · right
      set d := Nat.gcd n k
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k (NeZero.pos n)
      have hd_gt : 1 < d := by have : d ≠ 1 := hcop; omega
      have hn_gt : 1 < n :=
        lt_of_lt_of_le hd_gt (Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n k))
      have hk1_ne : (k : ZMod n) ≠ 1 := by
        intro hk1
        have hmod1 : k ≡ 1 [MOD n] := by
          rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]; exact hk1
        have hg : Nat.gcd k n = 1 := by simpa using hmod1.gcd_eq
        exact hcop ((Nat.gcd_comm n k).trans hg)
      have h1_not_dvd : ¬ d ∣ (1 : ZMod n).val := by
        rw [ZMod.val_one'' hn_gt.ne']
        exact Nat.not_dvd_of_pos_of_lt Nat.one_pos hd_gt
      have h1_empty : (Finset.univ.filter fun x : ZMod n ↦ k • x = 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        exact h1_not_dvd (exists_nsmul_eq_zmod_iff.mp ⟨x, hx⟩)
      have h1_nf : (cyclicKPowerGraph n k).neighborFinset (1 : ZMod n) = {(k : ZMod n)} := by
        rw [neighborFinset_cyclicKPowerGraph, h1_empty, Finset.erase_empty, Finset.empty_union,
          show k • (1 : ZMod n) = (k : ZMod n) by simp [nsmul_eq_mul],
          Finset.erase_eq_of_notMem (by simp [hk1_ne.symm])]
      have hdeg1 : (cyclicKPowerGraph n k).degree (1 : ZMod n) = 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, h1_nf, Finset.card_singleton]
      set C := (cyclicKPowerGraph n k).connectedComponentMk (1 : ZMod n)
      have h1_mem : (1 : ZMod n) ∈ C := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
      have hadj_1k : (cyclicKPowerGraph n k).Adj 1 (k : ZMod n) :=
        ⟨hk1_ne.symm, .inl (by simp [nsmul_eq_mul])⟩
      have hk_mem : (k : ZMod n) ∈ C := C.mem_supp_of_adj_mem_supp h1_mem hadj_1k
      have hC_k2 : Nonempty (C.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 2)) := by
        rcases degree_of_component_classification (hall C) h1_mem with ⟨_, _⟩ | ⟨_, hK2⟩ | ⟨_, _⟩
        · omega
        · exact hK2
        · omega
      have hdeg_k : (cyclicKPowerGraph n k).degree (k : ZMod n) = 1 := by
        rcases degree_of_component_classification (.inr (.inl hC_k2)) hk_mem with
          ⟨_, ⟨e1⟩⟩ | ⟨hk_deg, _⟩ | ⟨_, m, _, ⟨eC⟩⟩
        · have hcard : Nat.card C = 1 := (Nat.card_congr e1.toEquiv).trans (Nat.card_fin 1)
          have : Subsingleton C := (Nat.card_eq_one_iff_unique.mp hcard).1
          exact absurd
            (congrArg Subtype.val (Subsingleton.elim ⟨1, h1_mem⟩ ⟨(k : ZMod n), hk_mem⟩))
            hk1_ne.symm
        · exact hk_deg
        · obtain ⟨e2⟩ := hC_k2
          have hcard_m : Nat.card C = m := (Nat.card_congr eC.toEquiv).trans (Nat.card_fin m)
          have hcard_2 : Nat.card C = 2 := (Nat.card_congr e2.toEquiv).trans (Nat.card_fin 2)
          omega
      have hk_dvd : d ∣ (k : ZMod n).val := exists_nsmul_eq_zmod_iff.mp ⟨1, by simp [nsmul_eq_mul]⟩
      have hk_sol_card : #{x : ZMod n | k • x = (k : ZMod n)} = d := by
        rw [card_filter_nsmul_eq, ite_eq_left hk_dvd]
      have hkk_eq : k • (k : ZMod n) = (k : ZMod n) := by
        by_contra hkk_ne
        have hsub : (Finset.univ.filter fun x : ZMod n ↦ k • x = (k : ZMod n)) ⊆
            (cyclicKPowerGraph n k).neighborFinset (k : ZMod n) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rw [SimpleGraph.mem_neighborFinset, cyclicKPowerGraph_adj]
          exact ⟨by rintro rfl; exact hkk_ne hx, .inr hx⟩
        have hle :=
          (Finset.card_le_card hsub).trans_eq (SimpleGraph.card_neighborFinset_eq_degree _ _)
        rw [hk_sol_card, hdeg_k] at hle
        omega
      have hsq_mod : k ^ 2 ≡ k [MOD n] := by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, sq, ← nsmul_eq_mul]
        exact hkk_eq
      have hkk_mem : (k : ZMod n) ∈ (Finset.univ.filter fun x : ZMod n ↦ k • x = (k : ZMod n)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkk_eq⟩
      have hnf_k : (cyclicKPowerGraph n k).neighborFinset (k : ZMod n) =
          (Finset.univ.filter fun x : ZMod n ↦ k • x = (k : ZMod n)).erase (k : ZMod n) := by
        rw [neighborFinset_cyclicKPowerGraph, hkk_eq, Finset.erase_singleton, Finset.union_empty]
      have hdeg_k_eq : (cyclicKPowerGraph n k).degree (k : ZMod n) = d - 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf_k,
          Finset.card_erase_of_mem hkk_mem, hk_sol_card]
      exact ⟨by omega, hsq_mod⟩
  · rintro (hcop | ⟨hgcd, hsq⟩) C
    · exact connectedComponent_cyclicKPowerGraph_of_coprime hcop C
    · exact .inr (.inl (forall_connectedComponent_iso_completeGraph_two_of_gcd_two_of_sq_modEq
        hgcd hsq C))

/-- **Counterexample to the necessity direction of the naive component classification**: for
`n = 6` and `k = 4` (`2 ≤ 4 ≤ 6`), `¬ Nat.Coprime 6 4`, yet every connected component of
`cyclicKPowerGraph 6 4` is isomorphic to `SimpleGraph.completeGraph (Fin 2)`. -/
theorem counterexample_connectedComponent_cyclicKPowerGraph_six_four :
    ¬ Nat.Coprime 6 4 ∧
      ∀ C : (cyclicKPowerGraph 6 4).ConnectedComponent,
        Nonempty (C.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 2)) :=
  ⟨by decide, fun C ↦
    forall_connectedComponent_iso_completeGraph_two_of_gcd_two_of_sq_modEq
      (by decide) (by decide) C⟩

/-- Formal refutation of the printed biconditional in Section 3, Theorem 15 (`main.tex`,
lines 482–485) under the paper's standing assumptions (`2 ≤ n` and `2 ≤ k ≤ n`). -/
theorem not_forall_connectedComponent_cyclicKPowerGraph_iff_coprime :
    ¬ (∀ n k : ℕ, 2 ≤ n → 2 ≤ k → k ≤ n →
      ((∀ C : (cyclicKPowerGraph n k).ConnectedComponent,
        Nonempty (C.toSimpleGraph ≃g (⊥ : SimpleGraph (Fin 1))) ∨
          Nonempty (C.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 2)) ∨
          ∃ m : ℕ, 3 ≤ m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph m)) ↔
        Nat.Coprime n k)) := by
  intro h
  have h64 := (h 6 4 (by decide) (by decide) (by decide)).mp (fun C ↦
    .inr (.inl (counterexample_connectedComponent_cyclicKPowerGraph_six_four.2 C)))
  exact counterexample_connectedComponent_cyclicKPowerGraph_six_four.1 h64

/-- Vertex bijection `ZMod n ≃ Fin (n / 2) ⊕ Fin (n / 2)` separating even residues (mapped from the
left summand with `0 ↦ 0`) and odd residues (mapped from the right summand with
`0 ↦ ((n / 2 : ℕ) : ZMod n)`) when `Even n` and `Odd (n / 2)`. -/
def cyclicKPowerGraphHalfStarEquiv {n : ℕ} (heven : Even n) (hodd : Odd (n / 2)) :
    ZMod n ≃ Fin (n / 2) ⊕ Fin (n / 2) :=
  let hn_eq : n = 2 * (n / 2) := (Nat.mul_div_cancel' heven.two_dvd).symm
  let hm_pos : 0 < n / 2 := Odd.pos hodd
  let _hn_ne : NeZero n := ⟨by omega⟩
  let hhalf_add : ((n / 2 : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_add, show n / 2 + n / 2 = n by omega, ZMod.natCast_self]
  let hadd_even : ∀ a : ZMod n, a.val % 2 ≠ 0 → (a + ((n / 2 : ℕ) : ZMod n)).val % 2 = 0 := by
    intro a ha
    have hm_odd : (n / 2) % 2 = 1 := Nat.odd_iff.mp hodd
    have ha_odd : a.val % 2 = 1 := by omega
    have hhalf_val : ((n / 2 : ℕ) : ZMod n).val = n / 2 := ZMod.val_natCast_of_lt (by omega)
    rw [ZMod.val_add, hhalf_val, Nat.mod_mod_of_dvd _ heven.two_dvd]
    omega
  let toFun : ZMod n → Fin (n / 2) ⊕ Fin (n / 2) := fun a ↦
    if _ : a.val % 2 = 0 then .inl ⟨a.val / 2, by have := a.val_lt; omega⟩
    else .inr ⟨(a + ((n / 2 : ℕ) : ZMod n)).val / 2, by
      have := (a + ((n / 2 : ℕ) : ZMod n)).val_lt; omega⟩
  let invFun : Fin (n / 2) ⊕ Fin (n / 2) → ZMod n :=
    Sum.elim (fun j ↦ ((2 * j.val : ℕ) : ZMod n))
      (fun j ↦ ((2 * j.val : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n))
  { toFun := toFun
    invFun := invFun
    left_inv := fun a ↦ by
      by_cases ha : a.val % 2 = 0
      · simp only [toFun, invFun, dite_eq_left ha, Sum.elim_inl]
        rw [show 2 * (a.val / 2) = a.val by omega, ZMod.natCast_zmod_val]
      · simp only [toFun, invFun, dite_eq_right ha, Sum.elim_inr]
        have hev := hadd_even a ha
        rw [show 2 * ((a + ((n / 2 : ℕ) : ZMod n)).val / 2) =
          (a + ((n / 2 : ℕ) : ZMod n)).val by omega, ZMod.natCast_zmod_val, add_assoc,
          hhalf_add, add_zero]
    right_inv := by
      rintro (j | j)
      · have hlt : 2 * j.val < n := by have := j.isLt; omega
        have hmod : ((2 * j.val : ℕ) : ZMod n).val % 2 = 0 := by
          rw [ZMod.val_natCast_of_lt hlt]; omega
        simp only [invFun, toFun, Sum.elim_inl, dite_eq_left hmod, Sum.inl.injEq]
        exact Fin.ext (by simp only [ZMod.val_natCast_of_lt hlt]; omega)
      · have hlt : 2 * j.val < n := by have := j.isLt; omega
        have hm_odd : (n / 2) % 2 = 1 := Nat.odd_iff.mp hodd
        have hval_add : (((2 * j.val : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n)).val =
            (2 * j.val + n / 2) % n := by rw [← Nat.cast_add, ZMod.val_natCast]
        have hmod_ne : (((2 * j.val : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n)).val % 2 ≠ 0 := by
          rw [hval_add, Nat.mod_mod_of_dvd _ heven.two_dvd]; omega
        simp only [invFun, toFun, Sum.elim_inr, dite_eq_right hmod_ne, Sum.inr.injEq]
        exact Fin.ext (by
          simp only [add_assoc, hhalf_add, add_zero, ZMod.val_natCast_of_lt hlt]; omega) }

/-- Definitional inverse evaluation of `cyclicKPowerGraphHalfStarEquiv` on the left summand. -/
lemma cyclicKPowerGraphHalfStarEquiv_symm_inl {n : ℕ} (heven : Even n) (hodd : Odd (n / 2))
    (j : Fin (n / 2)) :
    (cyclicKPowerGraphHalfStarEquiv heven hodd).symm (.inl j) = ((2 * j.val : ℕ) : ZMod n) := rfl

/-- Definitional inverse evaluation of `cyclicKPowerGraphHalfStarEquiv` on the right summand. -/
lemma cyclicKPowerGraphHalfStarEquiv_symm_inr {n : ℕ} (heven : Even n) (hodd : Odd (n / 2))
    (j : Fin (n / 2)) :
    (cyclicKPowerGraphHalfStarEquiv heven hodd).symm (.inr j) =
      ((2 * j.val : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n) := rfl

/-- **Disjoint-star decomposition for `k = n / 2`**: when `Even n` and `Odd (n / 2)`,
`cyclicKPowerGraph n (n / 2)` is isomorphic to `starGraph (0 : Fin (n / 2)) ⊕g starGraph 0`. -/
def cyclicKPowerGraphHalfIsoStar {n : ℕ} (heven : Even n) (hodd : Odd (n / 2)) :
    let _ : NeZero (n / 2) := ⟨(Odd.pos hodd).ne'⟩
    cyclicKPowerGraph n (n / 2) ≃g
      SimpleGraph.starGraph (0 : Fin (n / 2)) ⊕g SimpleGraph.starGraph (0 : Fin (n / 2)) :=
  let _ : NeZero (n / 2) := ⟨(Odd.pos hodd).ne'⟩
  have hn_eq : n = 2 * (n / 2) := (Nat.mul_div_cancel' heven.two_dvd).symm
  have hm_sq : ((n / 2 : ℕ) : ZMod n) * ((n / 2 : ℕ) : ZMod n) = ((n / 2 : ℕ) : ZMod n) := by
    obtain ⟨q, hq⟩ := hodd
    have hcalc : (n / 2) * (n / 2) = n * q + n / 2 := calc
      (n / 2) * (n / 2) = (n / 2) * (2 * q + 1) := by rw [hq]
      _ = (2 * (n / 2)) * q + n / 2 := by ring
      _ = n * q + n / 2 := by rw [← hn_eq]
    rw [← Nat.cast_mul, hcalc]
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add]
  let eqv := cyclicKPowerGraphHalfStarEquiv heven hodd
  have hmul_even : ∀ j : Fin (n / 2), (n / 2) • eqv.symm (.inl j) = eqv.symm (.inl 0) := by
    intro j
    change (n / 2) • ((2 * j.val : ℕ) : ZMod n) = ((2 * (0 : Fin (n / 2)).val : ℕ) : ZMod n)
    have hmul : (n / 2) * (2 * j.val) = n * j.val := by
      have : n / 2 * (2 * j.val) = (2 * (n / 2)) * j.val := by ring
      rwa [← hn_eq] at this
    rw [nsmul_eq_mul, ← Nat.cast_mul, hmul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    simp
  have hmul_odd : ∀ j : Fin (n / 2), (n / 2) • eqv.symm (.inr j) = eqv.symm (.inr 0) := by
    intro j
    have h0 : (n / 2) • eqv.symm (.inl j) = 0 := by
      simpa [eqv, cyclicKPowerGraphHalfStarEquiv_symm_inl] using hmul_even j
    change (n / 2) • (((2 * j.val : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n)) =
      ((2 * (0 : Fin (n / 2)).val : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n)
    rw [smul_add, show (n / 2) • ((2 * j.val : ℕ) : ZMod n) = 0 from h0, zero_add,
      nsmul_eq_mul, hm_sq, Fin.val_zero, mul_zero, Nat.cast_zero, zero_add]
  SimpleGraph.Iso.symm
    { toEquiv := eqv.symm
      map_rel_iff' := by
        intro u v
        rw [cyclicKPowerGraph_adj]
        rcases u with i | i <;> rcases v with j | j
        · rw [hmul_even i, hmul_even j]
          simp only [ne_eq, eqv.symm.injective.eq_iff, Sum.inl.injEq,
            SimpleGraph.sum_adj_inl, SimpleGraph.starGraph_adj]
          tauto
        · rw [hmul_even i, hmul_odd j]
          simp [eqv.symm.injective.eq_iff, SimpleGraph.sum_adj]
        · rw [hmul_odd i, hmul_even j]
          simp [eqv.symm.injective.eq_iff, SimpleGraph.sum_adj]
        · rw [hmul_odd i, hmul_odd j]
          simp only [ne_eq, eqv.symm.injective.eq_iff, Sum.inr.injEq,
            SimpleGraph.sum_adj_inr, SimpleGraph.starGraph_adj]
          tauto }

/-- Canonical isomorphism between `SimpleGraph.starGraph (0 : Fin m)` and
`completeBipartiteGraph (Fin 1) (Fin (m - 1))` for `1 ≤ m`. -/
def starGraphZeroIsoCompleteBipartite {m : ℕ} (hm : 1 ≤ m) :
    let _ : NeZero m := ⟨by omega⟩
    SimpleGraph.starGraph (0 : Fin m) ≃g completeBipartiteGraph (Fin 1) (Fin (m - 1)) :=
  let _ : NeZero m := ⟨by omega⟩
  { toFun := fun j ↦ if _ : j = 0 then .inl 0 else .inr ⟨j.val - 1, by omega⟩
    invFun := Sum.elim (fun _ ↦ 0) (fun r ↦ ⟨r.val + 1, by omega⟩)
    left_inv := fun j ↦ by
      by_cases hj : j = 0
      · simp [hj]
      · have hj_val : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h))
        simp only [dite_eq_right hj, Sum.elim_inr]
        exact Fin.ext (by simp; omega)
    right_inv := by
      rintro (u | r)
      · fin_cases u; simp
      · have hne : (⟨r.val + 1, by omega⟩ : Fin m) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [hne]
    map_rel_iff' := by
      intro i j
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, eq_comm] }

/-- **Complete-bipartite decomposition for `k = n / 2`**: when `Even n` and `Odd (n / 2)`,
`cyclicKPowerGraph n (n / 2)` is isomorphic to `2 K_{1, n / 2 - 1}`. -/
def cyclicKPowerGraphHalfIso {n : ℕ} (heven : Even n) (hodd : Odd (n / 2)) :
    cyclicKPowerGraph n (n / 2) ≃g
      completeBipartiteGraph (Fin 1) (Fin (n / 2 - 1)) ⊕g
        completeBipartiteGraph (Fin 1) (Fin (n / 2 - 1)) :=
  (cyclicKPowerGraphHalfIsoStar heven hodd).trans
    (SimpleGraph.Iso.sumCongr (starGraphZeroIsoCompleteBipartite (Odd.pos hodd))
      (starGraphZeroIsoCompleteBipartite (Odd.pos hodd)))

/-- Vertex bijection `ZMod n ≃ Fin (n / 2) × Fin 2` pairing each even residue with its shift by
`n / 2` when `Even n` and `Odd (n / 2)`. -/
def cyclicKPowerGraphHalfAddOneEquiv {n : ℕ} (heven : Even n) (hodd : Odd (n / 2)) :
    ZMod n ≃ Fin (n / 2) × Fin 2 :=
  (cyclicKPowerGraphHalfStarEquiv heven hodd).trans
    { toFun := Sum.elim (fun j ↦ (j, 0)) (fun j ↦ (j, 1))
      invFun := fun p ↦ if p.2 = 0 then .inl p.1 else .inr p.1
      left_inv := by rintro (j | j) <;> simp
      right_inv := by rintro ⟨j, u⟩; fin_cases u <;> simp }

/-- Definitional inverse evaluation of `cyclicKPowerGraphHalfAddOneEquiv` at `0 : Fin 2`. -/
lemma cyclicKPowerGraphHalfAddOneEquiv_symm_zero {n : ℕ} (heven : Even n) (hodd : Odd (n / 2))
    (j : Fin (n / 2)) :
    (cyclicKPowerGraphHalfAddOneEquiv heven hodd).symm (j, 0) = ((2 * j.val : ℕ) : ZMod n) := by
  rfl

/-- Definitional inverse evaluation of `cyclicKPowerGraphHalfAddOneEquiv` at `1 : Fin 2`. -/
lemma cyclicKPowerGraphHalfAddOneEquiv_symm_one {n : ℕ} (heven : Even n) (hodd : Odd (n / 2))
    (j : Fin (n / 2)) :
    (cyclicKPowerGraphHalfAddOneEquiv heven hodd).symm (j, 1) =
      ((2 * j.val : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n) := by
  rfl

/-- **Disjoint-`P_2` decomposition for `k = n / 2 + 1`**: when `Even n` and `Odd (n / 2)`,
`cyclicKPowerGraph n (n / 2 + 1)` is isomorphic to `n / 2` disjoint copies of `pathGraph 2`. -/
def cyclicKPowerGraphHalfAddOneIso {n : ℕ} (heven : Even n) (hodd : Odd (n / 2)) :
    cyclicKPowerGraph n (n / 2 + 1) ≃g
      (⊥ : SimpleGraph (Fin (n / 2))) □ SimpleGraph.pathGraph 2 :=
  have hn_eq : n = 2 * (n / 2) := (Nat.mul_div_cancel' heven.two_dvd).symm
  have hhalf_add : ((n / 2 : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_add, show n / 2 + n / 2 = n by omega, ZMod.natCast_self]
  have hm_sq : ((n / 2 : ℕ) : ZMod n) * ((n / 2 : ℕ) : ZMod n) = ((n / 2 : ℕ) : ZMod n) := by
    obtain ⟨q, hq⟩ := hodd
    have hcalc : (n / 2) * (n / 2) = n * q + n / 2 := calc
      (n / 2) * (n / 2) = (n / 2) * (2 * q + 1) := by rw [hq]
      _ = (2 * (n / 2)) * q + n / 2 := by ring
      _ = n * q + n / 2 := by rw [← hn_eq]
    rw [← Nat.cast_mul, hcalc]
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add]
  have hmul_even : ∀ j : Fin (n / 2), (n / 2 + 1) • ((2 * j.val : ℕ) : ZMod n) =
      ((2 * j.val : ℕ) : ZMod n) := by
    intro j
    have hmul : (n / 2) * (2 * j.val) = n * j.val := by
      have : n / 2 * (2 * j.val) = (2 * (n / 2)) * j.val := by ring
      rwa [← hn_eq] at this
    rw [add_nsmul, one_nsmul, nsmul_eq_mul, ← Nat.cast_mul, hmul, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, zero_add]
  have hmul_odd : ∀ j : Fin (n / 2),
      (n / 2 + 1) • (((2 * j.val : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n)) =
        ((2 * j.val : ℕ) : ZMod n) := fun j ↦ by
    rw [smul_add, hmul_even j, add_nsmul, one_nsmul, nsmul_eq_mul, hm_sq, hhalf_add, add_zero]
  let eqv := cyclicKPowerGraphHalfAddOneEquiv heven hodd
  have hstep : ∀ p : Fin (n / 2) × Fin 2,
      (n / 2 + 1) • eqv.symm p = eqv.symm (p.1, 0) := by
    rintro ⟨j, u⟩
    fin_cases u
    · exact hmul_even j
    · exact hmul_odd j
  SimpleGraph.Iso.symm
    { toEquiv := eqv.symm
      map_rel_iff' := by
        rintro ⟨j₁, u₁⟩ ⟨j₂, u₂⟩
        simp only [cyclicKPowerGraph_adj, ne_eq, eqv.symm.injective.eq_iff,
          hstep, SimpleGraph.boxProd_adj, SimpleGraph.bot_adj, false_and, false_or,
          SimpleGraph.pathGraph_two_eq_top, SimpleGraph.top_adj]
        fin_cases u₁ <;> fin_cases u₂ <;> simp [eq_comm] }

/-- Non-vacuity benchmark on `ZMod 6`: `cyclicKPowerGraph 6 3` is isomorphic to
`2 K_{1, 2}` and `cyclicKPowerGraph 6 4` is isomorphic to `3 P_2`. -/
theorem cyclicKPowerGraph_six_parity_benchmark :
    Nonempty (cyclicKPowerGraph 6 3 ≃g
      completeBipartiteGraph (Fin 1) (Fin 2) ⊕g completeBipartiteGraph (Fin 1) (Fin 2)) ∧
      Nonempty (cyclicKPowerGraph 6 4 ≃g
        (⊥ : SimpleGraph (Fin 3)) □ SimpleGraph.pathGraph 2) :=
  ⟨⟨cyclicKPowerGraphHalfIso (by decide) (by decide)⟩,
    ⟨cyclicKPowerGraphHalfAddOneIso (by decide) (by decide)⟩⟩

end ClassificationAndParity

end Papers.arxiv_2301_10425
