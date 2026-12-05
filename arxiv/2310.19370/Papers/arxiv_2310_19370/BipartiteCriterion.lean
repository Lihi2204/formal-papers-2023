module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, Zhang Pengli,
   "Some properties of generalized Cayley graphs", arXiv:2310.19370,
   https://arxiv.org/abs/2310.19370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19370.BipartiteStab

import PaperLib.Combinatorics.SimpleGraph.OddGirth

/-!
# Bipartiteness Criterion for Generalized Cayley Graphs on Abelian Groups

This module formalizes the characterization of bipartite generalized Cayley graphs on commutative
groups via odd-sum exponent tuples in $\omega_\alpha(G)$, together with the odd-walk-to-odd-cycle
reduction, even-power coboundary membership for elements of $\Omega_\alpha(G)$, and concrete
bipartite and non-bipartite cubic generalized Cayley graph examples on $\mathbb{Z}_{14}$ and
$\mathbb{Z}_2^2 \times \mathbb{Z}_6$.

## Main declarations

* `Papers.«arxiv-2310.19370».exists_odd_isCycle_of_exists_odd_closedWalk`,
  `Papers.«arxiv-2310.19370».sq_mem_genCayleyOmega_of_mem_bigOmega`,
  `Papers.«arxiv-2310.19370».zpow_two_mul_mem_genCayleyOmega_of_mem_bigOmega`,
  `Papers.«arxiv-2310.19370».sq_and_zpow_two_mul_mem_genCayleyOmega_of_mem_inter_bigOmega`.
* `Papers.«arxiv-2310.19370».not_isBipartite_genCayleyGraph_coe_iff_exists_fun`,
  `Papers.«arxiv-2310.19370».not_isBipartite_genCayleyGraph_coe_iff`,
  `Papers.«arxiv-2310.19370».isBipartite_genCayleyGraph_coe_iff`,
  `Papers.«arxiv-2310.19370».isBipartite_genCayleyGraph_coe_iff_forall_fun`,
  `Papers.«arxiv-2310.19370».not_isBipartite_genCayleyGraph_iff`,
  `Papers.«arxiv-2310.19370».isBipartite_genCayleyGraph_iff`.
* `Papers.«arxiv-2310.19370».z14Gen`,
  `Papers.«arxiv-2310.19370».z14ExampleSet`,
  `Papers.«arxiv-2310.19370».isInvolutory_invAut_z14`,
  `Papers.«arxiv-2310.19370».genCayleyOmega_invAut_z14`,
  `Papers.«arxiv-2310.19370».z14ExampleSet_subset_genCayleyBigOmega`,
  `Papers.«arxiv-2310.19370».isGenCayleySet_z14ExampleSet`,
  `Papers.«arxiv-2310.19370».isBipartite_genCayleyGraph_z14ExampleSet`.
* `Papers.«arxiv-2310.19370».z2SqZ6Aut`,
  `Papers.«arxiv-2310.19370».z2SqZ6Aut_generators`,
  `Papers.«arxiv-2310.19370».isInvolutory_z2SqZ6Aut`,
  `Papers.«arxiv-2310.19370».z2SqZ6ExampleSet`,
  `Papers.«arxiv-2310.19370».z2SqZ6Example_mem_genCayleyBigOmega`,
  `Papers.«arxiv-2310.19370».z2SqZ6Example_subset_genCayleyMho`,
  `Papers.«arxiv-2310.19370».isGenCayleySet_z2SqZ6ExampleSet`,
  `Papers.«arxiv-2310.19370».not_isBipartite_genCayleyGraph_z2SqZ6ExampleSet`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v1`, Section 2:

* Section 2, Lemma 2.3 (`\label{lem1.3}`): `exists_odd_isCycle_of_exists_odd_closedWalk`.
* Section 2, inline Fact on $S \cap \Omega_\alpha(G)$:
  `sq_mem_genCayleyOmega_of_mem_bigOmega`,
  `zpow_two_mul_mem_genCayleyOmega_of_mem_bigOmega`,
  `sq_and_zpow_two_mul_mem_genCayleyOmega_of_mem_inter_bigOmega`.
* Section 2, Theorem 2.4 (`\label{thm2.6}`):
  `not_isBipartite_genCayleyGraph_coe_iff_exists_fun`,
  `not_isBipartite_genCayleyGraph_coe_iff`,
  `isBipartite_genCayleyGraph_coe_iff`,
  `isBipartite_genCayleyGraph_coe_iff_forall_fun`,
  `not_isBipartite_genCayleyGraph_iff`,
  `isBipartite_genCayleyGraph_iff`.
* Section 2, Example 2.5 ($GC(\mathbb{Z}_{14}, \{g, g^3, g^5\}, \iota)$):
  `z14Gen`, `z14Gen_def`, `z14ExampleSet`, `z14ExampleSet_def`, `isInvolutory_invAut_z14`,
  `genCayleyOmega_invAut_z14`, `z14ExampleSet_subset_genCayleyBigOmega`,
  `isGenCayleySet_z14ExampleSet`, `isBipartite_genCayleyGraph_z14ExampleSet`.
* Section 2, Example 2.6 ($GC(\mathbb{Z}_2^2 \times \mathbb{Z}_6, S_2, \alpha)$):
  `z2SqZ6Aut`, `z2SqZ6Aut_ofAdd`, `z2SqZ6Aut_generators`, `isInvolutory_z2SqZ6Aut`,
  `z2SqZ6ExampleSet`, `z2SqZ6ExampleSet_def`, `z2SqZ6Example_mem_genCayleyBigOmega`,
  `z2SqZ6Example_subset_genCayleyMho`, `isGenCayleySet_z2SqZ6ExampleSet`,
  `not_isBipartite_genCayleyGraph_z2SqZ6ExampleSet`.
-/

public section

namespace Papers.arxiv_2310_19370

open SimpleGraph

/-! ### 1. Odd Closed Walks, Odd Cycles, and Even Powers in $\Omega_\alpha(G)$ -/

section OddCycleAndFact

/-- Every simple graph containing a closed walk of odd length contains a simple cycle of odd
length. -/
theorem exists_odd_isCycle_of_exists_odd_closedWalk {V : Type*} {H : SimpleGraph V}
    (h : ∃ (u : V) (w : H.Walk u u), Odd w.length) :
    ∃ (v : V) (c : H.Walk v v), c.IsCycle ∧ Odd c.length := by
  obtain ⟨u, w, hodd⟩ := h
  obtain ⟨v, c, hc, hcodd, _, _⟩ := w.exists_isCycle_odd_length_le hodd
  exact ⟨v, c, hc, hcodd⟩

/-- Every element `s ∈ genCayleyBigOmega α` satisfies `s ^ 2 ∈ genCayleyOmega α`. -/
theorem sq_mem_genCayleyOmega_of_mem_bigOmega {G : Type*} [Group G] {α : MulAut G} {s : G}
    (hs : s ∈ genCayleyBigOmega α) : s ^ 2 ∈ genCayleyOmega α :=
  sq_mem_genCayleyOmega_of_apply_eq_inv hs.2

/-- Every element `s ∈ genCayleyBigOmega α` satisfies `s ^ (2 * k) ∈ genCayleyOmega α` for all
`k : ℤ`. -/
theorem zpow_two_mul_mem_genCayleyOmega_of_mem_bigOmega {G : Type*} [Group G] {α : MulAut G}
    {s : G} (hs : s ∈ genCayleyBigOmega α) (k : ℤ) : s ^ (2 * k) ∈ genCayleyOmega α :=
  zpow_two_mul_mem_genCayleyOmega_of_apply_eq_inv hs.2 k

/-- For any element `s ∈ S ∩ genCayleyBigOmega α`, `s ^ 2` and every even integer power
`s ^ (2 * k)` belong to `genCayleyOmega α`. -/
theorem sq_and_zpow_two_mul_mem_genCayleyOmega_of_mem_inter_bigOmega {G : Type*} [Group G]
    {α : MulAut G} {S : Set G} {s : G} (hs : s ∈ S ∩ genCayleyBigOmega α) :
    s ^ 2 ∈ genCayleyOmega α ∧ ∀ k : ℤ, s ^ (2 * k) ∈ genCayleyOmega α :=
  ⟨sq_mem_genCayleyOmega_of_mem_bigOmega hs.2,
    zpow_two_mul_mem_genCayleyOmega_of_mem_bigOmega hs.2⟩

end OddCycleAndFact

/-! ### 2. Bipartiteness Criterion on Commutative Groups -/

section BipartiteCriterion

variable {G : Type*} [CommGroup G]

private lemma exists_list_of_walk {α : MulAut G} {U : Set G} (hU : IsGenCayleySet α U)
    {x y : G} (p : (genCayleyGraph α U).Walk x y) :
    ∃ (L : List G) (P : G),
      (∀ s ∈ L, s ∈ U) ∧ L.length = p.length ∧ L.prod * x = omegaElem α P * y := by
  induction p with
  | nil =>
    exact ⟨[], 1, by simp, rfl, by simp⟩
  | @cons a b c hadj q ih =>
    obtain ⟨L', P', hL'U, hlen, hprod⟩ := ih
    have hs : α a⁻¹ * b ∈ U := hU.genCayleyGraph_adj.mp hadj
    refine ⟨(α a⁻¹ * b) :: L', a * P', ?_, by simp [hlen], ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hs
      · exact hL'U t ht'
    · calc ((α a⁻¹ * b) :: L').prod * a
          = α a⁻¹ * a * (L'.prod * b) := by
              simp only [List.prod_cons]
              ac_rfl
        _ = omegaElem α a * (omegaElem α P' * c) := by
              rw [hprod, ← omegaElem_def]
        _ = omegaElem α (a * P') * c := by
              rw [omegaElem_mul, mul_assoc]

private lemma exists_walk_of_even_list {α : MulAut G} {U : Set G} (hU : IsGenCayleySet α U) :
    ∀ (k : ℕ) (M : List G), (∀ s ∈ M, s ∈ U) → M.length = 2 * k →
      ∃ u ∈ genCayleyOmega α, ∀ x : G,
        ∃ q : (genCayleyGraph α U).Walk x (x * (M.prod * u)), q.length = M.length
  | 0, M, _, hlen => by
      cases M with
      | nil =>
        refine ⟨1, one_mem_genCayleyOmega α, fun x ↦ ?_⟩
        exact ⟨Walk.nil.copy rfl (by simp), by rw [Walk.length_copy]; rfl⟩
      | cons _ _ => simp at hlen
  | k + 1, M, hMU, hlen => by
      rcases M with _ | ⟨a, _ | ⟨b, M'⟩⟩
      · simp at hlen
      · simp only [List.length_cons, List.length_nil] at hlen
        omega
      · have ha : a ∈ U := hMU a (by simp)
        have hb : b ∈ U := hMU b (by simp)
        have hM'U : ∀ s ∈ M', s ∈ U := fun s hs ↦ hMU s (by simp [hs])
        have hM'len : M'.length = 2 * k := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨u', hu', hwalk'⟩ := exists_walk_of_even_list hU k M' hM'U hM'len
        have hb_om : omegaElem α b⁻¹ ∈ genCayleyOmega α := omegaElem_mem_genCayleyOmega α b⁻¹
        refine ⟨omegaElem α b⁻¹ * u', mul_mem_genCayleyOmega hb_om hu', fun x ↦ ?_⟩
        have hadj1 : (genCayleyGraph α U).Adj x (α x * b) :=
          hU.genCayleyGraph_adj_iff_exists.mpr ⟨b, hb, rfl⟩
        have hadj2 : (genCayleyGraph α U).Adj (α x * b) (x * (a * α b)) := by
          refine hU.genCayleyGraph_adj_iff_exists.mpr ⟨a, ha, ?_⟩
          rw [map_mul, hU.apply_apply]
          ac_rfl
        obtain ⟨q', hq'len⟩ := hwalk' (x * (a * α b))
        have htarget :
            x * (a * α b) * (M'.prod * u') =
              x * ((a :: b :: M').prod * (omegaElem α b⁻¹ * u')) := by
          have hab : a * α b = a * b * omegaElem α b⁻¹ := by
            simp only [omegaElem_def, inv_inv]
            calc a * α b = a * (b * b⁻¹) * α b := by simp
              _ = a * b * (α b * b⁻¹) := by ac_rfl
          simp only [List.prod_cons, hab]
          ac_rfl
        refine ⟨Walk.cons hadj1 (Walk.cons hadj2 (q'.copy rfl htarget)), ?_⟩
        rw [Walk.length_cons, Walk.length_cons, Walk.length_copy, hq'len]
        rfl

private lemma not_isBipartite_iff_exists_odd_list_prod_mem_omega {α : MulAut G} {U : Set G}
    (hU : IsGenCayleySet α U) :
    ¬ (genCayleyGraph α U).IsBipartite ↔
      ∃ L : List G, (∀ s ∈ L, s ∈ U) ∧ Odd L.length ∧ L.prod ∈ genCayleyOmega α := by
  rw [isBipartite_iff_forall_walk_even]
  push Not
  constructor
  · rintro ⟨u, w, hnotEven⟩
    have hOdd : Odd w.length := hnotEven
    obtain ⟨L, P, hLU, hlen, hprod⟩ := exists_list_of_walk hU w
    have hLprod : L.prod = omegaElem α P := mul_right_cancel hprod
    exact ⟨L, hLU, hlen ▸ hOdd, hLprod ▸ omegaElem_mem_genCayleyOmega α P⟩
  · rintro ⟨L, hLU, ⟨t, hlen⟩, hprod⟩
    rcases L with _ | ⟨s₀, M⟩
    · simp at hlen
    · have hs₀ : s₀ ∈ U := hLU s₀ (by simp)
      have hMU : ∀ s ∈ M, s ∈ U := fun s hs ↦ hLU s (by simp [hs])
      have hMlen : M.length = 2 * t := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨u, hu, hwalk⟩ := exists_walk_of_even_list hU t M hMU hMlen
      have hmem : s₀ * (M.prod * u) ∈ genCayleyOmega α := by
        have hEq : s₀ * (M.prod * u) = (s₀ :: M).prod * u := by simp [mul_assoc]
        rw [hEq]
        exact mul_mem_genCayleyOmega hprod hu
      obtain ⟨g, hg⟩ := mem_genCayleyOmega.mp hmem
      have hclose : α g * s₀ * (M.prod * u) = g := by
        calc α g * s₀ * (M.prod * u)
            = α g * (α g⁻¹ * g) := by rw [mul_assoc, ← hg]
          _ = (α g * (α g)⁻¹) * g := by rw [map_inv, mul_assoc]
          _ = g := by simp
      have hadj0 : (genCayleyGraph α U).Adj g (α g * s₀) :=
        hU.genCayleyGraph_adj_iff_exists.mpr ⟨s₀, hs₀, rfl⟩
      obtain ⟨q, hqlen⟩ := hwalk (α g * s₀)
      refine ⟨g, Walk.cons hadj0 (q.copy rfl hclose), ?_⟩
      refine ⟨t, ?_⟩
      simp [Walk.length_copy, hqlen, hMlen, Nat.add_comm]

private lemma exists_fun_of_list_mem_finset (S : Finset G) :
    ∀ L : List G, (∀ x ∈ L, x ∈ S) →
      ∃ k : G → ℕ, (∑ s ∈ S, k s) = L.length ∧ (∏ s ∈ S, s ^ k s) = L.prod
  | [], _ => ⟨fun _ ↦ 0, by simp, by simp⟩
  | a :: L', hL => by
      classical
      have ha : a ∈ S := hL a (by simp)
      have hL' : ∀ x ∈ L', x ∈ S := fun x hx ↦ hL x (by simp [hx])
      obtain ⟨k', hsum', hprod'⟩ := exists_fun_of_list_mem_finset S L' hL'
      refine ⟨fun s ↦ k' s + if s = a then 1 else 0, ?_, ?_⟩
      · rw [Finset.sum_add_distrib, hsum', Finset.sum_ite_eq' S a, List.length_cons]
        simp [ha]
      · have hpow : ∀ s : G,
            s ^ (k' s + if s = a then 1 else 0) = s ^ k' s * if s = a then s else 1 := by
          intro s
          by_cases hsa : s = a <;> simp [hsa, pow_add]
        simp_rw [hpow]
        rw [Finset.prod_mul_distrib, hprod', Finset.prod_ite_eq' S a, List.prod_cons, mul_comm]
        simp [ha]

private lemma exists_list_of_fun_finset (S : Finset G) (k : G → ℕ) :
    ∃ L : List G,
      (∀ x ∈ L, x ∈ S) ∧ L.length = ∑ s ∈ S, k s ∧ L.prod = ∏ s ∈ S, s ^ k s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp⟩
  | @insert a S' ha ih =>
    obtain ⟨L', hL'S, hlen', hprod'⟩ := ih
    refine ⟨List.replicate (k a) a ++ L', ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · rw [List.eq_of_mem_replicate hx1]
        exact Finset.mem_insert_self a S'
      · exact Finset.mem_insert_of_mem (hL'S x hx2)
    · rw [List.length_append, List.length_replicate, hlen', Finset.sum_insert ha]
    · rw [List.prod_append, List.prod_replicate, hprod', Finset.prod_insert ha]

/-- **Bipartiteness criterion (`Finset` total-exponent form)**: for a finite generalized Cayley
subset `S : Finset G` of a commutative group `G`, `genCayleyGraph α (S : Set G)` is not bipartite
if and only if there exists `k : G → ℕ` such that `∑ s ∈ S, k s` is odd and
`∏ s ∈ S, s ^ k s ∈ genCayleyOmega α`. -/
theorem not_isBipartite_genCayleyGraph_coe_iff_exists_fun {α : MulAut G} {S : Finset G}
    (hS : IsGenCayleySet α (S : Set G)) :
    ¬ (genCayleyGraph α (S : Set G)).IsBipartite ↔
      ∃ k : G → ℕ, Odd (∑ s ∈ S, k s) ∧ (∏ s ∈ S, s ^ k s) ∈ genCayleyOmega α := by
  rw [not_isBipartite_iff_exists_odd_list_prod_mem_omega hS]
  constructor
  · rintro ⟨L, hLS, hOdd, hprod⟩
    obtain ⟨k, hsum, hprod'⟩ :=
      exists_fun_of_list_mem_finset S L (fun x hx ↦ Finset.mem_coe.mp (hLS x hx))
    exact ⟨k, hsum.symm ▸ hOdd, hprod'.symm ▸ hprod⟩
  · rintro ⟨k, hOdd, hprod⟩
    obtain ⟨L, hLS, hlen, hprod'⟩ := exists_list_of_fun_finset S k
    exact ⟨L, fun x hx ↦ Finset.mem_coe.mpr (hLS x hx), hlen.symm ▸ hOdd, hprod'.symm ▸ hprod⟩

/-- **Bipartiteness criterion (`Finset.attach` form)**: for a finite generalized Cayley subset
`S : Finset G` of a commutative group `G`, `genCayleyGraph α (S : Set G)` is not bipartite if and
only if there exists an assignment `k : ∀ s ∈ S, ℕ` such that `∑ s ∈ S.attach, k s.1 s.2` is odd
and `∏ s ∈ S.attach, s.1 ^ k s.1 s.2 ∈ genCayleyOmega α`. -/
theorem not_isBipartite_genCayleyGraph_coe_iff {α : MulAut G} {S : Finset G}
    (hS : IsGenCayleySet α (S : Set G)) :
    ¬ (genCayleyGraph α (S : Set G)).IsBipartite ↔
      ∃ k : ∀ s ∈ S, ℕ,
        Odd (∑ s ∈ S.attach, k s.1 s.2) ∧
          (∏ s ∈ S.attach, s.1 ^ k s.1 s.2) ∈ genCayleyOmega α := by
  rw [not_isBipartite_genCayleyGraph_coe_iff_exists_fun hS]
  constructor
  · rintro ⟨k, hOdd, hprod⟩
    refine ⟨fun s _ ↦ k s, ?_, ?_⟩
    · rwa [Finset.sum_attach S k]
    · rwa [Finset.prod_attach S (fun s ↦ s ^ k s)]
  · rintro ⟨k, hOdd, hprod⟩
    classical
    let kTot : G → ℕ := fun s ↦ if hs : s ∈ S then k s hs else 0
    have hsum : (∑ s ∈ S, kTot s) = ∑ s ∈ S.attach, k s.1 s.2 := by
      rw [← Finset.sum_attach S kTot]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [kTot, s.2]
    have hprd : (∏ s ∈ S, s ^ kTot s) = ∏ s ∈ S.attach, s.1 ^ k s.1 s.2 := by
      rw [← Finset.prod_attach S (fun s ↦ s ^ kTot s)]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      simp [kTot, s.2]
    exact ⟨kTot, hsum ▸ hOdd, hprd ▸ hprod⟩

/-- Positive bipartiteness characterization (`Finset.attach` form) for
`genCayleyGraph α (S : Set G)` on a commutative group `G`. -/
theorem isBipartite_genCayleyGraph_coe_iff {α : MulAut G} {S : Finset G}
    (hS : IsGenCayleySet α (S : Set G)) :
    (genCayleyGraph α (S : Set G)).IsBipartite ↔
      ∀ k : ∀ s ∈ S, ℕ,
        Odd (∑ s ∈ S.attach, k s.1 s.2) →
          (∏ s ∈ S.attach, s.1 ^ k s.1 s.2) ∉ genCayleyOmega α := by
  rw [← not_iff_not, not_isBipartite_genCayleyGraph_coe_iff hS]
  push Not
  rfl

/-- Positive bipartiteness characterization (`Finset` total-exponent form) for
`genCayleyGraph α (S : Set G)` on a commutative group `G`. -/
theorem isBipartite_genCayleyGraph_coe_iff_forall_fun {α : MulAut G} {S : Finset G}
    (hS : IsGenCayleySet α (S : Set G)) :
    (genCayleyGraph α (S : Set G)).IsBipartite ↔
      ∀ k : G → ℕ, Odd (∑ s ∈ S, k s) → (∏ s ∈ S, s ^ k s) ∉ genCayleyOmega α := by
  rw [← not_iff_not, not_isBipartite_genCayleyGraph_coe_iff_exists_fun hS]
  push Not
  rfl

/-- **Bipartiteness criterion (`Set` form on finite commutative groups)**: for a generalized Cayley
subset `S : Set G` of a finite commutative group `G`, `genCayleyGraph α S` is not bipartite if and
only if there exists `k : S → ℕ` such that `∑ᶠ s : S, k s` is odd and
`∏ᶠ s : S, (s : G) ^ k s ∈ genCayleyOmega α`. -/
theorem not_isBipartite_genCayleyGraph_iff [Finite G] {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) :
    ¬ (genCayleyGraph α S).IsBipartite ↔
      ∃ k : S → ℕ, Odd (∑ᶠ s : S, k s) ∧ (∏ᶠ s : S, (s : G) ^ k s) ∈ genCayleyOmega α := by
  have hSfin : S.Finite := Set.toFinite S
  let T : Finset G := hSfin.toFinset
  have hTcoe : (T : Set G) = S := hSfin.coe_toFinset
  have hTFintype : Fintype S := Fintype.ofFinite S
  let e : {x // x ∈ T} ≃ S :=
    { toFun := fun x ↦ ⟨x.1, hSfin.mem_toFinset.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, hSfin.mem_toFinset.mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hST : IsGenCayleySet α (T : Set G) := hTcoe.symm ▸ hS
  have hiff : ¬ (genCayleyGraph α S).IsBipartite ↔
      ¬ (genCayleyGraph α (T : Set G)).IsBipartite := by rw [hTcoe]
  rw [hiff, not_isBipartite_genCayleyGraph_coe_iff hST]
  constructor
  · rintro ⟨k, hOdd, hprod⟩
    refine ⟨fun x ↦ k x.1 (e.symm x).2, ?_, ?_⟩
    · rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp e]
      simpa [e, Finset.univ_eq_attach] using hOdd
    · rw [finprod_eq_prod_of_fintype, ← Equiv.prod_comp e]
      simpa [e, Finset.univ_eq_attach] using hprod
  · rintro ⟨k, hOdd, hprod⟩
    refine ⟨fun s hs ↦ k (e ⟨s, hs⟩), ?_, ?_⟩
    · rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp e] at hOdd
      simpa [e, Finset.univ_eq_attach] using hOdd
    · rw [finprod_eq_prod_of_fintype, ← Equiv.prod_comp e] at hprod
      simpa [e, Finset.univ_eq_attach] using hprod

/-- Positive bipartiteness characterization (`Set` form) for `genCayleyGraph α S` on a finite
commutative group `G`. -/
theorem isBipartite_genCayleyGraph_iff [Finite G] {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) :
    (genCayleyGraph α S).IsBipartite ↔
      ∀ k : S → ℕ, Odd (∑ᶠ s : S, k s) → (∏ᶠ s : S, (s : G) ^ k s) ∉ genCayleyOmega α := by
  rw [← not_iff_not, not_isBipartite_genCayleyGraph_iff hS]
  push Not
  rfl

end BipartiteCriterion

/-! ### 3. Concrete Applications on $\mathbb{Z}_{14}$ and $\mathbb{Z}_2^2 \times \mathbb{Z}_6$ -/

section ExampleZ14

/-- Standard generator `g = ofAdd 1` of the cyclic group `Multiplicative (ZMod 14)`. -/
def z14Gen : Multiplicative (ZMod 14) :=
  Multiplicative.ofAdd (1 : ZMod 14)

/-- Definitional equality for `z14Gen`. -/
theorem z14Gen_def : z14Gen = Multiplicative.ofAdd (1 : ZMod 14) := by rfl

/-- The cubic subset `S₁ = {g, g³, g⁵}` of `Multiplicative (ZMod 14)`. -/
def z14ExampleSet : Finset (Multiplicative (ZMod 14)) :=
  {z14Gen, z14Gen ^ 3, z14Gen ^ 5}

/-- Definitional equality for `z14ExampleSet`. -/
theorem z14ExampleSet_def : z14ExampleSet = {z14Gen, z14Gen ^ 3, z14Gen ^ 5} := by rfl

/-- On `Multiplicative (ZMod 14)`, the inversion automorphism `invAut` is involutory. -/
theorem isInvolutory_invAut_z14 :
    IsInvolutory (invAut (Multiplicative (ZMod 14))) := by
  rw [isInvolutory_invAut_iff]
  exact ⟨z14Gen, by decide⟩

/-- On `Multiplicative (ZMod 14)` with `ι = invAut`, the coboundary subgroup `ω_ι` equals the
subgroup generated by `g²`. -/
theorem genCayleyOmega_invAut_z14 :
    genCayleyOmega (invAut (Multiplicative (ZMod 14))) =
      (Subgroup.zpowers (z14Gen ^ 2) : Set (Multiplicative (ZMod 14))) := by
  ext y
  simp only [mem_genCayleyOmega, invAut_apply, inv_inv, SetLike.mem_coe,
    Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(Multiplicative.toAdd x).val, ?_⟩
    have hx : z14Gen ^ (Multiplicative.toAdd x).val = x := by
      rw [z14Gen_def, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    rw [zpow_natCast, pow_right_comm, hx, sq]
  · rintro ⟨k, rfl⟩
    refine ⟨z14Gen ^ k, ?_⟩
    rw [← sq]
    change (z14Gen ^ k) ^ (2 : ℤ) = (z14Gen ^ (2 : ℤ)) ^ k
    rw [← zpow_mul, ← zpow_mul, mul_comm]

private lemma z14_not_mem_omega_of_mod_two_eq_one {x : Multiplicative (ZMod 14)}
    (hx : ZMod.castHom (by decide : 2 ∣ 14) (ZMod 2) (Multiplicative.toAdd x) = 1) :
    x ∉ genCayleyOmega (invAut (Multiplicative (ZMod 14))) := by
  rintro ⟨a, rfl⟩
  let π : ZMod 14 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 14) (ZMod 2)
  have h0 : π (Multiplicative.toAdd (invAut (Multiplicative (ZMod 14)) a⁻¹ * a)) = 0 := by
    simp only [invAut_apply, inv_inv, toAdd_mul, map_add]
    exact CharTwo.add_self_eq_zero (π (Multiplicative.toAdd a))
  exact absurd (h0.symm.trans hx) (by decide)

/-- The subset `S₁ = {g, g³, g⁵}` is contained in `Ω_ι(Z_{14})`. -/
theorem z14ExampleSet_subset_genCayleyBigOmega :
    (z14ExampleSet : Set (Multiplicative (ZMod 14))) ⊆
      genCayleyBigOmega (invAut (Multiplicative (ZMod 14))) := by
  intro s hs
  rw [z14ExampleSet_def] at hs
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hs
  rw [mem_genCayleyBigOmega, invAut_apply]
  refine ⟨?_, rfl⟩
  rcases hs with rfl | rfl | rfl
  · exact z14_not_mem_omega_of_mod_two_eq_one (by decide)
  · exact z14_not_mem_omega_of_mod_two_eq_one (by decide)
  · exact z14_not_mem_omega_of_mod_two_eq_one (by decide)

/-- `S₁ = {g, g³, g⁵}` is a generalized Cayley subset of `Multiplicative (ZMod 14)` induced by
`invAut`. -/
theorem isGenCayleySet_z14ExampleSet :
    IsGenCayleySet (invAut (Multiplicative (ZMod 14)))
      (z14ExampleSet : Set (Multiplicative (ZMod 14))) := by
  refine (isGenCayleySet_iff_disjoint_and_image_inv (invAut_mul_self _)).mpr ⟨?_, ?_⟩
  · refine Set.disjoint_left.mpr fun s hs hom ↦ ?_
    exact (z14ExampleSet_subset_genCayleyBigOmega hs).1 hom
  · ext s
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hs
      exact ⟨s⁻¹, Set.inv_mem_inv.mpr hs, by simp⟩

/-- The cubic generalized Cayley graph `GC(Z_{14}, {g, g³, g⁵}, ι)` is bipartite. -/
theorem isBipartite_genCayleyGraph_z14ExampleSet :
    (genCayleyGraph (invAut (Multiplicative (ZMod 14)))
      (z14ExampleSet : Set (Multiplicative (ZMod 14)))).IsBipartite := by
  rw [isBipartite_genCayleyGraph_coe_iff_forall_fun isGenCayleySet_z14ExampleSet]
  intro k hOdd
  have hne13 : z14Gen ≠ z14Gen ^ 3 := by decide
  have hne15 : z14Gen ≠ z14Gen ^ 5 := by decide
  have hne35 : z14Gen ^ 3 ≠ z14Gen ^ 5 := by decide
  have hsum :
      (∑ s ∈ z14ExampleSet, k s) = k z14Gen + k (z14Gen ^ 3) + k (z14Gen ^ 5) := by
    rw [z14ExampleSet_def, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
    · simp [hne35]
    · simp [hne13, hne15]
  have hprod :
      (∏ s ∈ z14ExampleSet, s ^ k s) =
        z14Gen ^ (k z14Gen + 3 * k (z14Gen ^ 3) + 5 * k (z14Gen ^ 5)) := by
    rw [z14ExampleSet_def, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton]
    · rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, add_assoc]
    · simp [hne35]
    · simp [hne13, hne15]
  rw [hsum] at hOdd
  rcases hOdd with ⟨m, hm⟩
  have hOddExp : Odd (k z14Gen + 3 * k (z14Gen ^ 3) + 5 * k (z14Gen ^ 5)) :=
    ⟨m + k (z14Gen ^ 3) + 2 * k (z14Gen ^ 5), by omega⟩
  rw [hprod]
  apply z14_not_mem_omega_of_mod_two_eq_one
  rcases hOddExp with ⟨q, hq⟩
  rw [hq, z14Gen_def, ← ofAdd_nsmul, nsmul_one, toAdd_ofAdd, map_natCast]
  have htwo : (2 : ZMod 2) = 0 := rfl
  simp [htwo]

end ExampleZ14

section ExampleZ2SqZ6

/-- Involutory group automorphism `α` of `Multiplicative (ZMod 2 × ZMod 2 × ZMod 6)` sending
`(a, b, c)` to `(a, b + (c mod 2), c)`. -/
def z2SqZ6Aut : MulAut (Multiplicative (ZMod 2 × ZMod 2 × ZMod 6)) where
  toFun x :=
    let p := Multiplicative.toAdd x
    Multiplicative.ofAdd (p.1, p.2.1 + ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) p.2.2, p.2.2)
  invFun x :=
    let p := Multiplicative.toAdd x
    Multiplicative.ofAdd (p.1, p.2.1 + ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) p.2.2, p.2.2)
  left_inv x := by
    rcases x with ⟨a, b, c⟩
    change Multiplicative.ofAdd
      (a, b + ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) c +
        ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) c, c) = Multiplicative.ofAdd (a, b, c)
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  right_inv x := by
    rcases x with ⟨a, b, c⟩
    change Multiplicative.ofAdd
      (a, b + ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) c +
        ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) c, c) = Multiplicative.ofAdd (a, b, c)
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  map_mul' x y := by
    rcases x with ⟨a₁, b₁, c₁⟩
    rcases y with ⟨a₂, b₂, c₂⟩
    change Multiplicative.ofAdd
      (a₁ + a₂, (b₁ + b₂) + ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) (c₁ + c₂), c₁ + c₂) =
      Multiplicative.ofAdd
        (a₁ + a₂,
          (b₁ + ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) c₁) +
            (b₂ + ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) c₂),
          c₁ + c₂)
    rw [map_add, add_add_add_comm]

@[simp, grind =]
theorem z2SqZ6Aut_ofAdd (a b : ZMod 2) (c : ZMod 6) :
    z2SqZ6Aut (Multiplicative.ofAdd (a, b, c)) =
      Multiplicative.ofAdd (a, b + ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) c, c) := by rfl

/-- Action of `z2SqZ6Aut` on the three standard generators `(1, 0, 0)`, `(0, 1, 0)`,
`(0, 0, 1)`. -/
theorem z2SqZ6Aut_generators :
    z2SqZ6Aut (Multiplicative.ofAdd (1, 0, 0)) = Multiplicative.ofAdd (1, 0, 0) ∧
      z2SqZ6Aut (Multiplicative.ofAdd (0, 1, 0)) = Multiplicative.ofAdd (0, 1, 0) ∧
      z2SqZ6Aut (Multiplicative.ofAdd (0, 0, 1)) = Multiplicative.ofAdd (0, 1, 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- `z2SqZ6Aut` is an involutory automorphism of `Multiplicative (ZMod 2 × ZMod 2 × ZMod 6)`. -/
theorem isInvolutory_z2SqZ6Aut : IsInvolutory z2SqZ6Aut := by
  refine isInvolutory_iff.mpr ⟨?_, ?_⟩
  · apply MulEquiv.ext
    intro x
    rcases x with ⟨a, b, c⟩
    change Multiplicative.ofAdd
      (a, b + ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) c +
        ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) c, c) = Multiplicative.ofAdd (a, b, c)
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · intro h1
    have h := DFunLike.congr_fun h1 (Multiplicative.ofAdd (0, 0, 1))
    exact absurd h (by decide)

/-- The cubic subset `S₂ = {(1, 0, 0), (0, 0, 2), (0, 0, 4)}` of
`Multiplicative (ZMod 2 × ZMod 2 × ZMod 6)`. -/
def z2SqZ6ExampleSet : Finset (Multiplicative (ZMod 2 × ZMod 2 × ZMod 6)) :=
  {Multiplicative.ofAdd (1, 0, 0), Multiplicative.ofAdd (0, 0, 2), Multiplicative.ofAdd (0, 0, 4)}

/-- Definitional equality for `z2SqZ6ExampleSet`. -/
theorem z2SqZ6ExampleSet_def :
    z2SqZ6ExampleSet =
      {Multiplicative.ofAdd (1, 0, 0), Multiplicative.ofAdd (0, 0, 2),
        Multiplicative.ofAdd (0, 0, 4)} := by rfl

/-- In `Multiplicative (ZMod 2 × ZMod 2 × ZMod 6)`, `(1, 0, 0)` belongs to
`genCayleyBigOmega z2SqZ6Aut`. -/
theorem z2SqZ6Example_mem_genCayleyBigOmega :
    Multiplicative.ofAdd (1, 0, 0) ∈ genCayleyBigOmega z2SqZ6Aut := by
  rw [mem_genCayleyBigOmega]
  refine ⟨?_, by decide⟩
  rintro ⟨x, hEq⟩
  rcases x with ⟨a, b, c⟩
  have h1 := congrArg (fun z ↦ (Multiplicative.toAdd z).1) hEq
  change (-a + a : ZMod 2) = 1 at h1
  simp only [neg_add_cancel] at h1
  exact absurd h1 (by decide)

/-- In `Multiplicative (ZMod 2 × ZMod 2 × ZMod 6)`, `{(0, 0, 2), (0, 0, 4)}` is contained in
`genCayleyMho z2SqZ6Aut`. -/
theorem z2SqZ6Example_subset_genCayleyMho :
    ({Multiplicative.ofAdd (0, 0, 2), Multiplicative.ofAdd (0, 0, 4)} :
        Set (Multiplicative (ZMod 2 × ZMod 2 × ZMod 6))) ⊆
      genCayleyMho z2SqZ6Aut := by
  rintro x (rfl | rfl) <;> rw [mem_genCayleyMho] <;> decide

/-- `S₂ = {(1, 0, 0), (0, 0, 2), (0, 0, 4)}` is a generalized Cayley subset induced by
`z2SqZ6Aut`. -/
theorem isGenCayleySet_z2SqZ6ExampleSet :
    IsGenCayleySet z2SqZ6Aut
      (z2SqZ6ExampleSet : Set (Multiplicative (ZMod 2 × ZMod 2 × ZMod 6))) := by
  refine (isGenCayleySet_iff_disjoint_and_image_inv isInvolutory_z2SqZ6Aut.mul_self).mpr ⟨?_, ?_⟩
  · refine Set.disjoint_left.mpr fun s hs hom ↦ ?_
    rw [z2SqZ6ExampleSet_def] at hs
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · exact z2SqZ6Example_mem_genCayleyBigOmega.1 hom
    · exact Set.disjoint_left.mp
        (disjoint_genCayleyOmega_genCayleyMho isInvolutory_z2SqZ6Aut.mul_self) hom
        (z2SqZ6Example_subset_genCayleyMho (Or.inl rfl))
    · exact Set.disjoint_left.mp
        (disjoint_genCayleyOmega_genCayleyMho isInvolutory_z2SqZ6Aut.mul_self) hom
        (z2SqZ6Example_subset_genCayleyMho (Or.inr rfl))
  · ext x
    rw [z2SqZ6ExampleSet_def]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_image, Set.mem_inv,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' :
          y = Multiplicative.ofAdd (1, 0, 0) ∨
            y = Multiplicative.ofAdd (0, 0, 4) ∨
            y = Multiplicative.ofAdd (0, 0, 2) := by
        rcases hy with h | h | h
        · exact Or.inl (inv_eq_iff_eq_inv.mp h)
        · exact Or.inr (Or.inl (inv_eq_iff_eq_inv.mp h))
        · exact Or.inr (Or.inr (inv_eq_iff_eq_inv.mp h))
      rcases hy' with rfl | rfl | rfl <;> decide
    · rintro (rfl | rfl | rfl)
      · exact ⟨Multiplicative.ofAdd (1, 0, 0), Or.inl (by decide), by decide⟩
      · exact ⟨Multiplicative.ofAdd (0, 0, 2), Or.inr (Or.inr (by decide)), by decide⟩
      · exact ⟨Multiplicative.ofAdd (0, 0, 4), Or.inr (Or.inl (by decide)), by decide⟩

/-- The cubic generalized Cayley graph `GC(Z_2² × Z_6, S₂, α)` is not bipartite, witnessed via the
odd-exponent product `(0, 0, 2)³ = 1 ∈ ω_α`. -/
theorem not_isBipartite_genCayleyGraph_z2SqZ6ExampleSet :
    ¬ (genCayleyGraph z2SqZ6Aut
      (z2SqZ6ExampleSet : Set (Multiplicative (ZMod 2 × ZMod 2 × ZMod 6)))).IsBipartite := by
  rw [not_isBipartite_genCayleyGraph_coe_iff_exists_fun isGenCayleySet_z2SqZ6ExampleSet]
  let u₀ : Multiplicative (ZMod 2 × ZMod 2 × ZMod 6) := Multiplicative.ofAdd (0, 0, 2)
  refine ⟨fun s ↦ if s = u₀ then 3 else 0, ?_, ?_⟩
  · rw [Finset.sum_ite_eq' z2SqZ6ExampleSet u₀]
    have hu₀ : u₀ ∈ z2SqZ6ExampleSet := by decide
    simp only [hu₀, ↓reduceIte]
    exact ⟨1, rfl⟩
  · have hpow : ∀ s : Multiplicative (ZMod 2 × ZMod 2 × ZMod 6),
        s ^ (if s = u₀ then 3 else 0) = if s = u₀ then u₀ ^ 3 else 1 := by
      intro s
      by_cases hs : s = u₀ <;> simp [hs]
    simp_rw [hpow]
    rw [Finset.prod_ite_eq' z2SqZ6ExampleSet u₀]
    have hu₀ : u₀ ∈ z2SqZ6ExampleSet := by decide
    have hcube : u₀ ^ 3 = 1 := by decide
    simp only [hu₀, ↓reduceIte, hcube]
    exact one_mem_genCayleyOmega z2SqZ6Aut

end ExampleZ2SqZ6

end Papers.arxiv_2310_19370
