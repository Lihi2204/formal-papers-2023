module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik D. Demaine, Yael Kirkpatrick, Rebecca
   Lin, "Graph Threading", arXiv:2309.10122, https://arxiv.org/abs/2309.10122, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2024.38. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10122.LocalToGlobal
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Graph Threading: Maximum Visits to One Edge

Formalization of Section 3.2 (Lemma 3.5, `lm:dmax`) and its weighted extension (Section 4.2,
`main.tex:723`) of *Graph Threading* (Demaine, Kirkpatrick, and Lin, `arXiv:2309.10122`):

- **Core step reduction** (`exists_strictly_smaller_of_ge_maxDegree`): any local threading visiting
  some edge at least `Δ = G.maxDegree` times can be strictly reduced on at least one edge without
  increasing any edge count, handling both endpoints of degree `≥ 3` and maximal degree-`2`
  components (including both distinct-endpoint paths `w₁ ≠ w_ℓ` and self-returning ears `w₁ = w_ℓ`).
- **Weighted and unweighted Lemma 3.5** (`weighted_optimal_max_visits_le`, `optimal_max_visits_le`,
  `optimalThreading_max_visits_le`, `weightedOptimalThreading_max_visits_le`): every optimal
  threading visits each edge at most `Δ - 1` times.
-/

public section

namespace Papers.arxiv_2309_10122

section MaxVisitsBound

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Local check at a vertex `v` of degree `≥ 3` when a single incident max-count edge `u₀v`
(with `x_{u₀v} = M ≥ Δ`) is decremented by `2`. -/
private lemma local_constraints_after_sub_one
    (x : Sym2 V → ℕ) (hx : IsLocalThreading G x)
    (v u₀ : V) (hu₀ : G.Adj v u₀) (hdv : 3 ≤ G.degree v)
    (hmax : ∀ w ∈ G.neighborFinset v, x s(w, v) ≤ x s(u₀, v))
    (hge : G.maxDegree ≤ x s(u₀, v)) :
    let x' : Sym2 V → ℕ := fun e ↦ if e = s(u₀, v) then x e - 2 else x e
    (∀ u ∈ G.neighborFinset v, 1 ≤ x' s(u, v)) ∧
    Even (∑ u ∈ G.neighborFinset v, x' s(u, v)) ∧
    (∀ u ∈ G.neighborFinset v, x' s(u, v) ≤ ∑ w ∈ (G.neighborFinset v).erase u, x' s(w, v)) ∧
    2 * (G.degree v - 1) ≤ ∑ u ∈ G.neighborFinset v, x' s(u, v) := by
  intro x'
  have hu₀_mem : u₀ ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u₀).2 hu₀
  have hdv_le : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
  have hM : 3 ≤ x s(u₀, v) := by omega
  have hsum_drop : ∑ u ∈ G.neighborFinset v, x' s(u, v) + 2 =
      ∑ u ∈ G.neighborFinset v, x s(u, v) := by
    rw [← Finset.add_sum_erase _ (fun u ↦ x' s(u, v)) hu₀_mem,
      ← Finset.add_sum_erase _ (fun u ↦ x s(u, v)) hu₀_mem]
    have her : ∑ u ∈ (G.neighborFinset v).erase u₀, x' s(u, v) =
        ∑ u ∈ (G.neighborFinset v).erase u₀, x s(u, v) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hne : s(u, v) ≠ s(u₀, v) := by
        intro hEq
        rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (Finset.mem_erase.1 hu).1 h1
        · exact G.ne_of_adj hu₀ h2
      simp [x', hne]
    rw [her]
    have hx'0 : x' s(u₀, v) = x s(u₀, v) - 2 := by simp [x']
    rw [hx'0]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    dsimp [x']
    split_ifs with heq
    · rw [heq]; omega
    · exact hx.c1 u v ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm
  · rcases hx.c2 v with ⟨t, ht⟩
    exact ⟨t - 1, by omega⟩
  · intro u hu
    by_cases hu_eq : u = u₀
    · subst hu_eq
      have her : ∑ w ∈ (G.neighborFinset v).erase u, x' s(w, v) =
          ∑ w ∈ (G.neighborFinset v).erase u, x s(w, v) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hne : s(w, v) ≠ s(u, v) := by
          intro hEq
          rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (Finset.mem_erase.1 hw).1 h1
          · exact G.ne_of_adj hu₀ h2
        simp [x', hne]
      rw [her]
      have hx'u : x' s(u, v) = x s(u, v) - 2 := by simp [x']
      rw [hx'u]
      have hc3 := hx.c3 u v hu₀.symm
      omega
    · have hu_ne_edge : s(u, v) ≠ s(u₀, v) := by
        intro hEq
        rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hu_eq h1
        · exact G.ne_of_adj hu₀ h2
      have hx'u : x' s(u, v) = x s(u, v) := by simp [x', hu_ne_edge]
      have hu₀_in_er : u₀ ∈ (G.neighborFinset v).erase u :=
        Finset.mem_erase.2 ⟨Ne.symm hu_eq, hu₀_mem⟩
      by_cases hd4 : 4 ≤ G.degree v
      · have hcard_rem : (((G.neighborFinset v).erase u).erase u₀).card = G.degree v - 2 := by
          rw [Finset.card_erase_of_mem hu₀_in_er, Finset.card_erase_of_mem hu,
            SimpleGraph.card_neighborFinset_eq_degree]
          omega
        have hrem_ge : G.degree v - 2 ≤
            ∑ w ∈ ((G.neighborFinset v).erase u).erase u₀, x' s(w, v) := by
          calc
            G.degree v - 2 = ∑ _w ∈ ((G.neighborFinset v).erase u).erase u₀, 1 := by
              simp [hcard_rem]
            _ ≤ ∑ w ∈ ((G.neighborFinset v).erase u).erase u₀, x' s(w, v) := by
              refine Finset.sum_le_sum fun w hw ↦ ?_
              have hw' : w ∈ G.neighborFinset v :=
                Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
              dsimp [x']
              split_ifs with heq
              · rw [heq]; omega
              · exact hx.c1 w v ((SimpleGraph.mem_neighborFinset G v w).1 hw').symm
        rw [← Finset.add_sum_erase _ (fun w ↦ x' s(w, v)) hu₀_in_er, hx'u]
        have hx'0 : x' s(u₀, v) = x s(u₀, v) - 2 := by simp [x']
        rw [hx'0]
        have hle := hmax u hu
        omega
      · have hd3 : G.degree v = 3 := by omega
        have hcard_rem : (((G.neighborFinset v).erase u).erase u₀).card = 1 := by
          rw [Finset.card_erase_of_mem hu₀_in_er, Finset.card_erase_of_mem hu,
            SimpleGraph.card_neighborFinset_eq_degree, hd3]
        obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.1 hcard_rem
        have hu₂_mem_rem : u₂ ∈ ((G.neighborFinset v).erase u).erase u₀ := by
          rw [hu₂_eq]; exact Finset.mem_singleton_self u₂
        have hu₂_ne_u₀ : u₂ ≠ u₀ := (Finset.mem_erase.1 hu₂_mem_rem).1
        have hu₂_mem : u₂ ∈ G.neighborFinset v :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₂_mem_rem)
        have hu₂_ne_edge : s(u₂, v) ≠ s(u₀, v) := by
          intro hEq
          rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hu₂_ne_u₀ h1
          · exact G.ne_of_adj hu₀ h2
        have hx'2 : x' s(u₂, v) = x s(u₂, v) := by simp [x', hu₂_ne_edge]
        have hsum_er_eq : ∑ w ∈ (G.neighborFinset v).erase u, x' s(w, v) =
            (x s(u₀, v) - 2) + x s(u₂, v) := by
          rw [← Finset.add_sum_erase _ (fun w ↦ x' s(w, v)) hu₀_in_er, hu₂_eq,
            Finset.sum_singleton, hx'2]
          have hx'0 : x' s(u₀, v) = x s(u₀, v) - 2 := by simp [x']
          rw [hx'0]
        have htot_eq : ∑ w ∈ G.neighborFinset v, x s(w, v) =
            x s(u, v) + (x s(u₀, v) + x s(u₂, v)) := by
          rw [← Finset.add_sum_erase _ (fun w ↦ x s(w, v)) hu,
            ← Finset.add_sum_erase _ (fun w ↦ x s(w, v)) hu₀_in_er, hu₂_eq, Finset.sum_singleton]
        have hc2 := hx.c2 v
        rw [htot_eq] at hc2
        have hle := hmax u hu
        have h1_u2 := hx.c1 u₂ v ((SimpleGraph.mem_neighborFinset G v u₂).1 hu₂_mem).symm
        rw [hx'u, hsum_er_eq]
        rcases hc2 with ⟨t, ht⟩
        omega
  · have hc3 := hx.c3 u₀ v hu₀.symm
    have hsplit : x s(u₀, v) + ∑ w ∈ (G.neighborFinset v).erase u₀, x s(w, v) =
        ∑ w ∈ G.neighborFinset v, x s(w, v) :=
      Finset.add_sum_erase (G.neighborFinset v) (fun w ↦ x s(w, v)) hu₀_mem
    omega

/-- Local check at a vertex `v` of degree `≥ 3` when TWO distinct incident max-count edges
`u₁v` and `u₂v` (both with `x = M ≥ Δ`) are each decremented by `2` (the `w₁ = w_ℓ` ear case
in Lemma 3.5). -/
private lemma local_constraints_after_sub_two
    (x : Sym2 V → ℕ) (hx : IsLocalThreading G x)
    (v u₁ u₂ : V) (hu₁ : G.Adj v u₁) (hu₂ : G.Adj v u₂) (h12 : u₁ ≠ u₂)
    (hdv : 3 ≤ G.degree v)
    (hEq12 : x s(u₁, v) = x s(u₂, v))
    (hmax : ∀ w ∈ G.neighborFinset v, x s(w, v) ≤ x s(u₁, v))
    (hge : G.maxDegree ≤ x s(u₁, v)) :
    let x' : Sym2 V → ℕ :=
      fun e ↦ if e = s(u₁, v) ∨ e = s(u₂, v) then x e - 2 else x e
    (∀ u ∈ G.neighborFinset v, 1 ≤ x' s(u, v)) ∧
    Even (∑ u ∈ G.neighborFinset v, x' s(u, v)) ∧
    (∀ u ∈ G.neighborFinset v, x' s(u, v) ≤ ∑ w ∈ (G.neighborFinset v).erase u, x' s(w, v)) ∧
    2 * (G.degree v - 1) ≤ ∑ u ∈ G.neighborFinset v, x' s(u, v) := by
  intro x'
  have hu₁_mem : u₁ ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u₁).2 hu₁
  have hu₂_mem : u₂ ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u₂).2 hu₂
  have hu₂_er : u₂ ∈ (G.neighborFinset v).erase u₁ := Finset.mem_erase.2 ⟨h12.symm, hu₂_mem⟩
  have hdv_le : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
  have hM : 3 ≤ x s(u₁, v) := by omega
  have hx'1 : x' s(u₁, v) = x s(u₁, v) - 2 := by simp [x']
  have hx'2 : x' s(u₂, v) = x s(u₂, v) - 2 := by simp [x']
  have hx'_other : ∀ w ∈ ((G.neighborFinset v).erase u₁).erase u₂, x' s(w, v) = x s(w, v) := by
    intro w hw
    have hw2 : w ≠ u₂ := (Finset.mem_erase.1 hw).1
    have hw1 : w ≠ u₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hw).2).1
    have hnot : ¬(s(w, v) = s(u₁, v) ∨ s(w, v) = s(u₂, v)) := by
      rintro (hEq | hEq)
      · rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hw1 h1
        · exact G.ne_of_adj hu₁ h2
      · rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hw2 h1
        · exact G.ne_of_adj hu₂ h2
    dsimp only [x']
    split_ifs
    rfl
  have hsum_drop : ∑ u ∈ G.neighborFinset v, x' s(u, v) + 4 =
      ∑ u ∈ G.neighborFinset v, x s(u, v) := by
    rw [← Finset.add_sum_erase _ (fun u ↦ x' s(u, v)) hu₁_mem,
      ← Finset.add_sum_erase _ (fun u ↦ x' s(u, v)) hu₂_er,
      ← Finset.add_sum_erase _ (fun u ↦ x s(u, v)) hu₁_mem,
      ← Finset.add_sum_erase _ (fun u ↦ x s(u, v)) hu₂_er]
    rw [Finset.sum_congr rfl hx'_other, hx'1, hx'2]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    dsimp [x']
    split_ifs with h
    · rcases h with h | h <;> rw [h] <;> omega
    · exact hx.c1 u v ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm
  · rcases hx.c2 v with ⟨t, ht⟩
    exact ⟨t - 2, by omega⟩
  · intro u hu
    by_cases h1 : u = u₁
    · subst h1
      have hle : x' s(u₂, v) ≤ ∑ w ∈ (G.neighborFinset v).erase u, x' s(w, v) :=
        Finset.single_le_sum (f := fun w ↦ x' s(w, v)) (fun _ _ ↦ Nat.zero_le _) hu₂_er
      rw [hx'2] at hle
      rw [hx'1]
      omega
    · by_cases h2 : u = u₂
      · subst h2
        have hu₁_er : u₁ ∈ (G.neighborFinset v).erase u := Finset.mem_erase.2 ⟨h12, hu₁_mem⟩
        have hle : x' s(u₁, v) ≤ ∑ w ∈ (G.neighborFinset v).erase u, x' s(w, v) :=
          Finset.single_le_sum (f := fun w ↦ x' s(w, v)) (fun _ _ ↦ Nat.zero_le _) hu₁_er
        rw [hx'1] at hle
        rw [hx'2]
        omega
      · have hu_rem : u ∈ ((G.neighborFinset v).erase u₁).erase u₂ :=
          Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hu⟩⟩
        have hx'u : x' s(u, v) = x s(u, v) := hx'_other u hu_rem
        have hu₁_er : u₁ ∈ (G.neighborFinset v).erase u := Finset.mem_erase.2 ⟨Ne.symm h1, hu₁_mem⟩
        have hu₂_er' : u₂ ∈ ((G.neighborFinset v).erase u).erase u₁ :=
          Finset.mem_erase.2 ⟨h12.symm, Finset.mem_erase.2 ⟨Ne.symm h2, hu₂_mem⟩⟩
        by_cases hd4 : 4 ≤ G.degree v
        · have hcard_rem :
              ((((G.neighborFinset v).erase u).erase u₁).erase u₂).card = G.degree v - 3 := by
            rw [Finset.card_erase_of_mem hu₂_er', Finset.card_erase_of_mem hu₁_er,
              Finset.card_erase_of_mem hu, SimpleGraph.card_neighborFinset_eq_degree]
            omega
          have hrem_ge : G.degree v - 3 ≤
              ∑ w ∈ (((G.neighborFinset v).erase u).erase u₁).erase u₂, x' s(w, v) := by
            calc
              G.degree v - 3 = ∑ _w ∈ (((G.neighborFinset v).erase u).erase u₁).erase u₂, 1 := by
                simp [hcard_rem]
              _ ≤ ∑ w ∈ (((G.neighborFinset v).erase u).erase u₁).erase u₂, x' s(w, v) := by
                refine Finset.sum_le_sum fun w hw ↦ ?_
                have hw' : w ∈ G.neighborFinset v :=
                  Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
                dsimp [x']
                split_ifs with h
                · rcases h with h | h <;> rw [h] <;> omega
                · exact hx.c1 w v ((SimpleGraph.mem_neighborFinset G v w).1 hw').symm
          rw [← Finset.add_sum_erase _ (fun w ↦ x' s(w, v)) hu₁_er,
            ← Finset.add_sum_erase _ (fun w ↦ x' s(w, v)) hu₂_er',
            hx'u, hx'1, hx'2]
          have hle := hmax u hu
          omega
        · have hd3 : G.degree v = 3 := by omega
          have hcard_rem : ((G.neighborFinset v).erase u₁ |>.erase u₂).card = 1 := by
            rw [Finset.card_erase_of_mem hu₂_er, Finset.card_erase_of_mem hu₁_mem,
              SimpleGraph.card_neighborFinset_eq_degree, hd3]
          have hrem_eq : ((G.neighborFinset v).erase u₁).erase u₂ = {u} := by
            obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hcard_rem
            have : u = z := Finset.mem_singleton.1 (hz ▸ hu_rem)
            subst this; exact hz
          have htot : ∑ w ∈ G.neighborFinset v, x s(w, v) =
              x s(u₁, v) + (x s(u₂, v) + x s(u, v)) := by
            rw [← Finset.add_sum_erase _ (fun w ↦ x s(w, v)) hu₁_mem,
              ← Finset.add_sum_erase _ (fun w ↦ x s(w, v)) hu₂_er, hrem_eq, Finset.sum_singleton]
          have hc2 := hx.c2 v
          rw [htot] at hc2
          have hle := hmax u hu
          have hge_sum : x' s(u₁, v) + x' s(u₂, v) ≤
              ∑ w ∈ (G.neighborFinset v).erase u, x' s(w, v) := by
            rw [← Finset.add_sum_erase _ (fun w ↦ x' s(w, v)) hu₁_er,
              ← Finset.add_sum_erase _ (fun w ↦ x' s(w, v)) hu₂_er']
            omega
          rw [hx'u]
          rw [hx'1, hx'2] at hge_sum
          rcases hc2 with ⟨t, ht⟩
          omega
  · by_cases hd4 : 4 ≤ G.degree v
    · have hcard_rem : (((G.neighborFinset v).erase u₁).erase u₂).card = G.degree v - 2 := by
        rw [Finset.card_erase_of_mem hu₂_er, Finset.card_erase_of_mem hu₁_mem,
          SimpleGraph.card_neighborFinset_eq_degree]
        omega
      have hrem_ge : G.degree v - 2 ≤
          ∑ w ∈ ((G.neighborFinset v).erase u₁).erase u₂, x' s(w, v) := by
        calc
          G.degree v - 2 = ∑ _w ∈ ((G.neighborFinset v).erase u₁).erase u₂, 1 := by
            simp [hcard_rem]
          _ ≤ ∑ w ∈ ((G.neighborFinset v).erase u₁).erase u₂, x' s(w, v) := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hw' : w ∈ G.neighborFinset v :=
              Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
            rw [hx'_other w hw]
            exact hx.c1 w v ((SimpleGraph.mem_neighborFinset G v w).1 hw').symm
      rw [← Finset.add_sum_erase _ (fun w ↦ x' s(w, v)) hu₁_mem,
        ← Finset.add_sum_erase _ (fun w ↦ x' s(w, v)) hu₂_er, hx'1, hx'2]
      omega
    · have hd3 : G.degree v = 3 := by omega
      have hcard_rem : (((G.neighborFinset v).erase u₁).erase u₂).card = 1 := by
        rw [Finset.card_erase_of_mem hu₂_er, Finset.card_erase_of_mem hu₁_mem,
          SimpleGraph.card_neighborFinset_eq_degree, hd3]
      obtain ⟨u₃, hu₃_eq⟩ := Finset.card_eq_one.1 hcard_rem
      have hu₃_rem : u₃ ∈ ((G.neighborFinset v).erase u₁).erase u₂ := by
        rw [hu₃_eq]; exact Finset.mem_singleton_self u₃
      have hu₃_mem : u₃ ∈ G.neighborFinset v :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₃_rem)
      have htot : ∑ w ∈ G.neighborFinset v, x s(w, v) =
          x s(u₁, v) + (x s(u₂, v) + x s(u₃, v)) := by
        rw [← Finset.add_sum_erase _ (fun w ↦ x s(w, v)) hu₁_mem,
          ← Finset.add_sum_erase _ (fun w ↦ x s(w, v)) hu₂_er, hu₃_eq, Finset.sum_singleton]
      have hc2 := hx.c2 v
      rw [htot] at hc2
      have h1_u3 := hx.c1 u₃ v ((SimpleGraph.mem_neighborFinset G v u₃).1 hu₃_mem).symm
      rcases hc2 with ⟨t, ht⟩
      omega

/-- **Core step-reduction for Lemma 3.5 (`lm:dmax`) and its weighted extension (Section 4.2)**:
If a local threading `x` of a connected graph `G` with `δ(G) ≥ 2` visits some edge at least
`Δ = G.maxDegree` times, then there exists a local threading `x'` with `x' e ≤ x e` on every edge
and `x' e < x e` on at least one edge. -/
theorem exists_strictly_smaller_of_ge_maxDegree
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (x : Sym2 V → ℕ) (hx : IsLocalThreading G x)
    (hbig : ∃ e ∈ G.edgeSet, G.maxDegree ≤ x e) :
    ∃ x' : Sym2 V → ℕ,
      IsLocalThreading G x' ∧
      (∀ e ∈ G.edgeSet, x' e ≤ x e) ∧
      (∃ e ∈ G.edgeSet, x' e < x e) := by
  classical
  have hneV : Nonempty V := hconn.nonempty
  obtain ⟨vMax, hvMax⟩ := G.exists_maximal_degree_vertex
  have hΔ_ge2 : 2 ≤ G.maxDegree := by rw [hvMax]; exact hmin vMax
  -- Case 1: Δ = 2 (2-regular graph); constant `1` is a valid local threading.
  by_cases hΔ2 : G.maxDegree = 2
  · have hdeg2 : ∀ v : V, G.degree v = 2 := fun v ↦ by
      have h1 := hmin v
      have h2 := G.degree_le_maxDegree v
      omega
    refine ⟨fun _ ↦ 1, ?_, fun e he ↦ ?_, ?_⟩
    · exact
        { c1 := fun _ _ _ ↦ le_rfl
          c2 := fun v ↦ by
            simp only [Finset.sum_const, smul_eq_mul, mul_one,
              SimpleGraph.card_neighborFinset_eq_degree, hdeg2 v]
            exact ⟨1, rfl⟩
          c3 := fun u v huv ↦ by
            have hu : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).2 huv.symm
            simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hu,
              SimpleGraph.card_neighborFinset_eq_degree, hdeg2 v]
            omega
          c4 := fun v ↦ by
            simp only [Finset.sum_const, smul_eq_mul, mul_one,
              SimpleGraph.card_neighborFinset_eq_degree, hdeg2 v]
            omega }
    · rcases e with ⟨a, b⟩
      exact hx.c1 a b he
    · rcases hbig with ⟨e₀, he₀, hle⟩
      exact ⟨e₀, he₀, by dsimp; omega⟩
  -- Case 2: Δ ≥ 3. Pick an edge `e₀` maximizing `x` over `G.edgeFinset`.
  have hΔ3 : 3 ≤ G.maxDegree := by omega
  have hE_ne : G.edgeFinset.Nonempty := by
    rcases hbig with ⟨e, he, _⟩
    exact ⟨e, (SimpleGraph.mem_edgeFinset).2 he⟩
  obtain ⟨e₀, he₀_mem, he₀_max⟩ := Finset.exists_max_image G.edgeFinset x hE_ne
  have hM_ge : G.maxDegree ≤ x e₀ := by
    rcases hbig with ⟨e, he, hle⟩
    exact hle.trans (he₀_max e ((SimpleGraph.mem_edgeFinset).2 he))
  have hM_ge3 : 3 ≤ x e₀ := by omega
  obtain ⟨u₀, v₀, he₀_eq⟩ : ∃ u₀ v₀, e₀ = s(u₀, v₀) := by
    rcases e₀ with ⟨a, b⟩
    exact ⟨a, b, rfl⟩
  have huv₀ : G.Adj u₀ v₀ := (SimpleGraph.mem_edgeFinset).1 (he₀_eq ▸ he₀_mem)
  -- Subcase 2a: Both endpoints of `e₀` have degree ≥ 3.
  by_cases hboth : 3 ≤ G.degree u₀ ∧ 3 ≤ G.degree v₀
  · let x' : Sym2 V → ℕ := fun e ↦ if e = s(u₀, v₀) then x e - 2 else x e
    have hx'u := local_constraints_after_sub_one G x hx u₀ v₀ huv₀ hboth.1
      (fun w hw ↦ by
        rw [Sym2.eq_swap (a := v₀) (b := u₀), ← he₀_eq]
        exact he₀_max s(w, u₀)
          ((SimpleGraph.mem_edgeFinset).2 ((SimpleGraph.mem_neighborFinset G u₀ w).1 hw).symm))
      (by rw [Sym2.eq_swap, ← he₀_eq]; exact hM_ge)
    have hx'v := local_constraints_after_sub_one G x hx v₀ u₀ huv₀.symm hboth.2
      (fun w hw ↦ by
        rw [← he₀_eq]
        exact he₀_max s(w, v₀)
          ((SimpleGraph.mem_edgeFinset).2 ((SimpleGraph.mem_neighborFinset G v₀ w).1 hw).symm))
      (by rw [← he₀_eq]; exact hM_ge)
    have hx'u_eq : (fun e ↦ if e = s(v₀, u₀) then x e - 2 else x e) = x' := by
      funext e; simp [x', Sym2.eq_swap]
    rw [hx'u_eq] at hx'u
    have hx'_loc : IsLocalThreading G x' :=
      { c1 := fun a b hab ↦ by
          dsimp [x']
          split_ifs with h
          · rw [h, ← he₀_eq]; omega
          · exact hx.c1 a b hab
        c2 := fun v ↦ by
          by_cases hv1 : v = u₀
          · subst hv1; exact hx'u.2.1
          · by_cases hv2 : v = v₀
            · subst hv2; exact hx'v.2.1
            · have hs : ∑ w ∈ G.neighborFinset v, x' s(w, v) =
                  ∑ w ∈ G.neighborFinset v, x s(w, v) := by
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                have hne : s(w, v) ≠ s(u₀, v₀) := by
                  intro hEq
                  rcases Sym2.eq_iff.1 hEq with ⟨_, h⟩ | ⟨_, h⟩
                  · exact hv2 h
                  · exact hv1 h
                simp [x', hne]
              rw [hs]; exact hx.c2 v
        c3 := fun a v hav ↦ by
          by_cases hv1 : v = u₀
          · subst hv1
            exact hx'u.2.2.1 a ((SimpleGraph.mem_neighborFinset G v a).2 hav.symm)
          · by_cases hv2 : v = v₀
            · subst hv2
              exact hx'v.2.2.1 a ((SimpleGraph.mem_neighborFinset G v a).2 hav.symm)
            · have hne : ∀ w : V, s(w, v) ≠ s(u₀, v₀) := fun w hEq ↦ by
                rcases Sym2.eq_iff.1 hEq with ⟨_, h⟩ | ⟨_, h⟩
                · exact hv2 h
                · exact hv1 h
              have hs : ∑ w ∈ (G.neighborFinset v).erase a, x' s(w, v) =
                  ∑ w ∈ (G.neighborFinset v).erase a, x s(w, v) :=
                Finset.sum_congr rfl fun w _ ↦ by simp [x', hne w]
              have ha_eq : x' s(a, v) = x s(a, v) := by simp [x', hne a]
              rw [hs, ha_eq]
              exact hx.c3 a v hav
        c4 := fun v ↦ by
          by_cases hv1 : v = u₀
          · subst hv1; exact hx'u.2.2.2
          · by_cases hv2 : v = v₀
            · subst hv2; exact hx'v.2.2.2
            · have hs : ∑ w ∈ G.neighborFinset v, x' s(w, v) =
                  ∑ w ∈ G.neighborFinset v, x s(w, v) := by
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                have hne : s(w, v) ≠ s(u₀, v₀) := by
                  intro hEq
                  rcases Sym2.eq_iff.1 hEq with ⟨_, h⟩ | ⟨_, h⟩
                  · exact hv2 h
                  · exact hv1 h
                simp [x', hne]
              rw [hs]; exact hx.c4 v }
    refine ⟨x', hx'_loc, fun e _ ↦ by dsimp [x']; split_ifs <;> omega,
      ⟨s(u₀, v₀), huv₀, by simp only [x', ↓reduceIte]; rw [← he₀_eq]; omega⟩⟩
  -- Subcase 2b: At least one endpoint of `e₀` has degree 2.
  -- Let `w₀` be an endpoint of `e₀` of degree 2, and `K` its connected component in `G[D₂]`.
  have hdeg2_ex : ∃ w₀ : V, w₀ ∈ e₀ ∧ G.degree w₀ = 2 := by
    by_cases h1 : G.degree u₀ = 2
    · exact ⟨u₀, by rw [he₀_eq]; exact Sym2.mem_mk_left u₀ v₀, h1⟩
    · have h2 : G.degree v₀ = 2 := by
        have hdu := hmin u₀
        have hdv := hmin v₀
        omega
      exact ⟨v₀, by rw [he₀_eq]; exact Sym2.mem_mk_right u₀ v₀, h2⟩
  obtain ⟨w₀, hw₀_mem, hw₀_deg⟩ := hdeg2_ex
  let D₂ : Set V := { v : V | G.degree v = 2 }
  let GD₂ : SimpleGraph D₂ := G.induce D₂
  let K : Finset V := Finset.univ.filter (fun v : V ↦
    ∃ hv : v ∈ D₂, GD₂.Reachable ⟨w₀, hw₀_deg⟩ ⟨v, hv⟩)
  have hw₀K : w₀ ∈ K :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hw₀_deg, SimpleGraph.Reachable.refl _⟩
  have hK_deg2 : ∀ v ∈ K, G.degree v = 2 := fun v hv ↦ (Finset.mem_filter.1 hv).2.1
  -- Every neighbor of `v ∈ K` with degree 2 also lies in `K`.
  have hK_closed : ∀ v ∈ K, ∀ z : V, G.Adj v z → G.degree z = 2 → z ∈ K := by
    intro v hv z hvz hdz
    rcases (Finset.mem_filter.1 hv).2 with ⟨hdv, hreach⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hdz, ?_⟩
    exact hreach.trans (SimpleGraph.Adj.reachable (show GD₂.Adj ⟨v, hdv⟩ ⟨z, hdz⟩ from hvz))
  -- Define `P_edges`: all edges of `G` with at least one endpoint in `K`.
  let P_edges : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ ∃ a ∈ K, a ∈ e)
  have he₀P : e₀ ∈ P_edges := Finset.mem_filter.2 ⟨he₀_mem, w₀, hw₀K, hw₀_mem⟩
  -- At any degree-2 vertex `v`, its two incident edges have equal `x`-count.
  have hdeg2_eq : ∀ v : V, G.degree v = 2 → ∀ a b : V, G.Adj v a → G.Adj v b → a ≠ b →
      x s(a, v) = x s(b, v) := by
    intro v hdv a b hva hvb hab
    have ha : a ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v a).2 hva
    have hb : b ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v b).2 hvb
    have hset : G.neighborFinset v = {a, b} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [SimpleGraph.card_neighborFinset_eq_degree, hdv, Finset.card_pair hab]
    have her_a : (G.neighborFinset v).erase a = {b} := by
      rw [hset, Finset.erase_insert (by simp [hab])]
    have her_b : (G.neighborFinset v).erase b = {a} := by
      rw [hset, Finset.pair_comm, Finset.erase_insert (by simp [hab.symm])]
    have h1 := hx.c3 a v hva.symm
    have h2 := hx.c3 b v hvb.symm
    rw [her_a, Finset.sum_singleton] at h1
    rw [her_b, Finset.sum_singleton] at h2
    omega
  -- Every edge in `P_edges` has the exact same `x`-count `x e₀`.
  have hP_const : ∀ e ∈ P_edges, x e = x e₀ := by
    -- First show every edge incident to `w₀` has `x`-count `x e₀`.
    have hw₀_inc : ∀ z : V, G.Adj w₀ z → x s(z, w₀) = x e₀ := by
      intro z hz
      have hother : ∃ z₀ : V, G.Adj w₀ z₀ ∧ s(z₀, w₀) = e₀ := by
        rcases Sym2.mem_iff.1 (he₀_eq ▸ hw₀_mem) with rfl | rfl
        · exact ⟨v₀, huv₀, by rw [he₀_eq, Sym2.eq_swap]⟩
        · exact ⟨u₀, huv₀.symm, by rw [he₀_eq]⟩
      rcases hother with ⟨z₀, hz₀, hzeq⟩
      by_cases hzz : z = z₀
      · rw [hzz, hzeq]
      · rw [hdeg2_eq w₀ hw₀_deg z z₀ hz hz₀ hzz, hzeq]
    -- Propagate along walks in `GD₂` from `w₀`.
    have hK_walk : ∀ {a b : D₂} (p : GD₂.Walk a b),
        (∀ z : V, G.Adj a.1 z → x s(z, a.1) = x e₀) →
        ∀ z : V, G.Adj b.1 z → x s(z, b.1) = x e₀ := by
      intro a b p
      induction p with
      | nil => exact fun ha ↦ ha
      | @cons a b c hab _ ih =>
        intro ha
        apply ih
        intro z hbz
        have hab_G : G.Adj a.1 b.1 := hab
        by_cases hza : z = a.1
        · rw [hza, Sym2.eq_swap]; exact ha b.1 hab_G
        · rw [hdeg2_eq b.1 b.2 z a.1 hbz hab_G.symm hza, Sym2.eq_swap]
          exact ha b.1 hab_G
    intro e he
    rcases (Finset.mem_filter.1 he) with ⟨heG, a, haK, hae⟩
    rcases (Finset.mem_filter.1 haK).2 with ⟨haD, hreach⟩
    obtain ⟨p⟩ := hreach
    have hinc_a := hK_walk p hw₀_inc
    obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, e = s(y₁, y₂) := by
      rcases e with ⟨a, b⟩
      exact ⟨a, b, rfl⟩
    have hy12 : G.Adj y₁ y₂ := (SimpleGraph.mem_edgeFinset).1 heG
    rcases Sym2.mem_iff.1 hae with rfl | rfl
    · rw [Sym2.eq_swap]; exact hinc_a y₂ hy12
    · exact hinc_a y₁ hy12.symm
  -- Count edges crossing the cut `(K, V \ K)` via handshaking on `G[K]`.
  let Cut : Finset (V × V) := (K ×ˢ (Finset.univ \ K)).filter (fun p ↦ G.Adj p.1 p.2)
  have hCut_card : Cut.card = 2 := by
    let GK : SimpleGraph K := G.induce (K : Set V)
    have hGK_conn : GK.Connected := by
      have : Nonempty K := ⟨⟨w₀, hw₀K⟩⟩
      have hreachK : ∀ v : K, GK.Reachable ⟨w₀, hw₀K⟩ v := by
        intro v
        rcases (Finset.mem_filter.1 v.2).2 with ⟨hvD, hreach⟩
        obtain ⟨p⟩ := hreach
        have hlift : ∀ {a b : D₂} (q : GD₂.Walk a b)
            (ha : GD₂.Reachable ⟨w₀, hw₀_deg⟩ a),
            GK.Reachable
              ⟨a.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, a.2, ha⟩⟩
              ⟨b.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2, ha.trans ⟨q⟩⟩⟩ := by
          intro a b q
          induction q with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons a b c hab q' ih =>
            intro ha
            have hb : GD₂.Reachable ⟨w₀, hw₀_deg⟩ b := ha.trans (SimpleGraph.Adj.reachable hab)
            have hadjGK : GK.Adj
                ⟨a.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, a.2, ha⟩⟩
                ⟨b.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2, hb⟩⟩ := hab
            exact hadjGK.reachable.trans (ih hb)
        exact hlift p (SimpleGraph.Reachable.refl _)
      exact ⟨fun a b ↦ (hreachK a).symm.trans (hreachK b)⟩
    have hGK_edges : K.card ≤ GK.edgeFinset.card + 1 := by
      have h := hGK_conn.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
        Fintype.card_coe] at h
      exact h
    -- Handshaking: `2 * K.card = ∑ a ∈ K, G.degree a = 2 * GK.edgeFinset.card + Cut.card`.
    have hdeg_split : ∀ a : K,
        G.degree a.1 = GK.degree a + ((G.neighborFinset a.1).filter (· ∉ K)).card := by
      intro a
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hcard_tot : ((G.neighborFinset a.1).filter (· ∈ K)).card +
          ((G.neighborFinset a.1).filter (· ∉ K)).card = (G.neighborFinset a.1).card := by
        simpa using Finset.sum_filter_add_sum_filter_not (G.neighborFinset a.1) (· ∈ K)
          (fun _ ↦ (1 : ℕ))
      rw [← hcard_tot]
      congr 1
      refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.1 hw).2⟩)
        (fun w hw ↦ (SimpleGraph.mem_neighborFinset GK a ⟨w, (Finset.mem_filter.1 hw).2⟩).2
          ((SimpleGraph.mem_neighborFinset G a.1 w).1 (Finset.mem_filter.1 hw).1))
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun w hw ↦ ⟨w.1, Finset.mem_filter.2
          ⟨(SimpleGraph.mem_neighborFinset G a.1 w.1).2
            ((SimpleGraph.mem_neighborFinset GK a w).1 hw), w.2⟩, rfl⟩)
    have hsum_K : 2 * K.card = 2 * GK.edgeFinset.card + Cut.card := by
      have h1 : 2 * K.card = ∑ a : K, G.degree a.1 := by
        have : ∑ a : K, G.degree a.1 = ∑ _a : K, 2 :=
          Finset.sum_congr rfl fun a _ ↦ hK_deg2 a.1 a.2
        rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
      have h2 : ∑ a : K, ((G.neighborFinset a.1).filter (· ∉ K)).card = Cut.card := by
        rw [Finset.sum_coe_sort K (fun a ↦ ((G.neighborFinset a).filter (· ∉ K)).card)]
        have hbij : Cut.card = ∑ a ∈ K, ((Finset.univ \ K).filter (fun z ↦ G.Adj a z)).card := by
          simp only [Cut, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        rw [hbij]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        ext z
        simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [h1]
      have h3 : ∑ a : K, G.degree a.1 =
          (∑ a : K, GK.degree a) + ∑ a : K, ((G.neighborFinset a.1).filter (· ∉ K)).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ hdeg_split a
      rw [h3, SimpleGraph.sum_degrees_eq_twice_card_edges GK, h2]
    have hCut_pos : 0 < Cut.card := by
      have hvMax_notK : vMax ∉ K := fun hmem ↦ by
        have h2 := hK_deg2 vMax hmem
        omega
      obtain ⟨p⟩ := hconn w₀ vMax
      have hex_step : ∀ {a b : V} (q : G.Walk a b), a ∈ K → b ∉ K →
          ∃ x ∈ K, ∃ y ∉ K, G.Adj x y := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact absurd ha hb
        | @cons a b c hab _ ih =>
          intro ha hc
          by_cases hb : b ∈ K
          · exact ih hb hc
          · exact ⟨a, ha, b, hb, hab⟩
      obtain ⟨a, haK, b, hbK, hab⟩ := hex_step p hw₀K hvMax_notK
      exact Finset.card_pos.2 ⟨(a, b), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨haK, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hbK⟩⟩, hab⟩⟩
    omega
  -- Decrement every edge in `P_edges` by 2.
  let x' : Sym2 V → ℕ := fun e ↦ if e ∈ P_edges then x e - 2 else x e
  have hvertex_ok : ∀ v : V,
      (∀ u ∈ G.neighborFinset v, 1 ≤ x' s(u, v)) ∧
      Even (∑ u ∈ G.neighborFinset v, x' s(u, v)) ∧
      (∀ u ∈ G.neighborFinset v, x' s(u, v) ≤ ∑ w ∈ (G.neighborFinset v).erase u, x' s(w, v)) ∧
      2 * (G.degree v - 1) ≤ ∑ u ∈ G.neighborFinset v, x' s(u, v) := by
    intro v
    by_cases hvK : v ∈ K
    · -- `v ∈ K` has degree 2, and both incident edges lie in `P_edges` with value `x e₀ - 2 ≥ 1`.
      have hdv : G.degree v = 2 := hK_deg2 v hvK
      have hincP : ∀ u ∈ G.neighborFinset v, s(u, v) ∈ P_edges := fun u hu ↦
        Finset.mem_filter.2 ⟨(SimpleGraph.mem_edgeFinset).2
          ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm, v, hvK, Sym2.mem_mk_right u v⟩
      have hx'_val : ∀ u ∈ G.neighborFinset v, x' s(u, v) = x e₀ - 2 := fun u hu ↦ by
        simp [x', hincP u hu, hP_const s(u, v) (hincP u hu)]
      have hsum_v : ∑ u ∈ G.neighborFinset v, x' s(u, v) = 2 * (x e₀ - 2) := by
        rw [Finset.sum_congr rfl hx'_val, Finset.sum_const,
          SimpleGraph.card_neighborFinset_eq_degree, hdv, smul_eq_mul]
      refine ⟨fun u hu ↦ by rw [hx'_val u hu]; omega, ?_, fun u hu ↦ ?_, ?_⟩
      · rw [hsum_v]; exact even_two_mul _
      · have htot : x' s(u, v) + ∑ w ∈ (G.neighborFinset v).erase u, x' s(w, v) =
            ∑ w ∈ G.neighborFinset v, x' s(w, v) :=
          Finset.add_sum_erase (G.neighborFinset v) (fun w ↦ x' s(w, v)) hu
        rw [hx'_val u hu, hsum_v] at htot
        rw [hx'_val u hu]
        omega
      · rw [hsum_v, hdv]; omega
    · -- `v ∉ K`: edges in `P_edges` map injectively to `Cut`, so there are 0, 1, or 2.
      let Nv : Finset V := (G.neighborFinset v).filter (fun u ↦ s(u, v) ∈ P_edges)
      have hNv_iff : ∀ u ∈ G.neighborFinset v, u ∈ Nv ↔ u ∈ K := by
        intro u hu
        simp only [Nv, Finset.mem_filter, P_edges, SimpleGraph.mem_edgeFinset, true_and, hu]
        constructor
        · rintro ⟨_, a, haK, hae⟩
          rcases Sym2.mem_iff.1 hae with rfl | rfl
          · exact haK
          · exact absurd haK hvK
        · intro huK
          exact ⟨((SimpleGraph.mem_neighborFinset G v u).1 hu).symm, u, huK, Sym2.mem_mk_left u v⟩
      have hNv_le2 : Nv.card ≤ 2 := by
        rw [← hCut_card]
        refine Finset.card_le_card_of_injOn (fun u ↦ (u, v)) ?_ ?_
        · intro u hu
          have hu_nb : u ∈ G.neighborFinset v := (Finset.mem_filter.1 hu).1
          have huK : u ∈ K := (hNv_iff u hu_nb).1 hu
          exact Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨huK, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvK⟩⟩,
              ((SimpleGraph.mem_neighborFinset G v u).1 hu_nb).symm⟩
        · intro u₁ _ u₂ _ hEq
          exact congrArg Prod.fst hEq
      have hcard_cases : Nv.card = 0 ∨ Nv.card = 1 ∨ Nv.card = 2 := by omega
      rcases hcard_cases with h0 | h1 | h2
      · -- 0 incident edges in `P_edges`: unchanged at `v`.
        have hEq : ∀ u ∈ G.neighborFinset v, x' s(u, v) = x s(u, v) := by
          intro u hu
          have hnot : s(u, v) ∉ P_edges := fun hm ↦ by
            have : u ∈ Nv := Finset.mem_filter.2 ⟨hu, hm⟩
            rw [Finset.card_eq_zero.1 h0] at this
            simp at this
          dsimp only [x']
          split_ifs
          rfl
        have hsum_eq : ∑ u ∈ G.neighborFinset v, x' s(u, v) =
            ∑ u ∈ G.neighborFinset v, x s(u, v) := Finset.sum_congr rfl hEq
        refine ⟨fun u hu ↦ by
            rw [hEq u hu]
            exact hx.c1 u v ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm,
          by rw [hsum_eq]; exact hx.c2 v,
          fun u hu ↦ ?_, by rw [hsum_eq]; exact hx.c4 v⟩
        have her : ∑ w ∈ (G.neighborFinset v).erase u, x' s(w, v) =
            ∑ w ∈ (G.neighborFinset v).erase u, x s(w, v) :=
          Finset.sum_congr rfl fun w hw ↦ hEq w (Finset.mem_of_mem_erase hw)
        rw [hEq u hu, her]
        exact hx.c3 u v ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm
      · -- 1 incident edge in `P_edges`: apply `local_constraints_after_sub_one`.
        obtain ⟨u₁, hNv_eq⟩ := Finset.card_eq_one.1 h1
        have hu₁_Nv : u₁ ∈ Nv := by rw [hNv_eq]; exact Finset.mem_singleton_self u₁
        have hu₁_nb : u₁ ∈ G.neighborFinset v := (Finset.mem_filter.1 hu₁_Nv).1
        have hu₁_adj : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).1 hu₁_nb
        have hu₁_K : u₁ ∈ K := (hNv_iff u₁ hu₁_nb).1 hu₁_Nv
        have hdv3 : 3 ≤ G.degree v := by
          have hdv2 := hmin v
          have hne2 : G.degree v ≠ 2 := fun h ↦ hvK (hK_closed u₁ hu₁_K v hu₁_adj.symm h)
          omega
        have hx_u1 : x s(u₁, v) = x e₀ := hP_const s(u₁, v) (Finset.mem_filter.1 hu₁_Nv).2
        have hloc := local_constraints_after_sub_one G x hx v u₁ hu₁_adj hdv3
          (fun w hw ↦ by
            rw [hx_u1]
            exact he₀_max s(w, v)
              ((SimpleGraph.mem_edgeFinset).2 ((SimpleGraph.mem_neighborFinset G v w).1 hw).symm))
          (by rw [hx_u1]; exact hM_ge)
        have hEq : ∀ u ∈ G.neighborFinset v,
            x' s(u, v) = (if s(u, v) = s(u₁, v) then x s(u, v) - 2 else x s(u, v)) := by
          intro u hu
          have hiff : s(u, v) ∈ P_edges ↔ s(u, v) = s(u₁, v) := by
            constructor
            · intro hm
              have : u ∈ Nv := Finset.mem_filter.2 ⟨hu, hm⟩
              rw [hNv_eq, Finset.mem_singleton] at this
              rw [this]
            · intro hEq
              rw [hEq]; exact (Finset.mem_filter.1 hu₁_Nv).2
          simp only [x', hiff]
        have hsum_eq : ∑ u ∈ G.neighborFinset v, x' s(u, v) =
            ∑ u ∈ G.neighborFinset v,
              (if s(u, v) = s(u₁, v) then x s(u, v) - 2 else x s(u, v)) :=
          Finset.sum_congr rfl hEq
        refine ⟨fun u hu ↦ by rw [hEq u hu]; exact hloc.1 u hu,
          by rw [hsum_eq]; exact hloc.2.1,
          fun u hu ↦ ?_, by rw [hsum_eq]; exact hloc.2.2.2⟩
        have her : ∑ w ∈ (G.neighborFinset v).erase u, x' s(w, v) =
            ∑ w ∈ (G.neighborFinset v).erase u,
              (if s(w, v) = s(u₁, v) then x s(w, v) - 2 else x s(w, v)) :=
          Finset.sum_congr rfl fun w hw ↦ hEq w (Finset.mem_of_mem_erase hw)
        rw [hEq u hu, her]
        exact hloc.2.2.1 u hu
      · -- 2 incident edges in `P_edges`: apply `local_constraints_after_sub_two`.
        obtain ⟨u₁, u₂, h12, hNv_eq⟩ := Finset.card_eq_two.1 h2
        have hu₁_Nv : u₁ ∈ Nv := by rw [hNv_eq]; exact Finset.mem_insert_self u₁ {u₂}
        have hu₂_Nv : u₂ ∈ Nv := by
          rw [hNv_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
        have hu₁_nb : u₁ ∈ G.neighborFinset v := (Finset.mem_filter.1 hu₁_Nv).1
        have hu₂_nb : u₂ ∈ G.neighborFinset v := (Finset.mem_filter.1 hu₂_Nv).1
        have hu₁_adj : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).1 hu₁_nb
        have hu₂_adj : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).1 hu₂_nb
        have hu₁_K : u₁ ∈ K := (hNv_iff u₁ hu₁_nb).1 hu₁_Nv
        have hdv3 : 3 ≤ G.degree v := by
          have hdv2 := hmin v
          have hne2 : G.degree v ≠ 2 := fun h ↦ hvK (hK_closed u₁ hu₁_K v hu₁_adj.symm h)
          omega
        have hx_u1 : x s(u₁, v) = x e₀ := hP_const s(u₁, v) (Finset.mem_filter.1 hu₁_Nv).2
        have hx_u2 : x s(u₂, v) = x e₀ := hP_const s(u₂, v) (Finset.mem_filter.1 hu₂_Nv).2
        have hloc := local_constraints_after_sub_two G x hx v u₁ u₂ hu₁_adj hu₂_adj h12 hdv3
          (hx_u1.trans hx_u2.symm)
          (fun w hw ↦ by
            rw [hx_u1]
            exact he₀_max s(w, v)
              ((SimpleGraph.mem_edgeFinset).2 ((SimpleGraph.mem_neighborFinset G v w).1 hw).symm))
          (by rw [hx_u1]; exact hM_ge)
        have hEq : ∀ u ∈ G.neighborFinset v,
            x' s(u, v) =
              (if s(u, v) = s(u₁, v) ∨ s(u, v) = s(u₂, v) then x s(u, v) - 2 else x s(u, v)) := by
          intro u hu
          have hiff : s(u, v) ∈ P_edges ↔ s(u, v) = s(u₁, v) ∨ s(u, v) = s(u₂, v) := by
            constructor
            · intro hm
              have : u ∈ Nv := Finset.mem_filter.2 ⟨hu, hm⟩
              rw [hNv_eq, Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (hEq | hEq)
              · rw [hEq]; exact (Finset.mem_filter.1 hu₁_Nv).2
              · rw [hEq]; exact (Finset.mem_filter.1 hu₂_Nv).2
          simp only [x', hiff]
        have hsum_eq : ∑ u ∈ G.neighborFinset v, x' s(u, v) =
            ∑ u ∈ G.neighborFinset v,
              (if s(u, v) = s(u₁, v) ∨ s(u, v) = s(u₂, v) then x s(u, v) - 2 else x s(u, v)) :=
          Finset.sum_congr rfl hEq
        refine ⟨fun u hu ↦ by rw [hEq u hu]; exact hloc.1 u hu,
          by rw [hsum_eq]; exact hloc.2.1,
          fun u hu ↦ ?_, by rw [hsum_eq]; exact hloc.2.2.2⟩
        have her : ∑ w ∈ (G.neighborFinset v).erase u, x' s(w, v) =
            ∑ w ∈ (G.neighborFinset v).erase u,
              (if s(w, v) = s(u₁, v) ∨ s(w, v) = s(u₂, v) then x s(w, v) - 2 else x s(w, v)) :=
          Finset.sum_congr rfl fun w hw ↦ hEq w (Finset.mem_of_mem_erase hw)
        rw [hEq u hu, her]
        exact hloc.2.2.1 u hu
  have hx'_loc : IsLocalThreading G x' :=
    { c1 := fun a b hab ↦
        (hvertex_ok b).1 a ((SimpleGraph.mem_neighborFinset G b a).2 hab.symm)
      c2 := fun v ↦ (hvertex_ok v).2.1
      c3 := fun a b hab ↦
        (hvertex_ok b).2.2.1 a ((SimpleGraph.mem_neighborFinset G b a).2 hab.symm)
      c4 := fun v ↦ (hvertex_ok v).2.2.2 }
  refine ⟨x', hx'_loc, fun e _ ↦ by dsimp [x']; split_ifs <;> omega,
    ⟨e₀, (SimpleGraph.mem_edgeFinset).1 he₀_mem, by simp only [x', he₀P, ↓reduceIte]; omega⟩⟩

/-- **Weighted Lemma 3.5 (Section 4.2, `main.tex:723`)**: For any positive edge lengths `ℓ`, every
weighted optimal local threading of a connected graph `G` with `δ(G) ≥ 2` visits every edge at most
`Δ - 1` times. -/
theorem weighted_optimal_max_visits_le
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (ℓ : Sym2 V → ℝ) (hℓ : ∀ e ∈ G.edgeSet, 0 < ℓ e)
    (x : Sym2 V → ℕ) (hx : IsWeightedOptimalLocalThreading G ℓ x) :
    ∀ e ∈ G.edgeSet, x e ≤ G.maxDegree - 1 := by
  intro e he
  by_contra hgt
  have hge : G.maxDegree ≤ x e := by
    have hneV : Nonempty V := hconn.nonempty
    obtain ⟨vMax, hvMax⟩ := G.exists_maximal_degree_vertex
    have hΔ : 2 ≤ G.maxDegree := by rw [hvMax]; exact hmin vMax
    omega
  have hx_loc : IsLocalThreading G x := ((isWeightedOptimalLocalThreading_iff G ℓ x).1 hx).1
  obtain ⟨x', hx'_loc, hle, e₁, he₁, hlt⟩ :=
    exists_strictly_smaller_of_ge_maxDegree G hconn hmin x hx_loc ⟨e, he, hge⟩
  have hstrict : weightedLocalLength G ℓ x' < weightedLocalLength G ℓ x := by
    rw [weightedLocalLength_eq, weightedLocalLength_eq]
    refine Finset.sum_lt_sum (fun e' he' ↦ ?_) ⟨e₁, (SimpleGraph.mem_edgeFinset).2 he₁, ?_⟩
    · have hpos := hℓ e' ((SimpleGraph.mem_edgeFinset).1 he')
      have hcast : (x' e' : ℝ) ≤ (x e' : ℝ) :=
        Nat.cast_le.2 (hle e' ((SimpleGraph.mem_edgeFinset).1 he'))
      exact mul_le_mul_of_nonneg_left hcast hpos.le
    · have hpos := hℓ e₁ he₁
      have hcast : (x' e₁ : ℝ) < (x e₁ : ℝ) := Nat.cast_lt.2 hlt
      exact mul_lt_mul_of_pos_left hcast hpos
  have hopt := ((isWeightedOptimalLocalThreading_iff G ℓ x).1 hx).2 x' hx'_loc
  linarith

/-- **Lemma 3.5 (`lm:dmax`)**, local form: every optimal unweighted local threading of a connected
graph `G` with `δ(G) ≥ 2` visits every edge at most `Δ - 1` times. -/
theorem optimal_max_visits_le
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (x : Sym2 V → ℕ) (hx : IsOptimalLocalThreading G x) :
    ∀ e ∈ G.edgeSet, x e ≤ G.maxDegree - 1 := by
  have hw : IsWeightedOptimalLocalThreading G (fun _ ↦ (1 : ℝ)) x := by
    rw [isWeightedOptimalLocalThreading_iff]
    refine ⟨((isOptimalLocalThreading_iff G x).1 hx).1, fun y hy ↦ ?_⟩
    rw [weightedLocalLength_eq, weightedLocalLength_eq]
    simp only [one_mul, ← Nat.cast_sum]
    rw [← localLength_eq, ← localLength_eq]
    exact Nat.cast_le.2 (((isOptimalLocalThreading_iff G x).1 hx).2 y hy)
  exact weighted_optimal_max_visits_le G hconn hmin (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) x hw

/-- **Lemma 3.5 (`lm:dmax`)**, global form: every optimal global graph threading of a connected
graph `G` with `δ(G) ≥ 2` visits every edge at most `Δ - 1` times. -/
theorem optimalThreading_max_visits_le
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (T : GraphThreading G) (hT : IsOptimalThreading G T) :
    ∀ e ∈ G.edgeSet, walkEdgeCount T.walk e ≤ G.maxDegree - 1 :=
  optimal_max_visits_le G hconn hmin (walkEdgeCount T.walk)
    ((isOptimalThreading_iff_isOptimalLocalThreading G hconn hmin T).1 hT)

/-- **Weighted Lemma 3.5 (Section 4.2)**, global form: every weighted optimal global graph
threading of a connected graph `G` with `δ(G) ≥ 2` visits every edge at most `Δ - 1` times. -/
theorem weightedOptimalThreading_max_visits_le
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (ℓ : Sym2 V → ℝ) (hℓ : ∀ e ∈ G.edgeSet, 0 < ℓ e)
    (T : GraphThreading G) (hT : IsWeightedOptimalThreading G ℓ T) :
    ∀ e ∈ G.edgeSet, walkEdgeCount T.walk e ≤ G.maxDegree - 1 :=
  weighted_optimal_max_visits_le G hconn hmin ℓ hℓ (walkEdgeCount T.walk)
    ((isWeightedOptimalThreading_iff_isWeightedOptimalLocalThreading G hconn hmin ℓ T).1 hT)

end MaxVisitsBound

end Papers.arxiv_2309_10122
