module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nijara Konch, A. Bharali, S. Pirzada, "On
   the eigenvalues and energy of the $A_\alpha$-matrix of graphs", arXiv:2304.00554,
   https://arxiv.org/abs/2304.00554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Degree

import PaperLib.Combinatorics.TopologicalIndex.Irregularity

/-!
# Zagreb-Index Inequalities for $A_\alpha$-Energy

Formalizes de Caen's upper bound (`lemma_6_de_caen`), Milovanović's lower bound and repaired
equality characterization (`theorem_2_milovanovic_ineq`, `theorem_2_milovanovic_eq_iff`), and
Fath–Tabar's upper bound and repaired equality characterization (`lemma_8_fath_tabar_ineq`,
`lemma_8_fath_tabar_eq_iff`) from Section 2 of Konch–Bharali–Pirzada (`arXiv:2304.00554`).

## Main declarations

* `lemma_6_de_caen`: de Caen's inequality $M_1(G) \le m\left(\frac{2m}{n - 1} + n - 2\right)$.
* `theorem_2_milovanovic_ineq`, `theorem_2_milovanovic_eq_iff`: Milovanović's lower bound on
  $M_1(G)$ and its exact repaired equality characterization (see `README.md#formalization-notes`).
* `lemma_8_fath_tabar_ineq`, `lemma_8_fath_tabar_eq_iff`: Fath–Tabar's upper bound on $M_1(G)$
  and its exact repaired equality characterization (see `README.md#formalization-notes`).

## Source correspondence (`main.tex`, `arXiv:2304.00554`)

* `\label{lemma 6}` (`L94-96`): `lemma_6_de_caen`.
* `\label{theorem 2}` (`L109-115`): `theorem_2_milovanovic_{ineq,eq_iff}` (equality repaired).
* `\label{lemma8}` (`L116-122`): `lemma_8_fath_tabar_{ineq,eq_iff}` (equality repaired).
-/

public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2304_00554

/-! ### 1. de Caen's Inequality -/

section Lemma6DeCaen

private lemma degree_add_degree_le_card_edgeFinset_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    G.degree u + G.degree v ≤ #G.edgeFinset + 1 := by
  classical
  let f : V → Sym2 V := fun w ↦ s(u, w)
  let g : V → Sym2 V := fun w ↦ s(v, w)
  let Su := ((G.neighborFinset u).erase v).image f
  let Sv := ((G.neighborFinset v).erase u).image g
  have hdisj : Disjoint Su Sv := by
    rw [Finset.disjoint_left]
    rintro e heu hev
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp heu
    obtain ⟨w₂, hw₂, hsym⟩ := Finset.mem_image.mp hev
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨huv, _⟩ | ⟨rfl, rfl⟩
    · exact (G.ne_of_adj hadj) huv.symm
    · exact (Finset.mem_erase.mp hw₁).1 rfl
  have hsub : Su ∪ Sv ⊆ G.edgeFinset.erase s(u, v) := by
    intro e he
    rw [Finset.mem_union] at he
    rcases he with heu | hev
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp heu
      have hwv := (Finset.mem_erase.mp hw).1
      have hwu := (G.mem_neighborFinset u w).mp (Finset.mem_erase.mp hw).2
      refine Finset.mem_erase.mpr ⟨?_, G.mem_edgeFinset.mpr hwu⟩
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨huv, _⟩
      · exact hwv rfl
      · exact (G.ne_of_adj hadj) huv
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hev
      have hwu := (Finset.mem_erase.mp hw).1
      have hwv := (G.mem_neighborFinset v w).mp (Finset.mem_erase.mp hw).2
      refine Finset.mem_erase.mpr ⟨?_, G.mem_edgeFinset.mpr hwv⟩
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hvu, _⟩ | ⟨_, rfl⟩
      · exact (G.ne_of_adj hadj.symm) hvu
      · exact hwu rfl
  have hcu : Su.card = G.degree u - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ by
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl),
      Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr hadj),
      G.card_neighborFinset_eq_degree]
  have hcv : Sv.card = G.degree v - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ by
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl),
      Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr hadj.symm),
      G.card_neighborFinset_eq_degree]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hcu, hcv,
    Finset.card_erase_of_mem (G.mem_edgeFinset.mpr hadj)] at hle
  have hm : 1 ≤ #G.edgeFinset := Finset.card_pos.mpr ⟨s(u, v), G.mem_edgeFinset.mpr hadj⟩
  have hdu : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
  have hdv : 1 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj.symm⟩
  omega

private lemma firstZagrebIndex_int_le_mul_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ u : V, (G.degree u : ℤ) ^ 2 ≤ (#G.edgeFinset : ℤ) * ((#G.edgeFinset : ℤ) + 1) := by
  have hreal : (∑ u : V, (G.degree u : ℝ) ^ 2) ≤
      (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) + 1) := by
    rw [← G.firstZagrebIndex_eq_sum_degree_sq, firstZagrebIndex_def, edgeDegreeSum_def,
      edgeWeightSum_def]
    calc ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) + (G.degree v : ℝ),
          fun _ _ ↦ add_comm _ _⟩ e
        ≤ ∑ _e ∈ G.edgeFinset, ((#G.edgeFinset : ℝ) + 1) := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          induction e using Sym2.ind with
          | _ u v =>
            simpa using Nat.cast_le.mpr
              (degree_add_degree_le_card_edgeFinset_add_one G (G.mem_edgeFinset.mp he))
      _ = (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  exact_mod_cast hreal

private lemma de_caen_int_aux (n : ℕ) (hn : 2 ≤ n) :
    ∀ {V : Type*} [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      ((n : ℤ) - 1) * ∑ v : V, (G.degree v : ℤ) ^ 2 ≤
        2 * (#G.edgeFinset : ℤ) ^ 2 + ((n : ℤ) - 1) * ((n : ℤ) - 2) * (#G.edgeFinset : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hcard G _
    classical
    rcases le_or_gt n 4 with hn4 | hn5
    · have hcompl :
          2 * (#Gᶜ.edgeFinset : ℤ) ^ 2 + ((n : ℤ) - 1) * ((n : ℤ) - 2) * (#Gᶜ.edgeFinset : ℤ) -
              ((n : ℤ) - 1) * ∑ v : V, (Gᶜ.degree v : ℤ) ^ 2 =
            2 * (#G.edgeFinset : ℤ) ^ 2 + ((n : ℤ) - 1) * ((n : ℤ) - 2) * (#G.edgeFinset : ℤ) -
              ((n : ℤ) - 1) * ∑ v : V, (G.degree v : ℤ) ^ 2 := by
        have hdeg_compl :
            ∀ v : V, (Gᶜ.degree v : ℤ) = ((n : ℤ) - 1) - (G.degree v : ℤ) := fun v ↦ by
          have hd := G.degree_compl v
          have hle : G.degree v ≤ Fintype.card V - 1 := by
            have := G.degree_lt_card_verts v; omega
          have h1 : 1 ≤ Fintype.card V := by omega
          zify [hle, h1] at hd
          omega
        have h2m : 2 * (#G.edgeFinset : ℤ) = ∑ v : V, (G.degree v : ℤ) := by
          exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm
        have h2mc : 2 * (#Gᶜ.edgeFinset : ℤ) = ∑ v : V, (Gᶜ.degree v : ℤ) := by
          exact_mod_cast Gᶜ.sum_degrees_eq_twice_card_edges.symm
        have hsum_c :
            ∑ v : V, (Gᶜ.degree v : ℤ) = (n : ℤ) * ((n : ℤ) - 1) - 2 * (#G.edgeFinset : ℤ) := by
          simp_rw [hdeg_compl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            hcard, nsmul_eq_mul, ← h2m]
          ring
        have hmc :
            2 * (#Gᶜ.edgeFinset : ℤ) = (n : ℤ) * ((n : ℤ) - 1) - 2 * (#G.edgeFinset : ℤ) := by
          rw [h2mc, hsum_c]
        have hsq_c : ∑ v : V, (Gᶜ.degree v : ℤ) ^ 2 =
            (n : ℤ) * ((n : ℤ) - 1) ^ 2 - 4 * ((n : ℤ) - 1) * (#G.edgeFinset : ℤ) +
              ∑ v : V, (G.degree v : ℤ) ^ 2 := by
          simp_rw [hdeg_compl, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← Finset.mul_sum, ← h2m]
          ring
        have hmc_sq : 4 * (#Gᶜ.edgeFinset : ℤ) ^ 2 =
            ((n : ℤ) * ((n : ℤ) - 1) - 2 * (#G.edgeFinset : ℤ)) ^ 2 := by
          calc 4 * (#Gᶜ.edgeFinset : ℤ) ^ 2 = (2 * (#Gᶜ.edgeFinset : ℤ)) ^ 2 := by ring
            _ = _ := by rw [hmc]
        have hdiff_2 : 2 * (2 * (#Gᶜ.edgeFinset : ℤ) ^ 2 +
              ((n : ℤ) - 1) * ((n : ℤ) - 2) * (#Gᶜ.edgeFinset : ℤ) -
              ((n : ℤ) - 1) * ∑ v : V, (Gᶜ.degree v : ℤ) ^ 2) =
            2 * (2 * (#G.edgeFinset : ℤ) ^ 2 +
              ((n : ℤ) - 1) * ((n : ℤ) - 2) * (#G.edgeFinset : ℤ) -
              ((n : ℤ) - 1) * ∑ v : V, (G.degree v : ℤ) ^ 2) := by
          linear_combination
            hmc_sq + ((n : ℤ) - 1) * ((n : ℤ) - 2) * hmc - 2 * ((n : ℤ) - 1) * hsq_c
        linarith
      have hsmall : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
          2 * (#H.edgeFinset : ℤ) ≤ n * (n - 1) / 2 →
          ((n : ℤ) - 1) * ∑ v : V, (H.degree v : ℤ) ^ 2 ≤
            2 * (#H.edgeFinset : ℤ) ^ 2 + ((n : ℤ) - 1) * ((n : ℤ) - 2) * (#H.edgeFinset : ℤ) := by
        intro H _ hm
        have hm1 := firstZagrebIndex_int_le_mul_succ H
        have hbound : ((n : ℤ) - 1) * ((#H.edgeFinset : ℤ) * ((#H.edgeFinset : ℤ) + 1)) ≤
            2 * (#H.edgeFinset : ℤ) ^ 2 + ((n : ℤ) - 1) * ((n : ℤ) - 2) * (#H.edgeFinset : ℤ) := by
          have hnn : (0 : ℤ) ≤ (#H.edgeFinset : ℤ) := Int.natCast_nonneg _
          interval_cases n
          · have hm0 : (#H.edgeFinset : ℤ) = 0 := by omega
            rw [hm0]; norm_num
          · have hm1' : (#H.edgeFinset : ℤ) ≤ 1 := by omega
            norm_num; linarith
          · have hm3 : (#H.edgeFinset : ℤ) ≤ 3 := by omega
            have hprod : 0 ≤ (#H.edgeFinset : ℤ) * (3 - (#H.edgeFinset : ℤ)) :=
              mul_nonneg hnn (sub_nonneg.mpr hm3)
            norm_num at *; linarith
        exact (mul_le_mul_of_nonneg_left hm1 (by omega)).trans hbound
      by_cases hm : 2 * (#G.edgeFinset : ℤ) ≤ n * (n - 1) / 2
      · exact hsmall G hm
      · have h2mc :
            2 * (#Gᶜ.edgeFinset : ℤ) = (n : ℤ) * ((n : ℤ) - 1) - 2 * (#G.edgeFinset : ℤ) := by
          have h2m : 2 * (#G.edgeFinset : ℤ) = ∑ v : V, (G.degree v : ℤ) := by
            exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm
          have h2mc' : 2 * (#Gᶜ.edgeFinset : ℤ) = ∑ v : V, (Gᶜ.degree v : ℤ) := by
            exact_mod_cast Gᶜ.sum_degrees_eq_twice_card_edges.symm
          have hdeg_compl :
              ∀ v : V, (Gᶜ.degree v : ℤ) = ((n : ℤ) - 1) - (G.degree v : ℤ) := fun v ↦ by
            have hd := G.degree_compl v
            have hle : G.degree v ≤ Fintype.card V - 1 := by
              have := G.degree_lt_card_verts v; omega
            have h1 : 1 ≤ Fintype.card V := by omega
            zify [hle, h1] at hd; omega
          simp_rw [h2mc', hdeg_compl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            hcard, nsmul_eq_mul, ← h2m]
          ring
        have hcm : 2 * (#Gᶜ.edgeFinset : ℤ) ≤ n * (n - 1) / 2 := by
          interval_cases n <;> omega
        have hc_ineq := hsmall Gᶜ hcm
        linarith
    · have hih_v : ∀ v : V,
          ((n : ℤ) - 2) * ∑ u : {x : V // x ≠ v}, ((G.induce {x : V | x ≠ v}).degree u : ℤ) ^ 2 ≤
            2 * (#(G.induce {x : V | x ≠ v}).edgeFinset : ℤ) ^ 2 +
              ((n : ℤ) - 2) * ((n : ℤ) - 3) *
                (#(G.induce {x : V | x ≠ v}).edgeFinset : ℤ) := fun v ↦ by
        have hcv : Fintype.card {x : V // x ≠ v} = n - 1 := by
          have hcu : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
          rw [Fintype.card_subtype_compl, hcu, hcard]
        have h := ih (n - 1) (by omega) (by omega) hcv (G.induce {x : V | x ≠ v})
        rwa [Nat.cast_sub (by omega), Nat.cast_one, show ((n : ℤ) - 1) - 1 = (n : ℤ) - 2 by ring,
          show ((n : ℤ) - 1) - 2 = (n : ℤ) - 3 by ring] at h
      have hdeg_ind : ∀ v : V, ∀ u : {x : V // x ≠ v},
          ((G.induce {x : V | x ≠ v}).degree u : ℤ) =
            (G.degree u.1 : ℤ) - (if G.Adj u.1 v then 1 else 0) := by
        intro v ⟨u, hu⟩
        dsimp only
        have hbij : ((G.induce {x : V | x ≠ v}).neighborFinset ⟨u, hu⟩).card =
            ((G.neighborFinset u).erase v).card := by
          refine Finset.card_bij (fun w _ ↦ w.1)
            (fun w hw ↦ Finset.mem_erase.mpr ⟨w.2, (G.mem_neighborFinset u w.1).mpr
              ((G.induce {x : V | x ≠ v}).mem_neighborFinset ⟨u, hu⟩ w |>.mp hw)⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.mp hw).1⟩,
              (G.induce {x : V | x ≠ v}).mem_neighborFinset ⟨u, hu⟩ _ |>.mpr
                ((G.mem_neighborFinset u w).mp (Finset.mem_erase.mp hw).2), rfl⟩)
        have hdeg_eq : (G.induce {x : V | x ≠ v}).degree ⟨u, hu⟩ =
            (G.degree u) - (if G.Adj u v then 1 else 0) := by
          rw [← (G.induce {x : V | x ≠ v}).card_neighborFinset_eq_degree, hbij]
          by_cases hadj : G.Adj u v
          · have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
            have h1 : (if G.Adj u v then 1 else 0) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hadj h
            rw [Finset.card_erase_of_mem hv_mem, G.card_neighborFinset_eq_degree, h1]
          · have hv_nmem : v ∉ G.neighborFinset u := by simpa [mem_neighborFinset] using hadj
            have h0 : (if G.Adj u v then 1 else 0) = 0 :=
              ite_eq_right_iff.mpr fun h ↦ absurd h hadj
            rw [Finset.erase_eq_of_notMem hv_nmem, G.card_neighborFinset_eq_degree, h0,
              Nat.sub_zero]
        by_cases hadj : G.Adj u v
        · have hpos : 1 ≤ G.degree u := by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
          have h1 : (if G.Adj u v then (1 : ℕ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h ↦ absurd hadj h
          have h1z : (if G.Adj u v then (1 : ℤ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h ↦ absurd hadj h
          rw [hdeg_eq, h1, h1z, Nat.cast_sub hpos, Nat.cast_one]
        · have h0 : (if G.Adj u v then (1 : ℕ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hadj
          have h0z : (if G.Adj u v then (1 : ℤ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hadj
          rw [hdeg_eq, h0, h0z, Nat.sub_zero, sub_zero]
      have hsum_deg_ind : ∀ v : V,
          (#(G.induce {x : V | x ≠ v}).edgeFinset : ℤ) =
            (#G.edgeFinset : ℤ) - (G.degree v : ℤ) := by
        intro v
        have h2 : ∑ u : {x : V // x ≠ v}, ((G.induce {x : V | x ≠ v}).degree u : ℤ) =
            2 * (#(G.induce {x : V | x ≠ v}).edgeFinset : ℤ) := by
          have hraw := congrArg (Nat.cast (R := ℤ))
            (G.induce {x : V | x ≠ v}).sum_degrees_eq_twice_card_edges
          push_cast at hraw
          convert hraw
        have h2G : ∑ u : V, (G.degree u : ℤ) = 2 * (#G.edgeFinset : ℤ) := by
          exact_mod_cast G.sum_degrees_eq_twice_card_edges
        have hsum_u : ∑ u : {x : V // x ≠ v}, ((G.induce {x : V | x ≠ v}).degree u : ℤ) =
            ∑ u ∈ Finset.univ.erase v, ((G.degree u : ℤ) - (if G.Adj u v then 1 else 0)) := by
          simp_rw [hdeg_ind]
          refine (Finset.sum_subtype (Finset.univ.erase v)
            (fun x ↦ by simp [Finset.mem_erase])
            (fun x ↦ (G.degree x : ℤ) - (if G.Adj x v then 1 else 0))).symm
        have hsum_full : (G.degree v : ℤ) + ∑ u ∈ Finset.univ.erase v, (G.degree u : ℤ) =
            2 * (#G.edgeFinset : ℤ) := by
          rw [Finset.add_sum_erase Finset.univ (fun u ↦ (G.degree u : ℤ)) (Finset.mem_univ v)]
          exact h2G
        have hsum_adj : ∑ u ∈ Finset.univ.erase v, (if G.Adj u v then (1 : ℤ) else 0) =
            (G.degree v : ℤ) := by
          have hnbr : ∑ u : V, (if G.Adj u v then (1 : ℤ) else 0) = (G.degree v : ℤ) := by
            have hsub : Finset.univ.filter (fun u : V ↦ G.Adj u v) = G.neighborFinset v := by
              ext u; simp [mem_neighborFinset, G.adj_comm]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hsub,
              G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
          have h1 := Finset.add_sum_erase Finset.univ (fun u ↦ if G.Adj u v then (1 : ℤ) else 0)
            (Finset.mem_univ v)
          have hno : (if G.Adj v v then (1 : ℤ) else 0) = 0 := by simp
          rw [hno, zero_add, hnbr] at h1
          exact h1
        rw [hsum_u, Finset.sum_sub_distrib] at h2
        linarith
      have hsum_sq_ind :
          ∑ v : V, ∑ u : {x : V // x ≠ v}, ((G.induce {x : V | x ≠ v}).degree u : ℤ) ^ 2 =
            ((n : ℤ) - 3) * ∑ u : V, (G.degree u : ℤ) ^ 2 + 2 * (#G.edgeFinset : ℤ) := by
        have hstep : ∀ v : V,
            ∑ u : {x : V // x ≠ v}, ((G.induce {x : V | x ≠ v}).degree u : ℤ) ^ 2 =
              ∑ u ∈ Finset.univ.erase v, ((G.degree u : ℤ) - (if G.Adj u v then 1 else 0)) ^ 2 := by
          intro v; simp_rw [hdeg_ind]
          exact (Finset.sum_subtype (Finset.univ.erase v) (fun x ↦ by simp [Finset.mem_erase])
            (fun x ↦ ((G.degree x : ℤ) - (if G.Adj x v then 1 else 0)) ^ 2)).symm
        simp_rw [hstep]
        let F : V → V → ℤ := fun u v ↦ ((G.degree u : ℤ) - (if G.Adj u v then 1 else 0)) ^ 2
        have hdiag : ∀ u : V, F u u = (G.degree u : ℤ) ^ 2 := fun u ↦ by simp [F]
        have h1 : (∑ v : V, F v v) + ∑ v : V, ∑ u ∈ Finset.univ.erase v, F u v =
            ∑ v : V, ∑ u : V, F u v := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ Finset.add_sum_erase Finset.univ (fun u ↦ F u v)
            (Finset.mem_univ v)
        have h2 : (∑ u : V, F u u) + ∑ u : V, ∑ v ∈ Finset.univ.erase u, F u v =
            ∑ u : V, ∑ v : V, F u v := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.add_sum_erase Finset.univ (fun v ↦ F u v)
            (Finset.mem_univ u)
        have hswap :
            ∑ v : V, ∑ u ∈ Finset.univ.erase v, F u v =
            ∑ u : V, ∑ v ∈ Finset.univ.erase u, F u v := by
          have hcomm : ∑ v : V, ∑ u : V, F u v = ∑ u : V, ∑ v : V, F u v := Finset.sum_comm
          linarith
        rw [show (∑ v : V, ∑ u ∈ Finset.univ.erase v,
              ((G.degree u : ℤ) - (if G.Adj u v then 1 else 0)) ^ 2) =
            ∑ v : V, ∑ u ∈ Finset.univ.erase v, F u v from rfl, hswap]
        have hinner : ∀ u : V,
            ∑ v ∈ Finset.univ.erase u, F u v =
              ((n : ℤ) - 3) * (G.degree u : ℤ) ^ 2 + (G.degree u : ℤ) := fun u ↦ by
          have hexp : ∀ v ∈ Finset.univ.erase u,
              F u v = (G.degree u : ℤ) ^ 2 - (2 * (G.degree u : ℤ) - 1) *
                (if G.Adj u v then 1 else 0) := fun v _ ↦ by dsimp only [F]; split_ifs <;> ring
          rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard, nsmul_eq_mul,
            ← Finset.mul_sum]
          have hnbr : ∑ v ∈ Finset.univ.erase u, (if G.Adj u v then (1 : ℤ) else 0) =
              (G.degree u : ℤ) := by
            have h1 := Finset.add_sum_erase Finset.univ (fun v ↦ if G.Adj u v then (1 : ℤ) else 0)
              (Finset.mem_univ u)
            have hno : (if G.Adj u u then (1 : ℤ) else 0) = 0 := by simp
            have hsub : Finset.univ.filter (fun v : V ↦ G.Adj u v) = G.neighborFinset u := by
              ext v; simp [mem_neighborFinset]
            have hfull : ∑ v : V, (if G.Adj u v then (1 : ℤ) else 0) = (G.degree u : ℤ) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hsub,
                G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
            rw [hno, zero_add, hfull] at h1; exact h1
          rw [hnbr, Nat.cast_sub (by omega), Nat.cast_one]; ring
        simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h2m : ∑ u : V, (G.degree u : ℤ) = 2 * (#G.edgeFinset : ℤ) := by
          exact_mod_cast G.sum_degrees_eq_twice_card_edges
        rw [h2m]
      have hsum_all := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ hih_v v
      rw [← Finset.mul_sum, hsum_sq_ind] at hsum_all
      simp_rw [hsum_deg_ind] at hsum_all
      have hrhs :
          ∑ v : V, (2 * ((#G.edgeFinset : ℤ) - (G.degree v : ℤ)) ^ 2 +
            ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((#G.edgeFinset : ℤ) - (G.degree v : ℤ))) =
            2 * (n : ℤ) * (#G.edgeFinset : ℤ) ^ 2 - 8 * (#G.edgeFinset : ℤ) ^ 2 +
              2 * ∑ v : V, (G.degree v : ℤ) ^ 2 +
              ((n : ℤ) - 2) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * (#G.edgeFinset : ℤ) := by
        have h2m : ∑ v : V, (G.degree v : ℤ) = 2 * (#G.edgeFinset : ℤ) := by
          exact_mod_cast G.sum_degrees_eq_twice_card_edges
        have hid : ∀ v : V,
            2 * ((#G.edgeFinset : ℤ) - (G.degree v : ℤ)) ^ 2 +
              ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((#G.edgeFinset : ℤ) - (G.degree v : ℤ)) =
              (2 * (#G.edgeFinset : ℤ) ^ 2 + ((n : ℤ) - 2) * ((n : ℤ) - 3) * (#G.edgeFinset : ℤ)) -
                (4 * (#G.edgeFinset : ℤ) + ((n : ℤ) - 2) * ((n : ℤ) - 3)) * (G.degree v : ℤ) +
                2 * (G.degree v : ℤ) ^ 2 := fun v ↦ by ring
        simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, hcard, nsmul_eq_mul, ← Finset.mul_sum, h2m]
        ring
      rw [hrhs] at hsum_all
      have hfactor : ((n : ℤ) - 4) * (((n : ℤ) - 1) * ∑ v : V, (G.degree v : ℤ) ^ 2) ≤
          ((n : ℤ) - 4) * (2 * (#G.edgeFinset : ℤ) ^ 2 +
            ((n : ℤ) - 1) * ((n : ℤ) - 2) * (#G.edgeFinset : ℤ)) := by
        linarith
      exact le_of_mul_le_mul_left hfactor (by omega)

/-- de Caen's inequality: for any finite simple graph `G` with $n \ge 2$ vertices and $m$ edges,
$M_1(G) \le m \left(\frac{2m}{n - 1} + n - 2\right)$. -/
theorem lemma_6_de_caen {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    G.firstZagrebIndex ≤
      (#G.edgeFinset : ℝ) * (2 * (#G.edgeFinset : ℝ) / ((Fintype.card V : ℝ) - 1) +
        (Fintype.card V : ℝ) - 2) := by
  have hint := de_caen_int_aux (Fintype.card V) hn rfl G
  have hreal : ((Fintype.card V : ℝ) - 1) * G.firstZagrebIndex ≤
      2 * (#G.edgeFinset : ℝ) ^ 2 +
        ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) * (#G.edgeFinset : ℝ) := by
    rw [G.firstZagrebIndex_eq_sum_degree_sq]
    exact_mod_cast hint
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  rw [show (#G.edgeFinset : ℝ) * (2 * (#G.edgeFinset : ℝ) / ((Fintype.card V : ℝ) - 1) +
      (Fintype.card V : ℝ) - 2) =
      (2 * (#G.edgeFinset : ℝ) ^ 2 +
        ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) * (#G.edgeFinset : ℝ)) /
        ((Fintype.card V : ℝ) - 1) by field_simp; ring]
  exact (le_div_iff₀ hn1).mpr (by linarith)

end Lemma6DeCaen

/-! ### 2. Milovanović and Fath–Tabar Zagreb Bounds -/

section ZagrebBounds

variable {V : Type*} [Fintype V]

private lemma firstZagrebIndex_sub_eq_sum_degree_sub_sq [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) =
      ∑ w : V, ((G.degree w : ℝ) - G.averageDegree) ^ 2 := by
  rw [← G.card_mul_degreeVariance, G.card_mul_degreeVariance_eq_firstZagrebIndex_sub,
    averageDegree_def]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp; ring

/-- Milovanović inequality: for any nonempty graph of order $n$ and size $m$,
$M_1(G) \ge \frac{4m^2}{n} + \frac{(\Delta - \delta)^2}{2}$. -/
theorem theorem_2_milovanovic_ineq [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    4 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) +
        ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2 ≤
      G.firstZagrebIndex := by
  classical
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have hvar := firstZagrebIndex_sub_eq_sum_degree_sub_sq G
  rcases eq_or_ne u v with rfl | huv
  · have hreg : G.maxDegree = G.minDegree := by rw [hu, hv]
    rw [hreg, sub_self, zero_pow two_ne_zero, zero_div, add_zero, ← sub_nonneg, hvar]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hsplit :
        ∑ w : V, ((G.degree w : ℝ) - G.averageDegree) ^ 2 =
          ((G.degree u : ℝ) - G.averageDegree) ^ 2 + ((G.degree v : ℝ) - G.averageDegree) ^ 2 +
            ∑ w ∈ (Finset.univ.erase u).erase v, ((G.degree w : ℝ) - G.averageDegree) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase (Finset.univ.erase u) _
          (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      ring
    have h2 : ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2 ≤
        ((G.degree u : ℝ) - G.averageDegree) ^ 2 + ((G.degree v : ℝ) - G.averageDegree) ^ 2 := by
      rw [← hu, ← hv]
      have hsq : ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2 +
          ((G.maxDegree : ℝ) + (G.minDegree : ℝ) - 2 * G.averageDegree) ^ 2 / 2 =
          ((G.maxDegree : ℝ) - G.averageDegree) ^ 2 +
            ((G.minDegree : ℝ) - G.averageDegree) ^ 2 := by
        ring
      linarith [sq_nonneg ((G.maxDegree : ℝ) + (G.minDegree : ℝ) - 2 * G.averageDegree)]
    have hrest : 0 ≤ ∑ w ∈ (Finset.univ.erase u).erase v,
        ((G.degree w : ℝ) - G.averageDegree) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- Repaired equality characterization for Milovanović's Zagreb bound
(see `README.md#formalization-notes` and `Counterexamples.lean` for the paw graph):
$M_1(G) = \frac{4m^2}{n} + \frac{(\Delta - \delta)^2}{2}$ iff $G$ is regular or there exist
distinct vertices $u \ne v$ of degrees $\Delta, \delta$ such that $\bar{d} = (\Delta + \delta)/2$
and every other vertex has degree $\bar{d}$. -/
theorem theorem_2_milovanovic_eq_iff [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.firstZagrebIndex =
        4 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) +
          ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2 ↔
      G.IsRegular ∨
        ∃ u v : V, u ≠ v ∧ G.degree u = G.maxDegree ∧ G.degree v = G.minDegree ∧
          G.averageDegree = ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) / 2 ∧
          ∀ w : V, w ≠ u → w ≠ v → (G.degree w : ℝ) = G.averageDegree := by
  classical
  have hvar := firstZagrebIndex_sub_eq_sum_degree_sub_sq G
  constructor
  · intro heq
    by_cases hreg : G.IsRegular
    · exact Or.inl hreg
    · right
      obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
      obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      have huv : u ≠ v := by
        intro h; apply hreg
        rw [isRegular_iff_minDegree_eq_maxDegree]; rw [h] at hu; omega
      have hsplit :
          ∑ w : V, ((G.degree w : ℝ) - G.averageDegree) ^ 2 =
            ((G.degree u : ℝ) - G.averageDegree) ^ 2 + ((G.degree v : ℝ) - G.averageDegree) ^ 2 +
              ∑ w ∈ (Finset.univ.erase u).erase v, ((G.degree w : ℝ) - G.averageDegree) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase (Finset.univ.erase u) _
            (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
        ring
      have hmid :
          ((G.maxDegree : ℝ) + (G.minDegree : ℝ) - 2 * G.averageDegree) ^ 2 / 2 +
            ∑ w ∈ (Finset.univ.erase u).erase v, ((G.degree w : ℝ) - G.averageDegree) ^ 2 = 0 := by
        have hid :
            ((G.degree u : ℝ) - G.averageDegree) ^ 2 + ((G.degree v : ℝ) - G.averageDegree) ^ 2 =
            ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2 +
              ((G.maxDegree : ℝ) + (G.minDegree : ℝ) - 2 * G.averageDegree) ^ 2 / 2 := by
          rw [← hu, ← hv]; ring
        linarith
      have hnn_rest : 0 ≤ ∑ w ∈ (Finset.univ.erase u).erase v,
          ((G.degree w : ℝ) - G.averageDegree) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h1 : ((G.maxDegree : ℝ) + (G.minDegree : ℝ) - 2 * G.averageDegree) ^ 2 / 2 = 0 :=
        le_antisymm (by linarith) (by positivity)
      have h2 : ∑ w ∈ (Finset.univ.erase u).erase v,
          ((G.degree w : ℝ) - G.averageDegree) ^ 2 = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h2
      refine ⟨u, v, huv, hu.symm, hv.symm, by linarith [sq_eq_zero_iff.mp (by linarith :
        ((G.maxDegree : ℝ) + (G.minDegree : ℝ) - 2 * G.averageDegree) ^ 2 = 0)], fun w hwu hwv ↦ ?_⟩
      have hwmem : w ∈ (Finset.univ.erase u).erase v :=
        Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h2 w hwmem))
  · rintro (hreg | ⟨u, v, huv, hu, hv, havg, hrest⟩)
    · obtain ⟨d, hd⟩ := (G.isRegular_iff).mp hreg
      rw [hd.firstZagrebIndex_eq, hd.minDegree_eq, hd.maxDegree_eq, sub_self, zero_pow two_ne_zero,
        zero_div, add_zero]
      have h2m : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
        simp [← G.averageDegree_mul_card_eq_two_mul_card_edgeFinset, hd.averageDegree_eq, mul_comm]
      have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      calc (#G.edgeFinset : ℝ) * (2 * (d : ℝ)) = 2 * (#G.edgeFinset : ℝ) * (d : ℝ) := by ring
        _ = (2 * (#G.edgeFinset : ℝ)) ^ 2 / (Fintype.card V : ℝ) := by rw [h2m]; field_simp
        _ = 4 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) := by ring
    · have hsplit :
          ∑ w : V, ((G.degree w : ℝ) - G.averageDegree) ^ 2 =
            ((G.degree u : ℝ) - G.averageDegree) ^ 2 + ((G.degree v : ℝ) - G.averageDegree) ^ 2 +
              ∑ w ∈ (Finset.univ.erase u).erase v, ((G.degree w : ℝ) - G.averageDegree) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase (Finset.univ.erase u) _
            (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
        ring
      have h0 : ∑ w ∈ (Finset.univ.erase u).erase v, ((G.degree w : ℝ) - G.averageDegree) ^ 2 = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by
          have hwv := (Finset.mem_erase.mp hw).1
          have hwu := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          rw [hrest w hwu hwv, sub_self, zero_pow two_ne_zero]
      rw [hsplit, h0, add_zero, hu, hv] at hvar
      have hid : ((G.maxDegree : ℝ) - G.averageDegree) ^ 2 +
          ((G.minDegree : ℝ) - G.averageDegree) ^ 2 =
          ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2 := by
        rw [havg]; ring
      linarith

/-- Fath–Tabar inequality:
$M_1(G) \le \frac{4m^2}{n} + \frac{n}{4}(\Delta - \delta)^2$. -/
theorem lemma_8_fath_tabar_ineq [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.firstZagrebIndex ≤
      4 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) +
        (Fintype.card V : ℝ) / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 := by
  let mid : ℝ := ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) / 2
  have hshift := G.sum_degree_sub_sq_eq_add_sq mid
  have hterm : ∀ w : V, ((G.degree w : ℝ) - mid) ^ 2 ≤
      (((G.maxDegree : ℝ) - (G.minDegree : ℝ)) / 2) ^ 2 := fun w ↦ by
    have hlo : (G.minDegree : ℝ) ≤ (G.degree w : ℝ) := Nat.cast_le.mpr (G.minDegree_le_degree w)
    have hhi : (G.degree w : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (G.degree_le_maxDegree w)
    rw [sq_le_sq, abs_of_nonneg (show 0 ≤ ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) / 2 by
      have : G.minDegree ≤ G.maxDegree := (G.minDegree_le_degree w).trans (G.degree_le_maxDegree w)
      have : (G.minDegree : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr this
      linarith), abs_le]
    dsimp only [mid]
    constructor <;> linarith
  have hsum_le : ∑ w : V, ((G.degree w : ℝ) - mid) ^ 2 ≤
      (Fintype.card V : ℝ) / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 := by
    calc ∑ w : V, ((G.degree w : ℝ) - mid) ^ 2
        ≤ ∑ _w : V, (((G.maxDegree : ℝ) - (G.minDegree : ℝ)) / 2) ^ 2 :=
          Finset.sum_le_sum fun w _ ↦ hterm w
      _ = (Fintype.card V : ℝ) / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hvar := firstZagrebIndex_sub_eq_sum_degree_sub_sq G
  have hsq : 0 ≤ (Fintype.card V : ℝ) * (G.averageDegree - mid) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

/-- Repaired equality characterization for Fath–Tabar's Zagreb bound
(see `README.md#formalization-notes` and `Counterexamples.lean` for $P_4$):
$M_1(G) = \frac{4m^2}{n} + \frac{n}{4}(\Delta - \delta)^2$ iff $G$ is regular or $n$ is even
and exactly $n/2$ vertices have degree $\Delta$ and $n/2$ have degree $\delta$. -/
theorem lemma_8_fath_tabar_eq_iff [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.firstZagrebIndex =
        4 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) +
          (Fintype.card V : ℝ) / 4 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 ↔
      G.IsRegular ∨
        Even (Fintype.card V) ∧
          (Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree).card = Fintype.card V / 2 ∧
          (Finset.univ.filter fun v : V ↦ G.degree v = G.minDegree).card = Fintype.card V / 2 := by
  classical
  let mid : ℝ := ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) / 2
  have hshift := G.sum_degree_sub_sq_eq_add_sq mid
  have hvar := firstZagrebIndex_sub_eq_sum_degree_sub_sq G
  constructor
  · intro heq
    by_cases hreg : G.IsRegular
    · exact Or.inl hreg
    · right
      have hlt : G.minDegree < G.maxDegree := by
        obtain ⟨v₀⟩ := ‹Nonempty V›
        have hle : G.minDegree ≤ G.maxDegree :=
          (G.minDegree_le_degree v₀).trans (G.degree_le_maxDegree v₀)
        exact lt_of_le_of_ne hle (fun h ↦ hreg (G.isRegular_iff_minDegree_eq_maxDegree.mpr h))
      have hdiff_sum :
          ∑ w : V, ((((G.maxDegree : ℝ) - (G.minDegree : ℝ)) / 2) ^ 2 -
            ((G.degree w : ℝ) - mid) ^ 2) +
            (Fintype.card V : ℝ) * (G.averageDegree - mid) ^ 2 = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linarith
      have hterm_nn : ∀ w : V,
          0 ≤ (((G.maxDegree : ℝ) - (G.minDegree : ℝ)) / 2) ^ 2 - ((G.degree w : ℝ) - mid) ^ 2 := by
        intro w
        have hlo : (G.minDegree : ℝ) ≤ (G.degree w : ℝ) := Nat.cast_le.mpr (G.minDegree_le_degree w)
        have hhi : (G.degree w : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (G.degree_le_maxDegree w)
        have : (((G.maxDegree : ℝ) - (G.minDegree : ℝ)) / 2) ^ 2 - ((G.degree w : ℝ) - mid) ^ 2 =
            ((G.maxDegree : ℝ) - (G.degree w : ℝ)) * ((G.degree w : ℝ) - (G.minDegree : ℝ)) := by
          simp only [mid]; ring
        rw [this]
        exact mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)
      have hnn_avg : 0 ≤ (Fintype.card V : ℝ) * (G.averageDegree - mid) ^ 2 :=
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      have h0_sum : ∑ w : V, ((((G.maxDegree : ℝ) - (G.minDegree : ℝ)) / 2) ^ 2 -
          ((G.degree w : ℝ) - mid) ^ 2) = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg fun w _ ↦ hterm_nn w)
      have h0_avg : G.averageDegree = mid := by
        have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hsq0 : (G.averageDegree - mid) ^ 2 = 0 := by
          nlinarith [hdiff_sum, h0_sum]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hterm_nn w] at h0_sum
      have hall_deg : ∀ w : V, G.degree w = G.maxDegree ∨ G.degree w = G.minDegree := fun w ↦ by
        have hw := h0_sum w (Finset.mem_univ w)
        have hfac : (((G.maxDegree : ℝ) - (G.minDegree : ℝ)) / 2) ^ 2 -
            ((G.degree w : ℝ) - mid) ^ 2 =
            ((G.maxDegree : ℝ) - (G.degree w : ℝ)) * ((G.degree w : ℝ) - (G.minDegree : ℝ)) := by
          simp only [mid]; ring
        rw [hfac, mul_eq_zero] at hw
        rcases hw with h1 | h2
        · left; exact Nat.cast_injective (sub_eq_zero.mp h1).symm
        · right; exact Nat.cast_injective (sub_eq_zero.mp h2)
      let Smax := Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree
      let Smin := Finset.univ.filter fun v : V ↦ G.degree v = G.minDegree
      have hdisj : Disjoint Smax Smin := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hunion : Smax ∪ Smin = Finset.univ := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Smax, Smin]
        exact ⟨fun _ ↦ trivial, fun _ ↦ hall_deg v⟩
      have hcard_sum : Smax.card + Smin.card = Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      have hsum_deg : ∑ v : V, (G.degree v : ℝ) =
          (Smax.card : ℝ) * (G.maxDegree : ℝ) + (Smin.card : ℝ) * (G.minDegree : ℝ) := by
        rw [← hunion, Finset.sum_union hdisj]
        congr 1
        · rw [Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
            Finset.sum_const, nsmul_eq_mul]
        · rw [Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
            Finset.sum_const, nsmul_eq_mul]
      have hbal : ((Smax.card : ℝ) - (Smin.card : ℝ)) *
          ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) = 0 := by
        have havg_sum : ∑ v : V, (G.degree v : ℝ) = (Fintype.card V : ℝ) * mid := by
          rw [← h0_avg, mul_comm, G.averageDegree_mul_card_eq_sum_degrees]
        have hcs : (Fintype.card V : ℝ) = (Smax.card : ℝ) + (Smin.card : ℝ) := by
          exact_mod_cast hcard_sum.symm
        rw [hsum_deg, hcs] at havg_sum
        simp only [mid] at havg_sum
        linarith
      have hdiff_ne : (G.maxDegree : ℝ) - (G.minDegree : ℝ) ≠ 0 := by
        have : (G.minDegree : ℝ) < (G.maxDegree : ℝ) := Nat.cast_lt.mpr hlt
        linarith
      have hsc_eq : Smax.card = Smin.card := by
        have := (mul_eq_zero.mp hbal).resolve_right hdiff_ne
        exact Nat.cast_injective (sub_eq_zero.mp this)
      have heven : Even (Fintype.card V) := ⟨Smax.card, by omega⟩
      refine ⟨heven, ?_, ?_⟩
      · dsimp only [Smax] at hsc_eq hcard_sum; omega
      · dsimp only [Smax, Smin] at hsc_eq hcard_sum; omega
  · rintro (hreg | ⟨heven, hmax_card, hmin_card⟩)
    · obtain ⟨d, hd⟩ := (G.isRegular_iff).mp hreg
      rw [hd.firstZagrebIndex_eq, hd.minDegree_eq, hd.maxDegree_eq, sub_self, zero_pow two_ne_zero,
        mul_zero, add_zero]
      have h2m : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
        simp [← G.averageDegree_mul_card_eq_two_mul_card_edgeFinset, hd.averageDegree_eq, mul_comm]
      have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      calc (#G.edgeFinset : ℝ) * (2 * (d : ℝ)) = 2 * (#G.edgeFinset : ℝ) * (d : ℝ) := by ring
        _ = (2 * (#G.edgeFinset : ℝ)) ^ 2 / (Fintype.card V : ℝ) := by rw [h2m]; field_simp
        _ = 4 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) := by ring
    · obtain ⟨k, hk⟩ := heven
      have hnk : Fintype.card V = 2 * k := by omega
      have hdiv : Fintype.card V / 2 = k := by omega
      rw [hdiv] at hmax_card hmin_card
      by_cases hreg : G.minDegree = G.maxDegree
      · have hregG : G.IsRegular := G.isRegular_iff_minDegree_eq_maxDegree.mpr hreg
        obtain ⟨d, hd⟩ := (G.isRegular_iff).mp hregG
        rw [hd.firstZagrebIndex_eq, hd.minDegree_eq, hd.maxDegree_eq, sub_self,
          zero_pow two_ne_zero, mul_zero, add_zero]
        have h2m : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
          simp [← G.averageDegree_mul_card_eq_two_mul_card_edgeFinset, hd.averageDegree_eq,
            mul_comm]
        have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        calc (#G.edgeFinset : ℝ) * (2 * (d : ℝ)) = 2 * (#G.edgeFinset : ℝ) * (d : ℝ) := by ring
          _ = (2 * (#G.edgeFinset : ℝ)) ^ 2 / (Fintype.card V : ℝ) := by rw [h2m]; field_simp
          _ = 4 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) := by ring
      · let Smax := Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree
        let Smin := Finset.univ.filter fun v : V ↦ G.degree v = G.minDegree
        have hdisj : Disjoint Smax Smin := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hunion : Smax ∪ Smin = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_union_of_disjoint hdisj, hmax_card, hmin_card, hnk]
          omega
        have h2m : 2 * (#G.edgeFinset : ℝ) =
            (k : ℝ) * ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) := by
          have hsum : (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
            exact_mod_cast G.sum_degrees_eq_twice_card_edges
          rw [← hsum, ← hunion, Finset.sum_union hdisj]
          have h1 : ∑ v ∈ Smax, (G.degree v : ℝ) = (k : ℝ) * (G.maxDegree : ℝ) := by
            rw [Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
              Finset.sum_const, hmax_card, nsmul_eq_mul]
          have h2 : ∑ v ∈ Smin, (G.degree v : ℝ) = (k : ℝ) * (G.minDegree : ℝ) := by
            rw [Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
              Finset.sum_const, hmin_card, nsmul_eq_mul]
          rw [h1, h2]; ring
        have hm1 : G.firstZagrebIndex =
            (k : ℝ) * ((G.maxDegree : ℝ) ^ 2 + (G.minDegree : ℝ) ^ 2) := by
          rw [G.firstZagrebIndex_eq_sum_degree_sq, ← hunion, Finset.sum_union hdisj]
          have h1 : ∑ v ∈ Smax, (G.degree v : ℝ) ^ 2 = (k : ℝ) * (G.maxDegree : ℝ) ^ 2 := by
            rw [Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
              Finset.sum_const, hmax_card, nsmul_eq_mul]
          have h2 : ∑ v ∈ Smin, (G.degree v : ℝ) ^ 2 = (k : ℝ) * (G.minDegree : ℝ) ^ 2 := by
            rw [Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
              Finset.sum_const, hmin_card, nsmul_eq_mul]
          rw [h1, h2]; ring
        have hnk_real : (Fintype.card V : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hnk
        have hk_ne : (k : ℝ) ≠ 0 := by
          have : 0 < Fintype.card V := Fintype.card_pos
          exact_mod_cast (by omega : k ≠ 0)
        rw [hm1, hnk_real, show 4 * (#G.edgeFinset : ℝ) ^ 2 = (2 * (#G.edgeFinset : ℝ)) ^ 2 by ring,
          h2m]
        field_simp; ring

end ZagrebBounds

end Papers.arxiv_2304_00554
