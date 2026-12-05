module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert E. Kooij, Massimo A. Achterberg,
   "Minimizing the effective graph resistance by adding links is NP-hard", arXiv:2302.12628,
   https://arxiv.org/abs/2302.12628. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_2302_12628.MilovanovicBound

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characterization of Complete Tripartite Graphs via Effective Graph Resistance (Lemma 4)

This module formalizes the effective resistance computation for the complete tripartite graph
`K_{n,n,n}` (`SimpleGraph.completeEquipartiteGraph 3 n`) following Gervacio (2016), the
structural isomorphism of any `3n`-vertex graph in Palacios's class `Γ_{2n}` with `K_{n,n,n}`,
and **Lemma 4** of Kooij and Achterberg (`arXiv:2302.12628`):

> A connected graph `H` with `N = 3n` vertices and `L ≤ 3n²` edges (`n > 1`) satisfies
> `R_G(H) ≤ (9n - 5) / 2` if and only if `H ≅ K_{n,n,n}`.

## Main results

* `Papers.arxiv_2302_12628.effectiveResistance_completeEquipartiteGraph_three_same`:
  `ω_{ij} = 1 / n` for distinct vertices in the same part of `K_{n,n,n}`.
* `Papers.arxiv_2302_12628.effectiveResistance_completeEquipartiteGraph_three_diff`:
  `ω_{ij} = (3n - 1) / (3n²)` for vertices in different parts of `K_{n,n,n}`.
* `Papers.arxiv_2302_12628.effectiveGraphResistance_completeEquipartiteGraph_three`:
  `R_G(K_{n,n,n}) = (9n - 5) / 2` for `n ≥ 1`.
* `Papers.arxiv_2302_12628.iso_completeEquipartiteGraph_three_of_inGammaClass`:
  every `3n`-vertex graph in `Γ_{2n}` (`n > 1`) is isomorphic to `K_{n,n,n}`.
* `Papers.arxiv_2302_12628.lemma_main`: Lemma 4 of `arXiv:2302.12628`.
-/

public section

namespace Papers.arxiv_2302_12628

open Finset Matrix SimpleGraph

/-! ### Basic Combinatorics of `K_{n,n,n}` -/

/-- `K_{n,n,n}` is connected for all `n ≥ 1`. -/
theorem connected_completeEquipartiteGraph_three {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.completeEquipartiteGraph 3 n).Connected := by
  have hne : Nonempty (Fin 3 × Fin n) := ⟨(0, ⟨0, hn⟩)⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases hpart : u.1 = v.1
  · let r : Fin 3 := ⟨(u.1.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
    have hur : u.1 ≠ r := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [r] at hv
      omega
    have hrv : r ≠ v.1 := by rw [← hpart]; exact hur.symm
    let w : Fin 3 × Fin n := (r, ⟨0, hn⟩)
    have hadj1 : (SimpleGraph.completeEquipartiteGraph 3 n).Adj u w := hur
    have hadj2 : (SimpleGraph.completeEquipartiteGraph 3 n).Adj w v := hrv
    exact hadj1.reachable.trans hadj2.reachable
  · exact SimpleGraph.Adj.reachable hpart

/-- Every vertex of `K_{n,n,n}` has degree `2n`. -/
theorem degree_completeEquipartiteGraph_three (n : ℕ) (v : Fin 3 × Fin n) :
    (SimpleGraph.completeEquipartiteGraph 3 n).degree v = 2 * n := by
  rw [SimpleGraph.degree]
  have hnf :
      (SimpleGraph.completeEquipartiteGraph 3 n).neighborFinset v =
        (Finset.univ.filter (fun p : Fin 3 ↦ p ≠ v.1)) ×ˢ (Finset.univ : Finset (Fin n)) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.completeEquipartiteGraph_adj,
      Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true, ne_comm]
  rw [hnf, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hcard3 : (Finset.univ.filter (fun p : Fin 3 ↦ p ≠ v.1)).card = 2 := by
    have her : Finset.univ.filter (fun p : Fin 3 ↦ p ≠ v.1) = Finset.univ.erase v.1 := by
      ext p; simp [Finset.mem_erase]
    rw [her, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hcard3]

/-- `K_{n,n,n}` has `3n²` edges. -/
theorem card_edgeFinset_completeEquipartiteGraph_three (n : ℕ) :
    (SimpleGraph.completeEquipartiteGraph 3 n).edgeFinset.card = 3 * n ^ 2 := by
  have hsum := (SimpleGraph.completeEquipartiteGraph 3 n).sum_degrees_eq_twice_card_edges
  simp_rw [degree_completeEquipartiteGraph_three] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at hsum
  have hring : 3 * n * (2 * n) = 2 * (3 * n ^ 2) := by ring
  omega

/-! ### Gervacio's Effective Resistance Formulas for `K_{n,n,n}` -/

/-- Pairwise effective resistance between two distinct vertices in the same partition of
`K_{n,n,n}` equals `1 / n` (Gervacio 2016; `arXiv:2302.12628`, p. 4). -/
theorem effectiveResistance_completeEquipartiteGraph_three_same {n : ℕ} (hn : 1 ≤ n)
    {u v : Fin 3 × Fin n} (hne : u ≠ v) (hpart : u.1 = v.1) :
    effectiveResistance (SimpleGraph.completeEquipartiteGraph 3 n) u v = 1 / (n : ℝ) := by
  have hconn := connected_completeEquipartiteGraph_three hn
  have hcard : 2 ≤ Fintype.card (Fin 3 × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  have hnadj : ¬ (SimpleGraph.completeEquipartiteGraph 3 n).Adj u v := by
    simpa only [SimpleGraph.completeEquipartiteGraph_adj, not_not] using hpart
  have hnbr : (SimpleGraph.completeEquipartiteGraph 3 n).neighborFinset u =
      (SimpleGraph.completeEquipartiteGraph 3 n).neighborFinset v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.completeEquipartiteGraph_adj, hpart]
  have heq := (effectiveResistance_eq_inv_degree_add_inv_degree_iff hconn hcard hne hnadj).mpr hnbr
  rw [heq, degree_completeEquipartiteGraph_three, degree_completeEquipartiteGraph_three]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp
  ring

/-- Pairwise effective resistance between two vertices in different partitions of `K_{n,n,n}`
equals `(3n - 1) / (3n²)` (Gervacio 2016; `arXiv:2302.12628`, p. 4). -/
theorem effectiveResistance_completeEquipartiteGraph_three_diff {n : ℕ} (hn : 1 ≤ n)
    {u v : Fin 3 × Fin n} (hpart : u.1 ≠ v.1) :
    effectiveResistance (SimpleGraph.completeEquipartiteGraph 3 n) u v =
      (3 * (n : ℝ) - 1) / (3 * (n : ℝ) ^ 2) := by
  have hconn := connected_completeEquipartiteGraph_three hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have huv : u ≠ v := fun h ↦ hpart (congrArg Prod.fst h)
  let K := SimpleGraph.completeEquipartiteGraph 3 n
  let φ : Fin 3 × Fin n → ℝ := fun w ↦
    if w = u then (3 * (n : ℝ) - 1) / (6 * (n : ℝ) ^ 2)
    else if w = v then -(3 * (n : ℝ) - 1) / (6 * (n : ℝ) ^ 2)
    else if w.1 = u.1 then -1 / (6 * (n : ℝ) ^ 2)
    else if w.1 = v.1 then 1 / (6 * (n : ℝ) ^ 2)
    else 0
  have hsum_part : ∀ p : Fin 3,
      ∑ y : Fin n, φ (p, y) =
        if p = u.1 then 1 / (3 * (n : ℝ))
        else if p = v.1 then -1 / (3 * (n : ℝ))
        else 0 := by
    intro p
    by_cases hpu : p = u.1
    · subst hpu
      have hterm : ∀ y : Fin n, φ (u.1, y) =
          (if y = u.2 then (3 * (n : ℝ)) / (6 * (n : ℝ) ^ 2) else 0) +
            (-1 / (6 * (n : ℝ) ^ 2)) := by
        intro y
        by_cases hy : y = u.2
        · subst hy
          simp only [φ, ↓reduceIte]
          field_simp
          ring
        · have hneu : (u.1, y) ≠ u := fun h ↦ hy (congrArg Prod.snd h)
          have hnev : (u.1, y) ≠ v := fun h ↦ hpart (by simpa using congrArg Prod.fst h)
          simp only [φ, hneu, hnev, hy, ↓reduceIte, zero_add]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    · by_cases hpv : p = v.1
      · subst hpv
        have hterm : ∀ y : Fin n, φ (v.1, y) =
            (if y = v.2 then -(3 * (n : ℝ)) / (6 * (n : ℝ) ^ 2) else 0) +
              (1 / (6 * (n : ℝ) ^ 2)) := by
          intro y
          by_cases hy : y = v.2
          · subst hy
            simp only [φ, huv.symm, ↓reduceIte]
            field_simp
            ring
          · have hneu : (v.1, y) ≠ u := fun h ↦ hpart (by simpa using (congrArg Prod.fst h).symm)
            have hnev : (v.1, y) ≠ v := fun h ↦ hy (congrArg Prod.snd h)
            simp only [φ, hneu, hnev, hpu, hy, ↓reduceIte, zero_add]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpu]
        field_simp
        ring
      · have hterm : ∀ y : Fin n, φ (p, y) = 0 := by
          intro y
          have hneu : (p, y) ≠ u := fun h ↦ hpu (congrArg Prod.fst h)
          have hnev : (p, y) ≠ v := fun h ↦ hpv (congrArg Prod.fst h)
          simp only [φ, hneu, hnev, hpu, hpv, ↓reduceIte]
        simp only [hterm, Finset.sum_const_zero, hpu, hpv, ↓reduceIte]
  have hsum_all : ∑ w : Fin 3 × Fin n, φ w = 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hsum_part]
    have hsplit : ∑ p : Fin 3, (if p = u.1 then 1 / (3 * (n : ℝ))
        else if p = v.1 then -1 / (3 * (n : ℝ)) else 0) =
      ∑ p : Fin 3, ((if p = u.1 then 1 / (3 * (n : ℝ)) else 0) +
        (if p = v.1 then -1 / (3 * (n : ℝ)) else 0)) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hpu : p = u.1
      · subst hpu; simp [hpart]
      · by_cases hpv : p = v.1
        · subst hpv; simp [hpu]
        · simp [hpu, hpv]
    rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hQφ : K.lapMatrix ℝ *ᵥ φ =
      Pi.single (M := fun _ ↦ ℝ) u 1 - Pi.single (M := fun _ ↦ ℝ) v 1 := by
    ext w
    rw [SimpleGraph.lapMatrix_mulVec_apply, degree_completeEquipartiteGraph_three]
    have hnbr_sum : ∑ z ∈ K.neighborFinset w, φ z = -∑ y : Fin n, φ (w.1, y) := by
      have hpart_split :
          (∑ z ∈ K.neighborFinset w, φ z) + ∑ y : Fin n, φ (w.1, y) =
            ∑ z : Fin 3 × Fin n, φ z := by
        have hcomp : K.neighborFinset w =
            Finset.univ.filter (fun z : Fin 3 × Fin n ↦ z.1 ≠ w.1) := by
          ext z
          simp only [K, SimpleGraph.mem_neighborFinset, SimpleGraph.completeEquipartiteGraph_adj,
            Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
        have hsame : ∑ y : Fin n, φ (w.1, y) =
            ∑ z ∈ Finset.univ.filter (fun z : Fin 3 × Fin n ↦ z.1 = w.1), φ z := by
          refine Finset.sum_nbij (fun y ↦ (w.1, y)) (fun y _ ↦ ?_) (fun a _ b _ h ↦ ?_)
            (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
          · simp
          · exact congrArg Prod.snd h
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            exact ⟨z.2, Finset.mem_univ _, Prod.ext hz.symm rfl⟩
        rw [hcomp, hsame, add_comm]
        exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : Fin 3 × Fin n ↦ z.1 = w.1) φ
      linarith
    rw [hnbr_sum, hsum_part w.1]
    simp only [Pi.sub_apply, Pi.single_apply]
    by_cases hwu : w = u
    · subst hwu
      simp only [φ, ↓reduceIte, huv, sub_zero]
      push_cast
      field_simp
      ring
    · by_cases hwv : w = v
      · subst hwv
        simp only [φ, hwu, hpart.symm, ↓reduceIte, zero_sub]
        push_cast
        field_simp
        ring
      · by_cases hp1 : w.1 = u.1
        · simp only [φ, hwu, hwv, hp1, ↓reduceIte, sub_self]
          push_cast
          field_simp
          ring
        · by_cases hp2 : w.1 = v.1
          · simp only [φ, hwu, hwv, hp2, hpart.symm, ↓reduceIte, sub_self]
            push_cast
            field_simp
            ring
          · simp only [φ, hwu, hwv, hp1, hp2, ↓reduceIte, mul_zero, neg_zero, sub_self]
  rw [effectiveResistance_eq_potential_sub hconn hQφ]
  simp only [φ, ↓reduceIte, huv.symm]
  field_simp
  ring

/-- The effective graph resistance of the complete tripartite graph `K_{n,n,n}` (`n ≥ 1`) equals
`(9n - 5) / 2` (`arXiv:2302.12628`, p. 4). -/
theorem effectiveGraphResistance_completeEquipartiteGraph_three {n : ℕ} (hn : 1 ≤ n) :
    effectiveGraphResistance (SimpleGraph.completeEquipartiteGraph 3 n) =
      (9 * (n : ℝ) - 5) / 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let K := SimpleGraph.completeEquipartiteGraph 3 n
  have hrow : ∀ u : Fin 3 × Fin n,
      ∑ v : Fin 3 × Fin n, effectiveResistance K u v =
        ((n : ℝ) - 1) * (1 / (n : ℝ)) +
          2 * (n : ℝ) * ((3 * (n : ℝ) - 1) / (3 * (n : ℝ) ^ 2)) := by
    intro u
    have hsplit :
        ∑ v : Fin 3 × Fin n, effectiveResistance K u v =
          (∑ v ∈ Finset.univ.filter (fun v : Fin 3 × Fin n ↦ v.1 = u.1),
            effectiveResistance K u v) +
          (∑ v ∈ Finset.univ.filter (fun v : Fin 3 × Fin n ↦ v.1 ≠ u.1),
            effectiveResistance K u v) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin 3 × Fin n ↦ v.1 = u.1)
        (fun v ↦ effectiveResistance K u v)).symm
    have hsame_sum :
        ∑ v ∈ Finset.univ.filter (fun v : Fin 3 × Fin n ↦ v.1 = u.1),
            effectiveResistance K u v =
          ((n : ℝ) - 1) * (1 / (n : ℝ)) := by
      have hterm :
          ∑ v ∈ Finset.univ.filter (fun v : Fin 3 × Fin n ↦ v.1 = u.1),
              effectiveResistance K u v =
            ∑ v ∈ (Finset.univ.filter (fun v : Fin 3 × Fin n ↦ v.1 = u.1)).erase u,
              (1 / (n : ℝ)) := by
        rw [← Finset.add_sum_erase _ _ (a := u) (by simp), effectiveResistance_self, zero_add]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [Finset.mem_erase, Finset.mem_filter] at hv
        exact effectiveResistance_completeEquipartiteGraph_three_same hn hv.1.symm hv.2.2.symm
      rw [hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard_same :
          (Finset.univ.filter (fun v : Fin 3 × Fin n ↦ v.1 = u.1)).card = n := by
        have hbij : (Finset.univ.filter (fun v : Fin 3 × Fin n ↦ v.1 = u.1)).card =
            (Finset.univ : Finset (Fin n)).card := by
          refine Finset.card_bij (fun v _ ↦ v.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
          · intro a ha b hb hab
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Prod.ext (ha.trans hb.symm) hab
          · intro b _
            exact ⟨(u.1, b), by simp, rfl⟩
        simpa only [Finset.card_univ, Fintype.card_fin] using hbij
      rw [Finset.card_erase_of_mem (by simp), hcard_same, Nat.cast_sub hn, Nat.cast_one]
    have hdiff_sum :
        ∑ v ∈ Finset.univ.filter (fun v : Fin 3 × Fin n ↦ v.1 ≠ u.1),
            effectiveResistance K u v =
          2 * (n : ℝ) * ((3 * (n : ℝ) - 1) / (3 * (n : ℝ) ^ 2)) := by
      have hterm :
          ∑ v ∈ Finset.univ.filter (fun v : Fin 3 × Fin n ↦ v.1 ≠ u.1),
              effectiveResistance K u v =
            ∑ _v ∈ Finset.univ.filter (fun v : Fin 3 × Fin n ↦ v.1 ≠ u.1),
              ((3 * (n : ℝ) - 1) / (3 * (n : ℝ) ^ 2)) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact effectiveResistance_completeEquipartiteGraph_three_diff hn hv.symm
      rw [hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard_diff :
          (Finset.univ.filter (fun v : Fin 3 × Fin n ↦ v.1 ≠ u.1)).card = 2 * n := by
        have hnf : Finset.univ.filter (fun v : Fin 3 × Fin n ↦ v.1 ≠ u.1) =
            K.neighborFinset u := by
          ext v
          simp only [K, SimpleGraph.mem_neighborFinset, SimpleGraph.completeEquipartiteGraph_adj,
            Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
        rw [hnf, ← SimpleGraph.degree, degree_completeEquipartiteGraph_three]
      rw [hcard_diff, Nat.cast_mul, Nat.cast_ofNat]
    rw [hsplit, hsame_sum, hdiff_sum]
  rw [effectiveGraphResistance_eq_half_sum]
  change (1 / 2 : ℝ) * ∑ u : Fin 3 × Fin n, ∑ v : Fin 3 × Fin n, effectiveResistance K u v = _
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
  simp only [Fintype.card_fin]
  push_cast
  field_simp
  ring

/-! ### Structural Isomorphism: `Γ_{2n}` on `3n` Vertices Equals `K_{n,n,n}` -/

/-- Any graph `H` on `3n` vertices (`n > 1`) belonging to Palacios's class `Γ_{2n}` is isomorphic
to the complete tripartite graph `K_{n,n,n}` (`arXiv:2302.12628`, proof of Lemma 4). -/
theorem iso_completeEquipartiteGraph_three_of_inGammaClass {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {n : ℕ} (hn : 1 < n) (hN : Fintype.card V = 3 * n)
    (hΓ : InGammaClass (2 * n) H) :
    Nonempty (H ≃g SimpleGraph.completeEquipartiteGraph 3 n) := by
  have hreg : H.IsRegularOfDegree (2 * n) := hΓ.isRegularOfDegree
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₁⟩ := hnonempty
  let S₁ : Finset V := Finset.univ.filter (fun u ↦ ¬ H.Adj v₁ u)
  have hS₁_eq : S₁ = Finset.univ \ H.neighborFinset v₁ := by
    ext u
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      SimpleGraph.mem_neighborFinset]
  have hS₁_card : S₁.card = n := by
    rw [hS₁_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hN,
      ← SimpleGraph.degree, hreg v₁]
    omega
  have hS₁_nbr : ∀ u ∈ S₁, H.neighborFinset u = H.neighborFinset v₁ := fun u hu ↦
    (hΓ.neighborFinset_eq_of_not_adj (Finset.mem_filter.mp hu).2).symm
  have hN₁_pos : 0 < (H.neighborFinset v₁).card := by
    rw [← SimpleGraph.degree, hreg v₁]; omega
  obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp hN₁_pos
  have hv₁v₂ : H.Adj v₁ v₂ := (SimpleGraph.mem_neighborFinset H v₁ v₂).mp hv₂
  let S₂ : Finset V := Finset.univ.filter (fun u ↦ ¬ H.Adj v₂ u)
  have hS₂_eq : S₂ = Finset.univ \ H.neighborFinset v₂ := by
    ext u
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      SimpleGraph.mem_neighborFinset]
  have hS₂_card : S₂.card = n := by
    rw [hS₂_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hN,
      ← SimpleGraph.degree, hreg v₂]
    omega
  have hS₂_nbr : ∀ u ∈ S₂, H.neighborFinset u = H.neighborFinset v₂ := fun u hu ↦
    (hΓ.neighborFinset_eq_of_not_adj (Finset.mem_filter.mp hu).2).symm
  have hdisj₁₂ : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have hadj : H.Adj u v₂ := by
      rw [← SimpleGraph.mem_neighborFinset, hS₁_nbr u hu₁, SimpleGraph.mem_neighborFinset]
      exact hv₁v₂
    exact (Finset.mem_filter.mp hu₂).2 hadj.symm
  let S₃ : Finset V := Finset.univ \ (S₁ ∪ S₂)
  have hS₃_card : S₃.card = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hN,
      Finset.card_union_of_disjoint hdisj₁₂, hS₁_card, hS₂_card]
    omega
  have hS₃_nbr : ∀ u ∈ S₃, H.neighborFinset u = S₁ ∪ S₂ := by
    intro u hu
    have hsub : S₁ ∪ S₂ ⊆ H.neighborFinset u := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_union.mp hw with hw₁ | hw₂
      · have hnu : u ∉ S₁ := fun h ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left S₂ h)
        have hv₁u : H.Adj v₁ u := by
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnu
          exact hnu
        have hwu : H.Adj w u := by
          rw [← SimpleGraph.mem_neighborFinset, hS₁_nbr w hw₁, SimpleGraph.mem_neighborFinset]
          exact hv₁u
        exact hwu.symm
      · have hnu : u ∉ S₂ := fun h ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right S₁ h)
        have hv₂u : H.Adj v₂ u := by
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnu
          exact hnu
        have hwu : H.Adj w u := by
          rw [← SimpleGraph.mem_neighborFinset, hS₂_nbr w hw₂, SimpleGraph.mem_neighborFinset]
          exact hv₂u
        exact hwu.symm
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_union_of_disjoint hdisj₁₂, hS₁_card, hS₂_card,
        ← SimpleGraph.degree, hreg u]
      omega)).symm
  -- Assign each vertex to its partition index in `Fin 3`
  let part : V → Fin 3 := fun u ↦ if u ∈ S₁ then 0 else if u ∈ S₂ then 1 else 2
  have hpart_iff : ∀ u v : V, H.Adj u v ↔ part u ≠ part v := by
    intro u v
    by_cases hu₁ : u ∈ S₁
    · have hp : part u = 0 := by simp [part, hu₁]
      rw [hp, ← SimpleGraph.mem_neighborFinset, hS₁_nbr u hu₁, SimpleGraph.mem_neighborFinset]
      have hv_iff : H.Adj v₁ v ↔ v ∉ S₁ := by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      rw [hv_iff]
      by_cases hv₁ : v ∈ S₁
      · simp [part, hv₁]
      · by_cases hv₂' : v ∈ S₂ <;> simp [part, hv₁, hv₂']
    · by_cases hu₂ : u ∈ S₂
      · have hp : part u = 1 := by simp [part, hu₁, hu₂]
        rw [hp, ← SimpleGraph.mem_neighborFinset, hS₂_nbr u hu₂, SimpleGraph.mem_neighborFinset]
        have hv_iff : H.Adj v₂ v ↔ v ∉ S₂ := by
          simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        rw [hv_iff]
        by_cases hv₁ : v ∈ S₁
        · have hv₂' : v ∉ S₂ := Finset.disjoint_left.mp hdisj₁₂ hv₁
          simp [part, hv₁, hv₂']
        · by_cases hv₂' : v ∈ S₂ <;> simp [part, hv₁, hv₂']
      · have hu₃ : u ∈ S₃ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [hu₁, hu₂]⟩
        have hp : part u = 2 := by simp [part, hu₁, hu₂]
        rw [hp, ← SimpleGraph.mem_neighborFinset, hS₃_nbr u hu₃, Finset.mem_union]
        by_cases hv₁ : v ∈ S₁
        · simp [part, hv₁]
        · by_cases hv₂' : v ∈ S₂ <;> simp [part, hv₁, hv₂']
  have hfiber_card : ∀ r : Fin 3, Fintype.card {u : V // part u = r} = n := by
    intro r
    rw [Fintype.card_subtype]
    fin_cases r
    · convert hS₁_card using 2
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, part]
      by_cases hu₁ : u ∈ S₁
      · simp [hu₁]
      · by_cases hu₂ : u ∈ S₂ <;> simp [hu₁, hu₂]
    · convert hS₂_card using 2
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, part]
      by_cases hu₁ : u ∈ S₁
      · have hu₂ : u ∉ S₂ := Finset.disjoint_left.mp hdisj₁₂ hu₁
        simp [hu₁, hu₂]
      · by_cases hu₂ : u ∈ S₂ <;> simp [hu₁, hu₂]
    · convert hS₃_card using 2
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, part, S₃, Finset.mem_sdiff,
        Finset.mem_union]
      by_cases hu₁ : u ∈ S₁
      · simp [hu₁]
      · by_cases hu₂ : u ∈ S₂ <;> simp [hu₁, hu₂]
  let eFib : ∀ r : Fin 3, {u : V // part u = r} ≃ Fin n :=
    fun r ↦ Fintype.equivFinOfCardEq (hfiber_card r)
  let e : V ≃ Fin 3 × Fin n :=
    (Equiv.sigmaFiberEquiv part).symm.trans
      ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaEquivProd (Fin 3) (Fin n)))
  have he_fst : ∀ u : V, (e u).1 = part u := fun _ ↦ rfl
  exact ⟨{
    toEquiv := e
    map_rel_iff' := fun {u v} ↦ by
      rw [SimpleGraph.completeEquipartiteGraph_adj, he_fst, he_fst, hpart_iff]
  }⟩

/-! ### Lemma 4 -/

/-- **Lemma 4 (`\label{main}`, `arXiv:2302.12628`)**:
A connected simple graph `H` with `N = 3n` vertices and `L ≤ 3n²` edges (`n > 1`) satisfies
`R_G(H) ≤ (9n - 5) / 2` if and only if `H ≅ K_{n,n,n}`. -/
theorem lemma_main {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {n : ℕ} (hn : 1 < n) (hconn : H.Connected)
    (hN : Fintype.card V = 3 * n) (hL : H.edgeFinset.card ≤ 3 * n ^ 2) :
    effectiveGraphResistance H ≤ (9 * (n : ℝ) - 5) / 2 ↔
      Nonempty (H ≃g SimpleGraph.completeEquipartiteGraph 3 n) := by
  have hn1 : 1 ≤ n := by omega
  constructor
  · intro hle
    have hcard2 : 2 ≤ Fintype.card V := by omega
    have hL_pos : 0 < H.edgeFinset.card := edgeFinset_card_pos_of_connected hconn hcard2
    have h2L_pos : (0 : ℝ) < 2 * (H.edgeFinset.card : ℝ) := by positivity
    have h6n2_pos : (0 : ℝ) < 6 * (n : ℝ) ^ 2 := by positivity
    have h2L_le : 2 * (H.edgeFinset.card : ℝ) ≤ 6 * (n : ℝ) ^ 2 := by
      have : (H.edgeFinset.card : ℝ) ≤ ((3 * n ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hL
      push_cast at this
      linarith
    have hnum_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard2
      nlinarith
    have hmil := milovanovic_lower_bound hconn hcard2
    have hbound_ge : (9 * (n : ℝ) - 5) / 2 ≤
        ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
          (2 * (H.edgeFinset.card : ℝ)) - 1 := by
      have hdiv : ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
          (6 * (n : ℝ) ^ 2) ≤
          ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
            (2 * (H.edgeFinset.card : ℝ)) :=
        div_le_div_of_nonneg_left hnum_pos.le h2L_pos h2L_le
      have heval : ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
          (6 * (n : ℝ) ^ 2) - 1 = (9 * (n : ℝ) - 5) / 2 := by
        rw [hN]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp
        ring
      linarith
    have hmil_eq : effectiveGraphResistance H =
        ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
          (2 * (H.edgeFinset.card : ℝ)) - 1 :=
      le_antisymm (hle.trans hbound_ge) hmil
    have hL_eq : H.edgeFinset.card = 3 * n ^ 2 := by
      have hdiv_eq : ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
          (2 * (H.edgeFinset.card : ℝ)) =
          ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) / (6 * (n : ℝ) ^ 2) := by
        have heval : ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1)) /
            (6 * (n : ℝ) ^ 2) - 1 = (9 * (n : ℝ) - 5) / 2 := by
          rw [hN]
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast
          field_simp
          ring
        linarith
      have hden_eq : 2 * (H.edgeFinset.card : ℝ) = 6 * (n : ℝ) ^ 2 := by
        have h1 := (div_eq_div_iff h2L_pos.ne' h6n2_pos.ne').mp hdiv_eq
        exact mul_left_cancel₀ hnum_pos.ne' (by linarith)
      have hnat : ((H.edgeFinset.card : ℕ) : ℝ) = ((3 * n ^ 2 : ℕ) : ℝ) := by
        push_cast; linarith
      exact Nat.cast_injective hnat
    rcases (milovanovic_eq_iff hconn hcard2).mp hmil_eq with htop | ⟨heven, hbip⟩ | ⟨d, hΓ⟩
    · exfalso
      obtain ⟨e⟩ := htop
      have hsum := H.sum_degrees_eq_twice_card_edges
      have hdeg : ∀ v : V, H.degree v = 3 * n - 1 := by
        intro v
        rw [← e.degree_eq v, SimpleGraph.degree]
        have hnf : (⊤ : SimpleGraph (Fin (Fintype.card V))).neighborFinset (e v) =
            Finset.univ.erase (e v) := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, Finset.mem_erase,
            Finset.mem_univ, and_true, ne_comm]
        rw [hnf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          hN]
      simp_rw [hdeg] at hsum
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hN, hL_eq] at hsum
      have hmul_add : 3 * n * (3 * n - 1) + 3 * n = 9 * n ^ 2 := by
        have h1 : 3 * n * (3 * n - 1) + 3 * n = 3 * n * (3 * n - 1 + 1) := by ring
        rw [h1, Nat.sub_add_cancel (by omega)]
        ring
      nlinarith
    · exfalso
      obtain ⟨e⟩ := hbip
      have hsum := H.sum_degrees_eq_twice_card_edges
      have hdeg : ∀ v : V, H.degree v = Fintype.card V / 2 := by
        intro v
        rw [← e.degree_eq v, SimpleGraph.degree]
        have hnf :
            (SimpleGraph.completeEquipartiteGraph 2 (Fintype.card V / 2)).neighborFinset (e v) =
              Finset.univ.filter
                (fun y : Fin 2 × Fin (Fintype.card V / 2) ↦ y.1 ≠ (e v).1) := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.completeEquipartiteGraph_adj,
            Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
        rw [hnf]
        have hbij :
            (Finset.univ.filter
              (fun y : Fin 2 × Fin (Fintype.card V / 2) ↦ y.1 ≠ (e v).1)).card =
              Fintype.card (Fin (Fintype.card V / 2)) := by
          refine Finset.card_bij (fun y _ ↦ y.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
          · intro a ha b hb hab
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            ext
            · omega
            · exact congrArg Fin.val hab
          · intro b _
            let c : Fin 2 := ⟨1 - (e v).1.1, by omega⟩
            refine ⟨(c, b), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
            intro h
            have hv := congrArg Fin.val h
            dsimp only at hv
            omega
        simpa only [Fintype.card_fin] using hbij
      simp_rw [hdeg] at hsum
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hN, hL_eq] at hsum
      obtain ⟨k, hk⟩ := heven
      rw [hN] at hk
      have hdiv2 : 3 * n / 2 = k := by omega
      rw [hdiv2] at hsum
      nlinarith
    · have hd : d = 2 * n := by
        have hsum := H.sum_degrees_eq_twice_card_edges
        have hdeg : ∀ v : V, H.degree v = d := hΓ.isRegularOfDegree
        simp_rw [hdeg] at hsum
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hN, hL_eq] at hsum
        nlinarith
      subst hd
      exact iso_completeEquipartiteGraph_three_of_inGammaClass hn hN hΓ
  · rintro ⟨e⟩
    rw [effectiveGraphResistance_iso e,
      effectiveGraphResistance_completeEquipartiteGraph_three hn1]

end Papers.arxiv_2302_12628
