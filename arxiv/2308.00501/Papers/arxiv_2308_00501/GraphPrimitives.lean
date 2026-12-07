module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2308_00501.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithmic Graph Primitives, Degeneracy Ordering, and Vertex-Cover Approximation

Shared polynomial-time graph primitives and binary-counted iteration combinators used across
Sections 2, 3, and 4 of `arXiv:2308.00501`.

## Main definitions

* `Papers.«arxiv-2308.00501».deleteVerts`: polynomial-time vertex deletion on encoded graphs.
* `Papers.«arxiv-2308.00501».degenOrder`, `laterNeighbors`, `degenBound`: polynomial-time greedy
  degeneracy ordering with at most `graphDegeneracy G` later neighbors per vertex.
* `Papers.«arxiv-2308.00501».approxVC`: polynomial-time greedy maximal-matching 2-approximation
  for Vertex Cover.

## Main results

* `Papers.«arxiv-2308.00501».computableInTimeO_iterate_polyStep`,
  `decidableInTimeO_of_iterate_polyStep`: generic binary-counted iteration of polynomial-time steps.
* `Papers.«arxiv-2308.00501».length_laterNeighbors_degenOrder_le`,
  `degenBound_le_graphDegeneracy`, `computableInPolyTime_degenOrder`: correctness and
  polynomial-time computability of greedy degeneracy ordering.
* `Papers.«arxiv-2308.00501».isVertexCover_approxVC`, `length_approxVC_le_two_mul_graphVC`,
  `computableInPolyTime_approxVC`: correctness and polytime computability of `approxVC`.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime


/-- Generic binary-counted iteration of a polynomial-time step over `n x` rounds (with `n x`
computed in binary) when every intermediate state has polynomially bounded encoded length. -/
theorem computableInTimeO_iterate_polyStep {γ β : Type} [Inhabited β]
    {encIn : γ ↪ List Bool} {encB : β ↪ List Bool}
    {n : γ → ℕ} {init : γ → β} {step : β → β}
    (hn : ComputableInPolyTime n encIn encNat)
    (hinit : ComputableInPolyTime init encIn encB)
    (hstep : ComputableInPolyTime step encB encB)
    (B : γ → ℕ) (hB : PolyBounded (fun x => (encIn x).length) B)
    (hstate : ∀ x, ∀ t ≤ n x, (encB (step^[t] (init x))).length ≤ B x) :
    ∃ e : ℕ, ComputableInTimeO (fun x => step^[n x] (init x)) encIn encB
      (fun x => ((n x : ℝ) + 1) * (((encIn x).length : ℝ) + 1) ^ e) := by
  obtain ⟨dn, _, hn'⟩ := hn.exists_degree
  obtain ⟨di, _, hinit'⟩ := hinit.exists_degree
  obtain ⟨ds, _, hstep'⟩ := hstep.exists_degree
  obtain ⟨cB, eB, hB_le⟩ := hB.exists_le
  obtain ⟨cn, en, hn_len⟩ := hn.polyBounded_length.exists_le
  have hiter := ComputableInO.iterate
    (hn := hn'.inO) (hinit := hinit'.inO) (hstep := hstep'.inO)
    (R := fun x => (B x + 1) ^ ds)
    (Q := fun x => (B x + 1) ^ ds)
    (B := B)
    (fun x t ht => Nat.pow_le_pow_left (Nat.add_le_add_right (hstate x t ht) 1) ds)
    (fun x t ht => Nat.pow_le_pow_left (Nat.add_le_add_right (hstate x t ht) 1) ds)
    hstate
  let E := max (max dn di) (max (eB * ds) (max eB (2 * en)))
  let C := 2 + (cB + 1) ^ ds + cB + (cn + 1) ^ 2
  refine ⟨E, (ComputableInTimeO.of_computableInO hiter (fun _ => le_rfl)).mono C (fun x => ?_)
    (fun _ => by positivity)⟩
  set L := (encIn x).length
  have hL1 : 1 ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hpow_le : ∀ a, a ≤ E → ((L : ℝ) + 1) ^ a ≤ ((L : ℝ) + 1) ^ E := fun a ha =>
    pow_le_pow_right₀ hL1 ha
  have hdn : ((L : ℝ) + 1) ^ dn ≤ ((L : ℝ) + 1) ^ E :=
    hpow_le dn (le_trans (le_max_left _ _) (le_max_left _ _))
  have hdi : ((L : ℝ) + 1) ^ di ≤ ((L : ℝ) + 1) ^ E :=
    hpow_le di (le_trans (le_max_right _ _) (le_max_left _ _))
  have hB_r : (B x : ℝ) ≤ (cB : ℝ) * ((L : ℝ) + 1) ^ eB := by exact_mod_cast hB_le x
  have hB1 : (B x : ℝ) + 1 ≤ ((cB : ℝ) + 1) * ((L : ℝ) + 1) ^ eB := by
    have h1 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ eB := one_le_pow₀ hL1
    nlinarith
  have hR_r : (((B x + 1) ^ ds : ℕ) : ℝ) ≤ ((cB + 1 : ℕ) : ℝ) ^ ds * ((L : ℝ) + 1) ^ E := by
    push_cast
    calc ((B x : ℝ) + 1) ^ ds
        ≤ (((cB : ℝ) + 1) * ((L : ℝ) + 1) ^ eB) ^ ds :=
          pow_le_pow_left₀ (by positivity) hB1 ds
      _ = ((cB : ℝ) + 1) ^ ds * ((L : ℝ) + 1) ^ (eB * ds) := by rw [mul_pow, ← pow_mul]
      _ ≤ ((cB : ℝ) + 1) ^ ds * ((L : ℝ) + 1) ^ E :=
          mul_le_mul_of_nonneg_left
            (hpow_le (eB * ds) (le_trans (le_max_left _ _) (le_max_right _ _))) (by positivity)
  have hB_E : (B x : ℝ) ≤ (cB : ℝ) * ((L : ℝ) + 1) ^ E :=
    hB_r.trans (mul_le_mul_of_nonneg_left
      (hpow_le eB (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      (Nat.cast_nonneg _))
  have hn_len_r : ((encNat (n x)).length : ℝ) + 1 ≤ ((cn : ℝ) + 1) * ((L : ℝ) + 1) ^ en := by
    have h1 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ en := one_le_pow₀ hL1
    have h2 : ((encNat (n x)).length : ℝ) ≤ (cn : ℝ) * ((L : ℝ) + 1) ^ en := by
      exact_mod_cast hn_len x
    nlinarith
  have hcnt_r : ((((encNat (n x)).length + 1) ^ 2 : ℕ) : ℝ) ≤
      ((cn + 1 : ℕ) : ℝ) ^ 2 * ((L : ℝ) + 1) ^ E := by
    push_cast
    calc (((encNat (n x)).length : ℝ) + 1) ^ 2
        ≤ (((cn : ℝ) + 1) * ((L : ℝ) + 1) ^ en) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hn_len_r 2
      _ = ((cn : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * en) := by
          rw [mul_pow, ← pow_mul, mul_comm en 2]
      _ ≤ ((cn : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ E :=
          mul_le_mul_of_nonneg_left
            (hpow_le (2 * en)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
            (by positivity)
  have hnx1 : (1 : ℝ) ≤ (n x : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (n x)]
  have htn_ti : (((L + 1) ^ dn + (L + 1) ^ di : ℕ) : ℝ) ≤
      2 * (((n x : ℝ) + 1) * ((L : ℝ) + 1) ^ E) := by
    push_cast
    have hsum : ((L : ℝ) + 1) ^ dn + ((L : ℝ) + 1) ^ di ≤ 2 * ((L : ℝ) + 1) ^ E := by linarith
    have hmul : ((L : ℝ) + 1) ^ E ≤ ((n x : ℝ) + 1) * ((L : ℝ) + 1) ^ E :=
      le_mul_of_one_le_left (by positivity) hnx1
    nlinarith
  have hbody : ((((n x + 1) * ((B x + 1) ^ ds + B x + ((encNat (n x)).length + 1) ^ 2)) : ℕ) : ℝ) ≤
      (((cB + 1) ^ ds + cB + (cn + 1) ^ 2 : ℕ) : ℝ) * (((n x : ℝ) + 1) * ((L : ℝ) + 1) ^ E) := by
    have hinner : (((B x + 1) ^ ds + B x + ((encNat (n x)).length + 1) ^ 2 : ℕ) : ℝ) ≤
        (((cB + 1) ^ ds + cB + (cn + 1) ^ 2 : ℕ) : ℝ) * ((L : ℝ) + 1) ^ E := by
      push_cast at hR_r hcnt_r ⊢
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ (n x : ℝ) + 1)
    push_cast at hmul ⊢
    nlinarith
  have htot : ((((L + 1) ^ dn + (L + 1) ^ di +
      (n x + 1) * ((B x + 1) ^ ds + B x + ((encNat (n x)).length + 1) ^ 2)) : ℕ) : ℝ) ≤
      (C : ℝ) * (((n x : ℝ) + 1) * ((L : ℝ) + 1) ^ E) := by
    have hadd : ((((L + 1) ^ dn + (L + 1) ^ di +
        (n x + 1) * ((B x + 1) ^ ds + B x + ((encNat (n x)).length + 1) ^ 2)) : ℕ) : ℝ) =
        (((L + 1) ^ dn + (L + 1) ^ di : ℕ) : ℝ) +
        ((((n x + 1) * ((B x + 1) ^ ds + B x + ((encNat (n x)).length + 1) ^ 2)) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hadd]
    have hC : (C : ℝ) = (2 : ℝ) + (((cB + 1) ^ ds + cB + (cn + 1) ^ 2 : ℕ) : ℝ) := by
      dsimp only [C]; push_cast; ring
    rw [hC]
    nlinarith
  exact htot.trans (le_add_of_nonneg_right (Nat.cast_nonneg C))

/-- Decision variant of `computableInTimeO_iterate_polyStep`: post-composing the iterated state
with a polynomial-time Boolean extractor `extract` gives `DecidableInTimeO` with the same
iteration factor `n x + 1`. -/
theorem decidableInTimeO_of_iterate_polyStep {γ β : Type} [Inhabited β]
    {encIn : γ ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set γ} {n : γ → ℕ} {init : γ → β} {step : β → β} {extract : β → Bool}
    (hn : ComputableInPolyTime n encIn encNat)
    (hinit : ComputableInPolyTime init encIn encB)
    (hstep : ComputableInPolyTime step encB encB)
    (hextract : ComputableInPolyTime extract encB encBool)
    (B : γ → ℕ) (hB : PolyBounded (fun x => (encIn x).length) B)
    (hstate : ∀ x, ∀ t ≤ n x, (encB (step^[t] (init x))).length ≤ B x)
    (hspec : ∀ x, x ∈ A ↔ extract (step^[n x] (init x)) = true) :
    ∃ e : ℕ, DecidableInTimeO A encIn
      (fun x => ((n x : ℝ) + 1) * (((encIn x).length : ℝ) + 1) ^ e) := by
  obtain ⟨e₁, hiter⟩ := computableInTimeO_iterate_polyStep hn hinit hstep B hB hstate
  obtain ⟨t₁, c₁, hfO, ht₁⟩ := hiter.exists_computableInO
  obtain ⟨de, _, he'⟩ := hextract.exists_degree
  obtain ⟨cB, eB, hB_le⟩ := hB.exists_le
  have hcomp := he'.inO.comp hfO
  let E := max e₁ (eB * de)
  let C := 2 * c₁ + (cB + 1) ^ de
  refine ⟨E, (DecidableInTimeO.of_computableInO hcomp hspec (fun _ => le_rfl)).mono C
    (fun x => ?_) (fun _ => by positivity)⟩
  set L := (encIn x).length
  have hL1 : 1 ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hnx1 : 1 ≤ (n x : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (n x)]
  have hB1 : ((encB (step^[n x] (init x))).length : ℝ) + 1 ≤
      ((cB : ℝ) + 1) * ((L : ℝ) + 1) ^ eB := by
    have h1 : (encB (step^[n x] (init x))).length ≤ B x := hstate x (n x) le_rfl
    have h2 : (B x : ℝ) ≤ (cB : ℝ) * ((L : ℝ) + 1) ^ eB := by exact_mod_cast hB_le x
    have h3 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ eB := one_le_pow₀ hL1
    have h1r : ((encB (step^[n x] (init x))).length : ℝ) ≤ (B x : ℝ) := by exact_mod_cast h1
    nlinarith
  have he_r : ((((encB (step^[n x] (init x))).length + 1) ^ de : ℕ) : ℝ) ≤
      ((cB + 1 : ℕ) : ℝ) ^ de * (((n x : ℝ) + 1) * ((L : ℝ) + 1) ^ E) := by
    push_cast
    calc (((encB (step^[n x] (init x))).length : ℝ) + 1) ^ de
        ≤ (((cB : ℝ) + 1) * ((L : ℝ) + 1) ^ eB) ^ de :=
          pow_le_pow_left₀ (by positivity) hB1 de
      _ = ((cB : ℝ) + 1) ^ de * ((L : ℝ) + 1) ^ (eB * de) := by rw [mul_pow, ← pow_mul]
      _ ≤ ((cB : ℝ) + 1) ^ de * ((L : ℝ) + 1) ^ E :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (le_max_right _ _)) (by positivity)
      _ ≤ ((cB : ℝ) + 1) ^ de * (((n x : ℝ) + 1) * ((L : ℝ) + 1) ^ E) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hnx1) (by positivity)
  have ht₁' : (t₁ x : ℝ) ≤ (2 * c₁ : ℝ) * (((n x : ℝ) + 1) * ((L : ℝ) + 1) ^ E) := by
    have hpow : ((L : ℝ) + 1) ^ e₁ ≤ ((L : ℝ) + 1) ^ E := pow_le_pow_right₀ hL1 (le_max_left _ _)
    have h1 : (1 : ℝ) ≤ ((n x : ℝ) + 1) * ((L : ℝ) + 1) ^ E :=
      one_le_mul_of_one_le_of_one_le hnx1 (one_le_pow₀ hL1)
    have hstep1 := ht₁ x
    have hmul : ((n x : ℝ) + 1) * ((L : ℝ) + 1) ^ e₁ ≤ ((n x : ℝ) + 1) * ((L : ℝ) + 1) ^ E :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    nlinarith [(Nat.cast_nonneg c₁ : (0 : ℝ) ≤ c₁)]
  have hC : (C : ℝ) = (2 * c₁ : ℝ) + ((cB + 1 : ℕ) : ℝ) ^ de := by
    dsimp only [C]; push_cast; ring
  have hsum : (((t₁ x + ((encB (step^[n x] (init x))).length + 1) ^ de) : ℕ) : ℝ) ≤
      (C : ℝ) * (((n x : ℝ) + 1) * ((L : ℝ) + 1) ^ E) := by
    have hcast : (((t₁ x + ((encB (step^[n x] (init x))).length + 1) ^ de) : ℕ) : ℝ) =
        (t₁ x : ℝ) + ((((encB (step^[n x] (init x))).length + 1) ^ de : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hC]
    nlinarith
  exact hsum.trans (le_add_of_nonneg_right (Nat.cast_nonneg C))

/-! ### Vertex deletion on `Cslib.Complexity.Graph` -/

/-- Delete a list `D` of vertex labels from an encoded graph `G` by removing them from its
distinct declared vertex list. -/
def deleteVerts (G : Graph) (D : List ℕ) : Graph :=
  ⟨G.distinctVertices.filter (fun v => !D.any (fun d => decide (d = v))), G.edges⟩

/-- Membership in `(deleteVerts G D).vertices`. -/
theorem mem_deleteVerts_vertices {G : Graph} {D : List ℕ} {v : ℕ} :
    v ∈ (deleteVerts G D).vertices ↔ v ∈ G.vertices ∧ v ∉ D := by
  simp only [deleteVerts, List.mem_filter, Graph.mem_distinctVertices, Bool.not_eq_true',
    List.any_eq_false, decide_eq_true_eq]
  exact and_congr_right fun _ =>
    ⟨fun h hv => h v hv rfl, fun h d hd hdv => h (hdv ▸ hd)⟩

/-- `(deleteVerts G D).vertices` has no duplicates. -/
theorem nodup_deleteVerts_vertices (G : Graph) (D : List ℕ) :
    (deleteVerts G D).vertices.Nodup :=
  (Graph.nodup_distinctVertices G).filter _

/-- Adjacency in `(deleteVerts G D).induced` agrees with adjacency in `G.induced`. -/
theorem deleteVerts_induced_adj_iff (G : Graph) (D : List ℕ)
    (u v : { w // w ∈ (deleteVerts G D).vertices }) :
    (deleteVerts G D).induced.Adj u v ↔
      G.induced.Adj ⟨u.1, (mem_deleteVerts_vertices.mp u.2).1⟩
        ⟨v.1, (mem_deleteVerts_vertices.mp v.2).1⟩ := by
  rw [Graph.induced_adj, Graph.induced_adj]
  rfl

/-- Deleting vertices does not increase the number of distinct vertices. -/
theorem length_distinctVertices_deleteVerts_le (G : Graph) (D : List ℕ) :
    (deleteVerts G D).distinctVertices.length ≤ G.distinctVertices.length := by
  classical
  rw [← List.toFinset_card_of_nodup (Graph.nodup_distinctVertices (deleteVerts G D)),
    ← List.toFinset_card_of_nodup (Graph.nodup_distinctVertices G)]
  refine Finset.card_le_card fun v hv => ?_
  rw [List.mem_toFinset, Graph.mem_distinctVertices] at hv ⊢
  exact (mem_deleteVerts_vertices.mp hv).1

/-- Deleting vertices from `G` is computable in polynomial time. -/
theorem computableInPolyTime_deleteVerts :
    ComputableInPolyTime (fun p : Graph × List ℕ => deleteVerts p.1 p.2)
      (encPair encGraph (encList encNat)) encGraph := by
  unfold deleteVerts
  fun_prop

/-- Any duplicate-free list whose elements lie in `ys` has encoded length at most
`(encList encNat ys).length`. -/
theorem length_encList_nodup_subset_le {xs ys : List ℕ}
    (hxs : xs.Nodup) (hxy : ∀ x ∈ xs, x ∈ ys) :
    (encList encNat xs).length ≤ (encList encNat ys).length := by
  induction xs generalizing ys with
  | nil => simp [encList_nil]
  | cons a tl ih =>
    rw [List.nodup_cons] at hxs
    have ha : a ∈ ys := hxy a (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x ∈ ys.erase a := fun x hx =>
      (List.mem_erase_of_ne (by rintro rfl; exact hxs.1 hx)).mpr (hxy x (List.mem_cons_of_mem _ hx))
    have hrec := ih hxs.2 htl
    have herase : (encList encNat (ys.erase a)).length +
        ((encNat a).length + (encNat a).length + 1) ≤ (encList encNat ys).length := by
      clear ih htl hrec hxy hxs
      induction ys with
      | nil => cases ha
      | cons b bs ihb =>
        by_cases hab : b = a
        · subst hab
          rw [List.erase_cons_head, encList_cons, List.length_append, length_frame]
          omega
        · have ha' : a ∈ bs := (List.mem_cons.mp ha).resolve_left (Ne.symm hab)
          have hbeq : (b == a) = false := beq_false_of_ne hab
          have her : (b :: bs).erase a = b :: bs.erase a := by
            simp [hbeq]
          rw [her, encList_cons, encList_cons, List.length_append, List.length_append,
            length_frame]
          have := ihb ha'
          omega
    simp only [encList_cons, List.length_append, length_frame]
    omega

/-- Any duplicate-free list of declared vertices of `G` has encoded length at most
`(encGraph G).length`. -/
theorem length_encList_nodup_subset_vertices_le {G : Graph} {L : List ℕ}
    (hnd : L.Nodup) (hmem : ∀ v ∈ L, v ∈ G.vertices) :
    (encList encNat L).length ≤ (encGraph G).length :=
  (length_encList_nodup_subset_le hnd hmem).trans (by enc_len [encGraph_apply])

/-- Sublist of `G.distinctVertices` has encoded length bounded linearly in `(encGraph G).length`. -/
theorem length_encList_sublist_vertices_le {G : Graph} {L : List ℕ}
    (hsub : L.Sublist G.distinctVertices) :
    (encList encNat L).length ≤ 2 * (encGraph G).length + 2 :=
  (length_encList_nodup_subset_vertices_le ((Graph.nodup_distinctVertices G).sublist hsub)
    (fun _ hv => Graph.mem_distinctVertices.mp (hsub.subset hv))).trans (by omega)

/-- Encoded length of `deleteVerts G D` is bounded linearly in `(encGraph G).length`. -/
theorem length_encGraph_deleteVerts_le (G : Graph) (D : List ℕ) :
    (encGraph (deleteVerts G D)).length ≤ 5 * (encGraph G).length + 10 := by
  have hv := length_encList_sublist_vertices_le (G := G)
    (L := (deleteVerts G D).vertices) (List.filter_sublist)
  have he : (encList (encPair encNat encNat) G.edges).length ≤ (encGraph G).length := by
    enc_len [encGraph_apply]
  rw [encGraph_apply, length_encPair]
  dsimp only [deleteVerts] at hv ⊢
  omega

/-- `(deleteVerts G D).induced` is isomorphic to `G.induced` with vertices in `D` removed. -/
def deleteVertsInducedIso (G : Graph) (D : List ℕ) :
    (deleteVerts G D).induced ≃g G.induced.induce { v : { u // u ∈ G.vertices } | v.1 ∉ D } where
  toFun x := ⟨⟨x.1, (mem_deleteVerts_vertices.mp x.2).1⟩, (mem_deleteVerts_vertices.mp x.2).2⟩
  invFun y := ⟨y.1.1, mem_deleteVerts_vertices.mpr ⟨y.1.2, y.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Deleting vertices from `G` does not increase degeneracy. -/
theorem graphDegeneracy_deleteVerts_le (G : Graph) (D : List ℕ) :
    graphDegeneracy (deleteVerts G D) ≤ graphDegeneracy G := by
  rw [graphDegeneracy_eq, graphDegeneracy_eq, (deleteVertsInducedIso G D).degeneracy_eq]
  exact SimpleGraph.degeneracy_le_of_embedding (SimpleGraph.Embedding.induce _)

/-- `deleteVerts G D` is biclique-free iff `D` (intersected with `G.vertices`) hits every biclique
of `G.induced`. -/
theorem isBicliqueFree_deleteVerts_iff (G : Graph) (D : List ℕ) (i j : ℕ) :
    IsBicliqueFree (deleteVerts G D).induced i j ↔
      IsBicliqueFree
        (G.induced.induce (((Finset.univ.filter (fun v : { u // u ∈ G.vertices } => v.1 ∈ D) :
          Finset _) : Set _)ᶜ)) i j := by
  have heq : { v : { u // u ∈ G.vertices } | v.1 ∉ D } =
      (((Finset.univ.filter (fun v : { u // u ∈ G.vertices } => v.1 ∈ D) :
        Finset _) : Set _)ᶜ) := by
    ext v
    simp
  rw [isBicliqueFree_iso_iff (deleteVertsInducedIso G D), heq]

/-- A `Graph` `G` has a `BFVD` solution iff there exists a list `D` of at most `k` declared
vertices whose deletion leaves `deleteVerts G D` biclique-free. -/
theorem hasBFVDSolution_induced_iff_exists_list (G : Graph) (i j k : ℕ) :
    HasBFVDSolution G.induced i j k ↔
      ∃ D : List ℕ, D.Nodup ∧ (∀ v ∈ D, v ∈ G.vertices) ∧ D.length ≤ k ∧
        IsBicliqueFree (deleteVerts G D).induced i j := by
  classical
  rw [hasBFVDSolution_iff]
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨hScard, hSfree⟩ := isBFVDSolution_iff.mp hS
    let D : List ℕ := S.toList.map Subtype.val
    have hnd : D.Nodup := (Finset.nodup_toList S).map Subtype.val_injective
    have hmem : ∀ v ∈ D, v ∈ G.vertices := by
      intro v hv
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
      exact x.2
    have hlen : D.length ≤ k := by simpa [D] using hScard
    refine ⟨D, hnd, hmem, hlen, ?_⟩
    rw [isBicliqueFree_deleteVerts_iff]
    have hfilt : Finset.univ.filter (fun v : { u // u ∈ G.vertices } => v.1 ∈ D) = S := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, D, List.mem_map,
        Finset.mem_toList]
      exact ⟨fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    rwa [hfilt]
  · rintro ⟨D, _, _, hlen, hfree⟩
    rw [isBicliqueFree_deleteVerts_iff] at hfree
    let S := Finset.univ.filter (fun v : { u // u ∈ G.vertices } => v.1 ∈ D)
    have hScard : S.card ≤ k := by
      have hinj : (S.image Subtype.val) ⊆ D.toFinset := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
      calc S.card = (S.image Subtype.val).card :=
            (Finset.card_image_of_injective S Subtype.val_injective).symm
        _ ≤ D.toFinset.card := Finset.card_le_card hinj
        _ ≤ D.length := List.toFinset_card_le D
        _ ≤ k := hlen
    exact ⟨S, isBFVDSolution_iff.mpr ⟨hScard, hfree⟩⟩

/-! ### Greedy degeneracy ordering in polynomial time -/

/-- Degree of vertex `v` inside a candidate vertex list `rem`. -/
def degInList (G : Graph) (rem : List ℕ) (v : ℕ) : ℕ :=
  rem.countP (G.adjBool v)

/-- Pick a vertex of minimum degree inside `rem` (defaulting to `0` if `rem` is empty). -/
def minDegVert (G : Graph) (rem : List ℕ) : ℕ :=
  match rem with
  | [] => 0
  | v₀ :: rest =>
    rest.foldl
      (fun best u => if degInList G rem u < degInList G rem best then u else best)
      v₀

/-- One peeling step of the greedy degeneracy ordering: move a minimum-degree vertex from `rem`
onto the head of `acc`. -/
def degenStep (G : Graph) (st : List ℕ × List ℕ) : List ℕ × List ℕ :=
  match st.1 with
  | [] => st
  | _ :: _ =>
    let v := minDegVert G st.1
    (st.1.filter (fun u => decide (u ≠ v)), v :: st.2)

/-- Greedy degeneracy ordering of `G.distinctVertices`: each vertex has at most
`graphDegeneracy G` neighbors appearing later in `degenOrder G`. -/
def degenOrder (G : Graph) : List ℕ :=
  ((degenStep G)^[G.distinctVertices.length] (G.distinctVertices, [])).2.reverse

/-- Neighbors of the `r`-th vertex of `ord` that appear strictly after index `r`. -/
def laterNeighbors (G : Graph) (ord : List ℕ) (r : ℕ) : List ℕ :=
  (ord.drop (r + 1)).filter (G.adjBool (ord.getD r 0))

/-- Membership characterization for `laterNeighbors`. -/
theorem mem_laterNeighbors_iff {G : Graph} {ord : List ℕ} {r v : ℕ} :
    v ∈ laterNeighbors G ord r ↔ v ∈ ord.drop (r + 1) ∧ G.adjBool (ord.getD r 0) v = true := by
  simp [laterNeighbors]

/-- `laterNeighbors` preserves duplicate-freeness. -/
theorem nodup_laterNeighbors {G : Graph} {ord : List ℕ} (hnd : ord.Nodup) (r : ℕ) :
    (laterNeighbors G ord r).Nodup :=
  hnd.drop.filter _

/-- Maximum number of later neighbors across all positions in `ord`. -/
def degenBound (G : Graph) (ord : List ℕ) : ℕ :=
  (List.range ord.length).foldl (fun m r => max m (laterNeighbors G ord r).length) 0

private lemma minDegVert_mem {G : Graph} {rem : List ℕ} (hne : rem ≠ []) :
    minDegVert G rem ∈ rem := by
  cases rem with
  | nil => exact (hne rfl).elim
  | cons v₀ rest =>
    have hinv : ∀ (xs : List ℕ) (b : ℕ), b ∈ v₀ :: rest → (∀ x ∈ xs, x ∈ v₀ :: rest) →
        xs.foldl (fun best u =>
          if degInList G (v₀ :: rest) u < degInList G (v₀ :: rest) best then u else best) b ∈
          v₀ :: rest := by
      intro xs
      induction xs with
      | nil => intro b hb _; exact hb
      | cons x xs ih =>
        intro b hb hxs
        dsimp only [List.foldl_cons]
        apply ih
        · split_ifs
          · exact hxs x (List.mem_cons_self ..)
          · exact hb
        · intro y hy; exact hxs y (List.mem_cons_of_mem _ hy)
    exact hinv rest v₀ (List.mem_cons_self ..) fun x hx => List.mem_cons_of_mem _ hx

private lemma degInList_minDegVert_le {G : Graph} {rem : List ℕ} {w : ℕ} (hw : w ∈ rem) :
    degInList G rem (minDegVert G rem) ≤ degInList G rem w := by
  cases rem with
  | nil => cases hw
  | cons v₀ rest =>
    have hstep : ∀ (xs : List ℕ) (b : ℕ),
        degInList G (v₀ :: rest)
          (xs.foldl (fun best u =>
            if degInList G (v₀ :: rest) u < degInList G (v₀ :: rest) best then u else best) b) ≤
          degInList G (v₀ :: rest) b ∧
        ∀ x ∈ xs, degInList G (v₀ :: rest)
          (xs.foldl (fun best u =>
            if degInList G (v₀ :: rest) u < degInList G (v₀ :: rest) best then u else best) b) ≤
          degInList G (v₀ :: rest) x := by
      intro xs
      induction xs with
      | nil => intro b; exact ⟨le_rfl, fun _ h => by cases h⟩
      | cons x xs ih =>
        intro b
        dsimp only [List.foldl_cons]
        split_ifs with hlt
        · obtain ⟨h1, h2⟩ := ih x
          exact ⟨h1.trans hlt.le, fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact h1
            · exact h2 y hy'⟩
        · obtain ⟨h1, h2⟩ := ih b
          exact ⟨h1, fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact h1.trans (Nat.le_of_not_lt hlt)
            · exact h2 y hy'⟩
    obtain ⟨h1, h2⟩ := hstep rest v₀
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact h1
    · exact h2 w hw'

private lemma degInList_eq_ncard {G : Graph} {rem : List ℕ} (hnd : rem.Nodup)
    (hsub : ∀ u ∈ rem, u ∈ G.vertices) {v : ℕ} (hv : v ∈ rem) :
    degInList G rem v =
      ({ w ∈ ({ x : { u // u ∈ G.vertices } | x.1 ∈ rem } : Set _) |
        G.induced.Adj ⟨v, hsub v hv⟩ w }).ncard := by
  classical
  have h1 : degInList G rem v = (rem.filter (G.adjBool v)).toFinset.card := by
    rw [degInList, List.countP_eq_length_filter, List.toFinset_card_of_nodup (hnd.filter _)]
  rw [h1]
  let S : Set { u // u ∈ G.vertices } :=
    { w ∈ ({ x : { u // u ∈ G.vertices } | x.1 ∈ rem } : Set _) |
      G.induced.Adj ⟨v, hsub v hv⟩ w }
  have himg : Subtype.val '' S = ((rem.filter (G.adjBool v)).toFinset : Set ℕ) := by
    ext u
    simp only [Set.mem_image, S, Set.mem_ofPred_eq, Graph.induced_adj,
      Finset.mem_coe, List.mem_toFinset, List.mem_filter, Graph.adjBool_eq_true_iff]
    constructor
    · rintro ⟨⟨w, _⟩, ⟨hwrem, hadj⟩, rfl⟩
      exact ⟨hwrem, hadj⟩
    · rintro ⟨hurem, hadj⟩
      exact ⟨⟨u, hsub u hurem⟩, ⟨hurem, hadj⟩, rfl⟩
  rw [← Set.ncard_image_of_injective S Subtype.val_injective, himg, Set.ncard_coe_finset]

private lemma degenStep_inv (G : Graph) (t : ℕ) (ht : t ≤ G.distinctVertices.length) :
    let st := (degenStep G)^[t] (G.distinctVertices, [])
    st.1.Nodup ∧ st.2.Nodup ∧ (∀ v, v ∈ st.1 ↔ v ∈ G.vertices ∧ v ∉ st.2) ∧
    (∀ v ∈ st.2, v ∈ G.vertices) ∧ st.2.length = t ∧
    st.1.length + t = G.distinctVertices.length ∧
    ∀ idx < st.2.length,
      ((st.1 ++ st.2.take idx).filter (G.adjBool (st.2.getD idx 0))).length ≤
        graphDegeneracy G := by
  induction t with
  | zero =>
    refine ⟨Graph.nodup_distinctVertices G, List.nodup_nil, ?_, ?_, rfl, by simp, ?_⟩
    · intro v; simp [Graph.mem_distinctVertices]
    · intro _ h; cases h
    · intro _ h; simp at h
  | succ t ih =>
    obtain ⟨hnd1, hnd2, hmem1, hmem2, hlen2, hsum, hdeg⟩ := ih (Nat.le_of_succ_le ht)
    rw [Function.iterate_succ_apply']
    set st := (degenStep G)^[t] (G.distinctVertices, [])
    have hne : st.1 ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hsum
      omega
    have hstep_eq : degenStep G st =
        (st.1.filter (fun u => decide (u ≠ minDegVert G st.1)), minDegVert G st.1 :: st.2) := by
      cases h1 : st.1 with
      | nil => exact (hne h1).elim
      | cons a as => simp [degenStep, h1]
    rw [hstep_eq]
    set v := minDegVert G st.1
    have hv1 : v ∈ st.1 := minDegVert_mem hne
    have hvG : v ∈ G.vertices := (hmem1 v).mp hv1 |>.1
    have hv2 : v ∉ st.2 := (hmem1 v).mp hv1 |>.2
    have hnd1' : (st.1.filter (fun u => decide (u ≠ v))).Nodup := hnd1.filter _
    have hnd2' : (v :: st.2).Nodup := List.nodup_cons.mpr ⟨hv2, hnd2⟩
    have hmem1' : ∀ u, u ∈ st.1.filter (fun x => decide (x ≠ v)) ↔
        u ∈ G.vertices ∧ u ∉ v :: st.2 := by
      intro u
      simp only [List.mem_filter, decide_eq_true_eq, hmem1, List.mem_cons, not_or]
      tauto
    have hmem2' : ∀ u ∈ v :: st.2, u ∈ G.vertices := fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hvG
      · exact hmem2 u hu'
    have hlen1' : (st.1.filter (fun u => decide (u ≠ v))).length + 1 = st.1.length := by
      have hperm := List.length_eq_length_filter_add (fun u => decide (u ≠ v)) (l := st.1)
      have hcount : (st.1.filter (fun u => !decide (u ≠ v))).length = 1 := by
        have heq : st.1.filter (fun u => !decide (u ≠ v)) = st.1.filter (· == v) := by
          congr 1; funext u; by_cases huv : u = v <;> simp [huv]
        rw [heq, ← List.countP_eq_length_filter, ← List.count_eq_countP,
          List.Nodup.count hnd1]
        simp [hv1]
      omega
    refine ⟨hnd1', hnd2', hmem1', hmem2', by simp [hlen2], by dsimp only; omega, ?_⟩
    intro idx hidx
    cases idx with
    | zero =>
      simp only [List.take_zero, List.append_nil, List.getD_cons_zero]
      have hfilt : (st.1.filter (fun u => decide (u ≠ v))).filter (G.adjBool v) =
          st.1.filter (G.adjBool v) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro u _
        by_cases huv : u = v
        · subst huv; simp
        · simp [huv]
      rw [hfilt, ← List.countP_eq_length_filter]
      change degInList G st.1 v ≤ graphDegeneracy G
      have hsubG : ∀ u ∈ st.1, u ∈ G.vertices := fun u hu => (hmem1 u).mp hu |>.1
      let Sset : Set { u // u ∈ G.vertices } := { x | x.1 ∈ st.1 }
      have hSne : Sset.Nonempty := ⟨⟨v, hvG⟩, hv1⟩
      obtain ⟨w, hwS, hwcard⟩ :=
        G.induced.isSubgraphDegenerate_degeneracy_of_finite Sset (Set.toFinite Sset) hSne
      have hw_deg : degInList G st.1 w.1 ≤ graphDegeneracy G := by
        rw [degInList_eq_ncard hnd1 hsubG hwS, graphDegeneracy_eq]
        exact hwcard
      exact (degInList_minDegVert_le hwS).trans hw_deg
    | succ idx' =>
      simp only [List.take_succ_cons, List.getD_cons_succ]
      have hidx' : idx' < st.2.length := by simpa using hidx
      have hperm : ((st.1.filter (fun u => decide (u ≠ v))) ++ (v :: st.2.take idx')).Perm
          (st.1 ++ st.2.take idx') := by
        have hp1 : (v :: st.1.filter (fun u => decide (u ≠ v))).Perm st.1 := by
          rw [List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨by simp, hnd1'⟩) hnd1]
          intro u
          simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro (rfl | ⟨hu, _⟩)
            · exact hv1
            · exact hu
          · intro hu
            by_cases huv : u = v
            · exact Or.inl huv
            · exact Or.inr ⟨hu, huv⟩
        exact List.perm_middle.trans (hp1.append_right _)
      rw [(hperm.filter _).length_eq]
      exact hdeg idx' hidx'

/-- `degenOrder G` is duplicate-free. -/
theorem nodup_degenOrder (G : Graph) : (degenOrder G).Nodup := by
  have h := degenStep_inv G G.distinctVertices.length le_rfl
  exact List.nodup_reverse.mpr h.2.1

/-- `degenOrder G` contains precisely the declared vertices of `G`. -/
theorem mem_degenOrder_iff {G : Graph} {v : ℕ} : v ∈ degenOrder G ↔ v ∈ G.vertices := by
  have h := degenStep_inv G G.distinctVertices.length le_rfl
  have hnil : ((degenStep G)^[G.distinctVertices.length] (G.distinctVertices, [])).1 = [] := by
    apply List.eq_nil_of_length_eq_zero
    have := h.2.2.2.2.2.1
    omega
  rw [degenOrder, List.mem_reverse]
  refine ⟨h.2.2.2.1 v, fun hv => ?_⟩
  by_contra hnot
  have hmem1 := (h.2.2.1 v).mpr ⟨hv, hnot⟩
  rw [hnil] at hmem1
  cases hmem1

/-- Length of `degenOrder G` equals `G.distinctVertices.length`. -/
theorem length_degenOrder (G : Graph) : (degenOrder G).length = G.distinctVertices.length := by
  have h := degenStep_inv G G.distinctVertices.length le_rfl
  rw [degenOrder, List.length_reverse]
  exact h.2.2.2.2.1

/-- Every vertex in `degenOrder G` has at most `graphDegeneracy G` later neighbors. -/
theorem length_laterNeighbors_degenOrder_le (G : Graph) (r : ℕ)
    (hr : r < (degenOrder G).length) :
    (laterNeighbors G (degenOrder G) r).length ≤ graphDegeneracy G := by
  have h := degenStep_inv G G.distinctVertices.length le_rfl
  set st := (degenStep G)^[G.distinctVertices.length] (G.distinctVertices, [])
  have hnil : st.1 = [] := List.eq_nil_of_length_eq_zero (by have := h.2.2.2.2.2.1; omega)
  have hlen : st.2.length = (degenOrder G).length := by simp [degenOrder, st]
  let idx := st.2.length - 1 - r
  have hidx : idx < st.2.length := by omega
  have hget : (degenOrder G).getD r 0 = st.2.getD idx 0 := by
    simp only [degenOrder, List.getD_eq_getElem?_getD]
    rw [List.getElem?_reverse (by omega : r < st.2.length)]
  have hdrop : (degenOrder G).drop (r + 1) = (st.2.take idx).reverse := by
    rw [degenOrder]
    have heq : st.2.length - (r + 1) = idx := by omega
    rw [List.drop_reverse, heq]
  rw [laterNeighbors, hget, hdrop, List.filter_reverse, List.length_reverse]
  have hbound := h.2.2.2.2.2.2 idx hidx
  simpa [hnil] using hbound

/-- Every position `r < ord.length` has `(laterNeighbors G ord r).length ≤ degenBound G ord`. -/
theorem length_laterNeighbors_le_degenBound (G : Graph) (ord : List ℕ) (r : ℕ)
    (hr : r < ord.length) :
    (laterNeighbors G ord r).length ≤ degenBound G ord := by
  have hfold : ∀ (xs : List ℕ) (m : ℕ),
      m ≤ xs.foldl (fun a b => max a (laterNeighbors G ord b).length) m ∧
      ∀ x ∈ xs, (laterNeighbors G ord x).length ≤
        xs.foldl (fun a b => max a (laterNeighbors G ord b).length) m := by
    intro xs
    induction xs with
    | nil => intro m; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro m
      dsimp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max m (laterNeighbors G ord x).length)
      refine ⟨(le_max_left _ _).trans h1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (le_max_right _ _).trans h1
      · exact h2 y hy'
  exact (hfold (List.range ord.length) 0).2 r (List.mem_range.mpr hr)

/-- `degenBound G (degenOrder G)` is at most `graphDegeneracy G`. -/
theorem degenBound_le_graphDegeneracy (G : Graph) :
    degenBound G (degenOrder G) ≤ graphDegeneracy G := by
  have hfold : ∀ (xs : List ℕ) (m : ℕ), m ≤ graphDegeneracy G →
      (∀ r ∈ xs, r < (degenOrder G).length) →
      xs.foldl (fun a r => max a (laterNeighbors G (degenOrder G) r).length) m ≤
        graphDegeneracy G := by
    intro xs
    induction xs with
    | nil => intro m hm _; exact hm
    | cons x xs ih =>
      intro m hm hxs
      apply ih
      · exact max_le hm (length_laterNeighbors_degenOrder_le G x (hxs x (List.mem_cons_self ..)))
      · intro r hr; exact hxs r (List.mem_cons_of_mem _ hr)
  exact hfold (List.range (degenOrder G).length) 0 (Nat.zero_le _) fun _ hr => List.mem_range.mp hr

/-- `degenBound G (degenOrder G)` is at most `(encGraph G).length`. -/
theorem degenBound_le_encGraph (G : Graph) :
    degenBound G (degenOrder G) ≤ (encGraph G).length := by
  have hfold : ∀ (xs : List ℕ) (m : ℕ), m ≤ (degenOrder G).length →
      xs.foldl (fun a r => max a (laterNeighbors G (degenOrder G) r).length) m ≤
        (degenOrder G).length := by
    intro xs
    induction xs with
    | nil => intro m hm; exact hm
    | cons x xs ih =>
      intro m hm
      apply ih
      exact max_le hm ((List.length_filter_le _ _).trans (by simp [List.length_drop]))
  exact (hfold _ 0 (Nat.zero_le _)).trans
    (by rw [length_degenOrder]; exact Graph.length_distinctVertices_le G)

private theorem computableInPolyTime_degInList :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => degInList p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encUnary := by
  unfold degInList
  exact countPWithInput (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_minDegVert :
    ComputableInPolyTime (fun p : Graph × List ℕ => minDegVert p.1 p.2)
      (encPair encGraph (encList encNat)) encNat := by
  let encP := encPair encGraph (encList encNat)
  let encQ := encPair (encPair encP encNat) encNat
  let f : Graph × List ℕ → ℕ := fun p =>
    p.2.foldl
      (fun best u => if degInList p.1 p.2 u < degInList p.1 p.2 best then u else best)
      (p.2.headD 0)
  have heq : (fun p : Graph × List ℕ => minDegVert p.1 p.2) = f := by
    funext ⟨G, rem⟩
    cases rem with
    | nil => rfl
    | cons v₀ rest =>
      simp only [minDegVert, f, List.headD_cons, List.foldl_cons, lt_irrefl, ↓reduceIte]
  rw [heq]
  have hstep : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ =>
        if degInList q.1.1.1 q.1.1.2 q.2 < degInList q.1.1.1 q.1.1.2 q.1.2 then q.2 else q.1.2)
      encQ encNat := by
    have hq1 : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1) encQ encP :=
      (fst encP encNat).comp (fst (encPair encP encNat) encNat)
    have hq2 : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.2) encQ encNat :=
      (snd encP encNat).comp (fst (encPair encP encNat) encNat)
    have hq3 : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.2) encQ encNat :=
      snd (encPair encP encNat) encNat
    have hd1 : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × ℕ) × ℕ => degInList q.1.1.1 q.1.1.2 q.2) encQ encUnary :=
      computableInPolyTime_degInList.comp (hq1.prod hq3)
    have hd2 : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × ℕ) × ℕ => degInList q.1.1.1 q.1.1.2 q.1.2) encQ encUnary :=
      computableInPolyTime_degInList.comp (hq1.prod hq2)
    have hlt : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × ℕ) × ℕ =>
          decide (degInList q.1.1.1 q.1.1.2 q.2 < degInList q.1.1.1 q.1.1.2 q.1.2))
        encQ encBool :=
      (ComputableInPolyTime.unary_lt.comp (hd1.prod hd2)).of_enc_eq fun _ => by simp
    exact (ComputableInPolyTime.ite hlt hq3 hq2).of_enc_eq fun _ => by simp
  refine foldlWith (encA := encNat) (encL := encList encNat) (encP := encP) (encB := encNat)
    (par := id) (list := Prod.snd) (init := fun p => p.2.headD 0)
    (step := fun p best u => if degInList p.1 p.2 u < degInList p.1 p.2 best then u else best)
    id' (snd encGraph (encList encNat)) ((headD 0).comp (snd encGraph (encList encNat)))
    hstep PolyBounded.self ?_
  intro p i _
  have hmem : ((p.2.take i).foldl (fun best u =>
      if degInList p.1 p.2 u < degInList p.1 p.2 best then u else best) (p.2.headD 0)) = 0 ∨
      ((p.2.take i).foldl (fun best u =>
        if degInList p.1 p.2 u < degInList p.1 p.2 best then u else best) (p.2.headD 0)) ∈ p.2 := by
    have hinv : ∀ (xs : List ℕ) (b : ℕ), (b = 0 ∨ b ∈ p.2) → (∀ x ∈ xs, x ∈ p.2) →
        (xs.foldl (fun best u =>
          if degInList p.1 p.2 u < degInList p.1 p.2 best then u else best) b) = 0 ∨
        (xs.foldl (fun best u =>
          if degInList p.1 p.2 u < degInList p.1 p.2 best then u else best) b) ∈ p.2 := by
      intro xs
      induction xs with
      | nil => intro b hb _; exact hb
      | cons x xs ih =>
        intro b hb hxs
        dsimp only [List.foldl_cons]
        apply ih
        · split_ifs
          · exact Or.inr (hxs x (List.mem_cons_self ..))
          · exact hb
        · intro y hy; exact hxs y (List.mem_cons_of_mem _ hy)
    apply hinv
    · cases hp : p.2 with
      | nil => exact Or.inl rfl
      | cons a as => exact Or.inr (List.mem_cons_self ..)
    · intro x hx; exact List.mem_of_mem_take hx
  dsimp only [id]
  rcases hmem with h0 | hm
  · rw [h0]; change (0 : ℕ).bits.length ≤ _; simp
  · exact (length_le_encList_of_mem encNat hm).trans (length_le_encPair_right encGraph _ p)

private theorem computableInPolyTime_degenStep :
    ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => degenStep p.1 p.2)
      (encPair encGraph (encPair (encList encNat) (encList encNat)))
      (encPair (encList encNat) (encList encNat)) := by
  let encS := encPair (encList encNat) (encList encNat)
  let encIn := encPair encGraph encS
  have heq : (fun p : Graph × (List ℕ × List ℕ) => degenStep p.1 p.2) =
      fun p => if p.2.1.isEmpty then p.2 else
        (p.2.1.filter (fun u => decide (u ≠ minDegVert p.1 p.2.1)),
          minDegVert p.1 p.2.1 :: p.2.2) := by
    funext ⟨G, rem, acc⟩
    cases rem <;> rfl
  rw [heq]
  have hp1 : ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => p.1) encIn encGraph :=
    fst encGraph encS
  have hp2 : ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => p.2) encIn encS :=
    snd encGraph encS
  have hrem : ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => p.2.1)
      encIn (encList encNat) := hp2.fst'
  have hacc : ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => p.2.2)
      encIn (encList encNat) := hp2.snd'
  have hv : ComputableInPolyTime (fun p : Graph × (List ℕ × List ℕ) => minDegVert p.1 p.2.1)
      encIn encNat := computableInPolyTime_minDegVert.comp (hp1.prod hrem)
  have hfilt : ComputableInPolyTime
      (fun p : Graph × (List ℕ × List ℕ) =>
        p.2.1.filter (fun u => decide (u ≠ minDegVert p.1 p.2.1)))
      encIn (encList encNat) :=
    filterWithInput hrem (decide_ne (snd encIn encNat) (hv.comp (fst encIn encNat)))
  exact ComputableInPolyTime.ite ((listIsEmpty' encNat).comp hrem) hp2
    (hfilt.prod ((cons encNat).comp (hv.prod hacc)))

/-- Computing the greedy degeneracy ordering `degenOrder G` is polynomial-time. -/
theorem computableInPolyTime_degenOrder :
    ComputableInPolyTime degenOrder encGraph (encList encNat) := by
  have hiter : ComputableInPolyTime
      (fun G : Graph => (degenStep G)^[G.distinctVertices.length] (G.distinctVertices, []))
      encGraph (encPair (encList encNat) (encList encNat)) := by
    refine (iterateWith_spec (par := id) (count := fun G => G.distinctVertices.length)
      (init := fun G => (G.distinctVertices, [])) (step := degenStep)
      id' (by fun_prop) (by fun_prop) computableInPolyTime_degenStep
      (invariant := fun G _ st =>
        st.1.Nodup ∧ st.2.Nodup ∧ (∀ v ∈ st.1, v ∉ st.2) ∧
          (∀ v ∈ st.1, v ∈ G.vertices) ∧ (∀ v ∈ st.2, v ∈ G.vertices))
      (fun G => ⟨Graph.nodup_distinctVertices G, List.nodup_nil, (fun _ _ h => by cases h),
        (fun _ h => Graph.mem_distinctVertices.mp h), (fun _ h => by cases h)⟩)
      (fun G _ st _ ⟨hnd1, hnd2, hdisj, h1, h2⟩ => by
        dsimp only [id]
        cases hs1 : st.1 with
        | nil =>
          have hstep : degenStep G st = st := by simp [degenStep, hs1]
          rw [hstep]
          exact ⟨hnd1, hnd2, hdisj, h1, h2⟩
        | cons a as =>
          have hne : st.1 ≠ [] := by simp [hs1]
          have hv1 : minDegVert G st.1 ∈ st.1 := minDegVert_mem hne
          have hstep : degenStep G st =
              (st.1.filter (fun u => decide (u ≠ minDegVert G st.1)),
                minDegVert G st.1 :: st.2) := by
            simp [degenStep, hs1]
          rw [hstep]
          refine ⟨hnd1.filter _, List.nodup_cons.mpr ⟨hdisj _ hv1, hnd2⟩, ?_,
            fun u hu => h1 u (List.mem_of_mem_filter hu),
            fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact h1 _ hv1
              · exact h2 u hu'⟩
          intro u hu
          have hu' := List.mem_filter.mp hu
          simp only [decide_eq_true_eq] at hu'
          rw [List.mem_cons, not_or]
          exact ⟨hu'.2, hdisj u hu'.1⟩)
      (size := fun G => 4 * (encGraph G).length + 4)
      (((PolyBounded.const 4).mul PolyBounded.self).add (PolyBounded.const 4))
      (fun G _ st _ ⟨hnd1, hnd2, _, h1, h2⟩ => by
        have hl1 := length_encList_nodup_subset_vertices_le hnd1 h1
        have hl2 := length_encList_nodup_subset_vertices_le hnd2 h2
        rw [length_encPair]
        omega)).1
  unfold degenOrder
  exact (listReverse encNat).comp (hiter.snd')

/-- Computing `laterNeighbors` (with `r` in unary) is polynomial-time. -/
theorem computableInPolyTime_laterNeighbors :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => laterNeighbors p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encUnary) (encList encNat) := by
  let encP := encPair (encPair encGraph (encList encNat)) encUnary
  have hG : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.1) encP encGraph :=
    (fst encGraph (encList encNat)).comp (fst _ encUnary)
  have hord : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2)
      encP (encList encNat) := (snd encGraph (encList encNat)).comp (fst _ encUnary)
  have hr : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.2) encP encUnary :=
    snd _ encUnary
  have hdrop : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ => p.1.2.drop (p.2 + 1)) encP (encList encNat) :=
    listDropWithInput hord (by fun_prop)
  have hget : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ => p.1.2.getD p.2 0) encP encNat :=
    listGetDWithInput hord hr 0
  unfold laterNeighbors
  refine filterWithInput hdrop ?_
  have hG' := hG.comp (fst encP encNat)
  have hget' := hget.comp (fst encP encNat)
  have hu' := snd encP encNat
  exact Graph.computableInPolyTime_adjBool.comp ((hG'.prod hget').prod hu')

/-- Computing `degenBound` in unary is polynomial-time. -/
theorem computableInPolyTime_degenBound :
    ComputableInPolyTime (fun p : Graph × List ℕ => degenBound p.1 p.2)
      (encPair encGraph (encList encNat)) encUnary := by
  let encP := encPair encGraph (encList encNat)
  let encQ := encPair (encPair encP encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ => max q.1.2 (laterNeighbors q.1.1.1 q.1.1.2 q.2).length)
      encQ encUnary := by
    have hm : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.2) encQ encUnary :=
      (snd encP encUnary).comp (fst _ encUnary)
    have hlat : ComputableInPolyTime
        (fun q : ((Graph × List ℕ) × ℕ) × ℕ => (laterNeighbors q.1.1.1 q.1.1.2 q.2).length)
        encQ encUnary :=
      (length_list encNat).comp
        (computableInPolyTime_laterNeighbors.comp
          (((fst encP encUnary).comp (fst _ encUnary)).prod (snd _ encUnary)))
    exact unary_max.comp (hm.prod hlat)
  unfold degenBound
  refine foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encP) (encB := encUnary)
    (par := id) (list := fun p : Graph × List ℕ => List.range p.2.length)
    (init := fun _ => 0) (step := fun p m r => max m (laterNeighbors p.1 p.2 r).length)
    id' (range.comp ((length_list encNat).comp (snd encGraph (encList encNat))))
    (const 0) hstep PolyBounded.self ?_
  intro p i _
  have hbound : ∀ (xs : List ℕ) (m : ℕ), m ≤ p.2.length →
      xs.foldl (fun a r => max a (laterNeighbors p.1 p.2 r).length) m ≤ p.2.length := by
    intro xs
    induction xs with
    | nil => intro m hm; exact hm
    | cons x xs ih =>
      intro m hm
      apply ih
      exact max_le hm ((List.length_filter_le _ _).trans (by simp [List.length_drop]))
  have hle := hbound ((List.range p.2.length).take i) 0 (Nat.zero_le _)
  have hlen : p.2.length ≤ (encList encNat p.2).length :=
    SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.2
  have hpair := length_le_encPair_right encGraph (encList encNat) p
  simp only [encUnary_apply, List.length_replicate]
  exact hle.trans (hlen.trans hpair)


/-! ### Greedy 2-approximation for Vertex Cover in polynomial time -/

/-- One greedy maximal-matching step: if `(u, v)` is a valid uncovered edge of `G`, add both
endpoints to `C`. -/
def approxVCStep (G : Graph) (C : List ℕ) (e : ℕ × ℕ) : List ℕ :=
  if G.vertices.any (· == e.1) && G.vertices.any (· == e.2) && decide (e.1 ≠ e.2) &&
      !C.any (· == e.1) && !C.any (· == e.2) then
    e.1 :: e.2 :: C
  else C

/-- Polynomial-time greedy maximal-matching 2-approximation for Vertex Cover. -/
def approxVC (G : Graph) : List ℕ :=
  G.edges.foldl (approxVCStep G) []

private lemma approxVC_inv (G : Graph) :
    ∀ (es : List (ℕ × ℕ)) (C : List ℕ),
      (∀ e ∈ es, e ∈ G.edges) →
      C.Nodup → (∀ v ∈ C, v ∈ G.vertices) →
      (∃ M : List (ℕ × ℕ),
        (∀ e ∈ M, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ G.adjBool e.1 e.2 = true) ∧
        (∀ e ∈ M, e.1 ∈ C ∧ e.2 ∈ C) ∧
        (M.flatMap (fun e => [e.1, e.2])).Nodup ∧
        C.length = 2 * M.length) →
      let C' := es.foldl (approxVCStep G) C
      C'.Nodup ∧ (∀ v ∈ C', v ∈ G.vertices) ∧ (∀ v ∈ C, v ∈ C') ∧
      (∀ e ∈ es, e.1 ∈ G.vertices → e.2 ∈ G.vertices → e.1 ≠ e.2 → e.1 ∈ C' ∨ e.2 ∈ C') ∧
      (∃ M' : List (ℕ × ℕ),
        (∀ e ∈ M', e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ G.adjBool e.1 e.2 = true) ∧
        (∀ e ∈ M', e.1 ∈ C' ∧ e.2 ∈ C') ∧
        (M'.flatMap (fun e => [e.1, e.2])).Nodup ∧
        C'.length = 2 * M'.length) := by
  intro es
  induction es with
  | nil =>
    intro C _ hnd hmem hM
    exact ⟨hnd, hmem, (fun _ h => h), (fun _ h => by cases h), hM⟩
  | cons e es ih =>
    intro C hes hnd hmem ⟨M, hM_adj, hM_C, hM_nd, hM_len⟩
    dsimp only [List.foldl_cons]
    have heG : e ∈ G.edges := hes e (List.mem_cons_self ..)
    have hes' : ∀ e' ∈ es, e' ∈ G.edges := fun e' he' => hes e' (List.mem_cons_of_mem _ he')
    by_cases hcond : (G.vertices.any (· == e.1) && G.vertices.any (· == e.2) &&
        decide (e.1 ≠ e.2) && !C.any (· == e.1) && !C.any (· == e.2)) = true
    · have hcond' := hcond
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.not_eq_true', List.any_eq_false] at hcond'
      obtain ⟨⟨⟨⟨⟨_, hu, hu1⟩, ⟨_, hv, hv2⟩⟩, hne⟩, hnot1⟩, hnot2⟩ := hcond'
      have he1G : e.1 ∈ G.vertices := hu1 ▸ hu
      have he2G : e.2 ∈ G.vertices := hv2 ▸ hv
      have he1C : e.1 ∉ C := fun h => hnot1 e.1 h rfl
      have he2C : e.2 ∉ C := fun h => hnot2 e.2 h rfl
      have hstep_eq : approxVCStep G C e = e.1 :: e.2 :: C := by
        dsimp only [approxVCStep]
        rw [hcond]
        rfl
      rw [hstep_eq]
      have hnd' : (e.1 :: e.2 :: C).Nodup :=
        List.nodup_cons.mpr ⟨by simp [hne, he1C], List.nodup_cons.mpr ⟨he2C, hnd⟩⟩
      have hmem' : ∀ v ∈ e.1 :: e.2 :: C, v ∈ G.vertices := fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact he1G
        · rcases List.mem_cons.mp hv' with rfl | hv''
          · exact he2G
          · exact hmem v hv''
      have hM' : ∃ M' : List (ℕ × ℕ),
          (∀ e' ∈ M', e'.1 ∈ G.vertices ∧ e'.2 ∈ G.vertices ∧ G.adjBool e'.1 e'.2 = true) ∧
          (∀ e' ∈ M', e'.1 ∈ e.1 :: e.2 :: C ∧ e'.2 ∈ e.1 :: e.2 :: C) ∧
          (M'.flatMap (fun e' => [e'.1, e'.2])).Nodup ∧
          (e.1 :: e.2 :: C).length = 2 * M'.length := by
        refine ⟨e :: M, ?_, ?_, ?_, by simp [hM_len]; omega⟩
        · intro e' he'
          rcases List.mem_cons.mp he' with heq | he''
          · subst heq
            exact ⟨he1G, he2G, (Graph.adjBool_eq_true_iff G e'.1 e'.2).mpr ⟨hne, Or.inl heG⟩⟩
          · exact hM_adj e' he''
        · intro e' he'
          rcases List.mem_cons.mp he' with heq | he''
          · subst heq
            exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
          · obtain ⟨h1, h2⟩ := hM_C e' he''
            exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1),
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩
        · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
          refine ⟨?_, ?_, hM_nd⟩
          · intro hmem1
            rcases List.mem_cons.mp hmem1 with h12 | hm
            · exact hne h12
            · obtain ⟨e', he', he'mem⟩ := List.mem_flatMap.mp hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he'mem
              rcases he'mem with h1 | h2
              · exact he1C (h1 ▸ (hM_C e' he').1)
              · exact he1C (h2 ▸ (hM_C e' he').2)
          · intro hm
            obtain ⟨e', he', he'mem⟩ := List.mem_flatMap.mp hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he'mem
            rcases he'mem with h1 | h2
            · exact he2C (h1 ▸ (hM_C e' he').1)
            · exact he2C (h2 ▸ (hM_C e' he').2)
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (e.1 :: e.2 :: C) hes' hnd' hmem' hM'
      refine ⟨h1, h2, fun v hv => h3 v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)), ?_, h5⟩
      intro e' he' h1G h2G hne'
      rcases List.mem_cons.mp he' with heq | he''
      · rw [heq]; exact Or.inl (h3 e.1 (List.mem_cons_self ..))
      · exact h4 e' he'' h1G h2G hne'
    · have hstep_eq : approxVCStep G C e = C := by
        have hf := Bool.eq_false_iff.mpr hcond
        dsimp only [approxVCStep]
        rw [hf]
        rfl
      rw [hstep_eq]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih C hes' hnd hmem ⟨M, hM_adj, hM_C, hM_nd, hM_len⟩
      refine ⟨h1, h2, h3, ?_, h5⟩
      intro e' he' h1G h2G hne'
      rcases List.mem_cons.mp he' with heq | he''
      · rw [heq] at h1G h2G hne' ⊢
        by_contra hnot
        push Not at hnot
        have h1C : e.1 ∉ C := fun h => hnot.1 (h3 _ h)
        have h2C : e.2 ∉ C := fun h => hnot.2 (h3 _ h)
        apply hcond
        simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq,
          Bool.not_eq_true', List.any_eq_false]
        exact ⟨⟨⟨⟨⟨e.1, h1G, rfl⟩, ⟨e.2, h2G, rfl⟩⟩, hne'⟩,
          fun x hx hxeq => h1C (hxeq ▸ hx)⟩, fun x hx hxeq => h2C (hxeq ▸ hx)⟩
      · exact h4 e' he'' h1G h2G hne'

/-- `approxVC G` is duplicate-free. -/
theorem nodup_approxVC (G : Graph) : (approxVC G).Nodup :=
  (approxVC_inv G G.edges [] (fun _ h => h) List.nodup_nil (fun _ h => by cases h)
    ⟨[], (fun _ h => by cases h), (fun _ h => by cases h), List.nodup_nil, rfl⟩).1

/-- Every element of `approxVC G` is a declared vertex of `G`. -/
theorem mem_approxVC_vertices {G : Graph} {v : ℕ} (hv : v ∈ approxVC G) : v ∈ G.vertices :=
  (approxVC_inv G G.edges [] (fun _ h => h) List.nodup_nil (fun _ h => by cases h)
    ⟨[], (fun _ h => by cases h), (fun _ h => by cases h), List.nodup_nil, rfl⟩).2.1 v hv

/-- `approxVC G` forms a vertex cover of `G.induced`. -/
theorem isVertexCover_approxVC (G : Graph) :
    G.induced.IsVertexCover { v : { u // u ∈ G.vertices } | v.1 ∈ approxVC G } := by
  have hcov := (approxVC_inv G G.edges [] (fun _ h => h) List.nodup_nil (fun _ h => by cases h)
    ⟨[], (fun _ h => by cases h), (fun _ h => by cases h), List.nodup_nil, rfl⟩).2.2.2.1
  intro u v ⟨hne, hedge⟩
  rcases hedge with h1 | h2
  · exact hcov (u.1, v.1) h1 u.2 v.2 hne
  · exact (hcov (v.1, u.1) h2 v.2 u.2 (Ne.symm hne)).symm

/-- `approxVC G` is a 2-approximation: `(approxVC G).length ≤ 2 * graphVC G`. -/
theorem length_approxVC_le_two_mul_graphVC (G : Graph) :
    (approxVC G).length ≤ 2 * graphVC G := by
  classical
  obtain ⟨M, hM_adj, _, hM_nd, hM_len⟩ :=
    (approxVC_inv G G.edges [] (fun _ h => h) List.nodup_nil (fun _ h => by cases h)
      ⟨[], (fun _ h => by cases h), (fun _ h => by cases h), List.nodup_nil, rfl⟩).2.2.2.2
  unfold approxVC
  rw [graphVC_eq, hM_len]
  obtain ⟨X, hXcard, hXvc⟩ := G.induced.vertexCoverNum_exists
  have hfin : X.Finite := Set.toFinite X
  have hXlen : hfin.toFinset.card = G.induced.vertexCoverNum.toNat := by
    have h1 : (hfin.toFinset.card : ℕ∞) = G.induced.vertexCoverNum := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hXcard]
    rw [← h1]; simp
  rw [← hXlen]
  suffices h : M.length ≤ hfin.toFinset.card by omega
  have hhit : ∀ e ∈ M,
      ∃ v : { u // u ∈ G.vertices }, v ∈ hfin.toFinset ∧ (v.1 = e.1 ∨ v.1 = e.2) := by
    intro e he
    obtain ⟨h1, h2, hadj⟩ := hM_adj e he
    have hadj' : G.induced.Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ := (Graph.adjBool_eq_true_iff G e.1 e.2).mp hadj
    rcases hXvc hadj' with hu | hv
    · exact ⟨⟨e.1, h1⟩, hfin.mem_toFinset.mpr hu, Or.inl rfl⟩
    · exact ⟨⟨e.2, h2⟩, hfin.mem_toFinset.mpr hv, Or.inr rfl⟩
  have hchoose : ∀ (ms : List (ℕ × ℕ)),
      (ms.flatMap (fun e => [e.1, e.2])).Nodup →
      (∀ e ∈ ms, ∃ v ∈ hfin.toFinset, v.1 = e.1 ∨ v.1 = e.2) →
      ms.length ≤ hfin.toFinset.card := by
    intro ms hnd_ms hhit_ms
    let f : Fin ms.length → { u // u ∈ G.vertices } := fun idx =>
      Classical.choose (hhit_ms ms[idx] (List.getElem_mem idx.isLt))
    have hf_mem : ∀ idx, f idx ∈ hfin.toFinset := fun idx =>
      (Classical.choose_spec (hhit_ms ms[idx] (List.getElem_mem idx.isLt))).1
    have hf_ep : ∀ idx, (f idx).1 = ms[idx].1 ∨ (f idx).1 = ms[idx].2 := fun idx =>
      (Classical.choose_spec (hhit_ms ms[idx] (List.getElem_mem idx.isLt))).2
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hne_val : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      have hdisj : ∀ a b : Fin ms.length, a.1 < b.1 →
          ∀ x ∈ [ms[a].1, ms[a].2], x ∉ [ms[b].1, ms[b].2] := by
        have hpair : ∀ (l : List (ℕ × ℕ)), (l.flatMap (fun e => [e.1, e.2])).Nodup →
            ∀ a b : ℕ, ∀ (ha : a < l.length) (hb : b < l.length), a < b →
              ∀ x ∈ [l[a].1, l[a].2], x ∉ [l[b].1, l[b].2] := by
          intro l
          induction l with
          | nil => intro _ _ _ ha; simp at ha
          | cons e l ih =>
            intro hnd' a b ha hb hab x hxa hxb
            simp only [List.flatMap_cons, List.nodup_append] at hnd'
            cases a with
            | zero =>
              cases b with
              | zero => omega
              | succ b' =>
                have hb' : b' < l.length := by simpa using hb
                have hmem_l : x ∈ l.flatMap (fun e' => [e'.1, e'.2]) :=
                  List.mem_flatMap.mpr ⟨l[b']'hb', List.getElem_mem hb', hxb⟩
                exact hnd'.2.2 x hxa x hmem_l rfl
            | succ a' =>
              cases b with
              | zero => omega
              | succ b' =>
                exact ih hnd'.2.1 a' b' (by simpa using ha) (by simpa using hb)
                  (by omega) x hxa hxb
        intro a b hab
        exact hpair ms hnd_ms a.1 b.1 a.isLt b.isLt hab
      have hxi : (f i).1 ∈ [ms[i].1, ms[i].2] := by
        rcases hf_ep i with h | h <;> simp [h]
      have hxj : (f i).1 ∈ [ms[j].1, ms[j].2] := by
        rw [hij]; rcases hf_ep j with h | h <;> simp [h]
      rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
      · exact hdisj i j hlt _ hxi hxj
      · exact hdisj j i hgt _ hxj hxi
    have himg : (Finset.univ.image f) ⊆ hfin.toFinset := by
      intro x hx
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hx
      exact hf_mem idx
    calc ms.length = (Finset.univ : Finset (Fin ms.length)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ hfin.toFinset.card := Finset.card_le_card himg
  exact hchoose M hM_nd hhit

/-- `approxVC` is computable in polynomial time. -/
theorem computableInPolyTime_approxVC :
    ComputableInPolyTime approxVC encGraph (encList encNat) := by
  let encE := encPair encNat encNat
  let encQ := encPair (encPair encGraph (encList encNat)) encE
  have hstep : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × (ℕ × ℕ) => approxVCStep q.1.1 q.1.2 q.2)
      encQ (encList encNat) := by
    have hG := (fst encGraph (encList encNat)).comp (fst _ encE)
    have hV : ComputableInPolyTime (fun q : (Graph × List ℕ) × (ℕ × ℕ) => q.1.1.vertices)
        encQ (encList encNat) := (by fun_prop : ComputableInPolyTime Graph.vertices encGraph
      (encList encNat)).comp hG
    have hC := (snd encGraph (encList encNat)).comp (fst _ encE)
    have he1 := (fst encNat encNat).comp (snd (encPair encGraph (encList encNat)) encE)
    have he2 := (snd encNat encNat).comp (snd (encPair encGraph (encList encNat)) encE)
    have h1 := anyWithInput (test := fun q x => x == q.2.1) hV
      (ComputableInPolyTime.beq (snd encQ encNat) (he1.comp (fst encQ encNat)))
    have h2 := anyWithInput (test := fun q x => x == q.2.2) hV
      (ComputableInPolyTime.beq (snd encQ encNat) (he2.comp (fst encQ encNat)))
    have h3 := decide_ne he1 he2
    have h4 := bool_not.comp
      (anyWithInput (test := fun q x => x == q.2.1) hC
        (ComputableInPolyTime.beq (snd encQ encNat) (he1.comp (fst encQ encNat))))
    have h5 := bool_not.comp
      (anyWithInput (test := fun q x => x == q.2.2) hC
        (ComputableInPolyTime.beq (snd encQ encNat) (he2.comp (fst encQ encNat))))
    have hcond := bool_and.comp
      ((bool_and.comp ((bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)).prod h4)).prod h5)
    have hpush := (cons encNat).comp (he1.prod ((cons encNat).comp (he2.prod hC)))
    unfold approxVCStep
    exact ComputableInPolyTime.ite hcond hpush hC
  unfold approxVC
  refine foldlWith (encA := encE) (encL := encList encE) (encP := encGraph)
    (encB := encList encNat) (par := id) (list := Graph.edges) (init := fun _ => [])
    (step := approxVCStep) id' (by fun_prop) (const []) hstep PolyBounded.self ?_
  intro G i _
  have htake : ∀ e ∈ G.edges.take i, e ∈ G.edges := fun _ he => List.mem_of_mem_take he
  have hinv := approxVC_inv G (G.edges.take i) [] htake List.nodup_nil (fun _ h => by cases h)
    ⟨[], (fun _ h => by cases h), (fun _ h => by cases h), List.nodup_nil, rfl⟩
  exact length_encList_nodup_subset_vertices_le hinv.1 hinv.2.1

/-- Deleting vertices from `G` preserves `G.edges`. -/
theorem deleteVerts_edges (G : Graph) (D : List ℕ) : (deleteVerts G D).edges = G.edges := by
  rfl

/-- Any graph `H` whose vertex list is duplicate-free and contained in `G.vertices` and whose
edge list equals `G.edges` has encoded length at most `3 * (encGraph G).length + 1`. -/
theorem length_encGraph_of_nodup_subset_edges {G H : Graph}
    (hnd : H.vertices.Nodup) (hsub : ∀ v ∈ H.vertices, v ∈ G.vertices)
    (hedges : H.edges = G.edges) :
    (encGraph H).length ≤ 3 * (encGraph G).length + 1 := by
  have hv : (encList encNat H.vertices).length ≤ (encGraph G).length :=
    length_encList_nodup_subset_vertices_le hnd hsub
  have he : (encList (encPair encNat encNat) H.edges).length ≤ (encGraph G).length := by
    rw [hedges]; enc_len [encGraph_apply]
  rw [encGraph_apply, length_encPair]
  dsimp only
  omega

end Papers.arxiv_2308_00501
