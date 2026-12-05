module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Tobias Friedrich, Simon Krogmann, Martin Schirneck, "Compact Distance Oracles with Large
   Sensitivity and Low Stretch", arXiv:2304.14184, https://arxiv.org/abs/2304.14184. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.Table
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2304_14184.DistanceOracle

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Replacement Path Coverings and Static Spanner Dictionaries

Formalization of the randomized $(L, f)$-replacement path covering (Weimann–Yuster 2013, used in
`main.tex:528-563` for Theorem 1 Part 1) via a finite product `PMF` over independent edge-deletion
masks, together with its integration with `CslibFrontier`'s Fredman–Komlós–Szemerédi static
dictionary (`Cslib.DataStructure.Dictionary.PerfectHashing`) for $O(1)$-time spanner-edge lookups.

## Main definitions

* `Papers.arxiv_2304_14184.EdgeType`: subtype of edges of a graph `G`.
* `Papers.arxiv_2304_14184.randSubgraph`, `randSubgraphFamily`: subgraph family induced by a
  tuple of edge-deletion masks.
* `Papers.arxiv_2304_14184.randRPCPMF`: exact product `PMF` deleting each edge independently
  with probability `1 / L` across `r` subgraphs.
* `Papers.arxiv_2304_14184.randRPCSuccessProb`: exact probability under `randRPCPMF` that the
  sampled family is an `(L, f)`-RPC.
* `Papers.arxiv_2304_14184.randRPCSampleCount`: explicit sample count
  `max 1 ⌈8 * (c + 2 * f + 2) * L ^ f * log n⌉₊`.

## Main results

* `Papers.arxiv_2304_14184.randRPC_whp`: for `r ≥ randRPCSampleCount n L f c`, the sampled
  family is an `(L, f)`-RPC with probability at least `1 - n ^ (-c)`.
* `Papers.arxiv_2304_14184.spanner_fks_dictionary`: connects `CslibFrontier`'s FKS static
  dictionary to spanner edge membership (`≤ 5 * |E(S)| + 2` cells, `≤ 3` memory probes).
-/

public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2304_14184

universe u

variable {V : Type u}

/-! ### Edge subtype and deletion-mask subgraph families -/

/-- The subtype of edges of `G`. -/
abbrev EdgeType (G : SimpleGraph V) : Type u :=
  {e : Sym2 V // e ∈ G.edgeSet}

/-- Subgraph obtained from `G` by deleting every edge marked `true` in `mask`. -/
def randSubgraph (G : SimpleGraph V) (mask : EdgeType G → Bool) : SimpleGraph V :=
  G.deleteEdges {e : Sym2 V | ∃ h : e ∈ G.edgeSet, mask ⟨e, h⟩ = true}

/-- `randSubgraph G mask ≤ G`. -/
theorem randSubgraph_le (G : SimpleGraph V) (mask : EdgeType G → Bool) :
    randSubgraph G mask ≤ G :=
  SimpleGraph.deleteEdges_le _

/-- Characterization of edges in `randSubgraph G mask`. -/
theorem mem_edgeSet_randSubgraph_iff {G : SimpleGraph V} {mask : EdgeType G → Bool}
    {e : Sym2 V} :
    e ∈ (randSubgraph G mask).edgeSet ↔ ∃ h : e ∈ G.edgeSet, mask ⟨e, h⟩ = false := by
  simp only [randSubgraph, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨he, hnot⟩
    refine ⟨he, ?_⟩
    cases hm : mask ⟨e, he⟩
    · rfl
    · exact absurd ⟨he, hm⟩ hnot
  · rintro ⟨he, hfalse⟩
    refine ⟨he, ?_⟩
    rintro ⟨_, htrue⟩
    rw [hfalse] at htrue
    cases htrue

/-- Subgraph family indexed by `Fin r` obtained from `r` deletion masks. -/
def randSubgraphFamily (G : SimpleGraph V) {r : ℕ}
    (ω : Fin r → (EdgeType G → Bool)) : Fin r → SimpleGraph V :=
  fun i ↦ randSubgraph G (ω i)

/-- Every subgraph in `randSubgraphFamily G ω` is a spanning subgraph of `G`. -/
theorem randSubgraphFamily_le (G : SimpleGraph V) {r : ℕ}
    (ω : Fin r → (EdgeType G → Bool)) (i : Fin r) :
    randSubgraphFamily G ω i ≤ G :=
  randSubgraph_le G (ω i)

private def liftWalk {H₁ H₂ : SimpleGraph V} {a b : V} :
    ∀ (p : H₁.Walk a b), (∀ e ∈ p.edges, e ∈ H₂.edgeSet) → H₂.Walk a b
  | .nil, _ => .nil
  | .cons (u := u) (v := v) _ p', hp =>
    SimpleGraph.Walk.cons (show H₂.Adj u v from hp s(u, v) List.mem_cons_self)
      (liftWalk p' fun e he ↦ hp e (List.mem_cons_of_mem _ he))

private theorem walkWeight_liftWalk {H₁ H₂ : SimpleGraph V} (w : V → V → ℝ≥0) {a b : V}
    (p : H₁.Walk a b) (hp : ∀ e ∈ p.edges, e ∈ H₂.edgeSet) :
    walkWeight w (liftWalk p hp) = walkWeight w p := by
  induction p with
  | nil => rfl
  | cons _ p' ih =>
    dsimp only [liftWalk]
    rw [walkWeight_cons, walkWeight_cons, ih]

private theorem length_liftWalk {H₁ H₂ : SimpleGraph V} {a b : V}
    (p : H₁.Walk a b) (hp : ∀ e ∈ p.edges, e ∈ H₂.edgeSet) :
    (liftWalk p hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ p' ih =>
    dsimp only [liftWalk]
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, ih]

section FiniteRPC

variable [Fintype V]

private noncomputable local instance instFintypeEdgeType (G : SimpleGraph V) :
    Fintype (EdgeType G) := by
  classical exact Subtype.fintype (· ∈ G.edgeSet)

private noncomputable local instance instDecidableEqEdgeType (G : SimpleGraph V) :
    DecidableEq (EdgeType G) :=
  Classical.decEq _

private theorem card_edgeType_eq (G : SimpleGraph V) :
    Fintype.card (EdgeType G) = edgeCard G := by
  classical
  have h1 : Fintype.card (EdgeType G) = Fintype.card {e : Sym2 V // e ∈ G.edgeSet} :=
    Fintype.card_congr (Equiv.refl _)
  rw [h1, Fintype.card_subtype, edgeCard_eq]
  congr 1
  ext e
  simp [SimpleGraph.mem_edgeFinset]

/-- Number of edges in a simple graph on `n` vertices is strictly less than `n ^ 2` for `n ≥ 1`. -/
theorem edgeCard_lt_sq (G : SimpleGraph V) (hn : 1 ≤ Fintype.card V) :
    edgeCard G < Fintype.card V ^ 2 := by
  classical
  rw [edgeCard_eq]
  have hsub : G.edgeFinset ⊆
      (Finset.univ.product Finset.univ).image (fun p : V × V ↦ s(p.1, p.2)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _⟩, rfl⟩
  have hnot_diag : ∃ v : V, s(v, v) ∉ G.edgeFinset := by
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hne
    exact ⟨v, by simp [SimpleGraph.mem_edgeFinset]⟩
  obtain ⟨v, hv⟩ := hnot_diag
  have hmem_img : s(v, v) ∈
      (Finset.univ.product Finset.univ).image (fun p : V × V ↦ s(p.1, p.2)) :=
    Finset.mem_image.mpr
      ⟨(v, v), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
  have hssub : G.edgeFinset ⊂
      (Finset.univ.product Finset.univ).image (fun p : V × V ↦ s(p.1, p.2)) :=
    Finset.ssubset_iff_of_subset hsub |>.mpr ⟨s(v, v), hmem_img, hv⟩
  calc G.edgeFinset.card
      < ((Finset.univ.product Finset.univ).image (fun p : V × V ↦ s(p.1, p.2))).card :=
        Finset.card_lt_card hssub
    _ ≤ (Finset.univ.product (Finset.univ : Finset V)).card := Finset.card_image_le
    _ = Fintype.card V ^ 2 := by simp [sq]

/-! ### Exact finite product `PMF` over deletion masks -/

private noncomputable def singleMaskWeight (G : SimpleGraph V) (p : ℝ)
    (mask : EdgeType G → Bool) : ℝ :=
  ∏ e : EdgeType G, if mask e then p else 1 - p

private theorem singleMaskWeight_nonneg (G : SimpleGraph V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (mask : EdgeType G → Bool) : 0 ≤ singleMaskWeight G p mask := by
  unfold singleMaskWeight
  refine Finset.prod_nonneg fun e _ ↦ ?_
  split_ifs <;> linarith

private theorem sum_singleMaskWeight (G : SimpleGraph V) (p : ℝ) :
    ∑ mask : EdgeType G → Bool, singleMaskWeight G p mask = 1 := by
  have h := (Fintype.prod_sum (fun (_ : EdgeType G) (b : Bool) ↦ if b then p else 1 - p)).symm
  simpa [singleMaskWeight] using h

private noncomputable def familyWeight (G : SimpleGraph V) (p : ℝ) {r : ℕ}
    (ω : Fin r → (EdgeType G → Bool)) : ℝ :=
  ∏ i : Fin r, singleMaskWeight G p (ω i)

private theorem familyWeight_nonneg (G : SimpleGraph V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {r : ℕ} (ω : Fin r → (EdgeType G → Bool)) : 0 ≤ familyWeight G p ω :=
  Finset.prod_nonneg fun i _ ↦ singleMaskWeight_nonneg G hp0 hp1 (ω i)

private theorem sum_familyWeight (G : SimpleGraph V) (p : ℝ) (r : ℕ) :
    ∑ ω : Fin r → (EdgeType G → Bool), familyWeight G p ω = 1 := by
  change ∑ ω : Fin r → (EdgeType G → Bool), ∏ i : Fin r, singleMaskWeight G p (ω i) = 1
  rw [← Fintype.prod_sum]
  simp [sum_singleMaskWeight G p]

/-- Exact finite product `PMF` over `r` independent deletion masks where each edge of `G` is
deleted independently with probability `1 / L` (for `2 ≤ L`). -/
noncomputable def randRPCPMF (G : SimpleGraph V) (L r : ℕ) :
    PMF (Fin r → (EdgeType G → Bool)) :=
  if hL : 2 ≤ L then
    have hp0 : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
    have hp1 : (1 : ℝ) / (L : ℝ) ≤ 1 := by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      exact div_le_one_of_le₀ hL1 (by positivity)
    PMF.ofFintype (fun ω ↦ ENNReal.ofReal (familyWeight G (1 / (L : ℝ)) ω)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun ω _ ↦ familyWeight_nonneg G hp0 hp1 ω), sum_familyWeight G (1 / (L : ℝ)) r,
        ENNReal.ofReal_one])
  else PMF.pure (fun _ _ ↦ false)

/-- Exact success probability under `randRPCPMF G L r` that `randSubgraphFamily G ω` is an
`(L, f)`-replacement path covering of `(G, w)`. -/
noncomputable def randRPCSuccessProb (G : SimpleGraph V) (w : V → V → ℝ≥0) (L f r : ℕ) : ℝ := by
  classical
  exact ∑ ω : Fin r → (EdgeType G → Bool),
    if IsRPC G w L f (randSubgraphFamily G ω) then (randRPCPMF G L r ω).toReal else 0

/-- Exact probability under `randRPCPMF G L r` of an event `P` on the sampled masks. -/
noncomputable def randRPCEventProb (G : SimpleGraph V) (L r : ℕ)
    (P : (Fin r → (EdgeType G → Bool)) → Prop) : ℝ := by
  classical
  exact ∑ ω : Fin r → (EdgeType G → Bool),
    if P ω then (randRPCPMF G L r ω).toReal else 0

/-- Monotonicity of `randRPCSuccessProb`: any event implied by `IsRPC` has at least as large
probability under `randRPCPMF`. -/
theorem randRPCSuccessProb_le_eventProb {G : SimpleGraph V} {w : V → V → ℝ≥0} {L f r : ℕ}
    {P : (Fin r → (EdgeType G → Bool)) → Prop}
    (hP : ∀ ω, IsRPC G w L f (randSubgraphFamily G ω) → P ω) :
    randRPCSuccessProb G w L f r ≤ randRPCEventProb G L r P := by
  classical
  unfold randRPCSuccessProb randRPCEventProb
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hP ω h1) h2
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Sample count `max 1 ⌈8 * (c + 2 * f + 2) * L ^ f * log n⌉₊` guaranteeing an `(L, f)`-RPC
with probability at least `1 - n ^ (-c)`. -/
noncomputable def randRPCSampleCount (n L f : ℕ) (c : ℝ) : ℕ :=
  max 1 ⌈8 * (c + 2 * (f : ℝ) + 2) * (L : ℝ) ^ f * Real.log (n : ℝ)⌉₊

/-- Upper bound `(randRPCSampleCount n L f c : ℝ) ≤ 8 * (c + 2 * f + 2) * L ^ f * log n + 1`. -/
theorem randRPCSampleCount_le {n L f : ℕ} {c : ℝ} (hc : 0 ≤ c) (hn : 1 ≤ n) :
    (randRPCSampleCount n L f c : ℝ) ≤
      8 * (c + 2 * (f : ℝ) + 2) * (L : ℝ) ^ f * Real.log (n : ℝ) + 1 := by
  unfold randRPCSampleCount
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hpos : 0 ≤ 8 * (c + 2 * (f : ℝ) + 2) * (L : ℝ) ^ f * Real.log (n : ℝ) := by positivity
  by_cases h1 : 1 ≤ ⌈8 * (c + 2 * (f : ℝ) + 2) * (L : ℝ) ^ f * Real.log (n : ℝ)⌉₊
  · rw [max_eq_right h1]; exact le_of_lt (Nat.ceil_lt_add_one hpos)
  · rw [max_eq_left (by omega : ⌈_⌉₊ ≤ 1)]; push_cast; linarith

/-! ### Exact single-query coverage probability and union bound -/

private theorem one_sub_inv_pow_ge_eighth {L : ℕ} (hL : 2 ≤ L) :
    (1 : ℝ) / 8 ≤ (1 - 1 / (L : ℝ)) ^ L := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set x : ℝ := 1 / (L : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx_half : x ≤ 1 / 2 := by
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    exact one_div_le_one_div_of_le (by norm_num) hL2
  have hexp_ge : 1 + 2 * x ≤ Real.exp (2 * x) := by
    linarith [Real.add_one_le_exp (2 * x)]
  have hprod_ge : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have h1 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_ge (by linarith))
  have hstep : Real.exp (-(2 * x)) ≤ 1 - x := by
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
  have hpow : (Real.exp (-(2 * x))) ^ L ≤ (1 - x) ^ L :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hstep L
  have hexp_pow : (Real.exp (-(2 * x))) ^ L = Real.exp (-2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [x]
    field_simp
  rw [hexp_pow] at hpow
  have he8 : (1 : ℝ) / 8 ≤ Real.exp (-2) := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (Real.exp_pos 2) ?_
    have he := Real.exp_one_lt_d9
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [he2]
    nlinarith [Real.exp_pos 1]
  exact he8.trans hpow

/-- Exact probability that a single deletion mask deletes all edges in `B` and keeps all edges
in `A` (for disjoint `A, B ⊆ EdgeType G`). -/
private theorem sum_singleMaskWeight_disjoint (G : SimpleGraph V) (p : ℝ)
    (A B : Finset (EdgeType G)) (hdisj : Disjoint A B) :
    ∑ mask : EdgeType G → Bool,
      (if (∀ e ∈ B, mask e = true) ∧ (∀ e ∈ A, mask e = false)
        then singleMaskWeight G p mask else 0) =
      p ^ B.card * (1 - p) ^ A.card := by
  classical
  let f : EdgeType G → Bool → ℝ := fun e b ↦
    if e ∈ B then (if b = true then p else 0)
    else if e ∈ A then (if b = false then 1 - p else 0)
    else (if b = true then p else 1 - p)
  have hprod_eq : ∀ mask : EdgeType G → Bool,
      (if (∀ e ∈ B, mask e = true) ∧ (∀ e ∈ A, mask e = false)
        then singleMaskWeight G p mask else 0) =
      ∏ e : EdgeType G, f e (mask e) := by
    intro mask
    split_ifs with hcond
    · unfold singleMaskWeight
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      dsimp only [f]
      by_cases heB : e ∈ B
      · simp [heB, hcond.1 e heB]
      · by_cases heA : e ∈ A
        · simp [heB, heA, hcond.2 e heA]
        · cases mask e <;> simp [heB, heA]
    · symm
      refine Finset.prod_eq_zero_iff.mpr ?_
      rw [not_and_or] at hcond
      rcases hcond with hB | hA
      · push Not at hB
        obtain ⟨e, heB, hne⟩ := hB
        refine ⟨e, Finset.mem_univ _, ?_⟩
        simp [f, heB, hne]
      · push Not at hA
        obtain ⟨e, heA, hne⟩ := hA
        refine ⟨e, Finset.mem_univ _, ?_⟩
        have heB : e ∉ B := Finset.disjoint_left.mp hdisj heA
        simp [f, heB, heA, hne]
  have hsum_eq : ∑ mask : EdgeType G → Bool,
      (if (∀ e ∈ B, mask e = true) ∧ (∀ e ∈ A, mask e = false)
        then singleMaskWeight G p mask else 0) =
      ∏ e : EdgeType G, ∑ b : Bool, f e b := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun mask _ ↦ hprod_eq mask
  rw [hsum_eq]
  have hterm : ∀ e : EdgeType G, ∑ b : Bool, f e b =
      if e ∈ B then p else if e ∈ A then 1 - p else 1 := by
    intro e
    simp only [Fintype.sum_bool, f]
    by_cases heB : e ∈ B
    · simp [heB]
    · by_cases heA : e ∈ A
      · simp [heB, heA]
      · simp [heB, heA]
  simp_rw [hterm]
  have hsplit1 : ∏ e : EdgeType G, (if e ∈ B then p else if e ∈ A then 1 - p else 1) =
      (∏ _e ∈ B, p) * ∏ e ∈ Finset.univ \ B, (if e ∈ A then 1 - p else 1) := by
    rw [← Finset.prod_mul_prod_compl B]
    congr 1
    · refine Finset.prod_congr rfl fun e he ↦ by simp [he]
    · refine Finset.prod_congr (by ext e; simp) fun e he ↦ ?_
      have heB : e ∉ B := by simpa using he
      simp [heB]
  rw [hsplit1, Finset.prod_const]
  congr 1
  have hA_sub : A ⊆ Finset.univ \ B := fun e heA ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj heA⟩
  rw [← Finset.prod_sdiff hA_sub]
  have hrest : ∏ e ∈ (Finset.univ \ B) \ A, (if e ∈ A then 1 - p else 1) = 1 :=
    Finset.prod_eq_one fun e he ↦ by
      have : e ∉ A := (Finset.mem_sdiff.mp he).2
      simp [this]
  have hAprod : ∏ e ∈ A, (if e ∈ A then 1 - p else 1) = (1 - p) ^ A.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun e he ↦ by simp [he]
  rw [hrest, hAprod, one_mul]

/-- Probability that NONE of `r` independent samples covers `(A, B)` is
`(1 - p ^ |B| * (1 - p) ^ |A|) ^ r`. -/
private theorem sum_familyWeight_none_covers (G : SimpleGraph V) (p : ℝ) (r : ℕ)
    (A B : Finset (EdgeType G)) (hdisj : Disjoint A B) :
    ∑ ω : Fin r → (EdgeType G → Bool),
      (if ∀ i : Fin r, ¬ ((∀ e ∈ B, ω i e = true) ∧ (∀ e ∈ A, ω i e = false))
        then familyWeight G p ω else 0) =
      (1 - p ^ B.card * (1 - p) ^ A.card) ^ r := by
  classical
  let good : (EdgeType G → Bool) → Prop :=
    fun mask ↦ (∀ e ∈ B, mask e = true) ∧ (∀ e ∈ A, mask e = false)
  let g : Fin r → (EdgeType G → Bool) → ℝ :=
    fun _ mask ↦ if ¬ good mask then singleMaskWeight G p mask else 0
  have hprod_eq : ∀ ω : Fin r → (EdgeType G → Bool),
      (if ∀ i : Fin r, ¬ good (ω i) then familyWeight G p ω else 0) =
      ∏ i : Fin r, g i (ω i) := by
    intro ω
    split_ifs with h
    · unfold familyWeight
      refine Finset.prod_congr rfl fun i _ ↦ by simp [g, h i]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hi])
  have hsum : ∑ ω : Fin r → (EdgeType G → Bool),
      (if ∀ i : Fin r, ¬ good (ω i) then familyWeight G p ω else 0) =
      ∏ i : Fin r, ∑ mask : EdgeType G → Bool, g i mask := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun ω _ ↦ hprod_eq ω
  rw [hsum]
  have hsingle : ∀ i : Fin r,
      ∑ mask : EdgeType G → Bool, g i mask = 1 - p ^ B.card * (1 - p) ^ A.card := by
    intro _
    have hsplit : (∑ mask : EdgeType G → Bool,
          if ¬ good mask then singleMaskWeight G p mask else 0) +
        (∑ mask : EdgeType G → Bool, if good mask then singleMaskWeight G p mask else 0) =
        ∑ mask : EdgeType G → Bool, singleMaskWeight G p mask := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun mask _ ↦ by by_cases hg : good mask <;> simp [hg]
    have hcov := sum_singleMaskWeight_disjoint G p A B hdisj
    have htot := sum_singleMaskWeight G p
    dsimp only [g]
    linarith
  simp_rw [hsingle]
  simp

/-- Counting subsets of `EdgeType G` of cardinality at most `f`: at most `(edgeCard G + 1) ^ f`. -/
private theorem card_subsets_card_le (G : SimpleGraph V) (f : ℕ) :
    ((Finset.univ : Finset (EdgeType G)).powerset.filter (fun B ↦ B.card ≤ f)).card ≤
      (edgeCard G + 1) ^ f := by
  classical
  let decode : (Fin f → Option (EdgeType G)) → Finset (EdgeType G) :=
    fun g ↦ Finset.univ.biUnion fun i ↦ match g i with | none => ∅ | some e => {e}
  have hsurj : (Finset.univ : Finset (EdgeType G)).powerset.filter (fun B ↦ B.card ≤ f) ⊆
      Finset.univ.image decode := by
    intro B hB
    have hcard : B.card ≤ f := (Finset.mem_filter.mp hB).2
    let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    let g : Fin f → Option (EdgeType G) := fun i ↦
      if h : i.1 < B.card then some (eB ⟨i.1, h⟩).1 else none
    refine Finset.mem_image.mpr ⟨g, Finset.mem_univ _, ?_⟩
    ext x
    simp only [decode, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [g] at hi
      split_ifs at hi with hlt
      · simp only [Finset.mem_singleton] at hi
        rw [hi]; exact (eB ⟨i.1, hlt⟩).2
      · simp at hi
    · intro hxB
      let idx := eB.symm ⟨x, hxB⟩
      refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 hcard⟩, ?_⟩
      dsimp only [g]
      have hlt : idx.1 < B.card := idx.2
      simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
      have heq : (eB ⟨idx.1, hlt⟩).1 = x := by
        have : (⟨idx.1, hlt⟩ : Fin B.card) = idx := Fin.ext rfl
        rw [this]
        exact congrArg Subtype.val (eB.apply_symm_apply ⟨x, hxB⟩)
      exact heq.symm
  calc ((Finset.univ : Finset (EdgeType G)).powerset.filter (fun B ↦ B.card ≤ f)).card
      ≤ (Finset.univ.image decode).card := Finset.card_le_card hsurj
    _ ≤ (Finset.univ : Finset (Fin f → Option (EdgeType G))).card := Finset.card_image_le
    _ = (edgeCard G + 1) ^ f := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
          card_edgeType_eq]

/-- **Weimann–Yuster (2013) Randomized `(L, f)`-RPC Theorem** (`main.tex:528-533`):
Sampling `r ≥ randRPCSampleCount n L f c` independent subgraphs by deleting each edge with
probability `1 / L` produces an `(L, f)`-replacement path covering with probability at least
`1 - n ^ (-c)`. -/
theorem randRPC_whp (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (hn : 2 ≤ Fintype.card V) {f L r : ℕ}
    (hL : 2 ≤ L) (c : ℝ)
    (hr : randRPCSampleCount (Fintype.card V) L f c ≤ r) :
    1 - (Fintype.card V : ℝ) ^ (-c) ≤ randRPCSuccessProb G w L f r := by
  classical
  set n := Fintype.card V
  set p : ℝ := 1 / (L : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    exact div_le_one_of_le₀ hL1 (by positivity)
  have hpmf_toReal : ∀ ω : Fin r → (EdgeType G → Bool),
      (randRPCPMF G L r ω).toReal = familyWeight G p ω := by
    intro ω
    unfold randRPCPMF
    simp only [hL, ↓reduceDIte]
    rw [PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (familyWeight_nonneg G hp0 hp1 ω)
  -- Express `1 - randRPCSuccessProb` as the failure probability
  have hcompl : 1 - randRPCSuccessProb G w L f r =
      ∑ ω : Fin r → (EdgeType G → Bool),
        if ¬ IsRPC G w L f (randSubgraphFamily G ω) then familyWeight G p ω else 0 := by
    unfold randRPCSuccessProb
    simp_rw [hpmf_toReal]
    have hsum : (∑ ω : Fin r → (EdgeType G → Bool),
          if IsRPC G w L f (randSubgraphFamily G ω) then familyWeight G p ω else 0) +
        (∑ ω : Fin r → (EdgeType G → Bool),
          if ¬ IsRPC G w L f (randSubgraphFamily G ω) then familyWeight G p ω else 0) =
        ∑ ω : Fin r → (EdgeType G → Bool), familyWeight G p ω := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ by
        by_cases h : IsRPC G w L f (randSubgraphFamily G ω) <;> simp [h]
    rw [sum_familyWeight G p r] at hsum
    linarith
  suffices hfail : (∑ ω : Fin r → (EdgeType G → Bool),
      if ¬ IsRPC G w L f (randSubgraphFamily G ω) then familyWeight G p ω else 0) ≤
      (n : ℝ) ^ (-c) by linarith
  -- Index set `Q` of all triples `(s, t, B)` where `B ⊆ EdgeType G`, `|B| ≤ f`, and `(s, t, B)`
  -- has a short replacement path of length ≤ L
  let Bset : Finset (Finset (EdgeType G)) :=
    (Finset.univ : Finset (EdgeType G)).powerset.filter (fun B ↦ B.card ≤ f)
  let Q : Finset (V × V × Finset (EdgeType G)) :=
    (Finset.univ.product (Finset.univ.product Bset)).filter fun q ↦
      let F : Finset (Sym2 V) := q.2.2.image Subtype.val
      ∃ path : (deleteEdgeSet G F).Walk q.1 q.2.1,
        IsReplacementPath G w F path ∧ path.length ≤ L
  -- For each `q ∈ Q`, choose one witness replacement path and its edge set `A q`
  have hQ_path : ∀ q ∈ Q,
      ∃ A : Finset (EdgeType G), A.card ≤ L ∧ Disjoint A q.2.2 ∧
        ∀ mask : EdgeType G → Bool,
          (∀ e ∈ q.2.2, mask e = true) → (∀ e ∈ A, mask e = false) →
          (∀ e ∈ q.2.2.image Subtype.val, e ∉ (randSubgraph G mask).edgeSet) ∧
            wdist (randSubgraph G mask) w q.1 q.2.1 =
              rdist G w q.1 q.2.1 (q.2.2.image Subtype.val) := by
    intro q hq
    set F : Finset (Sym2 V) := q.2.2.image Subtype.val
    obtain ⟨path, hrep, hlen⟩ := (Finset.mem_filter.mp hq).2
    let A : Finset (EdgeType G) := Finset.univ.filter fun e ↦ e.1 ∈ path.edges
    have hA_card : A.card ≤ L := by
      have hsub : A.image Subtype.val ⊆ path.edges.toFinset := by
        intro x hx
        obtain ⟨e, heA, rfl⟩ := Finset.mem_image.mp hx
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp heA).2
      calc A.card = (A.image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ path.edges.toFinset.card := Finset.card_le_card hsub
        _ ≤ path.edges.length := List.toFinset_card_le _
        _ = path.length := SimpleGraph.Walk.length_edges path
        _ ≤ L := hlen
    have hdisj : Disjoint A q.2.2 := by
      rw [Finset.disjoint_left]
      intro e heA heB
      have he_path : e.1 ∈ path.edges := (Finset.mem_filter.mp heA).2
      have he_del : e.1 ∈ (deleteEdgeSet G F).edgeSet :=
        SimpleGraph.Walk.edges_subset_edgeSet path he_path
      have heF : e.1 ∈ F := Finset.mem_image.mpr ⟨e, heB, rfl⟩
      generalize e.1 = eVal at he_del heF
      induction eVal using Sym2.ind with
      | _ a b => exact (deleteEdgeSet_adj.mp he_del).2 heF
    refine ⟨A, hA_card, hdisj, fun mask hB hA ↦ ?_⟩
    have havoid : ∀ e ∈ F, e ∉ (randSubgraph G mask).edgeSet := by
      intro x hxF hxR
      obtain ⟨e, heB, rfl⟩ := Finset.mem_image.mp hxF
      obtain ⟨heG, hfalse⟩ := mem_edgeSet_randSubgraph_iff.mp hxR
      have htrue := hB e heB
      have : (⟨e.1, heG⟩ : EdgeType G) = e := Subtype.ext rfl
      rw [this, htrue] at hfalse
      cases hfalse
    have hle_rdist : rdist G w q.1 q.2.1 F ≤ wdist (randSubgraph G mask) w q.1 q.2.1 :=
      rdist_le_wdist_of_disjoint (randSubgraph_le G mask) havoid q.1 q.2.1
    have hwalk_in : ∀ e ∈ path.edges, e ∈ (randSubgraph G mask).edgeSet := by
      intro x hx
      have hxG : x ∈ G.edgeSet :=
        SimpleGraph.edgeSet_mono (deleteEdgeSet_le G F)
          (SimpleGraph.Walk.edges_subset_edgeSet path hx)
      have hxA : (⟨x, hxG⟩ : EdgeType G) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      exact mem_edgeSet_randSubgraph_iff.mpr ⟨hxG, hA ⟨x, hxG⟩ hxA⟩
    let path' : (randSubgraph G mask).Walk q.1 q.2.1 :=
      liftWalk path fun e he ↦ hwalk_in e he
    have hge_rdist : wdist (randSubgraph G mask) w q.1 q.2.1 ≤ rdist G w q.1 q.2.1 F := by
      calc wdist (randSubgraph G mask) w q.1 q.2.1
          ≤ (walkWeight w path' : ℝ≥0∞) := wdist_le_walkWeight w path'
        _ = (walkWeight w path : ℝ≥0∞) := by rw [walkWeight_liftWalk]
        _ = rdist G w q.1 q.2.1 F :=
            (isShortestPath_iff.mp (isReplacementPath_iff.mp hrep)).trans
              (rdist_eq_wdist G w q.1 q.2.1 F).symm
    exact ⟨havoid, le_antisymm hge_rdist hle_rdist⟩
  -- Define bad event for each `q ∈ Q` using its chosen witness `A`
  let badQ (q : V × V × Finset (EdgeType G)) (hq : q ∈ Q) (ω : Fin r → (EdgeType G → Bool)) :
      Prop :=
    let A := Classical.choose (hQ_path q hq)
    ∀ i : Fin r, ¬ ((∀ e ∈ q.2.2, ω i e = true) ∧ (∀ e ∈ A, ω i e = false))
  -- If `ω` fails `IsRPC`, some `q ∈ Q` satisfies `badQ q hq ω`
  have hfail_cover : ∀ ω : Fin r → (EdgeType G → Bool),
      ¬ IsRPC G w L f (randSubgraphFamily G ω) →
      ∃ q : V × V × Finset (EdgeType G), ∃ hq : q ∈ Q, badQ q hq ω := by
    intro ω hnot
    rw [isRPC_iff] at hnot
    push Not at hnot
    obtain ⟨s, t, F, hFf, ⟨path, hrep, hlen⟩, hno⟩ := hnot (fun i ↦ randSubgraph_le G (ω i))
    let B : Finset (EdgeType G) := Finset.univ.filter fun e ↦ e.1 ∈ F
    have hB_card : B.card ≤ f := by
      have hsub : B.image Subtype.val ⊆ F := fun x hx ↦ by
        obtain ⟨e, heB, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp heB).2
      calc B.card = (B.image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ F.card := Finset.card_le_card hsub
        _ ≤ f := hFf
    set F' : Finset (Sym2 V) := B.image Subtype.val
    have hdel_eq : deleteEdgeSet G F' = deleteEdgeSet G F := by
      ext a b
      simp only [deleteEdgeSet_adj, F', Finset.mem_image, B, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hab, hnot'⟩
        refine ⟨hab, fun hmem ↦ hnot' ⟨⟨s(a, b), hab⟩, hmem, rfl⟩⟩
      · rintro ⟨hab, hnot'⟩
        refine ⟨hab, fun ⟨e, heF, heq⟩ ↦ hnot' (heq ▸ heF)⟩
    have hq_mem : (s, t, B) ∈ Q := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hB_card⟩⟩⟩, ?_⟩
      have hedge_eq : (deleteEdgeSet G F').edgeSet = (deleteEdgeSet G F).edgeSet :=
        congrArg SimpleGraph.edgeSet hdel_eq
      let path' : (deleteEdgeSet G F').Walk s t :=
        liftWalk path fun e he ↦ by
          rw [hedge_eq]; exact SimpleGraph.Walk.edges_subset_edgeSet path he
      refine ⟨path', ?_, ?_⟩
      · rw [isReplacementPath_iff, isShortestPath_iff, walkWeight_liftWalk, hdel_eq]
        exact isShortestPath_iff.mp (isReplacementPath_iff.mp hrep)
      · rw [length_liftWalk]; exact hlen
    refine ⟨(s, t, B), hq_mem, fun i hi ↦ ?_⟩
    have hspec := Classical.choose_spec (hQ_path (s, t, B) hq_mem)
    obtain ⟨havoid', hdist'⟩ := hspec.2.2 (ω i) hi.1 hi.2
    have havoid : ∀ e ∈ F, e ∉ (randSubgraph G (ω i)).edgeSet := by
      intro e heF heR
      have heG : e ∈ G.edgeSet := SimpleGraph.edgeSet_mono (randSubgraph_le G (ω i)) heR
      have heF' : e ∈ F' := Finset.mem_image.mpr
        ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heF⟩, rfl⟩
      exact havoid' e heF' heR
    have hrdist_eq : rdist G w s t F' = rdist G w s t F := by
      rw [rdist_eq_wdist, rdist_eq_wdist, hdel_eq]
    exact hno i havoid (hdist'.trans hrdist_eq)
  -- Union bound over `q ∈ Q`
  have hunion : (∑ ω : Fin r → (EdgeType G → Bool),
      if ¬ IsRPC G w L f (randSubgraphFamily G ω) then familyWeight G p ω else 0) ≤
      ∑ q ∈ Q.attach, ∑ ω : Fin r → (EdgeType G → Bool),
        if badQ q.1 q.2 ω then familyWeight G p ω else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    split_ifs with hnot
    · exact Finset.sum_nonneg fun x _ ↦ by
        split_ifs <;> [exact familyWeight_nonneg G hp0 hp1 ω; exact le_rfl]
    · obtain ⟨q, hq, hbad⟩ := hfail_cover ω hnot
      calc familyWeight G p ω
          = (if badQ q hq ω then familyWeight G p ω else 0) := by simp [hbad]
        _ ≤ ∑ x ∈ Q.attach, if badQ x.1 x.2 ω then familyWeight G p ω else 0 :=
            Finset.single_le_sum (f := fun x : {x // x ∈ Q} ↦
              if badQ x.1 x.2 ω then familyWeight G p ω else 0)
              (fun x _ ↦ by split_ifs <;> [exact familyWeight_nonneg G hp0 hp1 ω; exact le_rfl])
              (Finset.mem_attach Q ⟨q, hq⟩)
  -- Bound each individual bad event by `exp (-r / (8 * L ^ f))`
  have hsingle_bad : ∀ q : {x // x ∈ Q},
      (∑ ω : Fin r → (EdgeType G → Bool),
        if badQ q.1 q.2 ω then familyWeight G p ω else 0) ≤
      Real.exp (-(r : ℝ) / (8 * (L : ℝ) ^ f)) := by
    intro ⟨q, hq⟩
    set A := Classical.choose (hQ_path q hq)
    have hspec := Classical.choose_spec (hQ_path q hq)
    have hA_le : A.card ≤ L := hspec.1
    have hdisj : Disjoint A q.2.2 := hspec.2.1
    have hB_le : q.2.2.card ≤ f := by
      have h1 := (Finset.mem_filter.mp hq).1
      have h2 := (Finset.mem_product.mp h1).2
      have h3 := (Finset.mem_product.mp h2).2
      exact (Finset.mem_filter.mp h3).2
    have hexact := sum_familyWeight_none_covers G p r A q.2.2 hdisj
    change (∑ ω : Fin r → (EdgeType G → Bool),
        if ∀ i : Fin r, ¬ ((∀ e ∈ q.2.2, ω i e = true) ∧ (∀ e ∈ A, ω i e = false))
        then familyWeight G p ω else 0) ≤ _
    rw [hexact]
    have hcov_ge : 1 / (8 * (L : ℝ) ^ f) ≤ p ^ q.2.2.card * (1 - p) ^ A.card := by
      have hpB : (1 / (L : ℝ)) ^ f ≤ p ^ q.2.2.card :=
        pow_le_pow_of_le_one hp0 hp1 hB_le
      have h1pA : (1 - p) ^ L ≤ (1 - p) ^ A.card :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hA_le
      have h8 := one_sub_inv_pow_ge_eighth hL
      have hmul : (1 / (L : ℝ)) ^ f * (1 / 8) ≤ p ^ q.2.2.card * (1 - p) ^ A.card :=
        mul_le_mul hpB (h8.trans h1pA) (by positivity) (by positivity)
      refine le_trans (le_of_eq ?_) hmul
      rw [one_div_pow]
      ring
    have hbase_le : 1 - p ^ q.2.2.card * (1 - p) ^ A.card ≤ 1 - 1 / (8 * (L : ℝ) ^ f) := by
      linarith
    have hbase_nonneg : 0 ≤ 1 - p ^ q.2.2.card * (1 - p) ^ A.card := by
      have h1 : p ^ q.2.2.card ≤ 1 := pow_le_one₀ hp0 hp1
      have h2 : (1 - p) ^ A.card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      nlinarith [pow_nonneg hp0 q.2.2.card, pow_nonneg (by linarith : 0 ≤ 1 - p) A.card]
    calc (1 - p ^ q.2.2.card * (1 - p) ^ A.card) ^ r
        ≤ (1 - 1 / (8 * (L : ℝ) ^ f)) ^ r := pow_le_pow_left₀ hbase_nonneg hbase_le r
      _ ≤ (Real.exp (-(1 / (8 * (L : ℝ) ^ f)))) ^ r := by
          refine pow_le_pow_left₀ ?_ ?_ r
          · have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ f := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
            have : 1 / (8 * (L : ℝ) ^ f) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            linarith
          · linarith [Real.add_one_le_exp (-(1 / (8 * (L : ℝ) ^ f)))]
      _ = Real.exp (-(r : ℝ) / (8 * (L : ℝ) ^ f)) := by
          rw [← Real.exp_nat_mul]
          congr 1; ring
  -- Bound `|Q| ≤ n ^ (2 * f + 2)`
  have hQ_card : (Q.card : ℝ) ≤ (n : ℝ) ^ (2 * f + 2) := by
    have hQ_le : Q.card ≤ n * n * (edgeCard G + 1) ^ f := by
      calc Q.card ≤ (Finset.univ.product (Finset.univ.product Bset)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = n * (n * Bset.card) := by simp [n]
        _ ≤ n * (n * (edgeCard G + 1) ^ f) :=
            Nat.mul_le_mul_left n (Nat.mul_le_mul_left n (card_subsets_card_le G f))
        _ = n * n * (edgeCard G + 1) ^ f := by ring
    have hm_le : edgeCard G + 1 ≤ n ^ 2 := edgeCard_lt_sq G (by omega)
    have hpow : (edgeCard G + 1) ^ f ≤ (n ^ 2) ^ f := Nat.pow_le_pow_left hm_le f
    have hQ_nat : Q.card ≤ n ^ (2 * f + 2) := by
      calc Q.card ≤ n * n * (edgeCard G + 1) ^ f := hQ_le
        _ ≤ n * n * (n ^ 2) ^ f := Nat.mul_le_mul_left _ hpow
        _ = n ^ (2 * f + 2) := by rw [← pow_mul]; ring
    exact_mod_cast hQ_nat
  -- Combine `|Q| * exp(-r / (8 * L^f)) ≤ n^(-c)`
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden_pos : (0 : ℝ) < 8 * (L : ℝ) ^ f := by
    have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    positivity
  have hr_real : 8 * (c + 2 * (f : ℝ) + 2) * (L : ℝ) ^ f * Real.log (n : ℝ) ≤ (r : ℝ) := by
    have h1 : 8 * (c + 2 * (f : ℝ) + 2) * (L : ℝ) ^ f * Real.log (n : ℝ) ≤
        (⌈8 * (c + 2 * (f : ℝ) + 2) * (L : ℝ) ^ f * Real.log (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈8 * (c + 2 * (f : ℝ) + 2) * (L : ℝ) ^ f * Real.log (n : ℝ)⌉₊ : ℝ) ≤
        (randRPCSampleCount n L f c : ℝ) := by
      unfold randRPCSampleCount; exact_mod_cast le_max_right 1 _
    have h3 : (randRPCSampleCount n L f c : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    exact h1.trans (h2.trans h3)
  have hexp_le : Real.exp (-(r : ℝ) / (8 * (L : ℝ) ^ f)) ≤
      (n : ℝ) ^ (-(c + 2 * (f : ℝ) + 2)) := by
    rw [Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_iff₀ hden_pos]
    linarith
  calc (∑ ω : Fin r → (EdgeType G → Bool),
          if ¬ IsRPC G w L f (randSubgraphFamily G ω) then familyWeight G p ω else 0)
      ≤ ∑ q ∈ Q.attach, ∑ ω : Fin r → (EdgeType G → Bool),
          if badQ q.1 q.2 ω then familyWeight G p ω else 0 := hunion
    _ ≤ ∑ _q ∈ Q.attach, Real.exp (-(r : ℝ) / (8 * (L : ℝ) ^ f)) :=
        Finset.sum_le_sum fun q _ ↦ hsingle_bad q
    _ = (Q.card : ℝ) * Real.exp (-(r : ℝ) / (8 * (L : ℝ) ^ f)) := by
        simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ (2 * f + 2) * (n : ℝ) ^ (-(c + 2 * (f : ℝ) + 2)) :=
        mul_le_mul hQ_card hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
    _ = (n : ℝ) ^ (((2 * f + 2 : ℕ) : ℝ)) * (n : ℝ) ^ (-(c + 2 * (f : ℝ) + 2)) := by
        rw [Real.rpow_natCast]
    _ = (n : ℝ) ^ (-c) := by
        rw [← Real.rpow_add hn_pos]
        congr 1; push_cast; ring

/-- Existence of a deterministic witness sample achieving `IsRPC` with size
`randRPCSampleCount n L f 1`. -/
theorem exists_randRPC_sample (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (hn : 2 ≤ Fintype.card V) {f L : ℕ} (hL : 2 ≤ L) :
    ∃ ω : Fin (randRPCSampleCount (Fintype.card V) L f 1) → (EdgeType G → Bool),
      IsRPC G w L f (randSubgraphFamily G ω) := by
  classical
  set r := randRPCSampleCount (Fintype.card V) L f 1
  have hprob := randRPC_whp G w hn hL (c := 1) (r := r) le_rfl
  have hpos : (0 : ℝ) < 1 - (Fintype.card V : ℝ) ^ (-(1 : ℝ)) := by
    have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    rw [Real.rpow_neg_one]
    have hinv : (Fintype.card V : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hn2
    linarith
  have hsum_pos : (0 : ℝ) < randRPCSuccessProb G w L f r := lt_of_lt_of_le hpos hprob
  by_contra hnone
  push Not at hnone
  have hzero : randRPCSuccessProb G w L f r = 0 := by
    unfold randRPCSuccessProb
    exact Finset.sum_eq_zero fun ω _ ↦ by simp [hnone ω]
  linarith

end FiniteRPC

/-! ### Static FKS dictionary integration for spanner edge membership (`CslibFrontier`) -/

/-- Space and worst-case lookup guarantee for storing the edge set of a spanner `S` in a valid
Fredman–Komlós–Szemerédi static dictionary (`Cslib.DataStructure.Dictionary.PerfectHashing`,
`main.tex:555-558`): at most `5 * edgeCard S + 2` cells, at most `3` memory probes per edge
lookup, and exact membership decision `e ∈ S.edgeSet`. -/
theorem spanner_fks_dictionary {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (S : SimpleGraph V₀) [DecidableRel S.Adj]
    (F : Cslib.DataStructure.Dictionary.PerfectHashing.Family (Sym2 V₀))
    (D : Cslib.DataStructure.Dictionary.PerfectHashing.Description F)
    (hvalid : Cslib.DataStructure.Dictionary.PerfectHashing.Valid D S.edgeFinset.toList) :
    Cslib.DataStructure.Dictionary.PerfectHashing.size D S.edgeFinset.toList ≤
        5 * edgeCard S + 2 ∧
      (∀ e : Sym2 V₀,
        Cslib.OracleComp.IsQueryBounded
          (Cslib.DataStructure.Dictionary.PerfectHashing.lookup F e) 3) ∧
      (∀ e : Sym2 V₀,
        Cslib.DataStructure.Dictionary.PerfectHashing.runLookup F
          (Cslib.DataStructure.Dictionary.PerfectHashing.memory D S.edgeFinset.toList) e =
          decide (e ∈ S.edgeSet)) := by
  have hlen : S.edgeFinset.toList.length = edgeCard S := by
    rw [Finset.length_toList, edgeCard_eq]
  refine ⟨?_, ?_, ?_⟩
  · have hsz := Cslib.DataStructure.Dictionary.PerfectHashing.size_le hvalid
    omega
  · intro e
    exact Cslib.DataStructure.Dictionary.PerfectHashing.isQueryBounded_lookup F e
  · intro e
    have hrun := Cslib.DataStructure.Dictionary.PerfectHashing.runLookup_memory
      hvalid.secondaryInjective e
    rw [hrun]
    simp [SimpleGraph.mem_edgeFinset]

end Papers.arxiv_2304_14184
