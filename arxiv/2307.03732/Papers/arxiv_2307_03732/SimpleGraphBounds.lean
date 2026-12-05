module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis,
"Clustering and Cliques in P.A random graphs with edge insertion", arXiv:2307.03732 (v1),
https://arxiv.org/abs/2307.03732. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2307.03732/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Simple-Graph Triangle and Cherry Counts, Monotonicity, and Extremal Bounds

This module develops unordered triangle counts, cherry counts, global clustering identities,
monotonicity under injective homomorphisms, and extremal edge-count and clique-number bounds for
finite simple graphs under standard Lean axioms:

1. **Triangles, cherries, and global clustering**: `triangleNum`, `cherryNum`,
   `6 * triangleNum H = H.orderedTriangleCount`, `2 * cherryNum H = H.wedgeCount`, and
   `H.globalClusteringCoeff = 3 * triangleNum H / cherryNum H`.
2. **Injective homomorphism monotonicity**: `cliqueNum_le_of_injective`,
   `triangleNum_le_of_injective`, and `cherryNum_le_of_injective`.
3. **Extremal bounds**: Rivin's triangle--edge bound $2 \Delta(H)^2 \le |E(H)|^3$ and its real
   power form $\Delta(H) \le |E(H)|^{3/2}$, cherry--edge upper bounds
   $\Lambda(H) \le \binom{|E(H)|}{2} \le |E(H)|^2$, and clique/degree lower bounds
   $\binom{\omega(H)}{3} \le \Delta(H)$ and $\binom{\deg_H(v)}{2} \le \Lambda(H)$.

## Main declarations

- `Papers.«arxiv-2307.03732».triangleNum`, `Papers.«arxiv-2307.03732».cherryNum`,
  `Papers.«arxiv-2307.03732».six_mul_triangleNum_eq_orderedTriangleCount`,
  `Papers.«arxiv-2307.03732».two_mul_cherryNum_eq_wedgeCount`,
  `Papers.«arxiv-2307.03732».globalClusteringCoeff_eq_three_mul_triangleNum_div_cherryNum`
- `Papers.«arxiv-2307.03732».cliqueNum_le_of_injective`,
  `Papers.«arxiv-2307.03732».triangleNum_le_of_injective`,
  `Papers.«arxiv-2307.03732».cherryNum_le_of_injective`
- `Papers.«arxiv-2307.03732».two_mul_triangleNum_sq_le_card_edgeFinset_cube`,
  `Papers.«arxiv-2307.03732».triangleNum_le_card_edgeFinset_rpow_three_halves`,
  `Papers.«arxiv-2307.03732».cherryNum_le_choose_two_card_edgeFinset`,
  `Papers.«arxiv-2307.03732».cherryNum_le_card_edgeFinset_sq`,
  `Papers.«arxiv-2307.03732».choose_three_cliqueNum_le_triangleNum`,
  `Papers.«arxiv-2307.03732».choose_two_degree_le_cherryNum`

## Source correspondence

Corresponds to deterministic simple-graph definitions and bounds in `arXiv:2307.03732v1`:
- `intro.tex` & `proof_thm_2_3.tex` (`\label{def:gcc}`): `triangleNum`, `cherryNum`,
  `globalClusteringCoeff_eq_three_mul_triangleNum_div_cherryNum`,
  `choose_three_cliqueNum_le_triangleNum`.
- `applications.tex` (`\label{def:graphobs}`): `cliqueNum_le_of_injective`,
  `triangleNum_le_of_injective`, `cherryNum_le_of_injective`.
- `triangles.tex` (`\label{ss:triangles}`, `\label{ss:cherries}`):
  `two_mul_triangleNum_sq_le_card_edgeFinset_cube`,
  `triangleNum_le_card_edgeFinset_rpow_three_halves`,
  `cherryNum_le_choose_two_card_edgeFinset`,
  `cherryNum_le_card_edgeFinset_sq`,
  `choose_two_degree_le_cherryNum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2307_03732

open SimpleGraph
open scoped Sym2

section Observables
variable {V W : Type*}

/-- The number of unordered triangles ($3$-cliques) in a finite simple graph `H`. -/
noncomputable def triangleNum (H : SimpleGraph V) [Fintype V] : ℕ := by
  classical exact (H.cliqueFinset 3).card

/-- Definitional unfolding of `triangleNum` as the cardinality of `3`-cliques. -/
theorem triangleNum_def (H : SimpleGraph V) [Fintype V] :
    triangleNum H = by classical exact (H.cliqueFinset 3).card := (rfl)

/-- Under explicit decidability instances, `triangleNum H` equals `(H.cliqueFinset 3).card`. -/
theorem triangleNum_eq_card_cliqueFinset (H : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel H.Adj] : triangleNum H = (H.cliqueFinset 3).card := by
  rw [triangleNum_def]; congr 1; ext s; simp

/-- The edgeless simple graph `⊥` has zero triangles. -/
@[simp] theorem triangleNum_bot [Fintype V] : triangleNum (⊥ : SimpleGraph V) = 0 := by
  classical
  rw [triangleNum_eq_card_cliqueFinset, Finset.card_eq_zero, cliqueFinset_eq_empty_iff]
  exact cliqueFree_bot (by decide)

/-- The number of cherries $\sum_{v \in V} \binom{\deg_H(v)}{2}$ in a finite simple graph `H`. -/
noncomputable def cherryNum (H : SimpleGraph V) [Fintype V] : ℕ := by
  classical exact ∑ v : V, (H.degree v).choose 2

/-- Definitional unfolding of `cherryNum` as $\sum_{v \in V} \binom{\deg_H(v)}{2}$. -/
theorem cherryNum_def (H : SimpleGraph V) [Fintype V] :
    cherryNum H = by classical exact ∑ v : V, (H.degree v).choose 2 := (rfl)

/-- Under `[DecidableRel H.Adj]`, `cherryNum H` equals `∑ v : V, (H.degree v).choose 2`. -/
theorem cherryNum_eq_sum_choose_two (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] :
    cherryNum H = ∑ v : V, (H.degree v).choose 2 := by
  rw [cherryNum_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 2; exact Subsingleton.elim _ _

/-- The edgeless simple graph `⊥` has zero cherries. -/
@[simp] theorem cherryNum_bot [Fintype V] : cherryNum (⊥ : SimpleGraph V) = 0 := by
  classical rw [cherryNum_eq_sum_choose_two]; simp

private lemma card_edgeFinset_eq_fintypeEdgeSet (H : SimpleGraph V) [Fintype V]
    [DecidableRel H.Adj] [Fintype H.edgeSet] :
    H.edgeFinset.card = (@edgeFinset V H H.fintypeEdgeSet).card :=
  congrArg (fun inst : Fintype H.edgeSet ↦ (@edgeFinset V H inst).card) (Subsingleton.elim _ _)

private lemma orderedTriangleCount_eq_card_triples (H : SimpleGraph V) [Fintype V]
    [DecidableRel H.Adj] : H.orderedTriangleCount = (Finset.univ.filter fun t : V × V × V ↦
      H.Adj t.1 t.2.1 ∧ H.Adj t.2.1 t.2.2 ∧ H.Adj t.2.2 t.1).card := by
  rw [H.orderedTriangleCount_def]; simp_rw [H.triangleCountAt_def]
  rw [Finset.sum_comm (f := fun v u ↦ ∑ w : V, if H.Adj u v ∧ H.Adj v w ∧ H.Adj w u then 1 else 0),
    Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun u _ ↦ (Fintype.sum_prod_type (f := fun p : V × V ↦
    if H.Adj u p.1 ∧ H.Adj p.1 p.2 ∧ H.Adj p.2 u then 1 else 0)).symm

/-- Six times the unordered triangle count `triangleNum H` equals `H.orderedTriangleCount`. -/
theorem six_mul_triangleNum_eq_orderedTriangleCount (H : SimpleGraph V) [Fintype V]
    [DecidableRel H.Adj] : 6 * triangleNum H = H.orderedTriangleCount := by
  classical
  rw [triangleNum_eq_card_cliqueFinset H, orderedTriangleCount_eq_card_triples]
  let T := Finset.univ.filter fun t : V × V × V ↦
    H.Adj t.1 t.2.1 ∧ H.Adj t.2.1 t.2.2 ∧ H.Adj t.2.2 t.1
  have hmaps : ∀ t ∈ T, ({t.1, t.2.1, t.2.2} : Finset V) ∈ H.cliqueFinset 3 :=
    fun ⟨_, _, _⟩ ht ↦ by
      obtain ⟨huv, hvw, hwu⟩ := (Finset.mem_filter.mp ht).2
      exact mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨huv, hwu.symm, hvw⟩)
  have hsix : ∀ s ∈ H.cliqueFinset 3,
      (T.filter fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V) = s).card = 6 := fun s hs ↦ by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    have ⟨hne_ab, hne_ac, hne_bc⟩ := (⟨hab.ne, hac.ne, hbc.ne⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    let P : Finset (V × V × V) :=
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have hfeq : (T.filter fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V) = {a, b, c}) = P := by
      ext ⟨u, v, w⟩
      simp only [T, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨⟨huv, hvw, hwu⟩, hset⟩ ↦ ?_, ?_⟩
      · have hu : u ∈ ({a, b, c} : Finset V) := hset ▸ by simp
        have hv : v ∈ ({a, b, c} : Finset V) := hset ▸ by simp
        have hw : w ∈ ({a, b, c} : Finset V) := hset ▸ by simp
        have ⟨huv', hvw', hwu'⟩ := (⟨huv.ne, hvw.ne, hwu.ne⟩ : u ≠ v ∧ v ≠ w ∧ w ≠ u)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          rcases hw with rfl | rfl | rfl <;> simp_all
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        all_goals exact ⟨by simp_all [adj_comm], by ext; grind⟩
    rw [hfeq]; simp [P, hne_ab, hne_ac, hne_bc, hne_ab.symm, hne_ac.symm, hne_bc.symm]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hsix, Finset.sum_const,
    smul_eq_mul, mul_comm]

/-- Twice the cherry count `cherryNum H` equals `H.wedgeCount`. -/
theorem two_mul_cherryNum_eq_wedgeCount (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] :
    2 * cherryNum H = H.wedgeCount := by
  rw [cherryNum_eq_sum_choose_two H, H.wedgeCount_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self (H.degree v); rw [Nat.choose_two_right, hk]; omega

/-- Global clustering coefficient formula `3 * (triangleNum H : ℝ) / (cherryNum H : ℝ)`. -/
theorem globalClusteringCoeff_eq_three_mul_triangleNum_div_cherryNum (H : SimpleGraph V)
    [Fintype V] [DecidableRel H.Adj] :
    H.globalClusteringCoeff = 3 * (triangleNum H : ℝ) / (cherryNum H : ℝ) := by
  rw [H.globalClusteringCoeff_def, ← six_mul_triangleNum_eq_orderedTriangleCount H,
    ← two_mul_cherryNum_eq_wedgeCount H]; push_cast
  have h6 : (6 : ℝ) * (triangleNum H : ℝ) = 2 * (3 * (triangleNum H : ℝ)) := by ring
  rw [h6, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

/-! ### Monotonicity Along Injective SimpleGraph Homomorphisms -/

private lemma isClique_map_of_injective {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (φ : H₁ →g H₂) (hinj : Function.Injective φ) {s : Finset V} (hs : H₁.IsClique s) :
    H₂.IsClique (s.map ⟨φ, hinj⟩ : Finset W) := by
  rintro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_map] at hx hy
  obtain ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩ := hx, hy
  exact φ.map_rel (hs ha hb fun hab ↦ hxy (congrArg (⟨φ, hinj⟩ : V ↪ W) hab))

/-- An injective homomorphism `H₁ →g H₂` into a finite simple graph preserves or increases
`cliqueNum`. -/
theorem cliqueNum_le_of_injective {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} [Finite W]
    (φ : H₁ →g H₂) (hinj : Function.Injective φ) : H₁.cliqueNum ≤ H₂.cliqueNum := by
  obtain ⟨s, hs⟩ := H₁.exists_isNClique_cliqueNum
  exact hs.card_eq ▸ (Finset.card_map ⟨φ, hinj⟩).symm.trans_le
    (isClique_map_of_injective φ hinj hs.isClique).card_le_cliqueNum

/-- An injective homomorphism `H₁ →g H₂` between finite simple graphs preserves or increases
`triangleNum`. -/
theorem triangleNum_le_of_injective {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} [Fintype V]
    [Fintype W] (φ : H₁ →g H₂) (hinj : Function.Injective φ) :
    triangleNum H₁ ≤ triangleNum H₂ := by
  classical
  rw [triangleNum_eq_card_cliqueFinset H₁, triangleNum_eq_card_cliqueFinset H₂]
  refine Finset.card_le_card_of_injOn (fun s ↦ s.map ⟨φ, hinj⟩) (fun s hs ↦ ?_)
    (fun _ _ _ _ h ↦ Finset.map_injective ⟨φ, hinj⟩ h)
  rw [Finset.mem_coe, mem_cliqueFinset_iff] at hs ⊢
  exact ⟨isClique_map_of_injective φ hinj hs.isClique, (Finset.card_map _).trans hs.card_eq⟩

/-- An injective homomorphism `H₁ →g H₂` between finite simple graphs preserves or increases
`cherryNum`. -/
theorem cherryNum_le_of_injective {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} [Fintype V]
    [Fintype W] (φ : H₁ →g H₂) (hinj : Function.Injective φ) :
    cherryNum H₁ ≤ cherryNum H₂ := by
  classical
  rw [cherryNum_eq_sum_choose_two H₁, cherryNum_eq_sum_choose_two H₂]
  have hdeg : ∀ v : V, H₁.degree v ≤ H₂.degree (φ v) := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    exact Finset.card_le_card_of_injOn φ (fun u hu ↦ Finset.mem_coe.mpr
      ((H₂.mem_neighborFinset _ _).mpr (φ.map_rel ((H₁.mem_neighborFinset _ _).mp
        (Finset.mem_coe.mp hu))))) (fun _ _ _ _ h ↦ hinj h)
  exact (Finset.sum_le_sum fun v _ ↦ Nat.choose_le_choose 2 (hdeg v)).trans
    (((Finset.sum_image (f := fun w ↦ (H₂.degree w).choose 2) fun _ _ _ _ h ↦ hinj h).symm).trans_le
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)))

/-! ### Extremal Bounds on Finite Simple Graphs -/

private lemma nat_min_three_partition {x y z : ℕ} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    (if x < y ∧ x < z then 1 else 0) + (if y < z ∧ y < x then 1 else 0) +
      (if z < x ∧ z < y then 1 else 0) = 1 := by
  split_ifs <;> omega

/-- **Rivin's triangle--edge inequality (`ℕ` polynomial form)**: in any finite simple graph `H`,
`2 * triangleNum H ^ 2 ≤ H.edgeFinset.card ^ 3`. -/
theorem two_mul_triangleNum_sq_le_card_edgeFinset_cube (H : SimpleGraph V) [Fintype V]
    [DecidableRel H.Adj] : 2 * triangleNum H ^ 2 ≤ H.edgeFinset.card ^ 3 := by
  classical
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · have hzero : triangleNum H = 0 := by
      rw [triangleNum_eq_card_cliqueFinset H, Finset.card_eq_zero, cliqueFinset_eq_empty_iff]
      exact H.cliqueFree_of_card_lt (by simp)
    simp [hzero]
  have h2m : ∑ w : V, H.degree w = 2 * H.edgeFinset.card := by
    rw [card_edgeFinset_eq_fintypeEdgeSet H, H.sum_degrees_eq_twice_card_edges]
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let rk : V → ℕ := fun u ↦ H.degree u * (Fintype.card V + 1) + (e u : ℕ)
  have hrk_le : ∀ {u v : V}, rk u ≤ rk v → H.degree u ≤ H.degree v := fun {u v} hle ↦ by
    dsimp only [rk] at hle; have hv := (e v).isLt; by_contra! hgt
    have hstep := Nat.mul_le_mul_right (Fintype.card V + 1) hgt; nlinarith
  have hrk_inj : Function.Injective rk := fun u v huv ↦ by
    have hdeg : H.degree u = H.degree v := le_antisymm (hrk_le huv.le) (hrk_le huv.ge)
    dsimp only [rk] at huv; rw [hdeg] at huv
    exact e.injective (Fin.ext (Nat.add_left_cancel huv))
  let outNbr : V → Finset V := fun u ↦ (H.neighborFinset u).filter fun v ↦ rk u < rk v
  let dPlus : V → ℕ := fun u ↦ (outNbr u).card
  have hdPlus_sum : ∀ u : V, dPlus u = ∑ v : V, if H.Adj u v ∧ rk u < rk v then 1 else 0 :=
    fun u ↦ by
      have hf : outNbr u = Finset.univ.filter fun v ↦ H.Adj u v ∧ rk u < rk v := by
        ext v; simp [outNbr, mem_neighborFinset]
      change (outNbr u).card = _; rw [hf, Finset.card_filter]
  have hsum_dPlus : ∑ u : V, dPlus u = H.edgeFinset.card := by
    have hdouble : 2 * ∑ u : V, dPlus u = ∑ u : V, H.degree u := by
      have hsymm : (∑ u : V, ∑ v : V, if H.Adj u v ∧ rk v < rk u then 1 else 0) =
          ∑ u : V, ∑ v : V, if H.Adj u v ∧ rk u < rk v then 1 else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by simp [H.adj_comm v u]
      have hsplit : ∀ u v : V, (if H.Adj u v ∧ rk u < rk v then 1 else 0) +
          (if H.Adj u v ∧ rk v < rk u then 1 else 0) = if H.Adj u v then 1 else 0 := fun u v ↦ by
        by_cases hadj : H.Adj u v
        · rcases lt_or_gt_of_ne (fun h : rk u = rk v ↦ hadj.ne (hrk_inj h)) with hlt | hgt
          · simp [hadj, hlt, asymm hlt]
          · simp [hadj, hgt, asymm hgt]
        · simp [hadj]
      rw [two_mul]; simp_rw [hdPlus_sum]; nth_rw 2 [← hsymm]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hnb : Finset.univ.filter (H.Adj u) = H.neighborFinset u := by
        ext v; simp [mem_neighborFinset]
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun v _ ↦ hsplit u v,
        ← Finset.card_filter, hnb, card_neighborFinset_eq_degree]
    omega
  have hdPlus_sq : ∀ u : V, dPlus u ^ 2 ≤ 2 * H.edgeFinset.card := fun u ↦ by
    have hle_deg : dPlus u ≤ H.degree u :=
      card_neighborFinset_eq_degree H u ▸ Finset.card_filter_le _ _
    calc
      dPlus u ^ 2 ≤ dPlus u * H.degree u := sq (dPlus u) ▸ Nat.mul_le_mul_left _ hle_deg
      _ = ∑ _w ∈ outNbr u, H.degree u := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ outNbr u, H.degree w :=
        Finset.sum_le_sum fun w hw ↦ hrk_le (Finset.mem_filter.mp hw).2.le
      _ ≤ 2 * H.edgeFinset.card := (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq h2m
  have h2T : 2 * triangleNum H ≤ ∑ u : V, dPlus u ^ 2 := by
    let f : V → V → V → ℕ := fun a b c ↦
      if (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) ∧ rk a < rk b ∧ rk a < rk c then 1 else 0
    have h6T : 6 * triangleNum H = 3 * ∑ u : V, ∑ v : V, ∑ w : V, f u v w := by
      rw [six_mul_triangleNum_eq_orderedTriangleCount H, orderedTriangleCount_eq_card_triples,
        Finset.card_filter, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hpart : ∀ a b c : V, (if H.Adj a b ∧ H.Adj b c ∧ H.Adj c a then 1 else 0) =
          f a b c + f b c a + f c a b := fun a b c ↦ by
        by_cases htri : H.Adj a b ∧ H.Adj b c ∧ H.Adj c a
        · have ⟨hab, hbc, hca⟩ := htri
          dsimp only [f]; simp only [htri, true_and, ↓reduceIte]
          exact (nat_min_three_partition (fun h ↦ hab.ne (hrk_inj h))
            (fun h ↦ hbc.ne (hrk_inj h)) (fun h ↦ hca.ne (hrk_inj h))).symm
        · have hc1 : ¬ (H.Adj b c ∧ H.Adj c a ∧ H.Adj a b) := by tauto
          have hc2 : ¬ (H.Adj c a ∧ H.Adj a b ∧ H.Adj b c) := by tauto
          simp [f, htri, hc1, hc2]
      have hrot1 : (∑ a : V, ∑ b : V, ∑ c : V, f b c a) = ∑ u, ∑ v, ∑ w, f u v w :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
      have hrot2 : (∑ a : V, ∑ b : V, ∑ c : V, f c a b) = ∑ u, ∑ v, ∑ w, f u v w :=
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      simp_rw [hpart, Finset.sum_add_distrib]; rw [hrot1, hrot2]; omega
    have hbound : (∑ u : V, ∑ v : V, ∑ w : V, f u v w) ≤ ∑ u : V, dPlus u ^ 2 := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      calc
        (∑ v : V, ∑ w : V, f u v w) ≤ ∑ v : V, ∑ w : V,
            if (H.Adj u v ∧ rk u < rk v) ∧ (H.Adj u w ∧ rk u < rk w) then 1 else 0 :=
          Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦ by
            dsimp only [f]; split_ifs with h1 h2
            exacts [le_rfl, (h2 ⟨⟨h1.1.1, h1.2.1⟩, ⟨h1.1.2.2.symm, h1.2.2⟩⟩).elim,
              Nat.zero_le _, Nat.zero_le _]
        _ = dPlus u ^ 2 := by
          rw [sq, hdPlus_sum u, Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_; split_ifs <;> simp_all
    omega
  obtain ⟨u₀, -, hu₀⟩ := Finset.exists_max_image Finset.univ dPlus Finset.univ_nonempty
  have hsum_sq_le : ∑ u : V, dPlus u ^ 2 ≤ dPlus u₀ * H.edgeFinset.card :=
    (Finset.sum_congr rfl fun _ _ ↦ sq _).trans_le
      ((Finset.sum_le_sum fun u _ ↦ Nat.mul_le_mul_right _ (hu₀ u (Finset.mem_univ u))).trans_eq
        (by rw [← Finset.mul_sum, hsum_dPlus]))
  have h4 : 4 * triangleNum H ^ 2 ≤ 2 * H.edgeFinset.card ^ 3 := by
    calc
      4 * triangleNum H ^ 2 = (2 * triangleNum H) ^ 2 := by ring
      _ ≤ (dPlus u₀ * H.edgeFinset.card) ^ 2 := Nat.pow_le_pow_left (h2T.trans hsum_sq_le) 2
      _ = dPlus u₀ ^ 2 * H.edgeFinset.card ^ 2 := by ring
      _ ≤ (2 * H.edgeFinset.card) * H.edgeFinset.card ^ 2 := Nat.mul_le_mul_right _ (hdPlus_sq u₀)
      _ = 2 * H.edgeFinset.card ^ 3 := by ring
  omega

/-- **Rivin's triangle--edge inequality (`ℝ` power form)**: in any finite simple graph `H`,
`(triangleNum H : ℝ) ≤ (H.edgeFinset.card : ℝ) ^ ((3 : ℝ) / 2)`. -/
theorem triangleNum_le_card_edgeFinset_rpow_three_halves (H : SimpleGraph V) [Fintype V]
    [DecidableRel H.Adj] :
    (triangleNum H : ℝ) ≤ (H.edgeFinset.card : ℝ) ^ ((3 : ℝ) / 2) := by
  have hnat : triangleNum H ^ 2 ≤ H.edgeFinset.card ^ 3 := by
    have h := two_mul_triangleNum_sq_le_card_edgeFinset_cube H; omega
  have hm : 0 ≤ (H.edgeFinset.card : ℝ) := Nat.cast_nonneg _
  refine (sq_le_sq₀ (Nat.cast_nonneg _) (Real.rpow_nonneg hm _)).mp ?_
  calc
    (triangleNum H : ℝ) ^ 2 ≤ (H.edgeFinset.card : ℝ) ^ (3 : ℕ) := by exact_mod_cast hnat
    _ = (H.edgeFinset.card : ℝ) ^ (((3 : ℝ) / 2) * (2 : ℕ)) := by
      rw [← Real.rpow_natCast]; norm_num
    _ = ((H.edgeFinset.card : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) := by
      rw [Real.rpow_mul hm, Real.rpow_natCast]

/-- In any finite simple graph `H`, the cherry count is at most `H.edgeFinset.card.choose 2`. -/
theorem cherryNum_le_choose_two_card_edgeFinset (H : SimpleGraph V) [Fintype V]
    [DecidableRel H.Adj] : cherryNum H ≤ H.edgeFinset.card.choose 2 := by
  classical
  let E := @edgeFinset V H H.fintypeEdgeSet
  let Wset := Finset.univ.filter fun t : V × V × V ↦
    t.1 ≠ t.2.2 ∧ H.Adj t.1 t.2.1 ∧ H.Adj t.2.1 t.2.2
  have h2c : 2 * cherryNum H = Wset.card :=
    (two_mul_cherryNum_eq_wedgeCount H).trans H.wedgeCount_eq_card_ordered_triples
  have hmaps : ∀ t ∈ Wset, (s(t.2.1, t.1), s(t.2.1, t.2.2)) ∈ E.offDiag := fun ⟨u, v, w⟩ ht ↦ by
    obtain ⟨huw, huv, hvw⟩ := (Finset.mem_filter.mp ht).2
    refine Finset.mem_offDiag.mpr ⟨mem_edgeFinset.mpr huv.symm, mem_edgeFinset.mpr hvw, fun he ↦ ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h1, -⟩; exacts [huw h, hvw.ne h1]
  have hinj : Set.InjOn (fun t : V × V × V ↦ (s(t.2.1, t.1), s(t.2.1, t.2.2))) Wset := by
    intro ⟨u₁, v₁, w₁⟩ h₁ ⟨u₂, v₂, w₂⟩ _ heq
    have ⟨huw₁, huv₁, hvw₁⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
    dsimp only at huw₁ huv₁ hvw₁ heq
    obtain ⟨heq₁, heq₂⟩ := Prod.mk.inj heq
    rcases Sym2.eq_iff.mp heq₁ with ⟨hv, hu⟩ | ⟨hv, hu⟩ <;> subst hv hu
    · rcases Sym2.eq_iff.mp heq₂ with ⟨-, hw⟩ | ⟨-, hwv⟩
      · subst hw; rfl
      · exact (hvw₁.ne hwv.symm).elim
    · rcases Sym2.eq_iff.mp heq₂ with ⟨hvu, -⟩ | ⟨-, hwu⟩
      exacts [(huv₁.ne hvu.symm).elim, (huw₁ hwu.symm).elim]
  have hle : Wset.card ≤ E.offDiag.card := Finset.card_le_card_of_injOn _
    (fun t ht ↦ Finset.mem_coe.mpr (hmaps t (Finset.mem_coe.mp ht))) hinj
  rw [Finset.offDiag_card, ← card_edgeFinset_eq_fintypeEdgeSet H] at hle
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self H.edgeFinset.card
  have hchoose : 2 * H.edgeFinset.card.choose 2 =
      H.edgeFinset.card * H.edgeFinset.card - H.edgeFinset.card := by
    have hmul : H.edgeFinset.card * H.edgeFinset.card - H.edgeFinset.card =
        H.edgeFinset.card * (H.edgeFinset.card - 1) := by
      cases H.edgeFinset.card <;> simp [Nat.mul_succ]
    rw [Nat.choose_two_right, hmul, hk]; omega
  omega

/-- In any finite simple graph `H`, the cherry count is at most `H.edgeFinset.card ^ 2`. -/
theorem cherryNum_le_card_edgeFinset_sq (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj] :
    cherryNum H ≤ H.edgeFinset.card ^ 2 := by
  refine (cherryNum_le_choose_two_card_edgeFinset H).trans ?_; rw [Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))

/-- Every maximum clique of size `H.cliqueNum` contributes at least `H.cliqueNum.choose 3`
triangles to `triangleNum H`. -/
theorem choose_three_cliqueNum_le_triangleNum (H : SimpleGraph V) [Fintype V] :
    H.cliqueNum.choose 3 ≤ triangleNum H := by
  classical
  rw [triangleNum_eq_card_cliqueFinset H]; obtain ⟨S, hS⟩ := H.exists_isNClique_cliqueNum
  rw [← hS.card_eq, ← Finset.card_powersetCard]; refine Finset.card_le_card fun T hT ↦ ?_
  obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.mp hT
  exact mem_cliqueFinset_iff.mpr ⟨hS.isClique.subset (Finset.coe_subset.mpr hTS), hTcard⟩

/-- Every vertex `v` contributes at least `(H.degree v).choose 2` cherries to `cherryNum H`. -/
theorem choose_two_degree_le_cherryNum (H : SimpleGraph V) [Fintype V] [DecidableRel H.Adj]
    (v : V) : (H.degree v).choose 2 ≤ cherryNum H := by
  rw [cherryNum_eq_sum_choose_two H]
  exact Finset.single_le_sum (f := fun w ↦ (H.degree w).choose 2) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ v)

/-- Positive benchmark check on `⊤ : SimpleGraph (Fin 3)`: one triangle and three cherries. -/
theorem top_fin_three_triangleNum_and_cherryNum :
    triangleNum (⊤ : SimpleGraph (Fin 3)) = 1 ∧ cherryNum (⊤ : SimpleGraph (Fin 3)) = 3 := by
  have h1 : 6 * triangleNum (⊤ : SimpleGraph (Fin 3)) = 6 :=
    (six_mul_triangleNum_eq_orderedTriangleCount _).trans (by decide)
  have h2 : 2 * cherryNum (⊤ : SimpleGraph (Fin 3)) = 6 :=
    (two_mul_cherryNum_eq_wedgeCount _).trans (by decide)
  omega

end Observables

end Papers.arxiv_2307_03732
