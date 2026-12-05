module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Sen, Kenneth Goodenough, Don
   Towsley, "Multipartite Entanglement Distribution in Quantum Networks using Subgraph
   Complementations", arXiv:2308.13700, https://arxiv.org/abs/2308.13700, DOI:
   https://doi.org/10.22331/q-2025-11-17-1911. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2308_13700.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_13700.MinRank

/-!
# Subgraph Complementation and Parallelized Graph-State Distribution Protocols

Formalizes Sections 3 and 6.1–6.3 of `arXiv:2308.13700` (`main.tex:96-140, 234-278`):

- **Section 3.1 (`main.tex:98-126`)**: `bellNetworkGraph`, `singleSCProtocol`,
  `singleSCProtocol_correct`, `singleSCProtocol_clique` (4-clique / $k$-clique distribution),
  and gate-count formulas `singleSCProtocol_czCount` / `singleSCProtocol_lcCount` (`main.tex:139`).
- **Section 3.2 (`main.tex:127-136`)**: `edgeReset`, `edgeReset_correct`, `applySCProtocolList`,
  `finalEdgeSelect`, and `distributeGraph_correct` (distributing an arbitrary $n$-vertex graph
  state using $n - 1$ Bell pairs and $n - 1$ qubits at the central node).
- **Section 6.1 (`main.tex:235-246`)**: `ghzDoublingStep`, `ghzDoublingStep_correct` (doubling a
  star graph state in 3 parallel depth steps while leaving unrelated edges intact), and
  `logDepthStar_correct` / `logDepthStar_depth_le` ($O(\log k)$ depth star creation and
  uncomputation).
- **Section 6.2–6.3 (`main.tex:247-278`)**: `parallelStarToggle`, `parallelStarToggle_correct`,
  `parallelSCProtocol`, `parallelSCProtocol_correct`, `parallelSCDepth_bound` ($O(n/k + \log k)$),
  `parallelSCDepth_opt_bound` ($O(\log n)$ at $k \approx n / \log n$), and
  `parallelTotalTime_bound` ($O(n \log n)$ for arbitrary graphs).
-/

public section

namespace Papers.arxiv_2308_13700

/-! ### Graph-Level Gate Primitives -/

section Primitives

variable {V : Type*}

/-- Apply `CZ(u, center)` (`toggleEdge`) for every `u ∈ targets` in sequence. -/
def applyStarCZ (G : SimpleGraph V) (center : V) (targets : List V) : SimpleGraph V :=
  targets.foldl (fun K u ↦ toggleEdge K u center) G

/-- Apply `LC(u)` (`localCompl`) for every `u ∈ targets` in sequence. -/
def applyLCList (G : SimpleGraph V) (targets : List V) : SimpleGraph V :=
  targets.foldl localCompl G

/-- Apply `CZ(p.1, p.2)` for every pair `p ∈ pairs` in sequence. -/
def applyPairCZ (G : SimpleGraph V) (pairs : List (V × V)) : SimpleGraph V :=
  pairs.foldl (fun K p ↦ toggleEdge K p.1 p.2) G

private theorem iff_not_cancel (A P Q : Prop) :
    ((((A ↔ ¬ P) ↔ ¬ Q) ↔ ¬ P) ↔ (A ↔ ¬ Q)) := by
  tauto

/-- Adjacency characterization of `applyStarCZ` along a duplicate-free list `targets` not
containing `center`. -/
theorem applyStarCZ_adj (G : SimpleGraph V) (center : V) (targets : List V)
    (hnod : targets.Nodup) (hnc : center ∉ targets) (u v : V) :
    (applyStarCZ G center targets).Adj u v ↔
      u ≠ v ∧ (G.Adj u v ↔ ¬ ((u = center ∧ v ∈ targets) ∨ (v = center ∧ u ∈ targets))) := by
  induction targets using List.reverseRecOn with
  | nil =>
    simp only [applyStarCZ, List.foldl_nil, List.not_mem_nil, and_false, or_self,
      not_false_eq_true, iff_true]
    exact ⟨fun h ↦ ⟨h.ne, h⟩, fun h ↦ h.2⟩
  | append_singleton L a ih =>
    rw [List.nodup_append] at hnod
    have hncL : center ∉ L := fun h ↦ hnc (List.mem_append_left [a] h)
    have hac : a ≠ center := fun h ↦ hnc (by simp [h])
    have haL : a ∉ L := fun h ↦ hnod.2.2 a h a (by simp) rfl
    have hstep : applyStarCZ G center (L ++ [a]) =
        toggleEdge (applyStarCZ G center L) a center := by
      simp [applyStarCZ]
    rw [hstep, toggleEdge_adj, ih hnod.1 hncL]
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ne_eq, not_false_eq_true, true_and, List.mem_append, List.mem_singleton]
      by_cases huc : u = center <;> by_cases hvc : v = center
      · exact (huv (huc.trans hvc.symm)).elim
      · by_cases hva : v = a
        · subst huc; subst hva; simp [haL, hac]
        · subst huc; simp [hva, hac.symm]
      · by_cases hua : u = a
        · subst hvc; subst hua; simp [haL, hac]
        · subst hvc; simp [hua, huc]
      · simp [huc, hvc]

/-- Applying `applyStarCZ` twice with the same duplicate-free list is the identity. -/
theorem applyStarCZ_applyStarCZ (G : SimpleGraph V) (center : V) (targets : List V)
    (hnod : targets.Nodup) (hnc : center ∉ targets) :
    applyStarCZ (applyStarCZ G center targets) center targets = G := by
  ext u v
  rw [applyStarCZ_adj _ _ _ hnod hnc, applyStarCZ_adj _ _ _ hnod hnc]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ne_eq, not_false_eq_true, true_and]
    by_cases h : (u = center ∧ v ∈ targets) ∨ (v = center ∧ u ∈ targets) <;> simp [h]

/-- Adjacency characterization of `applyPairCZ` on a list of pairwise-distinct unordered pairs of
distinct vertices. -/
theorem applyPairCZ_adj (G : SimpleGraph V) (pairs : List (V × V))
    (hdisj : ∀ p ∈ pairs, p.1 ≠ p.2)
    (hnod : (pairs.map fun p ↦ s(p.1, p.2)).Nodup) (u v : V) :
    (applyPairCZ G pairs).Adj u v ↔
      u ≠ v ∧ (G.Adj u v ↔ ¬ (∃ p ∈ pairs, (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1))) := by
  induction pairs using List.reverseRecOn with
  | nil =>
    simp only [applyPairCZ, List.foldl_nil, List.not_mem_nil, false_and, exists_false,
      not_false_eq_true, iff_true]
    exact ⟨fun h ↦ ⟨h.ne, h⟩, fun h ↦ h.2⟩
  | append_singleton L p ih =>
    rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append] at hnod
    have hdisjL : ∀ q ∈ L, q.1 ≠ q.2 := fun q hq ↦ hdisj q (List.mem_append_left [p] hq)
    have hstep : applyPairCZ G (L ++ [p]) = toggleEdge (applyPairCZ G L) p.1 p.2 := by
      simp [applyPairCZ]
    rw [hstep, toggleEdge_adj, ih hdisjL hnod.1]
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ne_eq, not_false_eq_true, true_and, List.mem_append, List.mem_singleton]
      have hnot_in : (¬ ∃ q ∈ L, (u = q.1 ∧ v = q.2) ∨ (u = q.2 ∧ v = q.1)) ↔
          s(u, v) ∉ L.map fun q ↦ s(q.1, q.2) := by
        simp only [List.mem_map, not_exists, not_and, Sym2.eq_iff]
        constructor <;> intro h q hq hpair <;> exact h q hq (by tauto)
      by_cases hup : (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1)
      · have hs : s(u, v) = s(p.1, p.2) := Sym2.eq_iff.mpr hup
        have hnotL : ¬ ∃ q ∈ L, (u = q.1 ∧ v = q.2) ∨ (u = q.2 ∧ v = q.1) := by
          rw [hnot_in, hs]
          intro hm
          exact hnod.2.2 s(p.1, p.2) hm s(p.1, p.2) (by simp) rfl
        have hex : ∃ q, (q ∈ L ∨ q = p) ∧ ((u = q.1 ∧ v = q.2) ∨ (u = q.2 ∧ v = q.1)) :=
          ⟨p, Or.inr rfl, hup⟩
        simp [hup, hnotL, hex]
      · have hex_iff : (∃ q, (q ∈ L ∨ q = p) ∧ ((u = q.1 ∧ v = q.2) ∨ (u = q.2 ∧ v = q.1))) ↔
            ∃ q ∈ L, (u = q.1 ∧ v = q.2) ∨ (u = q.2 ∧ v = q.1) := by
          constructor
          · rintro ⟨q, hq | rfl, hpq⟩
            · exact ⟨q, hq, hpq⟩
            · exact (hup hpq).elim
          · rintro ⟨q, hq, hpq⟩; exact ⟨q, Or.inl hq, hpq⟩
        simp [hup, hex_iff]

end Primitives

/-! ### Section 3: Single Subgraph Complementation Protocol and Edge Reset (`main.tex:96-140`) -/

section SingleSCAndReset

variable {ι : Type*}

/-- Network graph state on `Bool × ι`: `(false, i)` represents central-node qubit $a_i$ in $A$,
`(true, i)` represents end-node qubit $c_i$, with pre-shared Bell pairs $(a_i, c_i)$ and current
end-node graph `H` on `{c_i}` (`main.tex:104, 128`). -/
def bellNetworkGraph (H : SimpleGraph ι) : SimpleGraph (Bool × ι) where
  Adj u v :=
    (u.1 = true ∧ v.1 = true ∧ H.Adj u.2 v.2) ∨
    (u.1 = false ∧ v.1 = true ∧ u.2 = v.2) ∨
    (u.1 = true ∧ v.1 = false ∧ u.2 = v.2)
  symm := ⟨fun ⟨a, i⟩ ⟨b, j⟩ h ↦ by
    rcases h with ⟨rfl, rfl, hadj⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  loopless := ⟨fun ⟨a, i⟩ h ↦ by
    rcases h with ⟨_, _, hadj⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact hadj.ne rfl
    · exact Bool.false_ne_true (h1.symm.trans h2)
    · exact Bool.false_ne_true (h2.symm.trans h1)⟩

/-- Adjacency characterization of `bellNetworkGraph`. -/
theorem bellNetworkGraph_adj (H : SimpleGraph ι) (u v : Bool × ι) :
    (bellNetworkGraph H).Adj u v ↔
      (u.1 = true ∧ v.1 = true ∧ H.Adj u.2 v.2) ∨
      (u.1 = false ∧ v.1 = true ∧ u.2 = v.2) ∨
      (u.1 = true ∧ v.1 = false ∧ u.2 = v.2) := by
  unfold bellNetworkGraph; rfl

/-- Steps 1–3 of the subgraph complementation protocol (`main.tex:119-122`), parameterized by
pivot `r : ι` (playing the role of `a_0`) and remaining indices `S : List ι` (`i ≠ 0`):
1. `∀ i ∈ S, CZ(a_i, a_r)`
2. `∀ i ∈ S, LC(a_i)`
3. `∀ i ∈ S, CZ(a_i, a_r)` -/
def scSteps1To3 (G : SimpleGraph (Bool × ι)) (r : ι) (S : List ι) : SimpleGraph (Bool × ι) :=
  let G₁ := applyStarCZ G (false, r) (S.map fun i ↦ (false, i))
  let G₂ := applyLCList G₁ (S.map fun i ↦ (false, i))
  applyStarCZ G₂ (false, r) (S.map fun i ↦ (false, i))

/-- Full single subgraph complementation protocol (Steps 1–4, `main.tex:119-124`):
Steps 1–3 followed by `LC(a_r)`. -/
def singleSCProtocol (G : SimpleGraph (Bool × ι)) (r : ι) (S : List ι) : SimpleGraph (Bool × ι) :=
  localCompl (scSteps1To3 G r S) (false, r)

/-- Edge reset operation (`main.tex:128`): Steps 3, 2, 1 in reverse order (identical to
`scSteps1To3` since Step 1 = Step 3 and all `LC(a_i)` in Step 2 commute). -/
def edgeReset (G : SimpleGraph (Bool × ι)) (r : ι) (S : List ι) : SimpleGraph (Bool × ι) :=
  scSteps1To3 G r S

/-- Number of $CZ$ gates in `singleSCProtocol` for subset `{r} ∪ S` of size `k = S.length + 1`
(`main.tex:139`: `2 * (k - 1)`). -/
def singleSCCZCount (S : List ι) : ℕ :=
  2 * S.length

/-- Number of $LC$ gates in `singleSCProtocol` for subset `{r} ∪ S` of size `k = S.length + 1`
(`main.tex:139`: `k`). -/
def singleSCLCCount (S : List ι) : ℕ :=
  S.length + 1

/-- Core lemma for `scSteps1To3`: on any graph `G` where every `a_i` (`i ∈ S`) has neighborhood
`{(true, i)}` (no other incident edges) and `a_r` has no edges to `{a_i : i ∈ S}`, Steps 1–3
toggle **exact** edges `((false, r), (true, i))` for `i ∈ S`, leaving all other edges unchanged! -/
theorem scSteps1To3_adj (G : SimpleGraph (Bool × ι)) (r : ι) (S : List ι)
    (hnod : S.Nodup) (hrS : r ∉ S)
    (hnb : ∀ i ∈ S, ∀ x : Bool × ι, G.Adj (false, i) x ↔ x = (true, i))
    (u v : Bool × ι) :
    (scSteps1To3 G r S).Adj u v ↔
      u ≠ v ∧ (G.Adj u v ↔
        ¬ ((u = (false, r) ∧ ∃ i ∈ S, v = (true, i)) ∨
           (v = (false, r) ∧ ∃ i ∈ S, u = (true, i)))) := by
  have hmap_nod : (S.map fun i ↦ (false, i)).Nodup :=
    hnod.map fun _ _ h ↦ (Prod.mk.inj h).2
  have hr_not_map : (false, r) ∉ S.map fun i ↦ (false, i) := by
    simp [hrS]
  let G₁ := applyStarCZ G (false, r) (S.map fun i ↦ (false, i))
  -- Step 1: in `G₁`, every `(false, i)` (`i ∈ S`) has exact neighborhood `{(false, r), (true, i)}`.
  have hG₁_adj : ∀ x y : Bool × ι, G₁.Adj x y ↔
      x ≠ y ∧ (G.Adj x y ↔
        ¬ ((x = (false, r) ∧ ∃ i ∈ S, y = (false, i)) ∨
           (y = (false, r) ∧ ∃ i ∈ S, x = (false, i)))) := by
    intro x y
    rw [applyStarCZ_adj G (false, r) _ hmap_nod hr_not_map]
    simp only [List.mem_map, eq_comm (a := y), eq_comm (a := x)]
  -- Step 2: inductively apply `localCompl` over a prefix `L ⊆ S`: each `LC(false, i)` ONLY toggles
  -- `((false, r), (true, i))` because `N(false, i) = {(false, r), (true, i)}` stays invariant!
  have hstep2 : ∀ L : List ι, L.Nodup → (∀ i ∈ L, i ∈ S) → ∀ x y : Bool × ι,
      (applyLCList G₁ (L.map fun i ↦ (false, i))).Adj x y ↔
        x ≠ y ∧ (G₁.Adj x y ↔
          ¬ ((x = (false, r) ∧ ∃ i ∈ L, y = (true, i)) ∨
             (y = (false, r) ∧ ∃ i ∈ L, x = (true, i)))) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ _ x y
      simp only [List.map_nil, applyLCList, List.foldl_nil, List.not_mem_nil, false_and,
        exists_false, and_false, or_self, not_false_eq_true, iff_true]
      exact ⟨fun h ↦ ⟨h.ne, h⟩, fun h ↦ h.2⟩
    | append_singleton L i ih =>
      intro hLnod hLsub x y
      rw [List.nodup_append] at hLnod
      have hiS : i ∈ S := hLsub i (by simp)
      have hLsub' : ∀ j ∈ L, j ∈ S := fun j hj ↦ hLsub j (List.mem_append_left [i] hj)
      have hiL : i ∉ L := fun h ↦ hLnod.2.2 i h i (by simp) rfl
      have hir : i ≠ r := fun h ↦ hrS (h ▸ hiS)
      let K := applyLCList G₁ (L.map fun j ↦ (false, j))
      have hK_adj : ∀ a b, K.Adj a b ↔
          a ≠ b ∧ (G₁.Adj a b ↔
            ¬ ((a = (false, r) ∧ ∃ j ∈ L, b = (true, j)) ∨
               (b = (false, r) ∧ ∃ j ∈ L, a = (true, j)))) := ih hLnod.1 hLsub'
      -- Compute the exact neighborhood of `(false, i)` in `K`: `{(false, r), (true, i)}`!
      have hK_nb : ∀ z : Bool × ι, K.Adj (false, i) z ↔ z = (false, r) ∨ z = (true, i) := by
        intro z
        rw [hK_adj, hG₁_adj]
        have h1 : ¬ (((false, i) = (false, r) ∧ ∃ j ∈ L, z = (true, j)) ∨
            (z = (false, r) ∧ ∃ j ∈ L, (false, i) = (true, j))) := by
          simp [hir]
        simp only [h1, not_false_eq_true, iff_true]
        by_cases hzr : z = (false, r)
        · subst hzr
          have hGnot : ¬ G.Adj (false, i) (false, r) := by
            rw [hnb i hiS]; simp
          have hne : ((false, i) : Bool × ι) ≠ (false, r) := by simp [hir]
          simp [hne, hGnot, hiS]
        · have h2 : ¬ (((false, i) = (false, r) ∧ ∃ j ∈ S, z = (false, j)) ∨
              (z = (false, r) ∧ ∃ j ∈ S, (false, i) = (false, j))) := by
            simp [hir, hzr]
          rw [eq_false h2]
          simp only [not_false_eq_true, iff_true, hzr, false_or, hnb i hiS]
          constructor
          · exact fun h ↦ h.2.2
          · rintro rfl; simp
      have hstep : applyLCList G₁ ((L ++ [i]).map fun j ↦ (false, j)) =
          localCompl K (false, i) := by
        simp [K, applyLCList]
      rw [hstep, localCompl_adj, hK_nb, hK_nb, hK_adj]
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ne_eq, not_false_eq_true, true_and, List.mem_append, List.mem_singleton]
        have hpair_iff :
            ((x = (false, r) ∨ x = (true, i)) ∧ (y = (false, r) ∨ y = (true, i))) ↔
              ((x = (false, r) ∧ y = (true, i)) ∨ (y = (false, r) ∧ x = (true, i))) := by
          constructor
          · rintro ⟨rfl | rfl, rfl | rfl⟩
            · exact (hxy rfl).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (hxy rfl).elim
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto
        rw [hpair_iff]
        by_cases hxi : (x = (false, r) ∧ y = (true, i)) ∨ (y = (false, r) ∧ x = (true, i))
        · have hnotL : ¬ ((x = (false, r) ∧ ∃ j ∈ L, y = (true, j)) ∨
              (y = (false, r) ∧ ∃ j ∈ L, x = (true, j))) := by
            rcases hxi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hiL]
          have hin : (x = (false, r) ∧ ∃ j, (j ∈ L ∨ j = i) ∧ y = (true, j)) ∨
              (y = (false, r) ∧ ∃ j, (j ∈ L ∨ j = i) ∧ x = (true, j)) := by
            rcases hxi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left; exact ⟨rfl, i, Or.inr rfl, rfl⟩
            · right; exact ⟨rfl, i, Or.inr rfl, rfl⟩
          rw [eq_true hxi, eq_false hnotL, eq_true hin]
          simp
        · have heq_ex :
              ((x = (false, r) ∧ ∃ j, (j ∈ L ∨ j = i) ∧ y = (true, j)) ∨
               (y = (false, r) ∧ ∃ j, (j ∈ L ∨ j = i) ∧ x = (true, j))) ↔
              ((x = (false, r) ∧ ∃ j ∈ L, y = (true, j)) ∨
               (y = (false, r) ∧ ∃ j ∈ L, x = (true, j))) := by
            constructor
            · rintro (⟨rfl, j, hj | rfl, rfl⟩ | ⟨rfl, j, hj | rfl, rfl⟩)
              · exact Or.inl ⟨rfl, j, hj, rfl⟩
              · exact (hxi (Or.inl ⟨rfl, rfl⟩)).elim
              · exact Or.inr ⟨rfl, j, hj, rfl⟩
              · exact (hxi (Or.inr ⟨rfl, rfl⟩)).elim
            · rintro (⟨rfl, j, hj, rfl⟩ | ⟨rfl, j, hj, rfl⟩)
              · exact Or.inl ⟨rfl, j, Or.inl hj, rfl⟩
              · exact Or.inr ⟨rfl, j, Or.inl hj, rfl⟩
          rw [eq_false hxi, heq_ex]
          simp
  -- Step 3 cancels the star `((false, r), (false, i))` from Step 1!
  unfold scSteps1To3
  change (applyStarCZ (applyLCList G₁ (S.map fun i ↦ (false, i))) (false, r)
    (S.map fun i ↦ (false, i))).Adj u v ↔ _
  rw [applyStarCZ_adj _ _ _ hmap_nod hr_not_map, hstep2 S hnod (fun _ h ↦ h), hG₁_adj]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ne_eq, not_false_eq_true, true_and, List.mem_map]
    have h1 : ∀ b : Bool × ι, (∃ i ∈ S, (false, i) = b) ↔ (∃ i ∈ S, b = (false, i)) := fun _ ↦
      exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm
    simp only [h1]
    exact iff_not_cancel _ _ _

/-- **Section 3.1 Single Subgraph Complementation Protocol Correctness (`main.tex:118-125`)**:
Starting from `bellNetworkGraph H` with pivot `r : ι` and duplicate-free list `S` (`r ∉ S`),
Steps 1–4 transform the network so that:
- end nodes `{c_i}` carry `subgraphCompl H {i | i = r ∨ i ∈ S}`,
- pivot qubit `a_r` is connected to `{c_i : i = r ∨ i ∈ S}`,
- every other central qubit `a_i` (`i ≠ r`) remains connected solely to `c_i`. -/
theorem singleSCProtocol_adj (H : SimpleGraph ι) (r : ι) (S : List ι)
    (hnod : S.Nodup) (hrS : r ∉ S) (u v : Bool × ι) :
    (singleSCProtocol (bellNetworkGraph H) r S).Adj u v ↔
      (u.1 = true ∧ v.1 = true ∧ (subgraphCompl H { i | i = r ∨ i ∈ S }).Adj u.2 v.2) ∨
      (u = (false, r) ∧ v.1 = true ∧ (v.2 = r ∨ v.2 ∈ S)) ∨
      (v = (false, r) ∧ u.1 = true ∧ (u.2 = r ∨ u.2 ∈ S)) ∨
      (u.1 = false ∧ u.2 ≠ r ∧ v = (true, u.2)) ∨
      (v.1 = false ∧ v.2 ≠ r ∧ u = (true, v.2)) := by
  have hnb : ∀ i ∈ S, ∀ x : Bool × ι, (bellNetworkGraph H).Adj (false, i) x ↔ x = (true, i) := by
    intro i _ ⟨b, j⟩
    rw [bellNetworkGraph_adj]
    cases b <;> simp [eq_comm]
  have h13 := scSteps1To3_adj (bellNetworkGraph H) r S hnod hrS hnb
  have hnb_r : ∀ x : Bool × ι, (scSteps1To3 (bellNetworkGraph H) r S).Adj (false, r) x ↔
      x.1 = true ∧ (x.2 = r ∨ x.2 ∈ S) := by
    intro ⟨b, j⟩
    rw [h13, bellNetworkGraph_adj]
    cases b
    · simp
    · by_cases hjr : j = r
      · subst hjr; simp [hrS]
      · simp [hjr, Ne.symm hjr]
  unfold singleSCProtocol
  rw [localCompl_adj, hnb_r, hnb_r, h13, bellNetworkGraph_adj]
  rcases u with ⟨bu, iu⟩; rcases v with ⟨bv, iv⟩
  cases bu <;> cases bv
  · simp
  · by_cases hi : iu = r
    · subst hi
      by_cases hiv : iv = iu
      · subst hiv; simp [hrS]
      · simp [hiv, Ne.symm hiv]
    · simpa [hi] using eq_comm (a := iu) (b := iv)
  · by_cases hi : iv = r
    · subst hi
      by_cases hiu : iu = iv
      · subst hiu; simp [hrS]
      · simp [hiu, Ne.symm hiu]
    · simp [hi]
  · simp [subgraphCompl_adj]
    tauto

/-- **Section 3.1 Clique Distribution Corollary (`main.tex:106-125`, Fig. 1)**:
Starting from pre-shared Bell pairs (`bellNetworkGraph ⊥`) on `k - 1` end nodes, running
`singleSCProtocol` on all `k - 1` nodes and measuring out `{a_i : i ≠ r}` leaves a **$k$-clique**
(`⊤`) on `{a_r} ∪ {c_i}`. -/
theorem singleSCProtocol_clique (r : ι) (S : List ι) (hnod : S.Nodup) (hrS : r ∉ S)
    (hall : ∀ i : ι, i = r ∨ i ∈ S) :
    (singleSCProtocol (bellNetworkGraph (⊥ : SimpleGraph ι)) r S).induce
        { x : Bool × ι | x = (false, r) ∨ x.1 = true } = ⊤ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  change (singleSCProtocol (bellNetworkGraph ⊥) r S).Adj u v ↔
    (⟨u, hu⟩ : { x : Bool × ι // _ }) ≠ ⟨v, hv⟩
  rw [singleSCProtocol_adj ⊥ r S hnod hrS]
  have hne_iff : ((⟨u, hu⟩ : { x : Bool × ι // _ }) ≠ ⟨v, hv⟩) ↔ u ≠ v := by
    constructor
    · intro h heq; exact h (Subtype.ext heq)
    · intro h heq; exact h (congrArg Subtype.val heq)
  rw [hne_iff]
  clear hne_iff
  rcases u with ⟨bu, iu⟩; rcases v with ⟨bv, iv⟩
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · rw [hu, hv]; simp
  · simp only [Prod.mk.injEq] at hu
    rcases hu with ⟨rfl, rfl⟩
    subst hv
    simp [hall iv]
  · simp only [Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, rfl⟩
    subst hu
    simp [hall iu]
  · subst hu; subst hv
    simp [subgraphCompl_adj, hall iu, hall iv]

/-- **Section 3.2 Edge Reset Correctness (`main.tex:128`, Fig. 2)**:
Applying `edgeReset` immediately after `singleSCProtocol` restores every Bell pair $(a_i, c_i)$
while leaving `subgraphCompl H {i | i = r ∨ i ∈ S}` on the end-node qubits `{c_i}`. -/
theorem edgeReset_singleSCProtocol (H : SimpleGraph ι) (r : ι) (S : List ι)
    (hnod : S.Nodup) (hrS : r ∉ S) :
    edgeReset (singleSCProtocol (bellNetworkGraph H) r S) r S =
      bellNetworkGraph (subgraphCompl H { i | i = r ∨ i ∈ S }) := by
  have hnb : ∀ i ∈ S, ∀ x : Bool × ι,
      (singleSCProtocol (bellNetworkGraph H) r S).Adj (false, i) x ↔ x = (true, i) := by
    intro i hiS ⟨b, j⟩
    have hir : i ≠ r := fun h ↦ hrS (h ▸ hiS)
    rw [singleSCProtocol_adj H r S hnod hrS]
    cases b <;> simp [hir, hir.symm, eq_comm]
  ext ⟨bu, iu⟩ ⟨bv, iv⟩
  unfold edgeReset
  rw [scSteps1To3_adj _ r S hnod hrS hnb, singleSCProtocol_adj H r S hnod hrS,
    bellNetworkGraph_adj]
  cases bu <;> cases bv
  · simp
  · by_cases hi : iu = r
    · subst hi
      by_cases hiv : iv = iu
      · subst hiv; simp [hrS]
      · simp [hiv, Ne.symm hiv]
    · simpa [hi] using eq_comm (a := iv) (b := iu)
  · by_cases hi : iv = r
    · subst hi
      by_cases hiu : iu = iv
      · subst hiu; simp [hrS]
      · simp [hiu, Ne.symm hiu]
    · simp [hi]
  · simp only [ne_eq, Prod.mk.injEq, true_and, Bool.true_eq_false, false_and, or_false,
      not_false_eq_true, iff_true]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

/-- One complete `(singleSCProtocol + edgeReset)` step on a finite subset `A : Finset ι`.
When `A` is empty, it is the identity; when `A` is nonempty, it picks any pivot `r ∈ A` and runs
`singleSCProtocol` followed by `edgeReset`. -/
noncomputable def fullSCStep [DecidableEq ι] (G : SimpleGraph (Bool × ι)) (A : Finset ι) :
    SimpleGraph (Bool × ι) :=
  if h : A.Nonempty then
    let r := h.choose
    edgeReset (singleSCProtocol G r (A.erase r).toList) r (A.erase r).toList
  else G

/-- `fullSCStep` maps `bellNetworkGraph H` to `bellNetworkGraph (subgraphCompl H A)`. -/
theorem fullSCStep_bellNetworkGraph [DecidableEq ι] (H : SimpleGraph ι) (A : Finset ι) :
    fullSCStep (bellNetworkGraph H) A = bellNetworkGraph (subgraphCompl H (A : Set ι)) := by
  unfold fullSCStep
  by_cases h : A.Nonempty
  · simp only [h, ↓reduceDIte]
    rw [edgeReset_singleSCProtocol H h.choose (A.erase h.choose).toList
      (Finset.nodup_toList _) (by simp)]
    congr 2
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_toList, Finset.mem_erase, Finset.mem_coe]
    constructor
    · rintro (rfl | ⟨_, hi⟩)
      · exact h.choose_spec
      · exact hi
    · intro hi
      by_cases heq : i = h.choose
      · exact Or.inl heq
      · exact Or.inr ⟨heq, hi⟩
  · simp only [h, ↓reduceDIte]
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp

/-- Final edge selection (`main.tex:130`): performs Step 1 (`∀ i ∈ S, CZ(a_i, a_r)`) followed by
Step 2 (`∀ i ∈ S, LC(a_i)`), adding edges `(a_r, c_i)` for all `i ∈ S`, before $Z$-measuring out
the remaining central qubits `{a_i : i ≠ r}`. -/
def finalEdgeSelect (G : SimpleGraph (Bool × ι)) (r : ι) (S : List ι) : SimpleGraph (Bool × ι) :=
  let G₁ := applyStarCZ G (false, r) (S.map fun i ↦ (false, i))
  applyLCList G₁ (S.map fun i ↦ (false, i))

/-- **Section 3.2 Arbitrary Graph-State Distribution Correctness (`main.tex:128-130`)**:
For any target graph `G : SimpleGraph (Option ι)` (where `none` is the central node $A$ and
`some i` are the `n - 1` end nodes) such that `none` has at least one neighbor `r : ι`, running
`fullSCStep` over any SC system `L` for the end-node subgraph `H` starting from `n - 1` Bell
pairs (`bellNetworkGraph ⊥`), followed by `finalEdgeSelect` for `N_G(none) \ {r}` and
$Z$-measurement of `{a_i : i ≠ r}`, produces a graph isomorphic to `G` on
`{(false, r)} ∪ {(true, i) : i ∈ ι}`. -/
theorem distributeGraph_correct [Fintype ι] [DecidableEq ι] (G : SimpleGraph (Option ι))
    [DecidableRel G.Adj] (L : List (Finset ι)) (hL : L.Nodup)
    (hsys : IsSCSystem (G.comap Option.some) L.toFinset)
    (r : ι) (hr : G.Adj none (some r)) :
    let net₁ := L.foldl fullSCStep (bellNetworkGraph (⊥ : SimpleGraph ι))
    let rest := ((Finset.univ.filter fun i : ι ↦ G.Adj none (some i)).erase r).toList
    let net₂ := finalEdgeSelect net₁ r rest
    let e : Option ι ≃ { x : Bool × ι // x = (false, r) ∨ x.1 = true } :=
      { toFun := fun o ↦ match o with
          | none => ⟨(false, r), Or.inl rfl⟩
          | some i => ⟨(true, i), Or.inr rfl⟩
        invFun := fun x ↦ if x.1.1 = false then none else some x.1.2
        left_inv := fun o ↦ by cases o <;> rfl
        right_inv := fun ⟨⟨b, i⟩, h⟩ ↦ by
          cases b
          · rcases h with h | h
            · simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; rfl
            · simp at h
          · rfl }
    ∀ u v : Option ι, (net₂.induce { x : Bool × ι | x = (false, r) ∨ x.1 = true }).Adj
      (e u) (e v) ↔ G.Adj u v := by
  intro net₁ rest net₂ e u v
  have hfold_step : ∀ (M : List (Finset ι)) (H : SimpleGraph ι),
      M.foldl fullSCStep (bellNetworkGraph H) =
        bellNetworkGraph (M.foldl (fun K (A : Finset ι) ↦ subgraphCompl K (SetLike.coe A)) H) := by
    intro M
    induction M using List.reverseRecOn with
    | nil => intro H; rfl
    | append_singleton M A ih =>
      intro H
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ih H, fullSCStep_bellNetworkGraph]
  have hnet₁ : net₁ = bellNetworkGraph (G.comap Option.some) := by
    change L.foldl fullSCStep (bellNetworkGraph ⊥) = _
    rw [hfold_step, foldl_subgraphCompl_eq_scSystemGraph L hL, isSCSystem_iff.mp hsys]
  -- On vertices `{(false, r)} ∪ {(true, i)}`, `finalEdgeSelect` agrees with `scSteps1To3` because
  -- Step 3 only touches edges `((false, r), (false, i))` (`i ≠ r`), none of which lie in this set!
  have hrest_nod : rest.Nodup := Finset.nodup_toList _
  have hr_not : r ∉ rest := by simp [rest]
  have hmap_nod : (rest.map fun i ↦ (false, i)).Nodup :=
    hrest_nod.map fun _ _ h ↦ (Prod.mk.inj h).2
  have hr_not_map : (false, r) ∉ rest.map fun i ↦ (false, i) := by simp [hr_not]
  have hnb : ∀ i ∈ rest, ∀ x : Bool × ι,
      (bellNetworkGraph (G.comap Option.some)).Adj (false, i) x ↔ x = (true, i) := by
    intro i _ ⟨b, j⟩; rw [bellNetworkGraph_adj]; cases b <;> simp [eq_comm]
  have hstep3_rel : scSteps1To3 net₁ r rest =
      applyStarCZ net₂ (false, r) (rest.map fun i ↦ (false, i)) := rfl
  have heq_on : ∀ a b : Bool × ι, (a = (false, r) ∨ a.1 = true) → (b = (false, r) ∨ b.1 = true) →
      (net₂.Adj a b ↔ (scSteps1To3 net₁ r rest).Adj a b) := by
    intro a b ha hb
    rw [hstep3_rel, applyStarCZ_adj net₂ (false, r) _ hmap_nod hr_not_map]
    have hnot_star : ¬ ((a = (false, r) ∧ b ∈ rest.map fun i ↦ (false, i)) ∨
        (b = (false, r) ∧ a ∈ rest.map fun i ↦ (false, i))) := by
      rintro (⟨_, h⟩ | ⟨_, h⟩)
      · rcases List.mem_map.mp h with ⟨i, hi, rfl⟩
        rcases hb with hbr | hbt
        · exact hr_not ((Prod.mk.inj hbr).2 ▸ hi)
        · simp at hbt
      · rcases List.mem_map.mp h with ⟨i, hi, rfl⟩
        rcases ha with har | hat
        · exact hr_not ((Prod.mk.inj har).2 ▸ hi)
        · simp at hat
    simp only [hnot_star, not_false_eq_true, iff_true]
    exact ⟨fun h ↦ ⟨h.ne, h⟩, fun h ↦ h.2⟩
  change net₂.Adj (e u).1 (e v).1 ↔ G.Adj u v
  rw [heq_on (e u).1 (e v).1 (e u).2 (e v).2, hnet₁,
    scSteps1To3_adj (bellNetworkGraph (G.comap Option.some)) r rest hrest_nod hr_not hnb,
    bellNetworkGraph_adj]
  cases u with
  | none =>
    cases v with
    | none => simp
    | some j =>
      simp only [e, Equiv.coe_fn_mk, rest, Finset.mem_toList, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases hjr : j = r
      · subst hjr; simp [hr]
      · simp [hjr, Ne.symm hjr]
  | some i =>
    cases v with
    | none =>
      simp only [e, Equiv.coe_fn_mk, rest, Finset.mem_toList, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases hir : i = r
      · subst hir; simp [hr.symm]
      · simp [hir, SimpleGraph.adj_comm]
    | some j =>
      simp only [e, Equiv.coe_fn_mk, ne_eq, Prod.mk.injEq, true_and, Bool.true_eq_false,
        false_and, or_false, not_false_eq_true, iff_true, SimpleGraph.comap_adj]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ h.ne (congrArg Option.some heq), h⟩⟩

end SingleSCAndReset

/-! ### Section 6: Log-Depth GHZ Doubling and Parallelized SC Protocol (`main.tex:234-278`) -/

section Parallelization

variable {V : Type*}

/-- One doubling round (`main.tex:240-244`, 3 parallel depth steps):
1. `∀ (p, t) ∈ pairs, CZ(p, t)` (depth 1)
2. `∀ (p, t) ∈ pairs, LC(p)` (depth 1)
3. `∀ (p, t) ∈ pairs, CZ(p, t)` (depth 1) -/
def ghzDoublingStep (G : SimpleGraph V) (pairs : List (V × V)) : SimpleGraph V :=
  let G₁ := applyPairCZ G pairs
  let G₂ := applyLCList G₁ (pairs.map Prod.fst)
  applyPairCZ G₂ pairs

/-- **Section 6.1 Doubling Protocol Correctness (`main.tex:240-245`)**:
Given a center `q₀` and a list of disjoint pairs `(p_j, t_j)` where each `p_j` is a degree-1 star
leaf attached solely to `q₀` (`N_G(p_j) = {q₀}`), all `p_j` are distinct, all `t_j` are distinct
and disjoint from `{q₀} ∪ {p_j}`, the 3-step doubling protocol `ghzDoublingStep` is **exact**
equivalent to toggling all edges `(q₀, t_j)` (i.e. `applyStarCZ G q₀ (pairs.map Prod.snd)`),
leaving every other edge in `G` completely unchanged! -/
theorem ghzDoublingStep_correct (G : SimpleGraph V) (q₀ : V) (pairs : List (V × V))
    (hp_nod : (pairs.map Prod.fst).Nodup)
    (ht_nod : (pairs.map Prod.snd).Nodup)
    (hdisj_pt : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ≠ q.2)
    (ht_ne_q₀ : ∀ p ∈ pairs, p.2 ≠ q₀)
    (hleaf : ∀ p ∈ pairs, ∀ x : V, G.Adj p.1 x ↔ x = q₀) :
    ghzDoublingStep G pairs = applyStarCZ G q₀ (pairs.map Prod.snd) := by
  have hpair_nod : (pairs.map fun p ↦ s(p.1, p.2)).Nodup := by
    induction pairs with
    | nil => simp
    | cons p L ih =>
      rw [List.map_cons, List.nodup_cons] at hp_nod ⊢
      refine ⟨?_, ih hp_nod.2 (List.nodup_cons.mp ht_nod).2
        (fun a ha b hb ↦ hdisj_pt a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        (fun a ha ↦ ht_ne_q₀ a (List.mem_cons_of_mem _ ha))
        (fun a ha ↦ hleaf a (List.mem_cons_of_mem _ ha))⟩
      rw [List.mem_map]
      rintro ⟨q, hqL, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hp_nod.1 (List.mem_map.mpr ⟨q, hqL, h1⟩)
      · exact hdisj_pt q (List.mem_cons_of_mem _ hqL) p (List.mem_cons_self ..) h1
  have hp_ne_t : ∀ p ∈ pairs, p.1 ≠ p.2 := fun p hp ↦ hdisj_pt p hp p hp
  have hp_ne_q₀ : ∀ p ∈ pairs, p.1 ≠ q₀ := fun p hp h ↦
    (G.loopless.irrefl q₀) ((hleaf p hp q₀).mpr rfl |> fun ha ↦ h ▸ ha)
  let G₁ := applyPairCZ G pairs
  have hG₁_adj := applyPairCZ_adj G pairs hp_ne_t hpair_nod
  -- Step 2: inductively apply `LC(p.1)` along any prefix `L` of `pairs`.
  have hstep2 : ∀ L : List (V × V),
      (L.map Prod.fst).Nodup → (∀ p ∈ L, p ∈ pairs) → ∀ x y : V,
      (applyLCList G₁ (L.map Prod.fst)).Adj x y ↔
        x ≠ y ∧ (G₁.Adj x y ↔
          ¬ ((x = q₀ ∧ y ∈ L.map Prod.snd) ∨ (y = q₀ ∧ x ∈ L.map Prod.snd))) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ _ x y
      simp only [List.map_nil, applyLCList, List.foldl_nil, List.not_mem_nil, and_false, or_self,
        not_false_eq_true, iff_true]
      exact ⟨fun h ↦ ⟨h.ne, h⟩, fun h ↦ h.2⟩
    | append_singleton L p ih =>
      intro hLnod hLsub x y
      rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append] at hLnod
      have hpP : p ∈ pairs := hLsub p (by simp)
      have hLsub' : ∀ q ∈ L, q ∈ pairs := fun q hq ↦ hLsub q (List.mem_append_left [p] hq)
      let K := applyLCList G₁ (L.map Prod.fst)
      have hK_adj := ih hLnod.1 hLsub'
      -- Exact neighborhood of `p.1` in `K` is `{q₀, p.2}`!
      have hK_nb : ∀ z : V, K.Adj p.1 z ↔ z = q₀ ∨ z = p.2 := by
        intro z
        rw [hK_adj, hG₁_adj]
        have hnot1 : ¬ ((p.1 = q₀ ∧ z ∈ L.map Prod.snd) ∨ (z = q₀ ∧ p.1 ∈ L.map Prod.snd)) := by
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact hp_ne_q₀ p hpP h1
          · rcases List.mem_map.mp h2 with ⟨q, hqL, hqp⟩
            exact hdisj_pt p hpP q (hLsub' q hqL) hqp.symm
        simp only [hnot1, not_false_eq_true, iff_true]
        have hpair_z : (∃ q ∈ pairs, (p.1 = q.1 ∧ z = q.2) ∨ (p.1 = q.2 ∧ z = q.1)) ↔ z = p.2 := by
          constructor
          · rintro ⟨q, hqP, ⟨h1, rfl⟩ | ⟨h1, _⟩⟩
            · -- Since `(pairs.map Prod.fst).Nodup` and `p.1 = q.1`, we must have `q = p`!
              have hqp : q = p := by
                have hmem_pair : ∀ (M : List (V × V)), (M.map Prod.fst).Nodup →
                    ∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b := by
                  intro M
                  induction M with
                  | nil => intro _ _ ha; simp at ha
                  | cons c M ihM =>
                    intro hMn a ha b hb hab
                    rw [List.map_cons, List.nodup_cons] at hMn
                    rcases List.mem_cons.mp ha with rfl | ha' <;>
                      rcases List.mem_cons.mp hb with rfl | hb'
                    · rfl
                    · exact (hMn.1 (List.mem_map.mpr ⟨b, hb', hab.symm⟩)).elim
                    · exact (hMn.1 (List.mem_map.mpr ⟨a, ha', hab⟩)).elim
                    · exact ihM hMn.2 a ha' b hb' hab
                exact hmem_pair pairs hp_nod q hqP p hpP h1.symm
              rw [hqp]
            · exact (hdisj_pt p hpP q hqP h1).elim
          · rintro rfl; exact ⟨p, hpP, Or.inl ⟨rfl, rfl⟩⟩
        rw [hpair_z, hleaf p hpP z]
        by_cases hz2 : z = p.2
        · subst hz2
          simp [hp_ne_t p hpP, (ht_ne_q₀ p hpP)]
        · by_cases hzq : z = q₀
          · subst hzq; simp [hp_ne_q₀ p hpP, hz2]
          · simp [hz2, hzq]
      have hstep : applyLCList G₁ ((L ++ [p]).map Prod.fst) = localCompl K p.1 := by
        simp [K, applyLCList]
      rw [hstep, localCompl_adj, hK_nb, hK_nb, hK_adj]
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ne_eq, not_false_eq_true, true_and, List.map_append, List.map_cons,
          List.map_nil, List.mem_append, List.mem_singleton]
        have hpair_iff : ((x = q₀ ∨ x = p.2) ∧ (y = q₀ ∨ y = p.2)) ↔
            ((x = q₀ ∧ y = p.2) ∨ (y = q₀ ∧ x = p.2)) := by
          constructor
          · rintro ⟨rfl | rfl, rfl | rfl⟩
            · exact (hxy rfl).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (hxy rfl).elim
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto
        rw [hpair_iff]
        -- `p.2 ∉ L.map Prod.snd` by `ht_nod` and `p.1 ∉ L.map Prod.fst`.
        have hp2_notL : p.2 ∉ L.map Prod.snd := by
          intro hmem
          rcases List.mem_map.mp hmem with ⟨q, hqL, hq2⟩
          have hqp : q = p := by
            have hmem_snd : ∀ (M : List (V × V)), (M.map Prod.snd).Nodup →
                ∀ a ∈ M, ∀ b ∈ M, a.2 = b.2 → a = b := by
              intro M
              induction M with
              | nil => intro _ _ ha; simp at ha
              | cons c M ihM =>
                intro hMn a ha b hb hab
                rw [List.map_cons, List.nodup_cons] at hMn
                rcases List.mem_cons.mp ha with rfl | ha' <;>
                  rcases List.mem_cons.mp hb with rfl | hb'
                · rfl
                · exact (hMn.1 (List.mem_map.mpr ⟨b, hb', hab.symm⟩)).elim
                · exact (hMn.1 (List.mem_map.mpr ⟨a, ha', hab⟩)).elim
                · exact ihM hMn.2 a ha' b hb' hab
            exact hmem_snd pairs ht_nod q (hLsub' q hqL) p hpP hq2
          subst hqp
          exact hLnod.2.2 q.1 (List.mem_map.mpr ⟨q, hqL, rfl⟩) q.1 (by simp) rfl
        by_cases hxp : (x = q₀ ∧ y = p.2) ∨ (y = q₀ ∧ x = p.2)
        · rcases hxp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hp2_notL, ht_ne_q₀ p hpP]
          · simp [hp2_notL, ht_ne_q₀ p hpP, (ht_ne_q₀ p hpP).symm]
        · have heq : ((x = q₀ ∧ (y ∈ L.map Prod.snd ∨ y = p.2)) ∨
              (y = q₀ ∧ (x ∈ L.map Prod.snd ∨ x = p.2))) ↔
              ((x = q₀ ∧ y ∈ L.map Prod.snd) ∨ (y = q₀ ∧ x ∈ L.map Prod.snd)) := by
            constructor
            · rintro (⟨rfl, h | rfl⟩ | ⟨rfl, h | rfl⟩)
              · exact Or.inl ⟨rfl, h⟩
              · exact (hxp (Or.inl ⟨rfl, rfl⟩)).elim
              · exact Or.inr ⟨rfl, h⟩
              · exact (hxp (Or.inr ⟨rfl, rfl⟩)).elim
            · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
              · exact Or.inl ⟨rfl, Or.inl h⟩
              · exact Or.inr ⟨rfl, Or.inl h⟩
          rw [eq_false hxp, heq]
          simp
  have hq0_not_t : q₀ ∉ pairs.map Prod.snd := by
    rw [List.mem_map]; rintro ⟨p, hp, h⟩; exact ht_ne_q₀ p hp h
  ext u v
  unfold ghzDoublingStep
  rw [applyPairCZ_adj _ pairs hp_ne_t hpair_nod, hstep2 pairs hp_nod (fun _ h ↦ h), hG₁_adj,
    applyStarCZ_adj G q₀ (pairs.map Prod.snd) ht_nod hq0_not_t]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ne_eq, not_false_eq_true, true_and]
    exact iff_not_cancel _ _ _

/-- Depth bound for log-depth $k$-qubit star creation (`main.tex:245, 261`): starting from
`1` edge (`c = 1` leaf, depth `1`), `r` doubling rounds yield `2 ^ r` star leaves in depth
`1 + 3 * r`, so `k` qubits (`k - 1` leaves) require `≤ 1 + 3 * Nat.clog 2 (k - 1)` parallel
depth steps. -/
def logDepthStarDepth (k : ℕ) : ℕ :=
  1 + 3 * Nat.clog 2 (k - 1)

/-- Number of doubling rounds `Nat.clog 2 (k - 1)` suffices to reach `≥ k - 1` star leaves
(`main.tex:245`). -/
private theorem logDepthStar_reaches_leaves (k : ℕ) :
    k - 1 ≤ 2 ^ Nat.clog 2 (k - 1) :=
  Nat.le_pow_clog (by omega) (k - 1)

/-- Explicit log-depth upper bound on `logDepthStarDepth k` for `k ≥ 2` (`main.tex:245, 261`). -/
theorem logDepthStarDepth_le_real {k : ℕ} (hk : 2 ≤ k) :
    (logDepthStarDepth k : ℝ) ≤ 3 * Real.logb 2 (k : ℝ) + 4 := by
  unfold logDepthStarDepth
  have hclog : (Nat.clog 2 (k - 1) : ℝ) ≤ Real.logb 2 (k : ℝ) + 1 := by
    by_cases hk2 : k = 2
    · subst hk2
      have h0 : Nat.clog 2 (2 - 1) = 0 := by decide
      rw [h0]
      simp only [Nat.cast_zero, Nat.cast_ofNat]
      rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    · have hk1 : 1 < k - 1 := by omega
      have hpos : 0 < Nat.clog 2 (k - 1) := Nat.clog_pos (by omega) hk1
      have hlt : 2 ^ (Nat.clog 2 (k - 1) - 1) < k - 1 :=
        Nat.pow_pred_clog_lt_self 2 hk1
      have hle_k : ((2 : ℝ) ^ (Nat.clog 2 (k - 1) - 1)) ≤ (k : ℝ) := by
        have : 2 ^ (Nat.clog 2 (k - 1) - 1) ≤ k := by omega
        exact_mod_cast this
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle_k
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
      have hcast : ((Nat.clog 2 (k - 1) - 1 : ℕ) : ℝ) = (Nat.clog 2 (k - 1) : ℝ) - 1 := by
        rw [Nat.cast_sub hpos]; simp
      linarith
  push_cast
  linarith

/-- **Section 6.2 Batched Parallel Star Toggle (`main.tex:259-265`)**:
Iterating `ghzDoublingStep` over batches of size `≤ k - 1` using the inner star
`{q₀, q₁, ..., q_{k-1}}` toggles every outer edge `(q₀, a)` for `a ∈ targets` in
`3 * batches.length` parallel depth steps. -/
theorem parallelBatchedStarToggle_correct (G : SimpleGraph V) (q₀ : V)
    (aux : List V) (haux_nod : aux.Nodup)
    (batches : List (List V))
    (hbatch_len : ∀ b ∈ batches, b.length ≤ aux.length)
    (hbatch_nod : batches.flatten.Nodup)
    (hdisj_aux : ∀ a ∈ aux, ∀ t ∈ batches.flatten, a ≠ t)
    (ht_ne_q₀ : ∀ t ∈ batches.flatten, t ≠ q₀)
    (hleaf : ∀ a ∈ aux, ∀ x : V, G.Adj a x ↔ x = q₀) :
    batches.foldl (fun K b ↦ ghzDoublingStep K (aux.zip b)) G =
      applyStarCZ G q₀ batches.flatten := by
  induction batches using List.reverseRecOn with
  | nil => simp [applyStarCZ]
  | append_singleton B b ih =>
    rw [List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hbatch_nod hdisj_aux ht_ne_q₀ ⊢
    rw [List.nodup_append] at hbatch_nod
    have hBlen : ∀ c ∈ B, c.length ≤ aux.length := fun c hc ↦
      hbatch_len c (List.mem_append_left [b] hc)
    have hblen : b.length ≤ aux.length := hbatch_len b (by simp)
    have hdisjB : ∀ a ∈ aux, ∀ t ∈ B.flatten, a ≠ t := fun a ha t ht ↦
      hdisj_aux a ha t (List.mem_append_left b ht)
    have htB : ∀ t ∈ B.flatten, t ≠ q₀ := fun t ht ↦ ht_ne_q₀ t (List.mem_append_left b ht)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hBlen hbatch_nod.1 hdisjB htB]
    have hzip_fst : (aux.zip b).map Prod.fst = aux.take b.length := by
      refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
      · simp [hblen]
      · simp
    have hzip_snd : (aux.zip b).map Prod.snd = b := by
      rw [List.map_snd_zip hblen]
    have hleaf_cur : ∀ p ∈ aux.zip b, ∀ x : V,
        (applyStarCZ G q₀ B.flatten).Adj p.1 x ↔ x = q₀ := by
      intro p hp x
      have hp_aux : p.1 ∈ aux := List.of_mem_zip hp |>.1
      have hq0_notB : q₀ ∉ B.flatten := fun h ↦ htB q₀ h rfl
      rw [applyStarCZ_adj G q₀ B.flatten hbatch_nod.1 hq0_notB]
      have hp_notB : p.1 ∉ B.flatten := fun h ↦ hdisjB p.1 hp_aux p.1 h rfl
      have hp_ne_q0 : p.1 ≠ q₀ := fun h ↦
        (G.loopless.irrefl q₀) ((hleaf p.1 hp_aux q₀).mpr rfl |> fun ha ↦ h ▸ ha)
      have hnot : ¬ ((p.1 = q₀ ∧ x ∈ B.flatten) ∨ (x = q₀ ∧ p.1 ∈ B.flatten)) := by
        simp [hp_ne_q0, hp_notB]
      simp only [hnot, not_false_eq_true, iff_true, hleaf p.1 hp_aux]
      constructor
      · exact fun h ↦ h.2
      · rintro rfl; exact ⟨hp_ne_q0, rfl⟩
    rw [ghzDoublingStep_correct _ q₀ (aux.zip b)
      (by rw [hzip_fst]; exact haux_nod.take)
      (by rw [hzip_snd]; exact hbatch_nod.2.1)
      (fun p hp q hq ↦ hdisj_aux p.1 (List.of_mem_zip hp).1 q.2
        (List.mem_append_right _ (List.of_mem_zip hq).2))
      (fun p hp ↦ ht_ne_q₀ p.2 (List.mem_append_right _ (List.of_mem_zip hp).2))
      hleaf_cur, hzip_snd]
    simp [applyStarCZ, List.foldl_append]

/-- **Section 6.2 Full Parallelized SC Protocol Correctness (`main.tex:259-267`)**:
Using `q₀` as the auxiliary star center (replacing `a₀` in Step 4 by `LC(q₀)` per `main.tex:267`),
toggling the star `{(q₀, a_i) : i ∈ S}` → `∀ i ∈ S, LC(a_i)` → toggling `{(q₀, a_i) : i ∈ S}` →
`LC(q₀)` → edge reset (toggling `{(q₀, a_i)}`, `∀ i ∈ S, LC(a_i)`, toggling `{(q₀, a_i)}`)
performs `subgraphCompl H S` on the end-node qubits `{c_i}` while preserving every Bell pair
`(a_i, c_i)` and leaving `q₀` completely disentangled! -/
theorem parallelSCProtocol_correct {ι : Type*} (H : SimpleGraph ι) (S : List ι) (hnod : S.Nodup) :
    -- Embed `bellNetworkGraph H` into `Option (Bool × ι)` where `none` is the auxiliary center `q₀`
    -- (isolated before and after) and `some (false, i)` / `some (true, i)` are `a_i` / `c_i`.
    let embed (K : SimpleGraph ι) : SimpleGraph (Option (Bool × ι)) :=
      { Adj := fun u v ↦ match u, v with
          | some x, some y => (bellNetworkGraph K).Adj x y
          | _, _ => False
        symm := ⟨fun u v h ↦ by
          cases u <;> cases v
          · exact h
          · exact h
          · exact h
          · exact h.symm⟩
        loopless := ⟨fun u h ↦ by
          cases u
          · exact h
          · exact h.ne rfl⟩ }
    let half (G : SimpleGraph (Option (Bool × ι))) : SimpleGraph (Option (Bool × ι)) :=
      let G₁ := applyStarCZ G none (S.map fun i ↦ some (false, i))
      let G₂ := applyLCList G₁ (S.map fun i ↦ some (false, i))
      applyStarCZ G₂ none (S.map fun i ↦ some (false, i))
    half (localCompl (half (embed H)) none) = embed (subgraphCompl H { i | i ∈ S }) := by
  intro embed half
  have hmap_nod : (S.map fun i ↦ (some (false, i) : Option (Bool × ι))).Nodup :=
    hnod.map fun _ _ h ↦ (Prod.mk.inj (Option.some.inj h)).2
  have hnone_not : (none : Option (Bool × ι)) ∉ S.map fun i ↦ some (false, i) := by simp
  -- Prove the general `half` characterization whenever every `some (false, i)` (`i ∈ S`) has
  -- neighborhood `{some (true, i)}`.
  have hhalf : ∀ G : SimpleGraph (Option (Bool × ι)),
      (∀ i ∈ S, ∀ x : Option (Bool × ι), G.Adj (some (false, i)) x ↔ x = some (true, i)) →
      ∀ u v : Option (Bool × ι),
        (half G).Adj u v ↔
          u ≠ v ∧ (G.Adj u v ↔
            ¬ ((u = none ∧ ∃ i ∈ S, v = some (true, i)) ∨
               (v = none ∧ ∃ i ∈ S, u = some (true, i)))) := by
    intro G hnb u v
    let G₁ := applyStarCZ G none (S.map fun i ↦ some (false, i))
    have hG₁ : ∀ x y, G₁.Adj x y ↔
        x ≠ y ∧ (G.Adj x y ↔
          ¬ ((x = none ∧ ∃ i ∈ S, y = some (false, i)) ∨
             (y = none ∧ ∃ i ∈ S, x = some (false, i)))) := by
      intro x y
      rw [applyStarCZ_adj G none _ hmap_nod hnone_not]
      simp only [List.mem_map, eq_comm (a := x), eq_comm (a := y)]
    have hstep2 : ∀ L : List ι, L.Nodup → (∀ i ∈ L, i ∈ S) → ∀ x y,
        (applyLCList G₁ (L.map fun i ↦ some (false, i))).Adj x y ↔
          x ≠ y ∧ (G₁.Adj x y ↔
            ¬ ((x = none ∧ ∃ i ∈ L, y = some (true, i)) ∨
               (y = none ∧ ∃ i ∈ L, x = some (true, i)))) := by
      intro L
      induction L using List.reverseRecOn with
      | nil =>
        intro _ _ x y
        simp only [List.map_nil, applyLCList, List.foldl_nil, List.not_mem_nil, false_and,
          exists_false, and_false, or_self, not_false_eq_true, iff_true]
        exact ⟨fun h ↦ ⟨h.ne, h⟩, fun h ↦ h.2⟩
      | append_singleton L i ih =>
        intro hLnod hLsub x y
        rw [List.nodup_append] at hLnod
        have hiS : i ∈ S := hLsub i (by simp)
        have hLsub' : ∀ j ∈ L, j ∈ S := fun j hj ↦ hLsub j (List.mem_append_left [i] hj)
        have hiL : i ∉ L := fun h ↦ hLnod.2.2 i h i (by simp) rfl
        let K := applyLCList G₁ (L.map fun j ↦ some (false, j))
        have hK := ih hLnod.1 hLsub'
        have hKnb : ∀ z, K.Adj (some (false, i)) z ↔ z = none ∨ z = some (true, i) := by
          intro z
          rw [hK, hG₁]
          have h1 : ¬ ((some (false, i) = (none : Option (Bool × ι)) ∧
                ∃ j ∈ L, z = some (true, j)) ∨
              (z = none ∧ ∃ j ∈ L, some (false, i) = some (true, j))) := by simp
          simp only [h1, not_false_eq_true, iff_true]
          cases z with
          | none =>
            have hGn : ¬ G.Adj (some (false, i)) none := by rw [hnb i hiS]; simp
            simp [hGn, hiS]
          | some p =>
            simp only [Option.some.injEq, reduceCtorEq, false_and, or_false, not_false_eq_true,
              iff_true, false_or, hnb i hiS]
            constructor
            · rintro ⟨_, _, h⟩; exact h
            · rintro rfl; simp
        have hstep : applyLCList G₁ ((L ++ [i]).map fun j ↦ some (false, j)) =
            localCompl K (some (false, i)) := by
          simp [K, applyLCList]
        rw [hstep, localCompl_adj, hKnb, hKnb, hK]
        by_cases hxy : x = y
        · simp [hxy]
        · simp only [hxy, ne_eq, not_false_eq_true, true_and, List.mem_append, List.mem_singleton]
          have hpair : ((x = none ∨ x = some (true, i)) ∧ (y = none ∨ y = some (true, i))) ↔
              ((x = none ∧ y = some (true, i)) ∨ (y = none ∧ x = some (true, i))) := by
            constructor
            · rintro ⟨rfl | rfl, rfl | rfl⟩
              · exact (hxy rfl).elim
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact (hxy rfl).elim
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto
          rw [hpair]
          by_cases hxi : (x = none ∧ y = some (true, i)) ∨ (y = none ∧ x = some (true, i))
          · rcases hxi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [hiL]
            · simp [hiL]
          · have heq : ((x = none ∧ ∃ j, (j ∈ L ∨ j = i) ∧ y = some (true, j)) ∨
                (y = none ∧ ∃ j, (j ∈ L ∨ j = i) ∧ x = some (true, j))) ↔
                ((x = none ∧ ∃ j ∈ L, y = some (true, j)) ∨
                 (y = none ∧ ∃ j ∈ L, x = some (true, j))) := by
              constructor
              · rintro (⟨rfl, j, hj | rfl, rfl⟩ | ⟨rfl, j, hj | rfl, rfl⟩)
                · exact Or.inl ⟨rfl, j, hj, rfl⟩
                · exact (hxi (Or.inl ⟨rfl, rfl⟩)).elim
                · exact Or.inr ⟨rfl, j, hj, rfl⟩
                · exact (hxi (Or.inr ⟨rfl, rfl⟩)).elim
              · rintro (⟨rfl, j, hj, rfl⟩ | ⟨rfl, j, hj, rfl⟩)
                · exact Or.inl ⟨rfl, j, Or.inl hj, rfl⟩
                · exact Or.inr ⟨rfl, j, Or.inl hj, rfl⟩
            rw [eq_false hxi, heq]
            simp
    change (applyStarCZ (applyLCList G₁ (S.map fun i ↦ some (false, i))) none
      (S.map fun i ↦ some (false, i))).Adj u v ↔ _
    rw [applyStarCZ_adj _ none _ hmap_nod hnone_not, hstep2 S hnod (fun _ h ↦ h), hG₁]
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ne_eq, not_false_eq_true, true_and, List.mem_map]
      have h1 : ∀ b : Option (Bool × ι),
          (∃ i ∈ S, some (false, i) = b) ↔ (∃ i ∈ S, b = some (false, i)) := fun _ ↦
        exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm
      simp only [h1]
      exact iff_not_cancel _ _ _
  have hnb1 : ∀ i ∈ S, ∀ x : Option (Bool × ι),
      (embed H).Adj (some (false, i)) x ↔ x = some (true, i) := by
    intro i _ x
    cases x with
    | none => simp [embed]
    | some p => rcases p with ⟨b, j⟩; cases b <;> simp [embed, bellNetworkGraph_adj, eq_comm]
  have h1 := hhalf (embed H) hnb1
  have hnb_none : ∀ x : Option (Bool × ι),
      (half (embed H)).Adj none x ↔ ∃ i ∈ S, x = some (true, i) := by
    intro x
    rw [h1]
    cases x with
    | none => simp
    | some p => simp [embed]
  have hLC_adj : ∀ u v, (localCompl (half (embed H)) none).Adj u v ↔
      u ≠ v ∧ ((half (embed H)).Adj u v ↔
        ¬ ((∃ i ∈ S, u = some (true, i)) ∧ (∃ j ∈ S, v = some (true, j)))) := by
    intro u v
    rw [localCompl_adj, hnb_none, hnb_none]
  have hnb2 : ∀ i ∈ S, ∀ x : Option (Bool × ι),
      (localCompl (half (embed H)) none).Adj (some (false, i)) x ↔ x = some (true, i) := by
    intro i hiS x
    rw [hLC_adj, h1]
    cases x with
    | none => simp [embed]
    | some p =>
      rcases p with ⟨b, j⟩
      cases b <;> simp [embed, bellNetworkGraph_adj, eq_comm]
  ext u v
  rw [hhalf _ hnb2, hLC_adj, h1]
  cases u with
  | none =>
    cases v with
    | none => simp [embed]
    | some p =>
      rcases p with ⟨b, j⟩
      cases b <;> simp [embed]
  | some p =>
    cases v with
    | none =>
      rcases p with ⟨b, j⟩
      cases b <;> simp [embed]
    | some q =>
      rcases p with ⟨bp, ip⟩; rcases q with ⟨bq, iq⟩
      cases bp <;> cases bq
      · simp [embed, bellNetworkGraph_adj]
      · simp [embed, bellNetworkGraph_adj]
      · simp [embed, bellNetworkGraph_adj]
      · simp [embed, bellNetworkGraph_adj, subgraphCompl_adj]
        tauto

/-- Total parallel circuit depth for one full parallelized SC operation (Steps 1–4 + Edge Reset)
on `m` vertices using `k ≥ 2` auxiliary qubits (`main.tex:259-271`):
- 4 parallel star toggles (`2 * logDepthStarDepth k + 3 * ⌈m / (k - 1)⌉` each),
- 2 parallel `LC(a_i)` layers + 1 `LC(q₀)` layer (`+ 3`). -/
def parallelSCDepth (m k : ℕ) : ℕ :=
  4 * (2 * logDepthStarDepth k + 3 * ((m + (k - 2)) / (k - 1))) + 3

/-- **Section 6.3 Single Parallelized SC Depth Bound (`main.tex:271`)**:
For any `m : ℕ` and `k ≥ 2` auxiliary qubits, the parallelized SC depth satisfies
$t(m) \le 12 \cdot \frac{m}{k - 1} + 24 \log_2 k + 47 = O(m / k + \log k)$. -/
theorem parallelSCDepth_bound (m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (parallelSCDepth m k : ℝ) ≤
      12 * ((m : ℝ) / ((k - 1 : ℕ) : ℝ)) + 24 * Real.logb 2 (k : ℝ) + 47 := by
  unfold parallelSCDepth
  have hlog := logDepthStarDepth_le_real hk
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  have hdiv : (((m + (k - 2)) / (k - 1) : ℕ) : ℝ) ≤ (m : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 := by
    have hnat : ((m + (k - 2)) / (k - 1)) * (k - 1) ≤ m + (k - 1) := by
      have h1 := Nat.div_mul_le_self (m + (k - 2)) (k - 1)
      omega
    have hreal : (((m + (k - 2)) / (k - 1) : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) ≤
        (m : ℝ) + ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hsum : (m : ℝ) / ((k - 1 : ℕ) : ℝ) + 1 =
        ((m : ℝ) + ((k - 1 : ℕ) : ℝ)) / ((k - 1 : ℕ) : ℝ) := by
      field_simp [hk1_pos.ne']
    rw [hsum, le_div_iff₀ hk1_pos]
    exact hreal
  push_cast
  linarith

/-- **Section 6.3 Optimal-Ancilla Log-Depth Bound (`main.tex:272-273`)**:
Choosing $k = \max(2, \lfloor n / \lceil \log_2 n \rceil \rfloor)$ (so $k \approx n / \log n$),
a single parallelized SC operation on $m \le n$ vertices takes $O(\log n)$ depth
(specifically $\le 60 \log_2 n + 83$ for all $n \ge 4$). -/
theorem parallelSCDepth_opt_bound {n m : ℕ} (hn : 4 ≤ n) (hm : m ≤ n) :
    let k := max 2 (n / Nat.clog 2 n)
    (parallelSCDepth m k : ℝ) ≤ 60 * Real.logb 2 (n : ℝ) + 83 := by
  intro k
  have hk2 : 2 ≤ k := le_max_left 2 _
  have hbase := parallelSCDepth_bound m hk2
  have hclog_pos : 1 ≤ Nat.clog 2 n := by
    have : 1 < n := by omega
    exact Nat.clog_pos (by omega) this
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
      Nat.pow_pred_clog_lt_self 2 (by omega)
    have hle : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : 2 ^ (Nat.clog 2 n - 1) ≤ n)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub hclog_pos]; simp
    linarith
  have hk_le_n : k ≤ n := by
    refine max_le (by omega) ?_
    exact Nat.div_le_self n _
  have hlog_k : Real.logb 2 (k : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) (by exact_mod_cast hk_le_n)
  have hdiv_le : (m : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ 3 * Real.logb 2 (n : ℝ) + 3 := by
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have : 0 < k - 1 := by omega
      exact_mod_cast this
    rw [div_le_iff₀ hk1_pos]
    have hlog_nn : (0 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    by_cases hbig : 2 ≤ n / Nat.clog 2 n
    · have hk_eq : k = n / Nat.clog 2 n := max_eq_right hbig
      have hmul : (n / Nat.clog 2 n + 1) * Nat.clog 2 n ≥ n := by
        have := Nat.div_add_mod n (Nat.clog 2 n)
        have hlt := Nat.mod_lt n (by omega : 0 < Nat.clog 2 n)
        nlinarith
      have h3 : n ≤ 3 * (k - 1) * Nat.clog 2 n := by
        have : n / Nat.clog 2 n + 1 ≤ 3 * (k - 1) := by omega
        nlinarith
      have h3r : (m : ℝ) ≤ 3 * ((k - 1 : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) := by
        have : m ≤ 3 * (k - 1) * Nat.clog 2 n := hm.trans h3
        exact_mod_cast this
      nlinarith
    · have hk_eq : k = 2 := max_eq_left (by omega)
      have hmul : n < 2 * Nat.clog 2 n := by
        have hlt1 : n / Nat.clog 2 n < 2 := by omega
        have := Nat.div_add_mod n (Nat.clog 2 n)
        have hmod := Nat.mod_lt n (by omega : 0 < Nat.clog 2 n)
        nlinarith
      have hmr : (m : ℝ) ≤ 2 * (Nat.clog 2 n : ℝ) := by
        have : m ≤ 2 * Nat.clog 2 n := by omega
        exact_mod_cast this
      have hk1_eq : ((k - 1 : ℕ) : ℝ) = 1 := by rw [hk_eq]; norm_num
      rw [hk1_eq, mul_one]
      nlinarith
  linarith

/-- **Section 6.3 General Parallelized Distribution Time Bound (`main.tex:276`)**:
For every graph `G` on `n ≥ 4` vertices, distributing `|G⟩` via a minimal SC system with
$k = \max(2, \lfloor n / \lceil \log_2 n \rceil \rfloor)$ auxiliary qubits takes
$O(n \log n)$ parallel time steps. -/
theorem parallelTotalTime_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 4 ≤ Fintype.card V) :
    let n := Fintype.card V
    let k := max 2 (n / Nat.clog 2 n)
    ∃ S : Finset (Finset V), IsSCSystem G S ∧ S.card = scNumber G ∧
      (∑ A ∈ S, (parallelSCDepth A.card k : ℝ)) ≤
        (n : ℝ) * (60 * Real.logb 2 (n : ℝ) + 83) := by
  intro n k
  obtain ⟨S, hS, hcard⟩ := exists_isSCSystem_card_eq G
  refine ⟨S, hS, hcard, ?_⟩
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hsc : scNumber G ≤ n := (scNumber_le_card_sub_one G).trans (Nat.sub_le _ _)
  have hpos : (0 : ℝ) ≤ 60 * Real.logb 2 (n : ℝ) + 83 := by
    have : (0 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    linarith
  calc ∑ A ∈ S, (parallelSCDepth A.card k : ℝ)
      ≤ ∑ _A ∈ S, (60 * Real.logb 2 (n : ℝ) + 83) := by
        refine Finset.sum_le_sum fun A _ ↦ ?_
        have hA : A.card ≤ n := Finset.card_le_univ A
        exact parallelSCDepth_opt_bound hn hA
    _ = (S.card : ℝ) * (60 * Real.logb 2 (n : ℝ) + 83) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (60 * Real.logb 2 (n : ℝ) + 83) := by
        rw [hcard]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsc) hpos

end Parallelization

end Papers.arxiv_2308_13700
