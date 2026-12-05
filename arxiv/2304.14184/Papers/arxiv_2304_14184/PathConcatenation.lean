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

public import Papers.arxiv_2304_14184.Defs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Replacement Path Concatenation (Afek et al., Theorem 2)

Self-contained proof of the undirected weighted path concatenation theorem of
Afek, Bremler-Barr, Kaplan, Cohen, and Merritt (2002), Theorem 2, cited in `main.tex:315-319`,
`main.tex:626-630`, and `main.tex:1080-1091`.

Every shortest `s`-`t`-path `P` in `G - F` (`|F| ≤ f`) in an undirected positively weighted graph
decomposes into at most `f + 1` shortest paths in `G` interleaved with at most `f` edges of `P`.
The proof uses an `𝔽₂` parity-cancellation argument via the pigeonhole principle on `Fin k → Bool`
together with an Eulerian odd-degree path-extraction potential induction on `G - F`.

## Main definitions

* `Papers.arxiv_2304_14184.walkTake`, `walkDrop`, `subwalk`: prefix, suffix, and index-interval
  subwalks of a `SimpleGraph.Walk`.
* `Papers.arxiv_2304_14184.PathDecomp`: decomposition of a walk into `k + 1` shortest paths in
  `G` interleaved by `k` edges.

## Main results

* `Papers.arxiv_2304_14184.afek_path_concatenation`: every replacement path in `G - F`
  (`|F| ≤ f`) admits a decomposition into `≤ f + 1` shortest paths in `G` interleaved with `≤ f`
  edges.
* `Papers.arxiv_2304_14184.hopDiameter_deleteEdgeSet_le`: if `G` has hop diameter `≤ D`, then
  `G - F` (`|F| ≤ f`) has hop diameter `≤ (f + 1) * D + f` (`main.tex:319, 628`).
* `Papers.arxiv_2304_14184.exists_long_base_shortest_subpath`: if a minimum-hop replacement path
  in `G - F` (`|F| ≤ f`) has length at least `L / 2` with `4 * f + 2 ≤ L`, it contains a
  `K`-edge subpath (`K = L / (4 * f + 2)`) that is a shortest path in `G` and whose endpoints
  have minimum replacement-path hop count at least `K` (`main.tex:1086-1092`).
-/

public section

open scoped NNReal ENNReal BigOperators

namespace Papers.arxiv_2304_14184

universe u

section SubwalkAPI

variable {V : Type u}

/-- The prefix of `p` of length `i` (for `i ≤ p.length`), ending at `p.getVert i`. -/
@[expose] def walkTake {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ), i ≤ p.length → G.Walk u (p.getVert i)
  | _, _, .nil, 0, _ => .nil
  | _, _, .cons _ _, 0, _ => .nil
  | _, _, .cons h p, i + 1, hi =>
      .cons h (walkTake p i (Nat.le_of_succ_le_succ hi))

/-- The suffix of `p` starting at index `i` (for `i ≤ p.length`). -/
@[expose] def walkDrop {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ), i ≤ p.length → G.Walk (p.getVert i) v
  | _, _, .nil, 0, _ => .nil
  | _, _, .cons h p, 0, _ => .cons h p
  | _, _, .cons _ p, i + 1, hi => walkDrop p i (Nat.le_of_succ_le_succ hi)

/-- Length of `walkTake p i hi` is `i`. -/
@[simp]
theorem length_walkTake {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i ≤ p.length),
      (walkTake p i hi).length = i
  | _, _, .nil, 0, _ => rfl
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ p, i + 1, hi => by
      simp [walkTake, length_walkTake p i (Nat.le_of_succ_le_succ hi)]

/-- Length of `walkDrop p i hi` is `p.length - i`. -/
@[simp]
theorem length_walkDrop {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i ≤ p.length),
      (walkDrop p i hi).length = p.length - i
  | _, _, .nil, 0, _ => rfl
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ p, i + 1, hi => by
      simpa [walkDrop] using length_walkDrop p i (Nat.le_of_succ_le_succ hi)

/-- Concatenating `walkTake p i` and `walkDrop p i` recovers `p`. -/
theorem walkTake_append_walkDrop {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i ≤ p.length),
      (walkTake p i hi).append (walkDrop p i hi) = p
  | _, _, .nil, 0, _ => rfl
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons h p, i + 1, hi => by
      simp [walkTake, walkDrop, walkTake_append_walkDrop p i (Nat.le_of_succ_le_succ hi)]

/-- Vertex indexing in `walkDrop p i hi` shifts by `i`. -/
theorem getVert_walkDrop {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i ≤ p.length) (k : ℕ),
      (walkDrop p i hi).getVert k = p.getVert (i + k)
  | _, _, .nil, 0, _, k => by rw [Nat.zero_add]; rfl
  | _, _, .cons _ _, 0, _, k => by rw [Nat.zero_add]; rfl
  | _, _, .cons _ p, i + 1, hi, k => by
      simpa [walkDrop, Nat.succ_add] using getVert_walkDrop p i (Nat.le_of_succ_le_succ hi) k

/-- Vertex indexing in `walkTake p i hi` agrees with `p` for `k ≤ i`. -/
theorem getVert_walkTake {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i ≤ p.length) {k : ℕ}, k ≤ i →
      (walkTake p i hi).getVert k = p.getVert k
  | _, _, .nil, 0, _, 0, _ => rfl
  | _, _, .cons _ _, 0, _, 0, _ => rfl
  | _, _, .cons _ _, _ + 1, _, 0, _ => rfl
  | _, _, .cons _ p, i + 1, hi, k + 1, hk => by
      simpa [walkTake] using
        getVert_walkTake p i (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hk)

/-- The subwalk `P[i..j]` of `p` from `p.getVert i` to `p.getVert j` (`i ≤ j ≤ p.length`). -/
@[expose] def subwalk {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
    G.Walk (p.getVert i) (p.getVert j) :=
  (walkTake (walkDrop p i (hij.trans hj)) (j - i)
      (by rw [length_walkDrop]; omega)).copy
    rfl
    (by rw [getVert_walkDrop]; congr 1; omega)

/-- The length of `subwalk p i j hij hj` is `j - i`. -/
@[simp]
theorem length_subwalk {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
    (subwalk p i j hij hj).length = j - i := by
  simp [subwalk]

/-- Walk weight is invariant under `Walk.copy`. -/
@[simp]
theorem walkWeight_copy {G : SimpleGraph V} (w : V → V → ℝ≥0) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkWeight w (p.copy hu hv) = walkWeight w p := by
  subst hu; subst hv; rfl

private theorem walkWeight_walkDrop_congr {G : SimpleGraph V} (w : V → V → ℝ≥0)
    {u v : V} (p : G.Walk u v) {i₁ i₂ : ℕ} (hi₁ : i₁ ≤ p.length) (hi₂ : i₂ ≤ p.length)
    (h : i₁ = i₂) :
    walkWeight w (walkDrop p i₁ hi₁) = walkWeight w (walkDrop p i₂ hi₂) := by
  subst h; rfl

private theorem walkWeight_subwalk_congr {G : SimpleGraph V} (w : V → V → ℝ≥0)
    {u v : V} (p : G.Walk u v) {i₁ i₂ j₁ j₂ : ℕ}
    (h1 : i₁ ≤ j₁) (h2 : j₁ ≤ p.length) (h3 : i₂ ≤ j₂) (h4 : j₂ ≤ p.length)
    (hi : i₁ = i₂) (hj : j₁ = j₂) :
    walkWeight w (subwalk p i₁ j₁ h1 h2) = walkWeight w (subwalk p i₂ j₂ h3 h4) := by
  subst hi; subst hj; rfl

private theorem walkWeight_walkDrop_walkDrop {G : SimpleGraph V} (w : V → V → ℝ≥0)
    {u v : V} (p : G.Walk u v) (i k : ℕ) (hi : i ≤ p.length)
    (hk : k ≤ (walkDrop p i hi).length) (hik : i + k ≤ p.length) :
    walkWeight w (walkDrop (walkDrop p i hi) k hk) = walkWeight w (walkDrop p (i + k) hik) := by
  induction i generalizing u p with
  | zero =>
    cases p with
    | nil => exact walkWeight_walkDrop_congr w .nil hk hik (Nat.zero_add k).symm
    | cons _ p' =>
      exact walkWeight_walkDrop_congr w (.cons ‹_› p') hk hik (Nat.zero_add k).symm
  | succ i ih =>
    cases p with
    | nil => simp at hi
    | cons _ p' =>
      have hi' : i ≤ p'.length := Nat.le_of_succ_le_succ hi
      have hk' : k ≤ (walkDrop p' i hi').length := by simpa [walkDrop] using hk
      have hik' : i + k ≤ p'.length := by simp at hik; omega
      have h1 := ih p' hi' hk' hik'
      have h2 : walkWeight w (walkDrop (.cons ‹_› p') (i + 1 + k) hik) =
          walkWeight w (walkDrop p' (i + k) hik') := by
        have hstep : i + 1 + k = (i + k) + 1 := by omega
        rw [walkWeight_walkDrop_congr w (.cons ‹_› p') hik (by simp; omega) hstep]
        rfl
      simpa [walkDrop, h2] using h1

/-- Prefix weight plus subwalk weight equals the longer prefix weight. -/
theorem walkWeight_walkTake_add_subwalk {G : SimpleGraph V} (w : V → V → ℝ≥0)
    {u v : V} (p : G.Walk u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    walkWeight w (walkTake p i (hij.trans hj)) + walkWeight w (subwalk p i j hij hj) =
      walkWeight w (walkTake p j hj) := by
  have hi : i ≤ p.length := hij.trans hj
  have hji : j - i ≤ (walkDrop p i hi).length := by rw [length_walkDrop]; omega
  have h1 : walkWeight w (walkTake p i hi) + walkWeight w (walkDrop p i hi) = walkWeight w p := by
    rw [← walkWeight_append, walkTake_append_walkDrop]
  have h2 : walkWeight w (walkTake p j hj) + walkWeight w (walkDrop p j hj) = walkWeight w p := by
    rw [← walkWeight_append, walkTake_append_walkDrop]
  have h3 : walkWeight w (subwalk p i j hij hj) +
      walkWeight w (walkDrop (walkDrop p i hi) (j - i) hji) =
      walkWeight w (walkDrop p i hi) := by
    rw [subwalk, walkWeight_copy, ← walkWeight_append, walkTake_append_walkDrop]
  have h4 : walkWeight w (walkDrop (walkDrop p i hi) (j - i) hji) =
      walkWeight w (walkDrop p j hj) :=
    (walkWeight_walkDrop_walkDrop w p i (j - i) hi hji (by omega)).trans
      (walkWeight_walkDrop_congr w p (by omega) hj (by omega))
  have hsum : walkWeight w (walkTake p i hi) + walkWeight w (subwalk p i j hij hj) +
      walkWeight w (walkDrop p j hj) =
      walkWeight w (walkTake p j hj) + walkWeight w (walkDrop p j hj) := by
    calc walkWeight w (walkTake p i hi) + walkWeight w (subwalk p i j hij hj) +
            walkWeight w (walkDrop p j hj)
        = walkWeight w (walkTake p i hi) +
            (walkWeight w (subwalk p i j hij hj) +
              walkWeight w (walkDrop (walkDrop p i hi) (j - i) hji)) := by
          rw [add_assoc, h4]
      _ = walkWeight w (walkTake p i hi) + walkWeight w (walkDrop p i hi) := by rw [h3]
      _ = walkWeight w p := h1
      _ = walkWeight w (walkTake p j hj) + walkWeight w (walkDrop p j hj) := h2.symm
  exact add_right_cancel hsum

/-- Subwalk weights add over adjacent intervals `[i, j]` and `[j, k]`. -/
theorem walkWeight_subwalk_add {G : SimpleGraph V} (w : V → V → ℝ≥0)
    {u v : V} (p : G.Walk u v) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ p.length) :
    walkWeight w (subwalk p i j hij (hjk.trans hk)) + walkWeight w (subwalk p j k hjk hk) =
      walkWeight w (subwalk p i k (hij.trans hjk) hk) := by
  have h1 := walkWeight_walkTake_add_subwalk w p hij (hjk.trans hk)
  have h2 := walkWeight_walkTake_add_subwalk w p hjk hk
  have h3 := walkWeight_walkTake_add_subwalk w p (hij.trans hjk) hk
  have hsum : walkWeight w (walkTake p i ((hij.trans hjk).trans hk)) +
      (walkWeight w (subwalk p i j hij (hjk.trans hk)) + walkWeight w (subwalk p j k hjk hk)) =
      walkWeight w (walkTake p i ((hij.trans hjk).trans hk)) +
      walkWeight w (subwalk p i k (hij.trans hjk) hk) := by
    rw [← add_assoc, h1, h2, h3]
  exact add_left_cancel hsum

/-- Every subwalk of a shortest path is a shortest path. -/
theorem isShortestPath_subwalk {G : SimpleGraph V} {w : V → V → ℝ≥0}
    {u v : V} {p : G.Walk u v} (hp : IsShortestPath G w p)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    IsShortestPath G w (subwalk p i j hij hj) := by
  have hdrop : IsShortestPath G w (walkDrop p i (hij.trans hj)) := by
    have hspec := walkTake_append_walkDrop p i (hij.trans hj)
    rw [← hspec] at hp
    exact (isShortestPath_of_append hp).2
  have htake : IsShortestPath G w
      (walkTake (walkDrop p i (hij.trans hj)) (j - i) (by rw [length_walkDrop]; omega)) := by
    have hspec := walkTake_append_walkDrop (walkDrop p i (hij.trans hj)) (j - i)
      (by rw [length_walkDrop]; omega)
    rw [← hspec] at hdrop
    exact (isShortestPath_of_append hdrop).1
  rw [isShortestPath_iff] at htake ⊢
  rw [subwalk, walkWeight_copy, htake]
  congr 1
  rw [getVert_walkDrop]
  congr 1
  omega

/-- Congruence for `IsShortestPath` of `subwalk` under equal index bounds. -/
theorem isShortestPath_subwalk_congr {G : SimpleGraph V} {w : V → V → ℝ≥0}
    {u v : V} {p : G.Walk u v} {i₁ i₂ j₁ j₂ : ℕ}
    (hij₁ : i₁ ≤ j₁) (hj₁ : j₁ ≤ p.length) (hij₂ : i₂ ≤ j₂) (hj₂ : j₂ ≤ p.length)
    (hi : i₁ = i₂) (hj : j₁ = j₂)
    (h : IsShortestPath G w (subwalk p i₁ j₁ hij₁ hj₁)) :
    IsShortestPath G w (subwalk p i₂ j₂ hij₂ hj₂) := by
  subst hi; subst hj; exact h

/-- Mapping a walk along `H ≤ G` preserves `getVert`. -/
theorem getVert_mapLe {H G : SimpleGraph V} (hHG : H ≤ G) {u v : V} (p : H.Walk u v) (i : ℕ) :
    (p.mapLe hHG).getVert i = p.getVert i := by
  induction p generalizing i with
  | nil => rfl
  | cons _ p ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i'

/-- Mapping `walkTake` along `H ≤ G` preserves walk weight. -/
private theorem walkWeight_walkTake_mapLe {H G : SimpleGraph V} (hHG : H ≤ G) (w : V → V → ℝ≥0) :
    ∀ {u v : V} (p : H.Walk u v) (k : ℕ) (hk : k ≤ p.length),
      walkWeight w (walkTake (p.mapLe hHG) k (by simpa using hk)) =
        walkWeight w (walkTake p k hk)
  | _, _, .nil, 0, _ => rfl
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ p, k + 1, hk => by
      simp [walkTake, walkWeight_walkTake_mapLe hHG w p k (Nat.le_of_succ_le_succ hk)]

/-- Mapping `subwalk` along `H ≤ G` preserves walk weight. -/
theorem walkWeight_subwalk_mapLe {H G : SimpleGraph V} (hHG : H ≤ G) (w : V → V → ℝ≥0)
    {u v : V} (p : H.Walk u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    walkWeight w (subwalk (p.mapLe hHG) i j hij (by simpa using hj)) =
      walkWeight w (subwalk p i j hij hj) := by
  have h1 := walkWeight_walkTake_add_subwalk w (p.mapLe hHG) hij (by simpa using hj)
  have h2 := walkWeight_walkTake_add_subwalk w p hij hj
  rw [walkWeight_walkTake_mapLe hHG w p i (hij.trans hj),
    walkWeight_walkTake_mapLe hHG w p j hj] at h1
  rw [← h2] at h1
  exact add_left_cancel h1

/-- Subwalk weight of a shortest path equals the weighted distance between its endpoints. -/
theorem walkWeight_subwalk_eq_wdist {G : SimpleGraph V} {w : V → V → ℝ≥0}
    {u v : V} {p : G.Walk u v} (hp : IsShortestPath G w p)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    (walkWeight w (subwalk p i j hij hj) : ℝ≥0∞) = wdist G w (p.getVert i) (p.getVert j) :=
  isShortestPath_iff.mp (isShortestPath_subwalk hp hij hj)

/-- On a simple path, `getVert` is injective on `{0, ..., p.length}`. -/
theorem getVert_injective_of_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hnodup : p.support.Nodup := hp.support_nodup
  have hi' : i < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
  have hj' : j < p.support.length := by rw [SimpleGraph.Walk.length_support]; omega
  have hget : p.support[i] = p.support[j] := by
    rw [← SimpleGraph.Walk.getVert_eq_support_getElem p hi,
      ← SimpleGraph.Walk.getVert_eq_support_getElem p hj]
    exact heq
  exact (List.Nodup.getElem_inj_iff hnodup).mp hget

end SubwalkAPI

section ParityHelpers

variable {V : Type u}

private theorem even_iff_not_odd_nat (n : ℕ) : Even n ↔ ¬ Odd n :=
  Nat.not_odd_iff_even.symm

/-- Edge weight lifted to unordered pairs `Sym2 V` via `Quot.out`. -/
private noncomputable def sym2W (w : V → V → ℝ≥0) (e : Sym2 V) : ℝ≥0 :=
  w e.out.1 e.out.2

private theorem sym2W_mk {w : V → V → ℝ≥0} (hsym : ∀ x y, w x y = w y x) (u v : V) :
    sym2W w s(u, v) = w u v := by
  unfold sym2W
  have h : s(s(u, v).out.1, s(u, v).out.2) = s(u, v) := Quot.out_eq s(u, v)
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, hsym]

/-- Canonical edge finset of a graph on a `Fintype`, independent of `DecidableRel` instances. -/
private noncomputable def edgeFin [Fintype V] (H : SimpleGraph V) : Finset (Sym2 V) := by
  classical exact Finset.univ.filter (fun e : Sym2 V ↦ e ∈ H.edgeSet)

private theorem mem_edgeFin [Fintype V] (H : SimpleGraph V) (e : Sym2 V) :
    e ∈ edgeFin H ↔ e ∈ H.edgeSet := by
  classical simp [edgeFin]

/-- Canonical vertex degree of a graph on a `Fintype`, independent of `DecidableRel` instances. -/
private noncomputable def vdeg [Fintype V] (H : SimpleGraph V) (v : V) : ℕ := by
  classical exact (edgeFin H |>.filter (fun e ↦ v ∈ e)).card

private theorem vdeg_eq_degree [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    vdeg H v = H.degree v := by
  classical
  rw [vdeg, ← SimpleGraph.card_incidenceFinset_eq_degree]
  congr 1
  ext e
  simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, mem_edgeFin]

private theorem sum_edges_toFinset_eq_walkWeight {G : SimpleGraph V} [DecidableEq V]
    {w : V → V → ℝ≥0} (hsym : ∀ x y, w x y = w y x) {u v : V} {p : G.Walk u v}
    (hp : p.IsTrail) :
    ∑ e ∈ p.edges.toFinset, sym2W w e = walkWeight w p := by
  have hnd : p.edges.Nodup := hp.edges_nodup
  induction p with
  | nil => simp
  | cons hadj p ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    simp only [SimpleGraph.Walk.edges_cons, List.toFinset_cons, walkWeight_cons]
    rw [Finset.sum_insert (by simpa using hnd.1), sym2W_mk hsym]
    have htr : p.IsTrail := ⟨hnd.2⟩
    rw [ih htr hnd.2]

private theorem odd_card_incident_edges_isPath {G : SimpleGraph V} [DecidableEq V]
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (z : V) :
    Odd (p.edges.toFinset.filter (fun e ↦ z ∈ e)).card ↔ ((z = u) ↔ ¬ (z = v)) := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    rename_i a b c
    have hmem_not : s(a, b) ∉ p.edges.toFinset := by
      rw [List.mem_toFinset]
      intro hmem
      have ha : a ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p hmem
      have hnd : (SimpleGraph.Walk.cons hadj p).support.Nodup := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 ha
    have hp' : p.IsPath := hp.of_cons
    have hne : a ≠ b := hadj.ne
    have hcard : ((SimpleGraph.Walk.cons hadj p).edges.toFinset.filter (fun e ↦ z ∈ e)).card =
        (if z ∈ s(a, b) then 1 else 0) + (p.edges.toFinset.filter (fun e ↦ z ∈ e)).card := by
      simp only [SimpleGraph.Walk.edges_cons, List.toFinset_cons, Finset.filter_insert]
      split_ifs with hz
      · rw [Finset.card_insert_of_notMem (by simp [hmem_not])]; omega
      · omega
    rw [hcard, Nat.odd_add, even_iff_not_odd_nat, ih hp']
    by_cases hza : z = a
    · subst hza
      simp [hne]
    · by_cases hzb : z = b
      · subst hzb
        simp [hza]
      · have hnot : z ∉ s(a, b) := by simp [Sym2.mem_iff, hza, hzb]
        simp [hnot, hza, hzb]

private theorem even_sum_nat {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ a ∈ s, Even (f a)) : Even (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem exists_ne_reachable_odd_vdeg [Fintype V]
    (H : SimpleGraph V) {x : V} (hx : Odd (vdeg H x)) :
    ∃ y : V, y ≠ x ∧ H.Reachable x y ∧ Odd (vdeg H y) := by
  classical
  let C : Set V := {v | H.Reachable x v}
  let HC : SimpleGraph C := H.induce C
  have hdeg_eq : ∀ v : C, HC.degree v = vdeg H v.1 := by
    intro ⟨v, hv⟩
    rw [vdeg_eq_degree H v, SimpleGraph.degree, SimpleGraph.degree]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      have huC : u ∈ C := hv.trans hu.reachable
      exact ⟨⟨u, huC⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hu, rfl⟩
  have heven : Even (∑ v : C, HC.degree v) := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  by_contra hnone
  push Not at hnone
  have hother : ∀ v : C, v ≠ ⟨x, SimpleGraph.Reachable.refl x⟩ → Even (HC.degree v) := by
    intro ⟨v, hv⟩ hne
    have hvne : v ≠ x := fun h ↦ hne (Subtype.ext h)
    rw [hdeg_eq ⟨v, hv⟩]
    exact hnone v hvne hv
  have hsplit : ∑ v : C, HC.degree v =
      HC.degree ⟨x, SimpleGraph.Reachable.refl x⟩ +
        ∑ v ∈ Finset.univ.erase ⟨x, SimpleGraph.Reachable.refl x⟩, HC.degree v :=
    (Finset.add_sum_erase Finset.univ (fun v ↦ HC.degree v) (Finset.mem_univ _)).symm
  have hsum_even : Even (∑ v ∈ Finset.univ.erase ⟨x, SimpleGraph.Reachable.refl x⟩,
      HC.degree v) :=
    even_sum_nat _ _ fun v hv ↦ hother v (Finset.ne_of_mem_erase hv)
  have hodd_x : Odd (HC.degree ⟨x, SimpleGraph.Reachable.refl x⟩) := by
    rw [hdeg_eq]; exact hx
  have hodd_tot : Odd (∑ v : C, HC.degree v) := by
    rw [hsplit]
    exact hodd_x.add_even hsum_even
  exact (Nat.not_even_iff_odd.mpr hodd_tot) heven

private theorem deleteEdges_path_props [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {w : V → V → ℝ≥0} (hsym : ∀ x y, w x y = w y x)
    {x y : V} (hxy : x ≠ y) (R : H.Walk x y) (hR : R.IsPath) :
    let H' := H.deleteEdges (R.edges.toFinset : Set (Sym2 V))
    H' ≤ H ∧
    (edgeFin H').card < (edgeFin H).card ∧
    ∑ e ∈ edgeFin H, sym2W w e = walkWeight w R + ∑ e ∈ edgeFin H', sym2W w e ∧
    ∀ z : V, Odd (vdeg H' z) ↔ (Odd (vdeg H z) ↔ (z ≠ x ∧ z ≠ y)) := by
  classical
  intro H'
  have hle : H' ≤ H := SimpleGraph.deleteEdges_le _
  have hsub : R.edges.toFinset ⊆ edgeFin H := by
    intro e he
    rw [mem_edgeFin]
    exact SimpleGraph.Walk.edges_subset_edgeSet R (List.mem_toFinset.mp he)
  have hedge_eq : edgeFin H' = edgeFin H \ R.edges.toFinset := by
    ext e
    simp [H', mem_edgeFin, SimpleGraph.edgeSet_deleteEdges]
  have hRne : R.edges.toFinset.Nonempty := by
    cases R with
    | nil => exact absurd rfl hxy
    | cons _ _ => rename_i v' _ _; exact ⟨s(x, v'), by simp⟩
  have hcard_lt : (edgeFin H').card < (edgeFin H).card := by
    rw [hedge_eq, Finset.card_sdiff_of_subset hsub]
    have hpos : 0 < R.edges.toFinset.card := hRne.card_pos
    have hle_card : R.edges.toFinset.card ≤ (edgeFin H).card := Finset.card_le_card hsub
    omega
  have hweight : ∑ e ∈ edgeFin H, sym2W w e =
      walkWeight w R + ∑ e ∈ edgeFin H', sym2W w e := by
    rw [hedge_eq, ← sum_edges_toFinset_eq_walkWeight hsym hR.isTrail]
    exact (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
  refine ⟨hle, hcard_lt, hweight, fun z ↦ ?_⟩
  have hdeg : ∀ K : SimpleGraph V, vdeg K z = (edgeFin K |>.filter (fun e ↦ z ∈ e)).card :=
    fun K ↦ by simp only [vdeg]; congr 1; ext e; simp
  rw [hdeg H', hdeg H, hedge_eq]
  have hsub' : R.edges.toFinset.filter (fun e ↦ z ∈ e) ⊆
      (edgeFin H).filter (fun e ↦ z ∈ e) := Finset.filter_subset_filter _ hsub
  have hfilt_eq : (edgeFin H \ R.edges.toFinset).filter (fun e ↦ z ∈ e) =
      ((edgeFin H).filter (fun e ↦ z ∈ e)) \ (R.edges.toFinset.filter (fun e ↦ z ∈ e)) := by
    ext e; simp; tauto
  have hpart : ((edgeFin H).filter (fun e ↦ z ∈ e)).card =
      ((edgeFin H \ R.edges.toFinset).filter (fun e ↦ z ∈ e)).card +
        (R.edges.toFinset.filter (fun e ↦ z ∈ e)).card := by
    rw [hfilt_eq]
    exact (Finset.card_sdiff_add_card_eq_card hsub').symm
  have hodd_R := odd_card_incident_edges_isPath hR z
  have hodd_H : Odd ((edgeFin H).filter (fun e ↦ z ∈ e)).card ↔
      (Odd ((edgeFin H \ R.edges.toFinset).filter (fun e ↦ z ∈ e)).card ↔
        ¬ Odd (R.edges.toFinset.filter (fun e ↦ z ∈ e)).card) := by
    rw [hpart, Nat.odd_add, even_iff_not_odd_nat]
  rw [hodd_R] at hodd_H
  by_cases hzx : z = x
  · subst hzx
    simp [hxy] at hodd_H
    simp [hodd_H]
  · by_cases hzy : z = y
    · subst hzy
      simp [hzx] at hodd_H
      simp [hodd_H]
    · simp [hzx, hzy] at hodd_H
      simp [hzx, hzy, hodd_H]

/-- **Combined Eulerian-pairing and 1D odd-interval crossing inequality**:
Given a shortest path `p` in `G - F`, strictly increasing vertex indices `u : Fin (k + 1) → ℕ`
along `p`, and any subgraph `H ≤ G - F` all of whose odd-degree vertices lie among
`{p.getVert (u a) | a : Fin (k + 1)}`, the sum of subwalk weights over intervals `i : Fin k`
having an odd number of odd-degree vertices `u a` with `a ≤ i` is at most the total edge weight
of `H`. -/
private theorem eulerian_interval_weight_le [Fintype V]
    {G : SimpleGraph V} {w : V → V → ℝ≥0} (hw : IsPosWeight G w) {F : Finset (Sym2 V)}
    {s t : V} {p : (deleteEdgeSet G F).Walk s t} (hp : IsReplacementPath G w F p)
    {k : ℕ} (u : Fin (k + 1) → ℕ)
    (hu_mono : ∀ i : Fin k, u i.castSucc < u i.succ)
    (hu_le : ∀ a : Fin (k + 1), u a ≤ p.length)
    (H : SimpleGraph V) (hH : H ≤ deleteEdgeSet G F)
    (hodd_sub : ∀ v : V, Odd (vdeg H v) → ∃ a : Fin (k + 1), p.getVert (u a) = v) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦
        Odd (Finset.univ.filter (fun a : Fin (k + 1) ↦
          a.1 ≤ i.1 ∧ Odd (vdeg H (p.getVert (u a))))).card),
      walkWeight w (subwalk p (u i.castSucc) (u i.succ) (le_of_lt (hu_mono i)) (hu_le i.succ)) ≤
    ∑ e ∈ edgeFin H, sym2W w e := by
  classical
  have hp_short : IsShortestPath (deleteEdgeSet G F) w p := isReplacementPath_iff.mp hp
  have hp_path : p.IsPath := isPath_of_isShortestPath (hw.mono (deleteEdgeSet_le G F)) hp_short
  have hu_strict : StrictMono u := by
    intro a b hab
    induction b using Fin.induction with
    | zero => exact absurd hab (Nat.not_lt_zero _)
    | succ b ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | heq
      · exact lt_trans (ih hlt) (hu_mono b)
      · have ha : a = b.castSucc := Fin.ext heq
        rw [ha]; exact hu_mono b
  have hv_inj : Function.Injective (fun a : Fin (k + 1) ↦ p.getVert (u a)) := by
    intro a b hab
    exact hu_strict.injective (getVert_injective_of_isPath hp_path (hu_le a) (hu_le b) hab)
  induction hm : (edgeFin H).card using Nat.strong_induction_on generalizing H with
  | ind m ih =>
    let S : Finset (Fin (k + 1)) :=
      Finset.univ.filter (fun a ↦ Odd (vdeg H (p.getVert (u a))))
    by_cases hS : S.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hS
      have hodd_a₀ : Odd (vdeg H (p.getVert (u a₀))) := (Finset.mem_filter.mp ha₀).2
      obtain ⟨y, hyne, hreach, hodd_y⟩ := exists_ne_reachable_odd_vdeg H hodd_a₀
      obtain ⟨b₀, hb₀_eq⟩ := hodd_sub y hodd_y
      have hab_ne : a₀ ≠ b₀ := fun h ↦ hyne (by rw [← hb₀_eq, h])
      have hex_ab : ∃ a b : Fin (k + 1), a < b ∧
          Odd (vdeg H (p.getVert (u a))) ∧ Odd (vdeg H (p.getVert (u b))) ∧
          H.Reachable (p.getVert (u a)) (p.getVert (u b)) := by
        rcases lt_or_gt_of_ne hab_ne with hlt | hgt
        · exact ⟨a₀, b₀, hlt, hodd_a₀, by rwa [hb₀_eq], by rwa [hb₀_eq]⟩
        · have hreach' : H.Reachable (p.getVert (u b₀)) (p.getVert (u a₀)) := by
            rw [hb₀_eq]; exact hreach.symm
          exact ⟨b₀, a₀, hgt, by rwa [hb₀_eq], hodd_a₀, hreach'⟩
      obtain ⟨a, b, hab, hodd_a, hodd_b, hreach_ab⟩ := hex_ab
      obtain ⟨R₀⟩ := hreach_ab
      obtain ⟨R, hRpath, _, _, _, _⟩ := exists_isPath_walkWeight_le (w := w) R₀
      have hvne : p.getVert (u a) ≠ p.getVert (u b) := fun h ↦ (ne_of_lt hab) (hv_inj h)
      obtain ⟨hH'le, hH'card, hH'weight, hH'odd⟩ :=
        deleteEdges_path_props H hw.symm hvne R hRpath
      set H' := H.deleteEdges (R.edges.toFinset : Set (Sym2 V))
      have hH'_sub : H' ≤ deleteEdgeSet G F := hH'le.trans hH
      have hH'_odd_sub : ∀ v : V, Odd (vdeg H' v) → ∃ c : Fin (k + 1), p.getVert (u c) = v := by
        intro v hv
        have hiff := hH'odd v
        by_cases h1 : v = p.getVert (u a)
        · exact ⟨a, h1.symm⟩
        · by_cases h2 : v = p.getVert (u b)
          · exact ⟨b, h2.symm⟩
          · exact hodd_sub v ((hiff.mp hv).mpr ⟨h1, h2⟩)
      have hIH := ih (edgeFin H').card (by omega) H' hH'_sub hH'_odd_sub rfl
      have hR_ge : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ a.1 ≤ i.1 ∧ i.1 < b.1),
          walkWeight w (subwalk p (u i.castSucc) (u i.succ) (le_of_lt (hu_mono i)) (hu_le i.succ)) ≤
          walkWeight w R := by
        have htelescope : ∀ (r : ℕ) (hr : a.1 + r ≤ k),
            ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ a.1 ≤ i.1 ∧ i.1 < a.1 + r),
              walkWeight w (subwalk p (u i.castSucc) (u i.succ)
                (le_of_lt (hu_mono i)) (hu_le i.succ)) =
            walkWeight w (subwalk p (u a) (u ⟨a.1 + r, by omega⟩)
              (hu_strict.monotone (Fin.mk_le_mk.mpr (by omega))) (hu_le _)) := by
          intro r
          induction r with
          | zero =>
            intro hr
            have hemp : Finset.univ.filter (fun i : Fin k ↦ a.1 ≤ i.1 ∧ i.1 < a.1 + 0) = ∅ := by
              ext i; simp
            rw [hemp, Finset.sum_empty]
            have hlen0 : (subwalk p (u a) (u ⟨a.1 + 0, by omega⟩)
                (hu_strict.monotone (Fin.mk_le_mk.mpr (by omega))) (hu_le _)).length = 0 := by
              rw [length_subwalk]
              have hfin : (⟨a.1 + 0, by omega⟩ : Fin (k + 1)) = a := Fin.ext (by simp)
              rw [hfin]; omega
            generalize subwalk p (u a) (u ⟨a.1 + 0, by omega⟩)
                (hu_strict.monotone (Fin.mk_le_mk.mpr (by omega))) (hu_le _) = Q at hlen0
            cases Q with
            | nil => rfl
            | cons _ _ => simp at hlen0
          | succ r' ihr =>
            intro hr
            let j : Fin k := ⟨a.1 + r', by omega⟩
            have hfilt : Finset.univ.filter (fun i : Fin k ↦ a.1 ≤ i.1 ∧ i.1 < a.1 + (r' + 1)) =
                insert j (Finset.univ.filter (fun i : Fin k ↦ a.1 ≤ i.1 ∧ i.1 < a.1 + r')) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, j]; omega
            rw [hfilt, Finset.sum_insert (by simp [j]), ihr (by omega), add_comm]
            exact walkWeight_subwalk_add w p
              (hu_strict.monotone (Fin.mk_le_mk.mpr (by dsimp [j]; omega)))
              (le_of_lt (hu_mono j)) (hu_le j.succ)
        have htele_b := htelescope (b.1 - a.1) (by omega)
        have hfilt_eq : Finset.univ.filter (fun i : Fin k ↦ a.1 ≤ i.1 ∧ i.1 < b.1) =
            Finset.univ.filter (fun i : Fin k ↦ a.1 ≤ i.1 ∧ i.1 < a.1 + (b.1 - a.1)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfilt_eq, htele_b]
        have hfin_b : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (k + 1)) = b :=
          Fin.ext (by dsimp; omega)
        have hsub_eq : walkWeight w (subwalk p (u a) (u ⟨a.1 + (b.1 - a.1), by omega⟩)
            (hu_strict.monotone (Fin.mk_le_mk.mpr (by omega))) (hu_le _)) =
            walkWeight w (subwalk p (u a) (u b) (le_of_lt (hu_strict hab)) (hu_le b)) :=
          walkWeight_subwalk_congr w p _ _ _ _ rfl (congrArg u hfin_b)
        rw [hsub_eq]
        have hshort := isShortestPath_subwalk hp_short (le_of_lt (hu_strict hab)) (hu_le b)
        have hle_R := (isShortestPath_iff_le_all.mp hshort) (R.mapLe hH)
        simpa [walkWeight_mapLe] using hle_R
      let fH : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦
        Odd (Finset.univ.filter (fun c : Fin (k + 1) ↦
          c.1 ≤ i.1 ∧ Odd (vdeg H (p.getVert (u c))))).card)
      let fH' : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦
        Odd (Finset.univ.filter (fun c : Fin (k + 1) ↦
          c.1 ≤ i.1 ∧ Odd (vdeg H' (p.getVert (u c))))).card)
      let fAB : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ a.1 ≤ i.1 ∧ i.1 < b.1)
      have hf_sub : fH ⊆ fAB ∪ fH' := by
        intro i hi
        rw [Finset.mem_union]
        by_cases hiAB : a.1 ≤ i.1 ∧ i.1 < b.1
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiAB⟩)
        · right
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          let A := Finset.univ.filter (fun c : Fin (k + 1) ↦
            c.1 ≤ i.1 ∧ Odd (vdeg H (p.getVert (u c))))
          let A' := Finset.univ.filter (fun c : Fin (k + 1) ↦
            c.1 ≤ i.1 ∧ Odd (vdeg H' (p.getVert (u c))))
          have hA'_eq : A' = (A.erase a).erase b := by
            ext c
            simp only [A, A', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            have hiff := hH'odd (p.getVert (u c))
            have hca : p.getVert (u c) ≠ p.getVert (u a) ↔ c ≠ a := hv_inj.ne_iff
            have hcb : p.getVert (u c) ≠ p.getVert (u b) ↔ c ≠ b := hv_inj.ne_iff
            rw [hiff, hca, hcb]
            by_cases h1 : c = b
            · subst h1; simp [hodd_b]
            · by_cases h2 : c = a
              · subst h2; simp [hodd_a]
              · simp [h1, h2]
          rcases lt_or_ge i.1 a.1 with hlt | hge
          · have ha_not : a ∉ A := by simp [A]; omega
            have hb_not : b ∉ A := by simp [A]; omega
            have hEq : A' = A := by
              rw [hA'_eq, Finset.erase_eq_of_notMem ha_not, Finset.erase_eq_of_notMem hb_not]
            change Odd A'.card
            rw [hEq]; exact hi.2
          · have hb_le : b.1 ≤ i.1 := by omega
            have ha_mem : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hge, hodd_a⟩⟩
            have hb_mem : b ∈ A.erase a :=
              Finset.mem_erase.mpr ⟨ne_of_gt hab,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hb_le, hodd_b⟩⟩⟩
            have hcard : A'.card + 2 = A.card := by
              rw [hA'_eq, Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem]
              have hge2 : 2 ≤ A.card := by
                have hpair : ({a, b} : Finset (Fin (k + 1))) ⊆ A := by
                  intro c hc
                  rcases Finset.mem_insert.mp hc with rfl | hc'
                  · exact ha_mem
                  · rw [Finset.mem_singleton.mp hc']
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hb_le, hodd_b⟩⟩
                calc 2 = ({a, b} : Finset (Fin (k + 1))).card :=
                      (Finset.card_pair (ne_of_lt hab)).symm
                  _ ≤ A.card := Finset.card_le_card hpair
              omega
            have hodd_A : Odd A.card := hi.2
            rw [← hcard] at hodd_A
            simpa [Nat.odd_add] using hodd_A
      calc ∑ i ∈ fH, walkWeight w (subwalk p (u i.castSucc) (u i.succ)
              (le_of_lt (hu_mono i)) (hu_le i.succ))
          ≤ ∑ i ∈ fAB ∪ fH', walkWeight w (subwalk p (u i.castSucc) (u i.succ)
              (le_of_lt (hu_mono i)) (hu_le i.succ)) :=
            Finset.sum_le_sum_of_subset hf_sub
        _ ≤ ∑ i ∈ fAB, walkWeight w (subwalk p (u i.castSucc) (u i.succ)
              (le_of_lt (hu_mono i)) (hu_le i.succ)) +
            ∑ i ∈ fH', walkWeight w (subwalk p (u i.castSucc) (u i.succ)
              (le_of_lt (hu_mono i)) (hu_le i.succ)) := by
            have hinter := Finset.sum_union_inter (s₁ := fAB) (s₂ := fH')
              (f := fun i : Fin k ↦ walkWeight w (subwalk p (u i.castSucc) (u i.succ)
                (le_of_lt (hu_mono i)) (hu_le i.succ)))
            exact le_trans (le_add_of_nonneg_right zero_le) (le_of_eq hinter)
        _ ≤ walkWeight w R + ∑ e ∈ edgeFin H', sym2W w e := add_le_add hR_ge hIH
        _ = ∑ e ∈ edgeFin H, sym2W w e := hH'weight.symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hfilt_empty : Finset.univ.filter (fun i : Fin k ↦
          Odd (Finset.univ.filter (fun a : Fin (k + 1) ↦
            a.1 ≤ i.1 ∧ Odd (vdeg H (p.getVert (u a))))).card) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have hinner : Finset.univ.filter (fun a : Fin (k + 1) ↦
            a.1 ≤ i.1 ∧ Odd (vdeg H (p.getVert (u a)))) = ∅ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro ⟨_, hodd⟩
          have : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩
          rw [hS] at this
          exact Finset.notMem_empty _ this
        rw [hinner]
        simp
      rw [hfilt_empty, Finset.sum_empty]
      exact zero_le

end ParityHelpers

section PathConcatenation

variable {V : Type u}

/-- A decomposition of a walk `p` into `k + 1` shortest paths in `G` interleaved by `k` edges:
indices `u_0 ≤ v_0 < u_1 = v_0 + 1 ≤ v_1 < ... ≤ v_k = p.length` such that every segment
`P[u_i .. v_i]` is a shortest path in `G`. -/
structure PathDecomp (G : SimpleGraph V) (w : V → V → ℝ≥0) {F : Finset (Sym2 V)}
    {s t : V} (p : (deleteEdgeSet G F).Walk s t) (k : ℕ) where
  /-- Start index `u_i` of the `i`-th shortest-path piece. -/
  segStart : Fin (k + 1) → ℕ
  /-- End index `v_i` of the `i`-th shortest-path piece. -/
  segEnd : Fin (k + 1) → ℕ
  /-- The first piece starts at index `0`. -/
  start_zero : segStart 0 = 0
  /-- The last piece ends at `p.length`. -/
  end_last : segEnd (Fin.last k) = p.length
  /-- Each piece has `segStart i ≤ segEnd i`. -/
  start_le_end : ∀ i : Fin (k + 1), segStart i ≤ segEnd i
  /-- Each piece end is within `p.length`. -/
  end_le_length : ∀ i : Fin (k + 1), segEnd i ≤ p.length
  /-- Consecutive pieces are separated by a single interleaving edge: `u_{i+1} = v_i + 1`. -/
  step_succ : ∀ i : Fin k, segStart i.succ = segEnd i.castSucc + 1
  /-- Each piece `P[u_i .. v_i]` is a shortest path in the base graph `G`. -/
  piece_shortest : ∀ i : Fin (k + 1),
    IsShortestPath G w
      (subwalk (p.mapLe (deleteEdgeSet_le G F)) (segStart i) (segEnd i)
        (start_le_end i) (by simpa using end_le_length i))

private theorem exists_greedy_decomp {G : SimpleGraph V} {w : V → V → ℝ≥0}
    {F : Finset (Sym2 V)} {s t : V} (p : (deleteEdgeSet G F).Walk s t) :
    ∃ (k : ℕ) (D : PathDecomp G w p k),
      ∀ i : Fin k,
        ¬ IsShortestPath G w
          (subwalk (p.mapLe (deleteEdgeSet_le G F)) (D.segStart i.castSucc) (D.segStart i.succ)
            (by have := D.start_le_end i.castSucc; have := D.step_succ i; omega)
            (by
              have hle : D.segStart i.succ ≤ p.length :=
                (D.start_le_end i.succ).trans (D.end_le_length i.succ)
              simpa using hle)) := by
  classical
  suffices h : ∀ (rem : ℕ) (a : ℕ) (ha : a ≤ p.length), p.length - a = rem →
      ∃ (k : ℕ) (u v : Fin (k + 1) → ℕ)
        (hle : ∀ i, u i ≤ v i) (hlen : ∀ i, v i ≤ p.length)
        (hsucc : ∀ i : Fin k, u i.succ = v i.castSucc + 1),
        u 0 = a ∧ v (Fin.last k) = p.length ∧
        (∀ i, IsShortestPath G w
          (subwalk (p.mapLe (deleteEdgeSet_le G F)) (u i) (v i)
            (hle i) (by simpa using hlen i))) ∧
        (∀ i : Fin k, ¬ IsShortestPath G w
          (subwalk (p.mapLe (deleteEdgeSet_le G F)) (u i.castSucc) (u i.succ)
            (by have := hle i.castSucc; have := hsucc i; omega)
            (by have := (hle i.succ).trans (hlen i.succ); simpa using this))) by
    obtain ⟨k, u, v, hle, hlen, hsucc, h0, hlast, hshort, hnot⟩ :=
      h p.length 0 (Nat.zero_le _) rfl
    exact ⟨k, ⟨u, v, h0, hlast, hle, hlen, hsucc, hshort⟩, hnot⟩
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro a ha hrem
    let good : Finset ℕ := (Finset.Icc a p.length).filter (fun b ↦
      ∃ (hab : a ≤ b) (hb : b ≤ p.length),
        IsShortestPath G w (subwalk (p.mapLe (deleteEdgeSet_le G F)) a b hab (by simpa using hb)))
    have ha_mem : a ∈ good := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ha⟩, le_rfl, ha, ?_⟩
      have hlen0 : (subwalk (p.mapLe (deleteEdgeSet_le G F)) a a le_rfl
          (by simpa using ha)).length = 0 := by rw [length_subwalk]; omega
      generalize subwalk (p.mapLe (deleteEdgeSet_le G F)) a a le_rfl
          (by simpa using ha) = Q at hlen0
      cases Q with
      | nil => exact isShortestPath_nil G w _
      | cons _ _ => simp at hlen0
    let b := good.max' ⟨a, ha_mem⟩
    have hb_mem : b ∈ good := Finset.max'_mem good ⟨a, ha_mem⟩
    obtain ⟨hab, hb_le, hb_short⟩ := (Finset.mem_filter.mp hb_mem).2
    by_cases hbend : b = p.length
    · refine ⟨0, fun _ ↦ a, fun _ ↦ b, fun _ ↦ hab, fun _ ↦ hb_le,
        fun i ↦ Fin.elim0 i, rfl, hbend, fun _ ↦ hb_short, fun i ↦ Fin.elim0 i⟩
    · have hb_lt : b + 1 ≤ p.length := by omega
      have hnot_succ : ¬ IsShortestPath G w
          (subwalk (p.mapLe (deleteEdgeSet_le G F)) a (b + 1) (by omega)
            (by simpa using hb_lt)) := by
        intro hbad
        have hmem_succ : b + 1 ∈ good :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hb_lt⟩, by omega, hb_lt, hbad⟩
        have hle_b := Finset.le_max' good (b + 1) hmem_succ
        omega
      obtain ⟨k', u', v', hle', hlen', hsucc', h0', hlast', hshort', hnot'⟩ :=
        ih (p.length - (b + 1)) (by omega) (b + 1) hb_lt rfl
      let u : Fin (k' + 2) → ℕ := Fin.cons a u'
      let v : Fin (k' + 2) → ℕ := Fin.cons b v'
      have hle_u : ∀ i, u i ≤ v i := fun i ↦ Fin.cases hab hle' i
      have hlen_v : ∀ i, v i ≤ p.length := fun i ↦ Fin.cases hb_le hlen' i
      have hsucc_u : ∀ i : Fin (k' + 1), u i.succ = v i.castSucc + 1 := fun i ↦
        Fin.cases (by simpa [u, v] using h0') hsucc' i
      refine ⟨k' + 1, u, v, hle_u, hlen_v, hsucc_u, rfl, hlast', ?_, ?_⟩
      · intro i; refine Fin.cases ?_ ?_ i
        · exact hb_short
        · intro j; exact hshort' j
      · intro i; refine Fin.cases ?_ ?_ i
        · intro hbad
          have hu0 : u (0 : Fin (k' + 1)).castSucc = a := rfl
          have hu1 : u (0 : Fin (k' + 1)).succ = b + 1 := by
            change u' 0 = b + 1; exact h0'
          exact hnot_succ (isShortestPath_subwalk_congr _ _ _ _ hu0 hu1 hbad)
        · intro j; exact hnot' j

private theorem exists_nonempty_even_incidence [DecidableEq V]
    {k : ℕ} {F : Finset (Sym2 V)} (hk : F.card < k) (E : Fin k → Finset (Sym2 V)) :
    ∃ I : Finset (Fin k), I.Nonempty ∧
      ∀ e ∈ F, Even (I.filter (fun i ↦ e ∈ E i)).card := by
  classical
  let φ : (Fin k → Bool) → (F → Bool) := fun c e ↦
    decide (Odd (Finset.univ.filter (fun i : Fin k ↦ c i = true ∧ e.1 ∈ E i)).card)
  have hcard : Fintype.card (F → Bool) < Fintype.card (Fin k → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by norm_num) hk
  obtain ⟨c₁, c₂, hne, hφeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  let I : Finset (Fin k) := Finset.univ.filter (fun i ↦ c₁ i ≠ c₂ i)
  have hIne : I.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    funext i
    by_contra hci
    have hi : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
    rw [hemp] at hi
    exact Finset.notMem_empty _ hi
  refine ⟨I, hIne, fun e he ↦ ?_⟩
  have hfeq : φ c₁ ⟨e, he⟩ = φ c₂ ⟨e, he⟩ := congrFun hφeq ⟨e, he⟩
  have hiff : Odd (Finset.univ.filter (fun i : Fin k ↦ c₁ i = true ∧ e ∈ E i)).card ↔
      Odd (Finset.univ.filter (fun i : Fin k ↦ c₂ i = true ∧ e ∈ E i)).card := by
    simpa [φ] using hfeq
  let A₁ := Finset.univ.filter (fun i : Fin k ↦ c₁ i = true ∧ e ∈ E i)
  let A₂ := Finset.univ.filter (fun i : Fin k ↦ c₂ i = true ∧ e ∈ E i)
  have hsymm : I.filter (fun i ↦ e ∈ E i) = (A₁ \ A₂) ∪ (A₂ \ A₁) := by
    ext i
    simp only [I, A₁, A₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff]
    cases c₁ i <;> cases c₂ i <;> simp
  have hdisj : Disjoint (A₁ \ A₂) (A₂ \ A₁) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hcard_symm : (I.filter (fun i ↦ e ∈ E i)).card + 2 * (A₁ ∩ A₂).card =
      A₁.card + A₂.card := by
    rw [hsymm, Finset.card_union_of_disjoint hdisj]
    have h1 := Finset.card_sdiff_add_card_inter A₁ A₂
    have h2 := Finset.card_sdiff_add_card_inter A₂ A₁
    rw [Finset.inter_comm] at h2
    omega
  rw [← Nat.not_odd_iff_even]
  intro hodd
  have hodd_lhs : Odd ((I.filter (fun i ↦ e ∈ E i)).card + 2 * (A₁ ∩ A₂).card) :=
    hodd.add_even (even_two_mul _)
  rw [hcard_symm, Nat.odd_add, even_iff_not_odd_nat] at hodd_lhs
  have hiff' : Odd A₁.card ↔ Odd A₂.card := hiff
  tauto

private theorem prefix_parity_of_xor {k : ℕ} (P : Fin (k + 1) → Prop) [DecidablePred P]
    (I : Finset (Fin k))
    (hodd : ∀ a : Fin (k + 1), P a ↔
      ((∃ h : a.1 < k, (⟨a.1, h⟩ : Fin k) ∈ I) ↔
        ¬ (∃ h : 0 < a.1, (⟨a.1 - 1, by omega⟩ : Fin k) ∈ I))) :
    ∀ (m : ℕ) (hm : m < k),
      Odd (Finset.univ.filter (fun a : Fin (k + 1) ↦ a.1 ≤ m ∧ P a)).card ↔
        (⟨m, hm⟩ : Fin k) ∈ I := by
  intro m
  induction m with
  | zero =>
    intro hm
    have hsing : Finset.univ.filter (fun a : Fin (k + 1) ↦ a.1 ≤ 0 ∧ P a) =
        if P 0 then {0} else ∅ := by
      ext a
      split_ifs with h0
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_zero]
        constructor
        · intro ⟨ha0, _⟩; exact Nat.eq_zero_of_le_zero ha0
        · intro ha0
          have ha' : a = 0 := Fin.ext ha0
          rw [ha']; exact ⟨le_rfl, h0⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro ⟨ha0, haP⟩
        have : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero ha0)
        rw [this] at haP; exact h0 haP
    rw [hsing]
    have h0 := hodd 0
    simp only [Fin.val_zero, hm, exists_true_left, lt_self_iff_false, IsEmpty.exists_iff,
      not_false_eq_true, iff_true] at h0
    split_ifs with h0'
    · simp [h0.mp h0']
    · simp only [Finset.card_empty, Nat.odd_iff, Nat.zero_mod, zero_ne_one, false_iff]
      exact fun hi ↦ h0' (h0.mpr hi)
  | succ m ih =>
    intro hm
    let a : Fin (k + 1) := ⟨m + 1, by omega⟩
    have hsplit : Finset.univ.filter (fun c : Fin (k + 1) ↦ c.1 ≤ m + 1 ∧ P c) =
        (Finset.univ.filter (fun c : Fin (k + 1) ↦ c.1 ≤ m ∧ P c)) ∪
        (if P a then {a} else ∅) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with ha
      · simp only [Finset.mem_singleton, Fin.ext_iff, a]
        constructor
        · intro ⟨hle, hP⟩
          rcases Nat.le_succ_iff.mp hle with hle' | heq
          · exact Or.inl ⟨hle', hP⟩
          · exact Or.inr heq
        · rintro (⟨hle, hP⟩ | heq)
          · exact ⟨by omega, hP⟩
          · have : c = a := Fin.ext heq; rw [this]; exact ⟨le_rfl, ha⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · intro ⟨hle, hP⟩
          rcases Nat.le_succ_iff.mp hle with hle' | heq
          · exact ⟨hle', hP⟩
          · have : c = a := Fin.ext heq; rw [this] at hP; exact absurd hP ha
        · intro ⟨hle, hP⟩; exact ⟨by omega, hP⟩
    have hdisj : Disjoint
        (Finset.univ.filter (fun c : Fin (k + 1) ↦ c.1 ≤ m ∧ P c))
        (if P a then {a} else ∅) := by
      split_ifs
      · rw [Finset.disjoint_singleton_right]; simp [a]
      · exact Finset.disjoint_empty_right _
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.odd_add, even_iff_not_odd_nat,
      ih (by omega)]
    have ha_iff := hodd a
    have hm_lt : m < k := by omega
    have h1 : (∃ h : a.1 < k, (⟨a.1, h⟩ : Fin k) ∈ I) ↔ (⟨m + 1, hm⟩ : Fin k) ∈ I := by
      simp [a, hm]
    have h2 : (∃ h : 0 < a.1, (⟨a.1 - 1, by omega⟩ : Fin k) ∈ I) ↔
        (⟨m, hm_lt⟩ : Fin k) ∈ I := by
      simp [a]
    rw [h1, h2] at ha_iff
    split_ifs with ha
    · simp only [Finset.card_singleton, Nat.odd_iff, Nat.one_mod, not_true_eq_false, iff_false]
      have := ha_iff.mp ha
      tauto
    · simp only [Finset.card_empty, Nat.odd_iff, Nat.zero_mod, zero_ne_one, not_false_eq_true,
        iff_true]
      by_contra hbad
      have hiff : ((⟨m + 1, hm⟩ : Fin k) ∈ I) ↔ ¬ ((⟨m, hm_lt⟩ : Fin k) ∈ I) := by tauto
      exact ha (ha_iff.mpr hiff)

/-- **Afek–Bremler-Barr–Kaplan–Cohen–Merritt (2002), Theorem 2** (Replacement Path Concatenation
Lemma; cited in `main.tex:315-319, 626-630, 1080-1091`):
In any finite undirected positively weighted graph `G`, every shortest `s`-`t`-path `p` in `G - F`
with `|F| ≤ f` decomposes into at most `f + 1` shortest paths in `G` interleaved with at most `f`
edges of `p`. -/
theorem afek_path_concatenation [Finite V] {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {F : Finset (Sym2 V)} {f : ℕ} (hF : F.card ≤ f)
    {s t : V} {p : (deleteEdgeSet G F).Walk s t} (hp : IsReplacementPath G w F p) :
    ∃ k ≤ f, Nonempty (PathDecomp G w p k) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨k, D, hnot⟩ := exists_greedy_decomp (G := G) (w := w) p
  suffices hk : k ≤ F.card from ⟨k, hk.trans hF, ⟨D⟩⟩
  by_contra hgt
  push Not at hgt
  have hp_short : IsShortestPath (deleteEdgeSet G F) w p := isReplacementPath_iff.mp hp
  have hp_path : p.IsPath := isPath_of_isShortestPath (hw.mono (deleteEdgeSet_le G F)) hp_short
  have hexQ : ∀ i : Fin k, ∃ Q : G.Walk (p.getVert (D.segStart i.castSucc))
      (p.getVert (D.segStart i.succ)),
      Q.IsPath ∧ walkWeight w Q <
        walkWeight w (subwalk p (D.segStart i.castSucc) (D.segStart i.succ)
          (by have := D.start_le_end i.castSucc; have := D.step_succ i; omega)
          (by have := D.start_le_end i.succ; have := D.end_le_length i.succ; omega)) := by
    intro i
    have hnot_i := hnot i
    rw [isShortestPath_iff_le_all] at hnot_i
    push Not at hnot_i
    obtain ⟨Q₀, hQ₀⟩ := hnot_i
    let Qcopy : G.Walk (p.getVert (D.segStart i.castSucc)) (p.getVert (D.segStart i.succ)) :=
      Q₀.copy (getVert_mapLe (deleteEdgeSet_le G F) p _) (getVert_mapLe (deleteEdgeSet_le G F) p _)
    obtain ⟨Q, hQpath, hQle, _, _, _⟩ := exists_isPath_walkWeight_le (w := w) Qcopy
    refine ⟨Q, hQpath, ?_⟩
    calc walkWeight w Q ≤ walkWeight w Qcopy := hQle
      _ = walkWeight w Q₀ := walkWeight_copy w Q₀ _ _
      _ < walkWeight w (subwalk (p.mapLe (deleteEdgeSet_le G F))
            (D.segStart i.castSucc) (D.segStart i.succ) _ _) := hQ₀
      _ = walkWeight w (subwalk p (D.segStart i.castSucc) (D.segStart i.succ) _ _) :=
          walkWeight_subwalk_mapLe (deleteEdgeSet_le G F) w p _ _
  choose Q hQpath hQlt using hexQ
  obtain ⟨I, hIne, hIeven⟩ := exists_nonempty_even_incidence hgt (fun i ↦ (Q i).edges.toFinset)
  let EH : Finset (Sym2 V) :=
    (edgeFin G).filter (fun e ↦ Odd (I.filter (fun i ↦ e ∈ (Q i).edges.toFinset)).card)
  have hEH_sub : EH ⊆ edgeFin G := Finset.filter_subset _ _
  have hH_exists : ∃ H : SimpleGraph V, H.edgeSet = (EH : Set (Sym2 V)) := by
    refine ⟨SimpleGraph.fromEdgeSet (EH : Set (Sym2 V)), ?_⟩
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
    intro he hdiag
    have heG : e ∈ G.edgeSet := (mem_edgeFin G e).mp (hEH_sub he)
    exact G.not_isDiag_of_mem_edgeSet heG hdiag
  obtain ⟨H, hH_edgeSet⟩ := hH_exists
  have hH_edgeFin : edgeFin H = EH := by
    ext e; simp [mem_edgeFin, hH_edgeSet]
  have hH_le_G : H ≤ G := by
    intro x y hxy
    have he : s(x, y) ∈ H.edgeSet := hxy
    rw [hH_edgeSet] at he
    exact (mem_edgeFin G _).mp (hEH_sub he)
  have hH_le_GF : H ≤ deleteEdgeSet G F := by
    refine le_deleteEdgeSet_of_disjoint hH_le_G fun e heF heH ↦ ?_
    rw [hH_edgeSet] at heH
    have hodd := (Finset.mem_filter.mp heH).2
    exact (Nat.not_even_iff_odd.mpr hodd) (hIeven e heF)
  -- Step 1: Total edge weight of `H` is strictly less than `∑ i ∈ I, walkWeight (subwalk i)`
  have hH_weight_lt : ∑ e ∈ edgeFin H, sym2W w e <
      ∑ i ∈ I, walkWeight w (subwalk p (D.segStart i.castSucc) (D.segStart i.succ)
        (by have := D.start_le_end i.castSucc; have := D.step_succ i; omega)
        (by have := D.start_le_end i.succ; have := D.end_le_length i.succ; omega)) := by
    have hle_sumQ : ∑ e ∈ edgeFin H, sym2W w e ≤ ∑ i ∈ I, walkWeight w (Q i) := by
      rw [hH_edgeFin]
      calc ∑ e ∈ EH, sym2W w e
          ≤ ∑ e ∈ EH, ((I.filter (fun i ↦ e ∈ (Q i).edges.toFinset)).card : ℝ≥0) * sym2W w e := by
            refine Finset.sum_le_sum fun e he ↦ ?_
            have hodd := (Finset.mem_filter.mp he).2
            have hpos : 1 ≤ (I.filter (fun i ↦ e ∈ (Q i).edges.toFinset)).card := by
              obtain ⟨m, hm⟩ := hodd; omega
            have h1 : (1 : ℝ≥0) ≤ ((I.filter (fun i ↦ e ∈ (Q i).edges.toFinset)).card : ℝ≥0) := by
              exact_mod_cast hpos
            simpa using mul_le_mul_of_nonneg_right h1 (zero_le : 0 ≤ sym2W w e)
        _ ≤ ∑ e ∈ edgeFin G,
              ((I.filter (fun i ↦ e ∈ (Q i).edges.toFinset)).card : ℝ≥0) * sym2W w e :=
            Finset.sum_le_sum_of_subset hEH_sub
        _ = ∑ e ∈ edgeFin G,
              ∑ i ∈ I, if e ∈ (Q i).edges.toFinset then sym2W w e else 0 := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i ∈ I, ∑ e ∈ edgeFin G,
              if e ∈ (Q i).edges.toFinset then sym2W w e else 0 := Finset.sum_comm
        _ = ∑ i ∈ I, ∑ e ∈ (Q i).edges.toFinset, sym2W w e := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext e
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            intro he
            rw [mem_edgeFin]
            exact SimpleGraph.Walk.edges_subset_edgeSet (Q i) (List.mem_toFinset.mp he)
        _ = ∑ i ∈ I, walkWeight w (Q i) :=
            Finset.sum_congr rfl fun i _ ↦
              sum_edges_toFinset_eq_walkWeight hw.symm (hQpath i).isTrail
    exact lt_of_le_of_lt hle_sumQ (Finset.sum_lt_sum_of_nonempty hIne fun i _ ↦ hQlt i)
  -- Step 2: Characterize odd-degree vertices of `H`
  have hH_deg_parity : ∀ v : V, Odd (vdeg H v) ↔
      Odd (I.filter (fun i ↦
        (v = p.getVert (D.segStart i.castSucc)) ↔ ¬ (v = p.getVert (D.segStart i.succ)))).card := by
    intro v
    have hdeg : vdeg H v = (EH.filter (fun e ↦ v ∈ e)).card := by
      simp [vdeg, hH_edgeFin]
    rw [hdeg]
    have hpar1 : Odd (EH.filter (fun e ↦ v ∈ e)).card ↔
        Odd (∑ e ∈ (edgeFin G).filter (fun e ↦ v ∈ e),
          (I.filter (fun i ↦ e ∈ (Q i).edges.toFinset)).card) := by
      have hsum_mod : (∑ e ∈ (edgeFin G).filter (fun e ↦ v ∈ e),
          (I.filter (fun i ↦ e ∈ (Q i).edges.toFinset)).card) % 2 =
          (EH.filter (fun e ↦ v ∈ e)).card % 2 := by
        have hsplit : (∑ e ∈ (edgeFin G).filter (fun e ↦ v ∈ e),
            (I.filter (fun i ↦ e ∈ (Q i).edges.toFinset)).card) % 2 =
            (∑ e ∈ (edgeFin G).filter (fun e ↦ v ∈ e),
              if Odd (I.filter (fun i ↦ e ∈ (Q i).edges.toFinset)).card then 1 else 0) % 2 := by
          rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
          congr 1
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs with ho
          · rw [Nat.odd_iff.mp ho]
          · rw [Nat.even_iff.mp ((even_iff_not_odd_nat _).mpr ho)]
        rw [hsplit]
        congr 1
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext e
        simp only [EH, Finset.mem_filter]
        tauto
      rw [Nat.odd_iff, Nat.odd_iff, hsum_mod]
    have hswap : ∑ e ∈ (edgeFin G).filter (fun e ↦ v ∈ e),
        (I.filter (fun i ↦ e ∈ (Q i).edges.toFinset)).card =
        ∑ i ∈ I, ((Q i).edges.toFinset.filter (fun e ↦ v ∈ e)).card := by
      calc ∑ e ∈ (edgeFin G).filter (fun e ↦ v ∈ e),
            (I.filter (fun i ↦ e ∈ (Q i).edges.toFinset)).card
          = ∑ e ∈ (edgeFin G).filter (fun e ↦ v ∈ e),
              ∑ i ∈ I, if e ∈ (Q i).edges.toFinset then 1 else 0 := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.sum_boole, Nat.cast_id]
        _ = ∑ i ∈ I, ∑ e ∈ (edgeFin G).filter (fun e ↦ v ∈ e),
              if e ∈ (Q i).edges.toFinset then 1 else 0 := Finset.sum_comm
        _ = ∑ i ∈ I, ((Q i).edges.toFinset.filter (fun e ↦ v ∈ e)).card := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext e
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨⟨_, hv⟩, he⟩; exact ⟨he, hv⟩
            · rintro ⟨he, hv⟩
              refine ⟨⟨?_, hv⟩, he⟩
              rw [mem_edgeFin]
              exact SimpleGraph.Walk.edges_subset_edgeSet (Q i) (List.mem_toFinset.mp he)
    rw [hpar1, hswap]
    have hpar2 : (∑ i ∈ I, ((Q i).edges.toFinset.filter (fun e ↦ v ∈ e)).card) % 2 =
        (I.filter (fun i : Fin k ↦
          (v = p.getVert (D.segStart i.castSucc)) ↔
            ¬ (v = p.getVert (D.segStart i.succ)))).card % 2 := by
      rw [Finset.sum_nat_mod]
      have hterm : ∑ i ∈ I, ((Q i).edges.toFinset.filter (fun e ↦ v ∈ e)).card % 2 =
          (I.filter (fun i : Fin k ↦
            (v = p.getVert (D.segStart i.castSucc)) ↔
              ¬ (v = p.getVert (D.segStart i.succ)))).card := by
        have hbool : (I.filter (fun i : Fin k ↦
            (v = p.getVert (D.segStart i.castSucc)) ↔
              ¬ (v = p.getVert (D.segStart i.succ)))).card =
            ∑ i ∈ I, if ((v = p.getVert (D.segStart i.castSucc)) ↔
              ¬ (v = p.getVert (D.segStart i.succ))) then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
        rw [hbool]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hodd_i := odd_card_incident_edges_isPath (hQpath i) v
        split_ifs with hcond
        · exact Nat.odd_iff.mp (hodd_i.mpr hcond)
        · exact Nat.even_iff.mp ((even_iff_not_odd_nat _).mpr (fun h ↦ hcond (hodd_i.mp h)))
      rw [hterm]
    rw [Nat.odd_iff, Nat.odd_iff, hpar2]
  -- Step 3: Apply Eulerian bound
  have hu_mono : ∀ i : Fin k, D.segStart i.castSucc < D.segStart i.succ := fun i ↦ by
    have := D.start_le_end i.castSucc
    have := D.step_succ i
    omega
  have hu_le : ∀ a : Fin (k + 1), D.segStart a ≤ p.length := fun a ↦
    (D.start_le_end a).trans (D.end_le_length a)
  have hu_strict : StrictMono D.segStart := by
    intro a b hab
    induction b using Fin.induction with
    | zero => exact absurd hab (Nat.not_lt_zero _)
    | succ b ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | heq
      · exact lt_trans (ih hlt) (hu_mono b)
      · have ha : a = b.castSucc := Fin.ext heq
        rw [ha]; exact hu_mono b
  have hv_inj : Function.Injective (fun a : Fin (k + 1) ↦ p.getVert (D.segStart a)) := by
    intro a b hab
    exact hu_strict.injective (getVert_injective_of_isPath hp_path (hu_le a) (hu_le b) hab)
  have hodd_sub : ∀ v : V, Odd (vdeg H v) → ∃ a : Fin (k + 1), p.getVert (D.segStart a) = v := by
    intro v hv
    rw [hH_deg_parity] at hv
    have hne : (I.filter (fun i ↦
        (v = p.getVert (D.segStart i.castSucc)) ↔
          ¬ (v = p.getVert (D.segStart i.succ)))).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp] at hv; simp at hv
    obtain ⟨i, hi⟩ := hne
    have hiff := (Finset.mem_filter.mp hi).2
    by_cases h1 : v = p.getVert (D.segStart i.castSucc)
    · exact ⟨i.castSucc, h1.symm⟩
    · have h2 : v = p.getVert (D.segStart i.succ) := by
        by_contra h2; exact h1 (hiff.mpr h2)
      exact ⟨i.succ, h2.symm⟩
  have hodd_at : ∀ a : Fin (k + 1), Odd (vdeg H (p.getVert (D.segStart a))) ↔
      ((∃ h : a.1 < k, (⟨a.1, h⟩ : Fin k) ∈ I) ↔
        ¬ (∃ h : 0 < a.1, (⟨a.1 - 1, by omega⟩ : Fin k) ∈ I)) := by
    intro a
    rw [hH_deg_parity]
    have hfilt_eq : I.filter (fun i : Fin k ↦
        (p.getVert (D.segStart a) = p.getVert (D.segStart i.castSucc)) ↔
          ¬ (p.getVert (D.segStart a) = p.getVert (D.segStart i.succ))) =
        I.filter (fun i : Fin k ↦ i.1 = a.1 ∨ i.1 + 1 = a.1) := by
      ext i
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      have h1 : p.getVert (D.segStart a) = p.getVert (D.segStart i.castSucc) ↔ i.1 = a.1 := by
        rw [hv_inj.eq_iff, Fin.ext_iff]; simp; omega
      have h2 : p.getVert (D.segStart a) = p.getVert (D.segStart i.succ) ↔ i.1 + 1 = a.1 := by
        rw [hv_inj.eq_iff, Fin.ext_iff]; simp; omega
      rw [h1, h2]
      omega
    rw [hfilt_eq]
    by_cases hL : ∃ h : a.1 < k, (⟨a.1, h⟩ : Fin k) ∈ I
    · by_cases hR : ∃ h : 0 < a.1, (⟨a.1 - 1, by omega⟩ : Fin k) ∈ I
      · obtain ⟨ha1, h1⟩ := hL
        obtain ⟨ha2, h2⟩ := hR
        have hpair : I.filter (fun i : Fin k ↦ i.1 = a.1 ∨ i.1 + 1 = a.1) =
            {⟨a.1, ha1⟩, ⟨a.1 - 1, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          constructor
          · rintro ⟨_, h | h⟩
            · exact Or.inl h
            · exact Or.inr (by omega)
          · rintro (h | h)
            · have hi : i = ⟨a.1, ha1⟩ := Fin.ext h
              rw [hi]; exact ⟨h1, Or.inl rfl⟩
            · have hi : i = ⟨a.1 - 1, by omega⟩ := Fin.ext h
              rw [hi]; exact ⟨h2, Or.inr (by omega)⟩
        rw [hpair, Finset.card_pair
          (by intro heq; have := congrArg Fin.val heq; simp at this; omega)]
        simp [h1, h2, ha1, ha2]
      · obtain ⟨ha1, h1⟩ := hL
        have hsing : I.filter (fun i : Fin k ↦ i.1 = a.1 ∨ i.1 + 1 = a.1) = {⟨a.1, ha1⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
          constructor
          · rintro ⟨hiI, h | h⟩
            · exact h
            · exfalso; apply hR; refine ⟨by omega, ?_⟩
              have heq : (⟨a.1 - 1, by omega⟩ : Fin k) = i := Fin.ext (by simp; omega)
              rw [heq]; exact hiI
          · intro h
            have hi : i = ⟨a.1, ha1⟩ := Fin.ext h
            rw [hi]; exact ⟨h1, Or.inl rfl⟩
        rw [hsing, Finset.card_singleton]
        exact ⟨fun _ ↦ ⟨fun _ ↦ hR, fun _ ↦ ⟨ha1, h1⟩⟩, fun _ ↦ odd_one⟩
    · by_cases hR : ∃ h : 0 < a.1, (⟨a.1 - 1, by omega⟩ : Fin k) ∈ I
      · obtain ⟨ha2, h2⟩ := hR
        have hsing : I.filter (fun i : Fin k ↦ i.1 = a.1 ∨ i.1 + 1 = a.1) =
            {⟨a.1 - 1, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
          constructor
          · rintro ⟨hiI, h | h⟩
            · exfalso; apply hL; refine ⟨by have := i.2; omega, ?_⟩
              have heq : (⟨a.1, by have := i.2; omega⟩ : Fin k) = i := Fin.ext (by simp; omega)
              rw [heq]; exact hiI
            · omega
          · intro h
            have hi : i = ⟨a.1 - 1, by omega⟩ := Fin.ext h
            rw [hi]; exact ⟨h2, Or.inr (by omega)⟩
        rw [hsing, Finset.card_singleton]
        exact ⟨fun _ ↦ ⟨fun h ↦ absurd h hL, fun h ↦ absurd ⟨ha2, h2⟩ h⟩, fun _ ↦ odd_one⟩
      · have hemp : I.filter (fun i : Fin k ↦ i.1 = a.1 ∨ i.1 + 1 = a.1) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hiI, h | h⟩
          · apply hL; refine ⟨by have := i.2; omega, ?_⟩
            have heq : (⟨a.1, by have := i.2; omega⟩ : Fin k) = i := Fin.ext (by simp; omega)
            rw [heq]; exact hiI
          · apply hR; refine ⟨by omega, ?_⟩
            have heq : (⟨a.1 - 1, by have := a.2; omega⟩ : Fin k) = i := Fin.ext (by simp; omega)
            rw [heq]; exact hiI
        rw [hemp, Finset.card_empty]
        exact ⟨fun h ↦ absurd h (by simp), fun h ↦ absurd (h.mpr hR) hL⟩
  have hprefix_parity :=
    prefix_parity_of_xor (fun a : Fin (k + 1) ↦ Odd (vdeg H (p.getVert (D.segStart a)))) I hodd_at
  have heul := eulerian_interval_weight_le hw hp D.segStart hu_mono hu_le H hH_le_GF hodd_sub
  have hI_eq : Finset.univ.filter (fun i : Fin k ↦
      Odd (Finset.univ.filter (fun a : Fin (k + 1) ↦
        a.1 ≤ i.1 ∧ Odd (vdeg H (p.getVert (D.segStart a))))).card) = I := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hprefix_parity i.1 i.2
  rw [hI_eq] at heul
  exact not_lt_of_ge heul hH_weight_lt

/-- **Hop diameter bound under `f` edge failures** (`main.tex:319, 628`, Afek et al. Theorem 2):
If a finite undirected positively weighted graph `G` has hop diameter at most `D`, then for every
failure set `F` with `|F| ≤ f`, `G - F` has hop diameter at most `(f + 1) * D + f`. -/
theorem hopDiameter_deleteEdgeSet_le [Finite V] {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {D f : ℕ} (hD : HasHopDiameter G w D)
    {F : Finset (Sym2 V)} (hF : F.card ≤ f) :
    HasHopDiameter (deleteEdgeSet G F) w ((f + 1) * D + f) := by
  rw [hasHopDiameter_iff]
  intro s t p hp
  obtain ⟨k, hkf, ⟨dec⟩⟩ := afek_path_concatenation hw hF (isReplacementPath_iff.mpr hp)
  have hpiece_le : ∀ i : Fin (k + 1), dec.segEnd i - dec.segStart i ≤ D := by
    intro i
    have hshort := dec.piece_shortest i
    have hlen := (hasHopDiameter_iff.mp hD) _ _ _ hshort
    simpa [length_subwalk] using hlen
  have hbound : ∀ (r : ℕ) (hr : r ≤ k), dec.segEnd ⟨r, by omega⟩ ≤ (r + 1) * D + r := by
    intro r
    induction r with
    | zero =>
      intro _
      have h0 := hpiece_le 0
      have hs0 := dec.start_zero
      change dec.segEnd 0 ≤ (0 + 1) * D + 0
      omega
    | succ r' ih =>
      intro hr
      have hprev := ih (by omega)
      have hstep : dec.segStart ⟨r' + 1, by omega⟩ = dec.segEnd ⟨r', by omega⟩ + 1 :=
        dec.step_succ ⟨r', by omega⟩
      have hcur := hpiece_le ⟨r' + 1, by omega⟩
      have hle_cur := dec.start_le_end ⟨r' + 1, by omega⟩
      have hstep2 : dec.segEnd ⟨r' + 1, by omega⟩ ≤ dec.segStart ⟨r' + 1, by omega⟩ + D := by omega
      nlinarith
  have hlast := hbound k le_rfl
  rw [show (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k from rfl, dec.end_last] at hlast
  nlinarith

/-- **Long shortest subpath extraction for Lemma 2** (`main.tex:1086-1092`):
Let `p` be a minimum-hop replacement path in `G - F` (`|F| ≤ f`) with at least `L / 2` edges,
where `4 * f + 2 ≤ L` and `K = L / (4 * f + 2)`. Then `p` contains indices `a ≤ b` with
`b - a = K` such that:
1. `P[a..b]` is a shortest path in the base graph `G` (and also in `G - F`) of length `K`, and
2. every shortest path in `G - F` between `p.getVert a` and `p.getVert b` has at least `K` edges. -/
theorem exists_long_base_shortest_subpath [Finite V] {G : SimpleGraph V} {w : V → V → ℝ≥0}
    (hw : IsPosWeight G w) {F : Finset (Sym2 V)} {f L : ℕ} (hF : F.card ≤ f)
    {s t : V} {p : (deleteEdgeSet G F).Walk s t}
    (hp : IsReplacementPath G w F p)
    (hminhop : ∀ q : (deleteEdgeSet G F).Walk s t, IsReplacementPath G w F q → p.length ≤ q.length)
    (hL : 4 * f + 2 ≤ L) (hplen : L ≤ 2 * p.length) :
    let K := L / (4 * f + 2)
    1 ≤ K ∧ K ≤ L ∧
    ∃ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ p.length),
      b - a = K ∧
      IsShortestPath G w (subwalk (p.mapLe (deleteEdgeSet_le G F)) a b hab (by simpa using hb)) ∧
      (∀ q : (deleteEdgeSet G F).Walk (p.getVert a) (p.getVert b),
        IsReplacementPath G w F q → K ≤ q.length) := by
  intro K
  have hKpos : 1 ≤ K := Nat.div_pos hL (by omega)
  have hKleL : K ≤ L := Nat.div_le_self L (4 * f + 2)
  have hKbound : 2 * ((f + 1) * K) ≤ L := by
    have hmul : (4 * f + 2) * K ≤ L := Nat.mul_div_le L (4 * f + 2)
    nlinarith
  obtain ⟨k, hkf, ⟨dec⟩⟩ := afek_path_concatenation hw hF hp
  have hex_long : ∃ i : Fin (k + 1), K ≤ dec.segEnd i - dec.segStart i := by
    by_contra hall
    push Not at hall
    have hpiece : ∀ i : Fin (k + 1), dec.segEnd i - dec.segStart i ≤ K - 1 := fun i ↦ by
      have := hall i; omega
    have hbound : ∀ (r : ℕ) (hr : r ≤ k), dec.segEnd ⟨r, by omega⟩ ≤ (r + 1) * (K - 1) + r := by
      intro r
      induction r with
      | zero =>
        intro _
        have h0 := hpiece 0
        have hs0 := dec.start_zero
        change dec.segEnd 0 ≤ (0 + 1) * (K - 1) + 0
        omega
      | succ r' ih =>
        intro hr
        have hprev := ih (by omega)
        have hstep : dec.segStart ⟨r' + 1, by omega⟩ = dec.segEnd ⟨r', by omega⟩ + 1 :=
          dec.step_succ ⟨r', by omega⟩
        have hcur := hpiece ⟨r' + 1, by omega⟩
        have hle_cur := dec.start_le_end ⟨r' + 1, by omega⟩
        have hstep2 : dec.segEnd ⟨r' + 1, by omega⟩ ≤
            dec.segStart ⟨r' + 1, by omega⟩ + (K - 1) := by omega
        nlinarith
    have hlast := hbound k le_rfl
    rw [show (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k from rfl, dec.end_last] at hlast
    have hsub1 : (k + 1) * (K - 1) + k + 1 = (k + 1) * K := by
      have : K = (K - 1) + 1 := by omega
      calc (k + 1) * (K - 1) + k + 1 = (k + 1) * (K - 1) + (k + 1) * 1 := by ring
        _ = (k + 1) * ((K - 1) + 1) := by rw [← mul_add]
        _ = (k + 1) * K := by rw [← this]
    have hple : p.length < (f + 1) * K := by nlinarith
    omega
  obtain ⟨i, hi⟩ := hex_long
  let a := dec.segStart i
  let b := a + K
  have hab : a ≤ b := by omega
  have hb_end : b ≤ dec.segEnd i := by omega
  have hb_len : b ≤ p.length := hb_end.trans (dec.end_le_length i)
  refine ⟨hKpos, hKleL, a, b, hab, hb_len, by omega, ?_, ?_⟩
  · have hpiece := isShortestPath_iff_le_all.mp (dec.piece_shortest i)
    rw [isShortestPath_iff_le_all]
    intro q
    let pG := p.mapLe (deleteEdgeSet_le G F)
    have hle := hpiece (q.append (subwalk pG b (dec.segEnd i) hb_end
      (by simpa [pG] using dec.end_le_length i)))
    rw [walkWeight_append, ← walkWeight_subwalk_add w pG hab hb_end
      (by simpa [pG] using dec.end_le_length i)] at hle
    exact le_of_add_le_add_right hle
  · intro q hq
    let pref := walkTake p a (hab.trans hb_len)
    let suff := walkDrop p b hb_len
    let qfull : (deleteEdgeSet G F).Walk s t := (pref.append q).append suff
    have hqfull_short : IsReplacementPath G w F qfull := by
      rw [isReplacementPath_iff, isShortestPath_iff]
      have hp_short := isReplacementPath_iff.mp hp
      have hp_ab := isShortestPath_iff.mp (isShortestPath_subwalk hp_short hab hb_len)
      have hq_short := isShortestPath_iff.mp (isReplacementPath_iff.mp hq)
      have hq_eq : walkWeight w q = walkWeight w (subwalk p a b hab hb_len) := by
        have h1 : (walkWeight w q : ℝ≥0∞) = (walkWeight w (subwalk p a b hab hb_len) : ℝ≥0∞) := by
          rw [hq_short, hp_ab]
        exact ENNReal.coe_inj.mp h1
      have hw_qfull : walkWeight w qfull = walkWeight w p := by
        simp only [qfull, walkWeight_append, hq_eq, pref, suff]
        rw [walkWeight_walkTake_add_subwalk w p hab hb_len,
          ← walkWeight_append, walkTake_append_walkDrop]
      rw [hw_qfull]
      exact isShortestPath_iff.mp hp_short
    have hlen_le := hminhop qfull hqfull_short
    have hqfull_len : qfull.length = a + q.length + (p.length - b) := by
      simp [qfull, pref, suff, SimpleGraph.Walk.length_append]
    omega

end PathConcatenation

end Papers.arxiv_2304_14184
