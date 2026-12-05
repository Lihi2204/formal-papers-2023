module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikio Ichishima, Francesc A.
   Muntaner-Batle, "Non-isomorphic graphs with common degree sequences", arXiv:2303.07630,
   https://arxiv.org/abs/2303.07630v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2303_07630.DegreeSeqOps

/-!
# Main Results: Infinite Families of Sequences with Prescribed Realization Counts

This module formalizes Section 2 of Ichishima and Muntaner-Batle (`arXiv:2303.07630`):

1. The iterated sequence operator `iterDegSeq` corresponding to `S₀^{(i)}` and its recurrence
   `iterDegSeq s₀ (l + 1) = stepDegSeq (iterDegSeq s₀ l)`.
2. The main theorem (`main`, matching `\label{main}`): if a graphical sequence `S₀` is realized
   by `k ≥ 1` non-isomorphic graphs, then every `S₀^{(i)}` (`i ≥ 1`) is graphical, increasing,
   and realized by `k` connected non-isomorphic graphs (all realizations of `S₀^{(i)}` are
   connected), together with the unconditional infinitude corollary (`infinitelyMany_realizesCount`,
   matching the summary statement at `main.tex:255-257`, clarifying that the sequence orders grow
   as `n + 2i`).
3. The even-order uniqueness corollary (`main2`, matching `\label{main2}` under the abstract's
   `Even n` hypothesis): for every positive even integer `n`, there exists a unique graph of
   order `n` up to isomorphism realizing `Sₙ : 1, 2, ..., n/2, n/2, ..., n - 1`.
4. Non-degenerate intended-domain witnesses (`realizesCount [1, 1, 2, 2, 2] = 2` via `P₅` and
   `K₂ ⊕g K₃`, yielding `connectedRealizesCount (iterDegSeq [1, 1, 2, 2, 2] i) = 2` for all
   `i ≥ 1`, alongside the `k = 1` uniqueness witness for `n = 4`).

## Main declarations

* `Papers.arxiv_2303_07630.iterDegSeq`
* `Papers.arxiv_2303_07630.main`
* `Papers.arxiv_2303_07630.infinitelyMany_realizesCount`
* `Papers.arxiv_2303_07630.imoDegreeSeq`
* `Papers.arxiv_2303_07630.main2`
* `Papers.arxiv_2303_07630.realizesCount_witness_two`
* `Papers.arxiv_2303_07630.main_witness_two`
* `Papers.arxiv_2303_07630.main2_witness_four`

## Source correspondence

`main.tex` (`arXiv:2303.07630`):
* `\label{main}` (`main.tex:191-245`): `iterDegSeq`, `main`.
* Observation (`main.tex:247`) & `\label{main2}` (`main.tex:250-253`; cf. Abstract
  `main.tex:67-73`): `realizesCount_pair_one`, `imoDegreeSeq`, `main2`.
* Summary remark (`main.tex:255-257`): `infinitelyMany_realizesCount` (see
  `README.md#formalization-notes` §2 for
  the order typo "of order $n$ each" in `main.tex:256`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2303_07630/Errata.lean` for the missing
`Even n` hypothesis in `\label{main2}` (`main.tex:252`) and the fixed-order typo in the closing
summary (`main.tex:255-256`).
-/

public section

namespace Papers.arxiv_2303_07630

open SimpleGraph

section IteratedSequence

/-- The `i`-th iterated degree sequence `S₀^{(i)}` built from `s₀ = [a₁, ..., aₙ]`:
`1, ..., i, a₁ + i, ..., aₙ + i, n + i, ..., n + 2i - 1`. -/
def iterDegSeq (s₀ : List ℕ) (i : ℕ) : List ℕ :=
  (List.range i).map (· + 1) ++ s₀.map (· + i) ++
    (List.range i).map (fun j ↦ s₀.length + i + j)

/-- Definitional unfolding lemma for `iterDegSeq`. -/
theorem iterDegSeq_def (s₀ : List ℕ) (i : ℕ) :
    iterDegSeq s₀ i =
      (List.range i).map (· + 1) ++ s₀.map (· + i) ++
        (List.range i).map (fun j ↦ s₀.length + i + j) := by
  rfl

/-- Base case `S₀^{(0)} = S₀`. -/
@[simp]
theorem iterDegSeq_zero (s₀ : List ℕ) : iterDegSeq s₀ 0 = s₀ := by
  simp [iterDegSeq_def]

/-- Length of `iterDegSeq s₀ i`: adding `i` isolated/universal pairs adds `2 * i` vertices. -/
@[simp]
theorem length_iterDegSeq (s₀ : List ℕ) (i : ℕ) :
    (iterDegSeq s₀ i).length = s₀.length + 2 * i := by
  simp only [iterDegSeq_def, List.length_append, List.length_map, List.length_range]
  omega

/-- First step `S₀^{(1)} = [1] ++ s₀.map (· + 1) ++ [n + 1]`. -/
theorem iterDegSeq_one (s₀ : List ℕ) :
    iterDegSeq s₀ 1 = [1] ++ s₀.map (· + 1) ++ [s₀.length + 1] := by
  simp [iterDegSeq_def, List.range_one]

/-- Second step `S₀^{(2)} = [1, 2] ++ s₀.map (· + 2) ++ [n + 2, n + 3]`. -/
theorem iterDegSeq_two (s₀ : List ℕ) :
    iterDegSeq s₀ 2 = [1, 2] ++ s₀.map (· + 2) ++ [s₀.length + 2, s₀.length + 3] := by
  simp [iterDegSeq_def, List.range_succ, Nat.add_assoc]

/-- Third step `S₀^{(3)} = [1, 2, 3] ++ s₀.map (· + 3) ++ [n + 3, n + 4, n + 5]`. -/
theorem iterDegSeq_three (s₀ : List ℕ) :
    iterDegSeq s₀ 3 =
      [1, 2, 3] ++ s₀.map (· + 3) ++ [s₀.length + 3, s₀.length + 4, s₀.length + 5] := by
  simp [iterDegSeq_def, List.range_succ, Nat.add_assoc]

/-- Recurrence relating consecutive iterated sequences: `iterDegSeq s₀ (l + 1)` equals
`stepDegSeq (iterDegSeq s₀ l)`. -/
theorem iterDegSeq_succ (s₀ : List ℕ) (l : ℕ) :
    iterDegSeq s₀ (l + 1) = stepDegSeq (iterDegSeq s₀ l) := by
  simp only [iterDegSeq_def, stepDegSeq_def, List.length_append, List.length_map,
    List.length_range, List.map_append, List.map_map]
  have hL : (List.range (l + 1)).map (· + 1) =
      1 :: (List.range l).map (Function.comp (· + 1) (· + 1)) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  have hM : s₀.map (· + (l + 1)) = s₀.map (Function.comp (· + 1) (· + l)) := by
    refine List.map_congr_left fun a _ ↦ ?_
    dsimp [Function.comp]
    omega
  have hR : (List.range (l + 1)).map (fun j ↦ s₀.length + (l + 1) + j) =
      (List.range l).map (Function.comp (· + 1) (fun j ↦ s₀.length + l + j)) ++
        [l + s₀.length + l + 1] := by
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun j _ ↦ ?_) ?_
    · dsimp [Function.comp]
      omega
    · congr 1
      omega
  rw [hL, hM, hR]
  simp only [List.append_assoc, List.cons_append]

private lemma pairwise_le_map_add (l : List ℕ) (c : ℕ)
    (hl : l.Pairwise (· ≤ ·)) : (l.map (· + c)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  exact hl.imp fun {a b} hab ↦ Nat.add_le_add_right hab c

private lemma pairwise_le_range_add (i c : ℕ) :
    ((List.range i).map (fun j ↦ c + j)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  refine List.pairwise_lt_range.imp fun {a b} hab ↦ by omega

private lemma pairwise_le_iterDegSeq {s₀ : List ℕ} (hs₀_sorted : s₀.Pairwise (· ≤ ·))
    (hs₀_bound : ∀ x ∈ s₀, x < s₀.length) (i : ℕ) :
    (iterDegSeq s₀ i).Pairwise (· ≤ ·) := by
  rw [iterDegSeq_def]
  have h1 : ((List.range i).map (· + 1)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun {a b} hab ↦ by omega
  have h2 : (s₀.map (· + i)).Pairwise (· ≤ ·) := pairwise_le_map_add s₀ i hs₀_sorted
  have h3 : ((List.range i).map (fun j ↦ s₀.length + i + j)).Pairwise (· ≤ ·) :=
    pairwise_le_range_add i (s₀.length + i)
  have h12 : ((List.range i).map (· + 1) ++ s₀.map (· + i)).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨h1, h2, fun a ha b hb ↦ ?_⟩
    rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hb with ⟨y, _, rfl⟩
    rw [List.mem_range] at hx
    omega
  refine List.pairwise_append.mpr ⟨h12, h3, fun a ha b hb ↦ ?_⟩
  rcases List.mem_map.mp hb with ⟨z, _, rfl⟩
  rcases List.mem_append.mp ha with ha1 | ha2
  · rcases List.mem_map.mp ha1 with ⟨x, hx, rfl⟩
    rw [List.mem_range] at hx
    omega
  · rcases List.mem_map.mp ha2 with ⟨y, hy, rfl⟩
    have hy_lt : y < s₀.length := hs₀_bound y hy
    omega

end IteratedSequence

section MainTheorem

private lemma exists_realizesDegSeq_iterDegSeq {s₀ : List ℕ}
    (hs₀ : SimpleGraph.IsGraphical (fun j : Fin s₀.length ↦ s₀[j])) (i : ℕ) :
    ∃ G : SimpleGraph (Fin (iterDegSeq s₀ i).length), RealizesDegSeq G (iterDegSeq s₀ i) := by
  induction i with
  | zero =>
    obtain ⟨G, hG⟩ := (isGraphical_iff_exists_realizesDegSeq s₀).mp hs₀
    let φ : Fin (iterDegSeq s₀ 0).length ≃ Fin s₀.length := finCongr (by simp [iterDegSeq_zero])
    refine ⟨G.comap φ, ?_⟩
    rw [realizesDegSeq_iso_iff (Iso.comap φ G)]
    simpa [iterDegSeq_zero] using hG
  | succ l ih =>
    rcases ih with ⟨G, hG⟩
    have hstep := realizesDegSeq_addIsolatedAndUniversal hG
    let ψ : ((Fin (iterDegSeq s₀ l).length ⊕ Unit) ⊕ Unit) ≃
        Fin (iterDegSeq s₀ (l + 1)).length :=
      (Equiv.sumCongr (Fintype.equivFin (Fin (iterDegSeq s₀ l).length ⊕ Unit))
        (Equiv.refl Unit)).trans
        ((Fintype.equivFin (Fin (Fintype.card (Fin (iterDegSeq s₀ l).length ⊕ Unit)) ⊕ Unit)).trans
          (finCongr (by simp [Fintype.card_sum]; omega)))
    refine ⟨(addIsolatedAndUniversal G).comap ψ.symm, ?_⟩
    rw [realizesDegSeq_iso_iff (Iso.comap ψ.symm (addIsolatedAndUniversal G)), iterDegSeq_succ]
    exact hstep

private lemma realizations_iterDegSeq_graphical {s₀ : List ℕ}
    (hs₀ : SimpleGraph.IsGraphical (fun j : Fin s₀.length ↦ s₀[j])) (i : ℕ) :
    SimpleGraph.IsGraphical (fun j : Fin (iterDegSeq s₀ i).length ↦ (iterDegSeq s₀ i)[j]) :=
  (isGraphical_iff_exists_realizesDegSeq (iterDegSeq s₀ i)).mpr
    (exists_realizesDegSeq_iterDegSeq hs₀ i)

private lemma realizesCount_iterDegSeq {s₀ : List ℕ} (i : ℕ) :
    realizesCount (iterDegSeq s₀ i) = realizesCount s₀ := by
  induction i with
  | zero => simp [iterDegSeq_zero]
  | succ l ih => rw [iterDegSeq_succ, realizesCount_stepDegSeq, ih]

/-- **Main theorem on degree-sequence families**: let `s₀` be an increasing graphical degree
sequence realized by exactly `k` (`1 ≤ k`) non-isomorphic simple graphs. Then for every `i ≥ 1`,
the iterated sequence `iterDegSeq s₀ i` is graphical and increasing, every graph realizing it is
connected, and both the number of connected non-isomorphic realizations and the total number of
non-isomorphic realizations equal `k` (with `1 ≤ connectedRealizesCount (iterDegSeq s₀ i)`). -/
theorem main (s₀ : List ℕ) (hs₀_sorted : s₀.Pairwise (· ≤ ·))
    (hs₀_graph : SimpleGraph.IsGraphical (fun j : Fin s₀.length ↦ s₀[j]))
    {k : ℕ} (hk_pos : 1 ≤ k) (hk : realizesCount s₀ = k) (i : ℕ) (hi : 1 ≤ i) :
    SimpleGraph.IsGraphical (fun j : Fin (iterDegSeq s₀ i).length ↦ (iterDegSeq s₀ i)[j]) ∧
      (iterDegSeq s₀ i).Pairwise (· ≤ ·) ∧
      (∀ C : UnlabeledGraph (iterDegSeq s₀ i).length,
        UnlabeledRealizesDegSeq (iterDegSeq s₀ i) C → liftUnlabeled (fun G ↦ G.Connected) C) ∧
      connectedRealizesCount (iterDegSeq s₀ i) = k ∧
      realizesCount (iterDegSeq s₀ i) = k ∧
      1 ≤ connectedRealizesCount (iterDegSeq s₀ i) := by
  obtain ⟨G₀, hG₀⟩ := (isGraphical_iff_exists_realizesDegSeq s₀).mp hs₀_graph
  have hs₀_bound : ∀ x ∈ s₀, x < s₀.length := fun x hx ↦ by
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    exact hG₀.lt_length ⟨j, hj⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hgraph := realizations_iterDegSeq_graphical hs₀_graph (m + 1)
  have hpair := pairwise_le_iterDegSeq hs₀_sorted hs₀_bound (m + 1)
  have hconn_all : ∀ C : UnlabeledGraph (iterDegSeq s₀ (m + 1)).length,
      UnlabeledRealizesDegSeq (iterDegSeq s₀ (m + 1)) C →
        liftUnlabeled (fun G ↦ G.Connected) C := by
    rw [iterDegSeq_succ]
    intro C hC
    exact connected_of_unlabeledRealizesDegSeq_stepDegSeq hC
  have hcnt_conn : connectedRealizesCount (iterDegSeq s₀ (m + 1)) = k := by
    rw [iterDegSeq_succ, connectedRealizesCount_stepDegSeq, realizesCount_iterDegSeq, hk]
  have hcnt : realizesCount (iterDegSeq s₀ (m + 1)) = k := by
    rw [realizesCount_iterDegSeq, hk]
  refine ⟨hgraph, hpair, hconn_all, hcnt_conn, hcnt, ?_⟩
  omega

/-- **Closing summary corollary (`main.tex:255-257`)**: if an increasing graphical sequence `s₀`
is realized by `k ≥ 1` non-isomorphic graphs, then there exist infinitely many distinct increasing
graphical sequences (namely `iterDegSeq s₀ (i + 1)` of strictly increasing orders
`s₀.length + 2 * (i + 1)`) each realized by `k` non-isomorphic graphs, all of which are
connected. -/
theorem infinitelyMany_realizesCount (s₀ : List ℕ) (hs₀_sorted : s₀.Pairwise (· ≤ ·))
    (hs₀_graph : SimpleGraph.IsGraphical (fun j : Fin s₀.length ↦ s₀[j]))
    {k : ℕ} (hk_pos : 1 ≤ k) (hk : realizesCount s₀ = k) :
    Set.Infinite
      {s : List ℕ |
        SimpleGraph.IsGraphical (fun j : Fin s.length ↦ s[j]) ∧
        s.Pairwise (· ≤ ·) ∧
        (∀ C : UnlabeledGraph s.length,
          UnlabeledRealizesDegSeq s C → liftUnlabeled (fun G ↦ G.Connected) C) ∧
        connectedRealizesCount s = k ∧
        realizesCount s = k} := by
  let f : ℕ → List ℕ := fun i ↦ iterDegSeq s₀ (i + 1)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hlen := congrArg List.length hij
    simp only [f, length_iterDegSeq] at hlen
    omega
  refine Set.infinite_of_injective_forall_mem hf_inj fun i ↦ ?_
  have hm := main s₀ hs₀_sorted hs₀_graph hk_pos hk (i + 1) (Nat.succ_pos i)
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩

end MainTheorem

section CorollaryIMO

/-- The even-order degree sequence `Sₙ : 1, 2, ..., n/2, n/2, n/2 + 1, ..., n - 1`. -/
def imoDegreeSeq (n : ℕ) : List ℕ :=
  (List.range (n / 2)).map (· + 1) ++ (List.range (n / 2)).map (· + (n / 2))

/-- Definitional unfolding lemma for `imoDegreeSeq`. -/
theorem imoDegreeSeq_def (n : ℕ) :
    imoDegreeSeq n =
      (List.range (n / 2)).map (· + 1) ++ (List.range (n / 2)).map (· + (n / 2)) := by
  rfl

/-- For even `n`, `imoDegreeSeq n` has length `n`. -/
theorem length_imoDegreeSeq_of_even {n : ℕ} (hn : Even n) : (imoDegreeSeq n).length = n := by
  rcases hn with ⟨m, rfl⟩
  simp only [imoDegreeSeq_def, List.length_append, List.length_map, List.length_range]
  omega

/-- For `n = 2 * (i + 1)`, `imoDegreeSeq n` coincides with `iterDegSeq [1, 1] i`. -/
theorem imoDegreeSeq_two_mul_succ (i : ℕ) :
    imoDegreeSeq (2 * (i + 1)) = iterDegSeq [1, 1] i := by
  have hdiv : (2 * (i + 1)) / 2 = i + 1 := by omega
  rw [imoDegreeSeq_def, hdiv, iterDegSeq_def]
  have h1 : (List.range (i + 1)).map (· + 1) = (List.range i).map (· + 1) ++ [i + 1] := by
    rw [List.range_succ, List.map_append, List.map_singleton]
  have h2 : (List.range (i + 1)).map (· + (i + 1)) =
      [i + 1] ++ (List.range i).map (fun j ↦ ([1, 1] : List ℕ).length + i + j) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons (by omega) (List.map_congr_left fun j _ ↦ ?_)
    simp [Function.comp]
    omega
  have hmid : ([1, 1] : List ℕ).map (· + i) = [i + 1, i + 1] := by
    simp only [List.map_cons, List.map_nil]
    exact congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega) rfl)
  rw [h1, h2, hmid]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- A simple graph on `Fin 2` realizes `[1, 1]` if and only if it is the complete graph `K₂`. -/
theorem realizesDegSeq_pair_one_iff (G : SimpleGraph (Fin 2)) :
    RealizesDegSeq G [1, 1] ↔ G = ⊤ := by
  classical
  rw [realizesDegSeq_iff]
  constructor
  · rintro ⟨e, he⟩
    have hdeg0 : G.degree (e 0) = 1 := by
      rw [← G.ncard_neighborSet (e 0), he 0]
      rfl
    have hadj : G.Adj (e 0) (e 1) := by
      have hne_empty : (G.neighborFinset (e 0)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        have := congrArg Finset.card h0
        rw [G.card_neighborFinset_eq_degree, hdeg0] at this
        simp at this
      rcases hne_empty with ⟨w, hw⟩
      rw [mem_neighborFinset] at hw
      have hw_ne : w ≠ e 0 := hw.ne'
      have hw_eq : w = e 1 := by
        rcases Fin.exists_fin_two.mp ⟨e.symm w, rfl⟩ with h0 | h1
        · exact absurd (by simpa [h0] using (e.apply_symm_apply w).symm) hw_ne
        · simpa [h1] using (e.apply_symm_apply w).symm
      exact hw_eq ▸ hw
    ext u v
    rcases Fin.exists_fin_two.mp ⟨e.symm u, rfl⟩ with hu | hu <;>
      rcases Fin.exists_fin_two.mp ⟨e.symm v, rfl⟩ with hv | hv
    · have : u = v := e.symm.injective (hu.trans hv.symm)
      subst this; simp
    · have hu' : u = e 0 := by simpa [hu] using (e.apply_symm_apply u).symm
      have hv' : v = e 1 := by simpa [hv] using (e.apply_symm_apply v).symm
      subst hu' hv'; simp [hadj, e.injective.ne (by decide : (0 : Fin 2) ≠ 1)]
    · have hu' : u = e 1 := by simpa [hu] using (e.apply_symm_apply u).symm
      have hv' : v = e 0 := by simpa [hv] using (e.apply_symm_apply v).symm
      subst hu' hv'; simp [hadj.symm, e.injective.ne (by decide : (1 : Fin 2) ≠ 0)]
    · have : u = v := e.symm.injective (hu.trans hv.symm)
      subst this; simp
  · rintro rfl
    refine ⟨Equiv.refl _, fun i ↦ ?_⟩
    fin_cases i
    · rw [SimpleGraph.ncard_neighborSet, SimpleGraph.complete_graph_degree]
      rfl
    · rw [SimpleGraph.ncard_neighborSet, SimpleGraph.complete_graph_degree]
      rfl

/-- There is a unique unlabeled simple graph of order `2` realizing `[1, 1]` (namely `K₂`). -/
theorem realizesCount_pair_one : realizesCount [1, 1] = 1 := by
  rw [realizesCount_def]
  have huniq : Unique {C : UnlabeledGraph ([1, 1] : List ℕ).length //
      UnlabeledRealizesDegSeq [1, 1] C} :=
    { default := ⟨Quotient.mk (isoSetoid (Fin 2)) (⊤ : SimpleGraph (Fin 2)), by
        change UnlabeledRealizesDegSeq [1, 1]
          (Quotient.mk (isoSetoid (Fin ([1, 1] : List ℕ).length)) (⊤ : SimpleGraph (Fin 2)))
        rw [unlabeledRealizesDegSeq_mk]
        exact (realizesDegSeq_pair_one_iff ⊤).mpr rfl⟩
      uniq := by
        rintro ⟨C, hC⟩
        apply Subtype.ext
        induction C using Quotient.inductionOn with
        | _ G =>
          rw [unlabeledRealizesDegSeq_mk, realizesDegSeq_pair_one_iff] at hC
          subst hC
          rfl }
  exact Nat.card_unique

/-- **Uniqueness for `Sₙ` of positive even order**: for every positive even integer `n`, there
exists a unique connected simple graph of order `n` (up to isomorphism) realizing
`imoDegreeSeq n`. -/
theorem main2 (n : ℕ) (hn_pos : 0 < n) (hn_even : Even n) :
    realizesCount (imoDegreeSeq n) = 1 ∧
      connectedRealizesCount (imoDegreeSeq n) = 1 ∧
      (∃ G : SimpleGraph (Fin n),
        RealizesDegSeq G (imoDegreeSeq n) ∧
        G.Connected ∧
        ∀ H : SimpleGraph (Fin n), RealizesDegSeq H (imoDegreeSeq n) → Nonempty (H ≃g G)) := by
  rcases hn_even with ⟨m, rfl⟩
  obtain ⟨i, him⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  have h2m : m + m = 2 * (i + 1) := by omega
  rw [h2m]
  have hseq : imoDegreeSeq (2 * (i + 1)) = iterDegSeq [1, 1] i := imoDegreeSeq_two_mul_succ i
  have hcnt : realizesCount (imoDegreeSeq (2 * (i + 1))) = 1 := by
    rw [hseq, realizesCount_iterDegSeq, realizesCount_pair_one]
  have hconn_cnt : connectedRealizesCount (imoDegreeSeq (2 * (i + 1))) = 1 := by
    cases i with
    | zero =>
      rw [hseq, iterDegSeq_zero, connectedRealizesCount_def]
      have huniq : Unique {C : UnlabeledGraph ([1, 1] : List ℕ).length //
          UnlabeledRealizesDegSeq [1, 1] C ∧ liftUnlabeled (fun G ↦ G.Connected) C} :=
        { default := ⟨Quotient.mk (isoSetoid (Fin 2)) (⊤ : SimpleGraph (Fin 2)), by
            change UnlabeledRealizesDegSeq [1, 1]
                (Quotient.mk (isoSetoid (Fin ([1, 1] : List ℕ).length))
                  (⊤ : SimpleGraph (Fin 2))) ∧
              liftUnlabeled (fun G ↦ G.Connected)
                (Quotient.mk (isoSetoid (Fin ([1, 1] : List ℕ).length))
                  (⊤ : SimpleGraph (Fin 2)))
            rw [unlabeledRealizesDegSeq_mk, liftUnlabeled_mk (fun φ ↦ φ.connected_iff)]
            refine ⟨(realizesDegSeq_pair_one_iff ⊤).mpr rfl, ?_⟩
            exact Connected.of_isUniversal (v := 0) fun w hne ↦ hne⟩
          uniq := by
            rintro ⟨C, hC, _⟩
            apply Subtype.ext
            induction C using Quotient.inductionOn with
            | _ G =>
              rw [unlabeledRealizesDegSeq_mk, realizesDegSeq_pair_one_iff] at hC
              subst hC
              rfl }
      exact Nat.card_unique
    | succ l =>
      have hs₀_sorted : ([1, 1] : List ℕ).Pairwise (· ≤ ·) := by decide
      have hs₀_graph : SimpleGraph.IsGraphical
          (fun j : Fin ([1, 1] : List ℕ).length ↦ ([1, 1] : List ℕ)[j]) :=
        (isGraphical_iff_exists_realizesDegSeq [1, 1]).mpr
          ⟨⊤, (realizesDegSeq_pair_one_iff ⊤).mpr rfl⟩
      have hm := main [1, 1] hs₀_sorted hs₀_graph (le_refl 1) realizesCount_pair_one
        (l + 1) (Nat.le_add_left 1 l)
      rw [hseq]
      exact hm.2.2.2.1
  have hex_unlabeled : ∃ C : UnlabeledGraph (imoDegreeSeq (2 * (i + 1))).length,
      UnlabeledRealizesDegSeq (imoDegreeSeq (2 * (i + 1))) C := by
    have hpos : 0 < Nat.card {C : UnlabeledGraph (imoDegreeSeq (2 * (i + 1))).length //
        UnlabeledRealizesDegSeq (imoDegreeSeq (2 * (i + 1))) C} := by
      rw [← realizesCount_def, hcnt]
      exact Nat.one_pos
    obtain ⟨⟨C, hC⟩⟩ := Nat.card_pos_iff.mp hpos
    exact ⟨C, hC⟩
  rcases hex_unlabeled with ⟨C, hC⟩
  have hlen : (imoDegreeSeq (2 * (i + 1))).length = 2 * (i + 1) :=
    length_imoDegreeSeq_of_even ⟨i + 1, by omega⟩
  let G : SimpleGraph (Fin (2 * (i + 1))) := C.out.comap (finCongr hlen).symm
  have hG_iso : Nonempty (G ≃g C.out) := ⟨Iso.comap (finCongr hlen).symm C.out⟩
  obtain ⟨φG⟩ := hG_iso
  have hG_real : RealizesDegSeq G (imoDegreeSeq (2 * (i + 1))) := by
    rw [realizesDegSeq_iso_iff φG]
    rw [← unlabeledRealizesDegSeq_mk (imoDegreeSeq (2 * (i + 1))) C.out, Quotient.out_eq]
    exact hC
  have hG_conn : G.Connected := by
    cases i with
    | zero =>
      rw [hseq, iterDegSeq_zero] at hG_real
      have hG_top : G = ⊤ := (realizesDegSeq_pair_one_iff G).mp hG_real
      rw [hG_top]
      exact Connected.of_isUniversal (v := (0 : Fin 2)) fun w hne ↦ hne
    | succ l =>
      rw [hseq, iterDegSeq_succ] at hG_real
      exact connected_of_realizesDegSeq_stepDegSeq hG_real
  have huniq : ∀ H : SimpleGraph (Fin (2 * (i + 1))),
      RealizesDegSeq H (imoDegreeSeq (2 * (i + 1))) → Nonempty (H ≃g G) := by
    intro H hH
    let H' : SimpleGraph (Fin (imoDegreeSeq (2 * (i + 1))).length) := H.comap (finCongr hlen)
    have hH'_iso : Nonempty (H' ≃g H) := ⟨Iso.comap (finCongr hlen) H⟩
    obtain ⟨φH⟩ := hH'_iso
    have hH'_real : UnlabeledRealizesDegSeq (imoDegreeSeq (2 * (i + 1)))
        (Quotient.mk (isoSetoid _) H') := by
      rw [unlabeledRealizesDegSeq_mk, realizesDegSeq_iso_iff φH]
      exact hH
    have hsub : Subsingleton {C : UnlabeledGraph (imoDegreeSeq (2 * (i + 1))).length //
        UnlabeledRealizesDegSeq (imoDegreeSeq (2 * (i + 1))) C} := by
      apply Nat.card_eq_one_iff_unique.mp (by rw [← realizesCount_def, hcnt]) |>.1
    have hEq : Quotient.mk (isoSetoid _) H' = C := by
      have := hsub.elim ⟨Quotient.mk (isoSetoid _) H', hH'_real⟩ ⟨C, hC⟩
      exact congrArg Subtype.val this
    obtain ⟨ψ⟩ := (isoSetoid_iff H' C.out).mp (Quotient.exact (hEq.trans (Quotient.out_eq C).symm))
    exact ⟨φH.symm.trans (ψ.trans φG.symm)⟩
  exact ⟨hcnt, hconn_cnt, ⟨G, hG_real, hG_conn, huniq⟩⟩

end CorollaryIMO

section NonVacuityWitnesses

private def witnessEquiv : Fin 5 ≃ Fin 2 ⊕ Fin 3 where
  toFun := ![.inl 0, .inl 1, .inr 0, .inr 1, .inr 2]
  invFun := Sum.elim ![0, 1] ![2, 3, 4]
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with (i | i) <;> fin_cases i <;> rfl

private def witnessK2PlusK3 : SimpleGraph (Fin 5) :=
  ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).comap witnessEquiv

private lemma witnessK2PlusK3_iso :
    Nonempty (witnessK2PlusK3 ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))) :=
  ⟨Iso.comap witnessEquiv _⟩

private lemma not_connected_witnessK2PlusK3 : ¬ witnessK2PlusK3.Connected := by
  obtain ⟨φ⟩ := witnessK2PlusK3_iso
  rw [φ.connected_iff]
  exact not_connected_sum

private lemma connected_pathGraph_five : (pathGraph 5).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hwalk : ∀ k : Fin 5, (pathGraph 5).Reachable 0 k := by
    intro k
    rcases k with ⟨k, hk⟩
    induction k with
    | zero => exact Reachable.refl 0
    | succ m ih =>
      have hm : m < 5 := by omega
      have hadj : (pathGraph 5).Adj ⟨m, hm⟩ ⟨m + 1, hk⟩ := by
        rw [pathGraph_adj]
        left
        rfl
      exact (ih hm).trans hadj.reachable
  exact (hwalk u).symm.trans (hwalk v)

private lemma realizesDegSeq_witnessK2PlusK3 :
    RealizesDegSeq witnessK2PlusK3 [1, 1, 2, 2, 2] := by
  obtain ⟨φ⟩ := witnessK2PlusK3_iso
  rw [realizesDegSeq_iso_iff φ, realizesDegSeq_iff]
  refine ⟨witnessEquiv, fun i ↦ ?_⟩
  fin_cases i
  · change (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).neighborSet
      (.inl 0)).ncard = 1
    rw [neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective,
      SimpleGraph.ncard_neighborSet, SimpleGraph.complete_graph_degree]
    decide
  · change (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).neighborSet
      (.inl 1)).ncard = 1
    rw [neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective,
      SimpleGraph.ncard_neighborSet, SimpleGraph.complete_graph_degree]
    decide
  · change (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).neighborSet
      (.inr 0)).ncard = 2
    rw [neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective,
      SimpleGraph.ncard_neighborSet, SimpleGraph.complete_graph_degree]
    decide
  · change (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).neighborSet
      (.inr 1)).ncard = 2
    rw [neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective,
      SimpleGraph.ncard_neighborSet, SimpleGraph.complete_graph_degree]
    decide
  · change (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).neighborSet
      (.inr 2)).ncard = 2
    rw [neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective,
      SimpleGraph.ncard_neighborSet, SimpleGraph.complete_graph_degree]
    decide

private lemma realizesDegSeq_pathGraph_five :
    RealizesDegSeq (pathGraph 5) [1, 1, 2, 2, 2] := by
  classical
  rw [realizesDegSeq_iff]
  let e : Fin 5 ≃ Fin 5 :=
    { toFun := ![0, 4, 1, 2, 3]
      invFun := ![0, 2, 3, 4, 1]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  refine ⟨e, fun i ↦ ?_⟩
  rw [SimpleGraph.ncard_neighborSet]
  fin_cases i <;> decide

private def pathIsoOfTriad {G : SimpleGraph (Fin 5)}
    {x y z : Fin 5}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (h_exhaust : ∀ v : Fin 5, v = 0 ∨ v = x ∨ v = z ∨ v = y ∨ v = 1)
    (h01 : ¬ G.Adj 0 1) (h0x : G.Adj 0 x) (h1y : G.Adj 1 y)
    (hzx_adj : G.Adj z x) (hzy_adj : G.Adj z y) (hxy_nadj : ¬ G.Adj x y)
    (h0_uniq : ∀ w, G.Adj 0 w → w = x) (h1_uniq : ∀ w, G.Adj 1 w → w = y) :
    G ≃g pathGraph 5 :=
  let toFun : Fin 5 → Fin 5 := fun v ↦
    if v = 0 then 0 else if v = x then 1 else if v = z then 2 else if v = y then 3 else 4
  have hf0 : toFun 0 = 0 := by simp [toFun]
  have hfx : toFun x = 1 := by simp [toFun, hx0]
  have hfz : toFun z = 2 := by simp [toFun, hz0, hzx]
  have hfy : toFun y = 3 := by simp [toFun, hy0, hxy.symm, hzy.symm]
  have hf1 : toFun 1 = 4 := by simp [toFun, hx1.symm, hz1.symm, hy1.symm]
  let σ : Fin 5 ≃ Fin 5 :=
    { toFun := toFun
      invFun := ![0, x, z, y, 1]
      left_inv := fun v ↦ by
        rcases h_exhaust v with hv | hv | hv | hv | hv
        · rw [hv, hf0]; rfl
        · rw [hv, hfx]; rfl
        · rw [hv, hfz]; rfl
        · rw [hv, hfy]; rfl
        · rw [hv, hf1]; rfl
      right_inv := fun i ↦ by
        fin_cases i
        · exact hf0
        · exact hfx
        · exact hfz
        · exact hfy
        · exact hf1 }
  { toEquiv := σ
    map_rel_iff' := by
      intro a b
      have h10 : ¬ G.Adj 1 0 := fun h ↦ h01 h.symm
      have h0z : ¬ G.Adj 0 z := fun h ↦ hzx (h0_uniq z h)
      have hz0' : ¬ G.Adj z 0 := fun h ↦ h0z h.symm
      have h0y : ¬ G.Adj 0 y := fun h ↦ hxy.symm (h0_uniq y h)
      have hy0' : ¬ G.Adj y 0 := fun h ↦ h0y h.symm
      have h1x : ¬ G.Adj 1 x := fun h ↦ hxy (h1_uniq x h)
      have hx1' : ¬ G.Adj x 1 := fun h ↦ h1x h.symm
      have h1z : ¬ G.Adj 1 z := fun h ↦ hzy (h1_uniq z h)
      have hz1' : ¬ G.Adj z 1 := fun h ↦ h1z h.symm
      have hyx_nadj : ¬ G.Adj y x := fun h ↦ hxy_nadj h.symm
      rcases h_exhaust a with rfl | rfl | rfl | rfl | rfl <;>
        rcases h_exhaust b with rfl | rfl | rfl | rfl | rfl <;>
        simp [σ, hf0, hfx, hfz, hfy, hf1, pathGraph_adj, h01, h10, h0x, h0x.symm, h1y, h1y.symm,
          hzx_adj, hzx_adj.symm, hzy_adj, hzy_adj.symm, hxy_nadj, hyx_nadj,
          h0z, hz0', h0y, hy0', h1x, hx1', h1z, hz1'] }

private lemma deg_witness_classify {G : SimpleGraph (Fin 5)} [DecidableRel G.Adj]
    (h0 : G.degree 0 = 1) (h1 : G.degree 1 = 1) (h2 : G.degree 2 = 2)
    (h3 : G.degree 3 = 2) (h4 : G.degree 4 = 2) :
    Nonempty (G ≃g witnessK2PlusK3) ∨ Nonempty (G ≃g pathGraph 5) := by
  classical
  have hdeg_card : ∀ u : Fin 5, (G.neighborFinset u).card = G.degree u := fun u ↦ rfl
  have hex_adj : ∀ u : Fin 5, G.degree u = 1 → ∃! v : Fin 5, G.Adj u v := fun u hu ↦ by
    have hcard1 : (G.neighborFinset u).card = 1 := by simpa [hdeg_card] using hu
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨v, (mem_neighborFinset G u v).mp (by rw [hv]; exact Finset.mem_singleton_self v),
      fun w hw ↦ ?_⟩
    have hmem : w ∈ G.neighborFinset u := (mem_neighborFinset G u w).mpr hw
    rw [hv, Finset.mem_singleton] at hmem
    exact hmem
  by_cases h01 : G.Adj 0 1
  · left
    obtain ⟨_, _, hu₀_uniq⟩ := hex_adj 0 h0
    obtain ⟨_, _, hu₁_uniq⟩ := hex_adj 1 h1
    have hn0 : ∀ w : Fin 5, G.Adj 0 w ↔ w = 1 := fun w ↦
      ⟨fun h ↦ (hu₀_uniq w h).trans (hu₀_uniq 1 h01).symm, fun hw ↦ hw ▸ h01⟩
    have hn1 : ∀ w : Fin 5, G.Adj 1 w ↔ w = 0 := fun w ↦
      ⟨fun h ↦ (hu₁_uniq w h).trans (hu₁_uniq 0 h01.symm).symm, fun hw ↦ hw ▸ h01.symm⟩
    have h234 : ∀ u : Fin 5, u = 2 ∨ u = 3 ∨ u = 4 →
        G.neighborFinset u ⊆ {2, 3, 4} := fun u hu w hw ↦ by
      rw [mem_neighborFinset] at hw
      have hw0 : w ≠ 0 := fun h ↦ by
        subst h
        have := (hn0 u).mp hw.symm
        rcases hu with rfl | rfl | rfl <;> exact absurd this (by decide)
      have hw1 : w ≠ 1 := fun h ↦ by
        subst h
        have := (hn1 u).mp hw.symm
        rcases hu with rfl | rfl | rfl <;> exact absurd this (by decide)
      fin_cases w <;> simp_all
    have hsub_eq : ∀ u : Fin 5, u = 2 ∨ u = 3 ∨ u = 4 →
        G.neighborFinset u = ({2, 3, 4} : Finset (Fin 5)).erase u := fun u hu ↦ by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((mem_neighborFinset G u w).mp hw)).symm,
          h234 u hu hw⟩
      · have hcu : (G.neighborFinset u).card = 2 := by
          rcases hu with rfl | rfl | rfl <;> assumption
        have hce : (({2, 3, 4} : Finset (Fin 5)).erase u).card = 2 := by
          rcases hu with rfl | rfl | rfl <;> decide
        omega
    have hadj23 : G.Adj 2 3 := (mem_neighborFinset G 2 3).mp
      (by rw [hsub_eq 2 (.inl rfl)]; decide)
    have hadj24 : G.Adj 2 4 := (mem_neighborFinset G 2 4).mp
      (by rw [hsub_eq 2 (.inl rfl)]; decide)
    have hadj34 : G.Adj 3 4 := (mem_neighborFinset G 3 4).mp
      (by rw [hsub_eq 3 (.inr (.inl rfl))]; decide)
    obtain ⟨φ₀⟩ := witnessK2PlusK3_iso
    let e : G ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3)) :=
      { toEquiv := witnessEquiv
        map_rel_iff' := by
          intro a b
          fin_cases a <;> fin_cases b <;>
            simp only [witnessEquiv, Equiv.coe_fn_mk, Fin.zero_eta, Fin.mk_one, Fin.isValue,
              Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              sum_adj, top_adj, ne_eq] <;>
            first
              | exact ⟨fun h ↦ absurd trivial h, fun h ↦ absurd rfl (G.ne_of_adj h)⟩
              | exact ⟨fun _ ↦ h01, fun _ ↦ by decide⟩
              | exact ⟨fun _ ↦ h01.symm, fun _ ↦ by decide⟩
              | exact ⟨fun _ ↦ hadj23, fun _ ↦ by decide⟩
              | exact ⟨fun _ ↦ hadj23.symm, fun _ ↦ by decide⟩
              | exact ⟨fun _ ↦ hadj24, fun _ ↦ by decide⟩
              | exact ⟨fun _ ↦ hadj24.symm, fun _ ↦ by decide⟩
              | exact ⟨fun _ ↦ hadj34, fun _ ↦ by decide⟩
              | exact ⟨fun _ ↦ hadj34.symm, fun _ ↦ by decide⟩
              | exact ⟨False.elim, fun h ↦ absurd ((hn0 _).mp h) (by decide)⟩
              | exact ⟨False.elim, fun h ↦ absurd ((hn0 _).mp h.symm) (by decide)⟩
              | exact ⟨False.elim, fun h ↦ absurd ((hn1 _).mp h) (by decide)⟩
              | exact ⟨False.elim, fun h ↦ absurd ((hn1 _).mp h.symm) (by decide)⟩ }
    exact ⟨e.trans φ₀.symm⟩
  · right
    obtain ⟨x, hx, hx_uniq⟩ := hex_adj 0 h0
    obtain ⟨y, hy, hy_uniq⟩ := hex_adj 1 h1
    have hx234 : x = 2 ∨ x = 3 ∨ x = 4 := by
      have hx0 : x ≠ 0 := hx.ne'
      have hx1 : x ≠ 1 := fun h ↦ h01 (h ▸ hx)
      fin_cases x <;> simp_all
    have hy234 : y = 2 ∨ y = 3 ∨ y = 4 := by
      have hy0 : y ≠ 0 := fun h ↦ h01 (h ▸ hy).symm
      have hy1 : y ≠ 1 := hy.ne'
      fin_cases y <;> simp_all
    have hxy : x ≠ y := by
      intro hxy_eq
      subst hxy_eq
      have hcard_x : (G.neighborFinset x).card = 2 := by
        rcases hx234 with rfl | rfl | rfl <;> assumption
      have hsub_01 : ({0, 1} : Finset (Fin 5)) ⊆ G.neighborFinset x := by
        intro w hw
        rw [mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hx.symm
        · exact hy.symm
      have heq_01 : G.neighborFinset x = {0, 1} :=
        (Finset.eq_of_subset_of_card_le hsub_01 (by rw [hcard_x]; decide)).symm
      obtain ⟨z, hz, hz234⟩ : ∃ z : Fin 5, z ≠ x ∧ (z = 2 ∨ z = 3 ∨ z = 4) := by
        rcases hx234 with rfl | rfl | rfl
        · exact ⟨3, by decide, Or.inr (Or.inl rfl)⟩
        · exact ⟨2, by decide, Or.inl rfl⟩
        · exact ⟨2, by decide, Or.inl rfl⟩
      have hz_n0 : ¬ G.Adj z 0 := fun h ↦ hz (hx_uniq z h.symm)
      have hz_n1 : ¬ G.Adj z 1 := fun h ↦ hz (hy_uniq z h.symm)
      have hz_nx : ¬ G.Adj z x := fun h ↦ by
        have hmem : z ∈ G.neighborFinset x := (mem_neighborFinset G x z).mpr h.symm
        rw [heq_01] at hmem
        rcases hz234 with rfl | rfl | rfl <;> simp at hmem
      have hsub_z : G.neighborFinset z ⊆ ({2, 3, 4} : Finset (Fin 5)) \ {x, z} := by
        intro w hw
        rw [mem_neighborFinset] at hw
        have hw0 : w ≠ 0 := fun h ↦ hz_n0 (h ▸ hw)
        have hw1 : w ≠ 1 := fun h ↦ hz_n1 (h ▸ hw)
        have hwx : w ≠ x := fun h ↦ hz_nx (h ▸ hw)
        have hwz : w ≠ z := hw.ne'
        fin_cases w <;> simp_all
      have hcard_le : (G.neighborFinset z).card ≤
          (({2, 3, 4} : Finset (Fin 5)) \ {x, z}).card := Finset.card_le_card hsub_z
      have hcard_rhs : (({2, 3, 4} : Finset (Fin 5)) \ {x, z}).card ≤ 1 := by
        rcases hx234 with rfl | rfl | rfl <;> rcases hz234 with rfl | rfl | rfl <;>
          first | exact absurd rfl hz | decide
      have hcard_lhs : (G.neighborFinset z).card = 2 := by
        rcases hz234 with rfl | rfl | rfl <;> assumption
      omega
    let z : Fin 5 := if x ≠ 2 ∧ y ≠ 2 then 2 else if x ≠ 3 ∧ y ≠ 3 then 3 else 4
    have hz_ne_x : z ≠ x := by
      dsimp [z]
      rcases hx234 with rfl | rfl | rfl <;> rcases hy234 with rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | decide
    have hz_ne_y : z ≠ y := by
      dsimp [z]
      rcases hx234 with rfl | rfl | rfl <;> rcases hy234 with rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | decide
    have hz234 : z = 2 ∨ z = 3 ∨ z = 4 := by
      dsimp [z]; split_ifs <;> simp
    have hx0 : x ≠ 0 := hx.ne'
    have hx1 : x ≠ 1 := fun h ↦ h01 (h ▸ hx)
    have hy0 : y ≠ 0 := fun h ↦ h01 (h ▸ hy).symm
    have hy1 : y ≠ 1 := hy.ne'
    have hz0_ne : z ≠ 0 := by rcases hz234 with h | h | h <;> simp [h]
    have hz1_ne : z ≠ 1 := by rcases hz234 with h | h | h <;> simp [h]
    have h_exhaust : ∀ v : Fin 5, v = 0 ∨ v = x ∨ v = z ∨ v = y ∨ v = 1 := by
      intro v
      rcases hx234 with rfl | rfl | rfl <;> rcases hy234 with rfl | rfl | rfl <;>
        (try exact absurd rfl hxy) <;>
        rcases hz234 with h | h | h <;>
        (try (exfalso; first | exact hz_ne_x h | exact hz_ne_y h)) <;>
        (fin_cases v <;> simp [h])
    have hz0 : ¬ G.Adj z 0 := fun h ↦ hz_ne_x (hx_uniq z h.symm)
    have hz1 : ¬ G.Adj z 1 := fun h ↦ hz_ne_y (hy_uniq z h.symm)
    have hz_sub : G.neighborFinset z ⊆ {x, y} := by
      intro w hw
      rw [mem_neighborFinset] at hw
      have hw0 : w ≠ 0 := fun h ↦ hz0 (h ▸ hw)
      have hw1 : w ≠ 1 := fun h ↦ hz1 (h ▸ hw)
      have hwz : w ≠ z := hw.ne'
      rcases h_exhaust w with rfl | rfl | rfl | rfl | rfl <;> simp_all
    have hz_card : (G.neighborFinset z).card = 2 := by
      rcases hz234 with h | h | h <;> rw [h] <;> assumption
    have hz_eq : G.neighborFinset z = {x, y} :=
      Finset.eq_of_subset_of_card_le hz_sub (by rw [hz_card, Finset.card_pair hxy])
    have hzx : G.Adj z x := (mem_neighborFinset G z x).mp (by rw [hz_eq]; simp)
    have hzy : G.Adj z y := (mem_neighborFinset G z y).mp (by rw [hz_eq]; simp)
    have hx_sub : ({0, z} : Finset (Fin 5)) ⊆ G.neighborFinset x := by
      intro w hw
      rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hx.symm
      · exact hzx.symm
    have hx_card : (G.neighborFinset x).card = 2 := by
      rcases hx234 with rfl | rfl | rfl <;> assumption
    have hx_eq : G.neighborFinset x = {0, z} :=
      (Finset.eq_of_subset_of_card_le hx_sub (by rw [hx_card, Finset.card_pair hz0_ne.symm])).symm
    have hxy_nadj : ¬ G.Adj x y := fun h ↦ by
      have hmem : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr h
      rw [hx_eq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | hyz
      · exact hy0 rfl
      · exact hz_ne_y hyz.symm
    exact ⟨pathIsoOfTriad hx0 hx1 hy0 hy1 hz0_ne hz1_ne hxy hz_ne_x hz_ne_y h_exhaust
      h01 hx hy hzx hzy hxy_nadj hx_uniq hy_uniq⟩

/-- Concrete non-degenerate `k = 2` witness: the graphical sequence `[1, 1, 2, 2, 2]` of order
`5` has exactly `2` non-isomorphic realizations (`K₂ ⊕g K₃` and `P₅`). -/
theorem realizesCount_witness_two : realizesCount [1, 1, 2, 2, 2] = 2 := by
  classical
  rw [realizesCount_def]
  let C₁ : UnlabeledGraph ([1, 1, 2, 2, 2] : List ℕ).length :=
    Quotient.mk (isoSetoid (Fin 5)) witnessK2PlusK3
  let C₂ : UnlabeledGraph ([1, 1, 2, 2, 2] : List ℕ).length :=
    Quotient.mk (isoSetoid (Fin 5)) (pathGraph 5)
  have hC₁ : UnlabeledRealizesDegSeq [1, 1, 2, 2, 2] C₁ := by
    change UnlabeledRealizesDegSeq [1, 1, 2, 2, 2]
      (Quotient.mk (isoSetoid (Fin ([1, 1, 2, 2, 2] : List ℕ).length)) witnessK2PlusK3)
    rw [unlabeledRealizesDegSeq_mk]
    exact realizesDegSeq_witnessK2PlusK3
  have hC₂ : UnlabeledRealizesDegSeq [1, 1, 2, 2, 2] C₂ := by
    change UnlabeledRealizesDegSeq [1, 1, 2, 2, 2]
      (Quotient.mk (isoSetoid (Fin ([1, 1, 2, 2, 2] : List ℕ).length)) (pathGraph 5))
    rw [unlabeledRealizesDegSeq_mk]
    exact realizesDegSeq_pathGraph_five
  have hne : C₁ ≠ C₂ := by
    intro h
    obtain ⟨φ⟩ := (isoSetoid_iff witnessK2PlusK3 (pathGraph 5)).mp (Quotient.exact h)
    exact not_connected_witnessK2PlusK3 (φ.connected_iff.mpr connected_pathGraph_five)
  have h_only : ∀ C : UnlabeledGraph ([1, 1, 2, 2, 2] : List ℕ).length,
      UnlabeledRealizesDegSeq [1, 1, 2, 2, 2] C → C = C₁ ∨ C = C₂ := by
    intro C hC
    induction C using Quotient.inductionOn with
    | _ G =>
      rw [unlabeledRealizesDegSeq_mk, realizesDegSeq_iff] at hC
      rcases hC with ⟨e, he⟩
      let G' : SimpleGraph (Fin 5) := G.comap e
      have hG'_iso : G' ≃g G := Iso.comap e G
      have hdeg : ∀ j : Fin 5, G'.degree j = ([1, 1, 2, 2, 2] : List ℕ)[j] := fun j ↦ by
        rw [← G'.ncard_neighborSet j]
        have hmap : G'.neighborSet j = e.symm '' G.neighborSet (e j) := by
          ext k
          simp only [G', mem_neighborSet, comap_adj, Set.mem_image]
          exact ⟨fun hjk ↦ ⟨e k, hjk, e.symm_apply_apply k⟩,
            fun ⟨w, hw, hwk⟩ ↦ by simpa [← hwk] using hw⟩
        rw [hmap, Set.ncard_image_of_injective _ e.symm.injective, he j]
      rcases deg_witness_classify (hdeg 0) (hdeg 1) (hdeg 2) (hdeg 3) (hdeg 4) with
        hK | hP
      · obtain ⟨ψ⟩ := hK
        left
        exact Quotient.sound ((isoSetoid_iff G witnessK2PlusK3).mpr ⟨hG'_iso.symm.trans ψ⟩)
      · obtain ⟨ψ⟩ := hP
        right
        exact Quotient.sound ((isoSetoid_iff G (pathGraph 5)).mpr ⟨hG'_iso.symm.trans ψ⟩)
  let eqv : {C : UnlabeledGraph ([1, 1, 2, 2, 2] : List ℕ).length //
      UnlabeledRealizesDegSeq [1, 1, 2, 2, 2] C} ≃ Bool :=
    { toFun := fun C ↦ decide (C.1 = C₁)
      invFun := fun b ↦ if b then ⟨C₁, hC₁⟩ else ⟨C₂, hC₂⟩
      left_inv := fun ⟨C, hC⟩ ↦ by
        rcases h_only C hC with rfl | rfl
        · simp
        · simp [hne.symm]
      right_inv := fun b ↦ by
        cases b <;> simp [hne.symm] }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Applying `main` to `s₀ = [1, 1, 2, 2, 2]` yields infinitely many sequences each realized by
exactly `2` connected non-isomorphic graphs (in particular `connectedRealizesCount = 2`). -/
theorem main_witness_two (i : ℕ) (hi : 1 ≤ i) :
    connectedRealizesCount (iterDegSeq [1, 1, 2, 2, 2] i) = 2 ∧
      realizesCount (iterDegSeq [1, 1, 2, 2, 2] i) = 2 := by
  have hs₀_sorted : ([1, 1, 2, 2, 2] : List ℕ).Pairwise (· ≤ ·) := by decide
  have hs₀_graph : SimpleGraph.IsGraphical
      (fun j : Fin ([1, 1, 2, 2, 2] : List ℕ).length ↦ ([1, 1, 2, 2, 2] : List ℕ)[j]) :=
    (isGraphical_iff_exists_realizesDegSeq [1, 1, 2, 2, 2]).mpr
      ⟨witnessK2PlusK3, realizesDegSeq_witnessK2PlusK3⟩
  have hm := main [1, 1, 2, 2, 2] hs₀_sorted hs₀_graph (by omega)
    realizesCount_witness_two i hi
  exact ⟨hm.2.2.2.1, hm.2.2.2.2.1⟩

/-- Concrete `k = 1` witness for `main2` at `n = 4`: `[1, 2, 2, 3]` has a unique realization
up to isomorphism. -/
theorem main2_witness_four :
    imoDegreeSeq 4 = [1, 2, 2, 3] ∧
      realizesCount [1, 2, 2, 3] = 1 ∧
      connectedRealizesCount [1, 2, 2, 3] = 1 := by
  have hseq : imoDegreeSeq 4 = [1, 2, 2, 3] := by decide
  have hm := main2 4 (by omega) ⟨2, rfl⟩
  rw [hseq] at hm
  exact ⟨hseq, hm.1, hm.2.1⟩

end NonVacuityWitnesses

end Papers.arxiv_2303_07630
