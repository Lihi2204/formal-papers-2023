module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gecia Bravo-Hermsdorff, Róbert Busa-Fekete,
   Mohammad Ghavamzadeh, Andres Muñoz Medina, Umar Syed, "Private and Communication-Efficient
   Algorithms for Entropy Estimation", arXiv:2305.07751 (v1), https://arxiv.org/abs/2305.07751.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07751.ChainCMIAndChowLiu

/-!
# Repaired Chain and Star Graph Structure Reconstruction

Formalization of the repaired structure-reconstruction subroutines for chain-structured and
star-structured joint distributions from Sections 5.3–5.4 of Bravo-Hermsdorff, Busa-Fekete,
Ghavamzadeh, Muñoz Medina, and Syed (*Private and Communication-Efficient Algorithms for Entropy
Estimation*, `arXiv:2305.07751v1`), together with exact query-complexity bounds.

## Main declarations

- **Repaired chain ordering (repaired Algorithms `\ref{alg:ternary}` and
  `\ref{alg:markov_chain}`)**:
  `Papers.arxiv_2305_07751.chainBinarySearchAux`,
  `Papers.arxiv_2305_07751.chainBinarySearch`,
  `Papers.arxiv_2305_07751.chainBinarySearchQueries`,
  `Papers.arxiv_2305_07751.chainBinarySearchQueries_le`,
  `Papers.arxiv_2305_07751.chainBinarySearch_spec`,
  `Papers.arxiv_2305_07751.repairedChainOrder`,
  `Papers.arxiv_2305_07751.repairedChainOrderQueries`,
  `Papers.arxiv_2305_07751.chainGraphOfOrder`,
  `Papers.arxiv_2305_07751.repairedChainOrderQueries_le`,
  `Papers.arxiv_2305_07751.repairedChainOrder_correct`.
- **Repaired star-center reconstruction (repaired Algorithm `\ref{alg:star}`)**:
  `Papers.arxiv_2305_07751.argmaxList`,
  `Papers.arxiv_2305_07751.repairedStarCenter`,
  `Papers.arxiv_2305_07751.repairedStarGraph`,
  `Papers.arxiv_2305_07751.repairedStarQueries`,
  `Papers.arxiv_2305_07751.repairedStarQueries_le`,
  `Papers.arxiv_2305_07751.repairedStarCenter_correct`,
  `Papers.arxiv_2305_07751.repairedStarGraph_correct`.

## Source correspondence

- Algorithm `\ref{alg:ternary}` & Algorithm `\ref{alg:markov_chain}` (`arxiv.tex`, Section 5.3):
  `chainBinarySearch`, `chainBinarySearch_spec`, `chainBinarySearchQueries_le`,
  `repairedChainOrder`, `repairedChainOrder_correct`, `repairedChainOrderQueries_le`.
- Algorithm `\ref{alg:star}` (`arxiv.tex`, Section 5.4):
  `repairedStarCenter`, `repairedStarGraph`, `repairedStarCenter_correct`,
  `repairedStarGraph_correct`, `repairedStarQueries_le`.

## Formalization Notes

- **Erratum 1 (Algorithm `\ref{alg:ternary}`, Line 3 & Line 6)**: `arxiv.tex` (`v1`) sets the
  search pivot to $k = \lceil \ell_h + \ell_l \rceil$ (omitting division by $2$) and passes vertex
  values $i = x_{\ell_l}$, $o = x_{\ell_h}$ rather than indices $\ell_l, \ell_h$ into recursive
  calls. For $(\ell_l, \ell_h) = (0, 2)$ this yields $k = 2 = \ell_h$ so `(k, ℓh)` does not shrink,
  and for $(\ell_l, \ell_h) = (1, 2)$ it yields $k = 3 > \ell_h$. Replacing the subroutine with
  binary search at $k = (\ell_l + \ell_h) / 2$ restores correctness (`chainBinarySearch_spec`)
  with $\lceil \log_2(\ell_h - \ell_l) \rceil_+$ queries (`chainBinarySearchQueries_le`).
- **Erratum 2 (Algorithm `\ref{alg:markov_chain}`, Lines 4–10)**: `arxiv.tex` (`v1`) branches on
  $\hat{I}(X_i; X_j \mid X_k) > \varepsilon$ to output $(i, k, j)$. When $X_i - X_j - X_k$ is a
  chain with $j$ in the middle, $I(X_i; X_k \mid X_j) = 0$ while $I(X_i; X_j \mid X_k) \ge
  \varepsilon$, misordering $(i, j, k)$ as $(i, k, j)$. Branching on the minimum CMI estimate
  correctly identifies the middle vertex (`repairedChainOrder_correct`).
- **Erratum 3 (Algorithm `\ref{alg:star}`, Lines 2–5)**: When the margin is $\varepsilon$,
  estimating pair mutual informations with additive error $\varepsilon$ rather than
  $< \varepsilon / 4$ (or $< \varepsilon / 2$ with cached symmetric estimates) allows a leaf-leaf
  estimate $\hat{I}(X_i; X_j) = I(X_i; X_j) + \varepsilon$ to beat the center estimate
  $\hat{I}(X_i; X_{c^*}) = I(X_i; X_{c^*}) - \varepsilon$. See
  `Papers.arxiv_2305_07751.ChainAndStarEstimation` for explicit counterexamples.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory MeasureTheory ProbabilityTheory Real SimpleGraph

namespace Papers.arxiv_2305_07751

/-! ### 1. Repaired Binary-Search Chain Reconstruction (`alg:ternary`, `alg:markov_chain`) -/

section RepairedChainReconstruction

/-- Repaired insertion binary search subroutine (replacing Algorithm `\ref{alg:ternary}`):
given a chain-ordered list `xs`, new vertex `j`, and index bounds `ℓl < ℓh`, uses midpoint
`k = (ℓl + ℓh) / 2` and recurses on `(ℓl, k)` when `cmiEst xs[ℓl] xs[k] j ≤ ε / 2` and `(k, ℓh)`
otherwise, returning `(insertionIndex, queryCount)`. -/
def chainBinarySearchAux {d : ℕ} (cmiEst : Fin d → Fin d → Fin d → ℝ) (ε : ℝ)
    (xs : List (Fin d)) (j : Fin d) (ℓl ℓh : ℕ) : ℕ × ℕ :=
  if h : ℓl + 1 < ℓh then
    let k := (ℓl + ℓh) / 2
    let u := xs.getD ℓl j
    let w := xs.getD k j
    if cmiEst u w j ≤ ε / 2 then
      let res := chainBinarySearchAux cmiEst ε xs j ℓl k
      (res.1, res.2 + 1)
    else
      let res := chainBinarySearchAux cmiEst ε xs j k ℓh
      (res.1, res.2 + 1)
  else
    (ℓl, 0)
termination_by ℓh - ℓl

/-- Insertion index returned by `chainBinarySearchAux`. -/
def chainBinarySearch {d : ℕ} (cmiEst : Fin d → Fin d → Fin d → ℝ) (ε : ℝ)
    (xs : List (Fin d)) (j : Fin d) (ℓl ℓh : ℕ) : ℕ :=
  (chainBinarySearchAux cmiEst ε xs j ℓl ℓh).1

/-- Number of CMI queries executed by `chainBinarySearchAux`. -/
def chainBinarySearchQueries {d : ℕ} (cmiEst : Fin d → Fin d → Fin d → ℝ) (ε : ℝ)
    (xs : List (Fin d)) (j : Fin d) (ℓl ℓh : ℕ) : ℕ :=
  (chainBinarySearchAux cmiEst ε xs j ℓl ℓh).2

/-- **Query complexity of `chainBinarySearch`**: for any `ℓl < ℓh`, `chainBinarySearch` executes at
most `Nat.clog 2 (ℓh - ℓl) = ⌈log₂(ℓh - ℓl)⌉₊` CMI queries. -/
theorem chainBinarySearchQueries_le {d : ℕ} (cmiEst : Fin d → Fin d → Fin d → ℝ) (ε : ℝ)
    (xs : List (Fin d)) (j : Fin d) {ℓl ℓh : ℕ} (_hlt : ℓl < ℓh) :
    chainBinarySearchQueries cmiEst ε xs j ℓl ℓh ≤ Nat.clog 2 (ℓh - ℓl) := by
  rw [chainBinarySearchQueries]
  unfold chainBinarySearchAux
  split_ifs with h
  · dsimp only
    set m := ℓh - ℓl
    have hm1 : 1 < m := by omega
    have hclog : Nat.clog 2 m = Nat.clog 2 ((m + 1) / 2) + 1 :=
      Nat.clog_of_one_lt (by norm_num) hm1
    set k := (ℓl + ℓh) / 2
    split_ifs with htest
    · have hk_gt : ℓl < k := by omega
      have hih : (chainBinarySearchAux cmiEst ε xs j ℓl k).2 ≤ Nat.clog 2 (k - ℓl) :=
        chainBinarySearchQueries_le cmiEst ε xs j hk_gt
      have hmono : Nat.clog 2 (k - ℓl) ≤ Nat.clog 2 ((m + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      omega
    · have hk_lt : k < ℓh := by omega
      have hih : (chainBinarySearchAux cmiEst ε xs j k ℓh).2 ≤ Nat.clog 2 (ℓh - k) :=
        chainBinarySearchQueries_le cmiEst ε xs j hk_lt
      have hmono : Nat.clog 2 (ℓh - k) ≤ Nat.clog 2 ((m + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      omega
  · simp
termination_by ℓh - ℓl

private lemma pairwise_lt_getElem {α : Type*} {r : α → α → Prop} {xs : List α}
    (h : xs.Pairwise r) {i j : ℕ} (hi : i < j) (hj : j < xs.length) :
    r xs[i] xs[j] :=
  List.pairwise_iff_getElem.mp h i j (hi.trans hj) hj hi

/-- **Correctness of `chainBinarySearch`**: if `xs` is strictly ordered along chain isomorphism
`e : T ≃g SimpleGraph.pathGraph d`, `j ∉ xs`, `ℓl < ℓh < xs.length`,
`e xs[ℓl] < e j < e xs[ℓh]`, and every queried CMI estimate has error `< ε / 2`, then
`ℓ := chainBinarySearch cmiEst ε xs j ℓl ℓh` satisfies `ℓl ≤ ℓ`, `ℓ + 1 ≤ ℓh`, and
`e xs[ℓ] < e j < e xs[ℓ + 1]`. -/
theorem chainBinarySearch_spec {d : ℕ} {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {hT : T.IsTree} {root : Fin d}
    (hTS : IsTreeStructured p T hT root) (e : T ≃g SimpleGraph.pathGraph d) {ε : ℝ}
    (hMargin : ∀ i' j' k' : Fin d, i' ≠ j' → j' ≠ k' → i' ≠ k' →
      |(mutualInfoRV (fun x : Fin d → α ↦ x i') (fun x : Fin d → α ↦ x j')
          hTS.1.toPMF.toMeasure).toReal -
        (mutualInfoRV (fun x : Fin d → α ↦ x j') (fun x : Fin d → α ↦ x k')
          hTS.1.toPMF.toMeasure).toReal| ≥ ε)
    (cmiEst : Fin d → Fin d → Fin d → ℝ)
    (hEst : ∀ a b c : Fin d, a ≠ b → b ≠ c → a ≠ c →
      |cmiEst a b c - condMutualInfoRVReal (fun x : Fin d → α ↦ x a)
        (fun x : Fin d → α ↦ x b) (fun x : Fin d → α ↦ x c) hTS.1.toPMF.toMeasure| < ε / 2)
    (xs : List (Fin d)) (hSorted : xs.Pairwise (fun a b ↦ e a < e b))
    (j : Fin d) (hj_not : j ∉ xs) {ℓl ℓh : ℕ} (hlh : ℓl < ℓh) (hlen : ℓh < xs.length)
    (hLow : e xs[ℓl] < e j) (hHigh : e j < e xs[ℓh]) :
    let ℓ := chainBinarySearch cmiEst ε xs j ℓl ℓh
    ℓl ≤ ℓ ∧ ℓ + 1 ≤ ℓh ∧
      ∀ (h1 : ℓ < xs.length) (h2 : ℓ + 1 < xs.length), e xs[ℓ] < e j ∧ e j < e xs[ℓ + 1] := by
  rw [chainBinarySearch]
  unfold chainBinarySearchAux
  split_ifs with h
  · set k := (ℓl + ℓh) / 2
    have hlk : ℓl < k := by omega
    have hkh : k < ℓh := by omega
    have hk_len : k < xs.length := hkh.trans hlen
    have hl_len : ℓl < xs.length := hlk.trans hk_len
    have hu_eq : xs.getD ℓl j = xs[ℓl] := List.getD_eq_getElem _ _ hl_len
    have hw_eq : xs.getD k j = xs[k] := List.getD_eq_getElem _ _ hk_len
    have h_lk_ord : e xs[ℓl] < e xs[k] := pairwise_lt_getElem hSorted hlk hk_len
    have h_lj_ne : xs[ℓl] ≠ j := fun heq ↦ hj_not (heq ▸ List.getElem_mem hl_len)
    have h_kj_ne : xs[k] ≠ j := fun heq ↦ hj_not (heq ▸ List.getElem_mem hk_len)
    have h_lk_ne : xs[ℓl] ≠ xs[k] := fun heq ↦ absurd (congrArg e heq) (ne_of_lt h_lk_ord)
    have hcmi_err := hEst xs[ℓl] xs[k] j h_lk_ne h_kj_ne h_lj_ne
    dsimp only
    rw [hu_eq, hw_eq]
    rcases lt_or_gt_of_ne (fun heq ↦ h_kj_ne (e.injective heq)) with hkj | hjk
    · obtain ⟨_, hge, _⟩ := IsChainGraph.condMutualInfo_chain_triple hTS e hMargin h_lk_ord hkj
      have hlo := (abs_lt.mp hcmi_err).1
      have htest : ¬ (cmiEst xs[ℓl] xs[k] j ≤ ε / 2) := not_le_of_gt (by linarith)
      rw [ite_eq_right htest]
      have ih :=
        chainBinarySearch_spec hTS e hMargin cmiEst hEst xs hSorted j hj_not hkh hlen hkj hHigh
      refine ⟨(le_of_lt hlk).trans ih.1, ih.2.1, ih.2.2⟩
    · obtain ⟨h0, _, _⟩ := IsChainGraph.condMutualInfo_chain_triple hTS e hMargin hLow hjk
      rw [h0, sub_zero] at hcmi_err
      have htest : cmiEst xs[ℓl] xs[k] j ≤ ε / 2 := le_of_lt (abs_lt.mp hcmi_err).2
      rw [ite_eq_left htest]
      have ih :=
        chainBinarySearch_spec hTS e hMargin cmiEst hEst xs hSorted j hj_not hlk hk_len hLow hjk
      refine ⟨ih.1, ih.2.1.trans (le_of_lt hkh), ih.2.2⟩
  · have heq : ℓh = ℓl + 1 := by omega
    refine ⟨le_rfl, by omega, fun h1 h2 ↦ ⟨hLow, ?_⟩⟩
    have hget : xs[ℓl + 1] = xs[ℓh] := by congr 1; omega
    rwa [hget]

/-- Single-element insertion step in `repairedChainOrderAux`. -/
def chainInsertStep {d : ℕ} (cmiEst : Fin d → Fin d → Fin d → ℝ) (ε : ℝ)
    (xs : List (Fin d)) (j : Fin d) : List (Fin d) × ℕ :=
  let r := xs[0]?.getD j
  let p := xs[xs.length - 1]?.getD j
  if cmiEst j p r ≤ ε / 2 then
    (j :: xs, 1)
  else if cmiEst r j p ≤ ε / 2 then
    (xs ++ [j], 2)
  else
    let res := chainBinarySearchAux cmiEst ε xs j 0 (xs.length - 1)
    (xs.take (res.1 + 1) ++ [j] ++ xs.drop (res.1 + 1), 2 + res.2)

/-- Iterative insertion loop for `repairedChainOrder` over prefixes `0, ..., m - 1` (`m ≤ d`). -/
def repairedChainOrderAux (d : ℕ) (cmiEst : Fin d → Fin d → Fin d → ℝ) (ε : ℝ) :
    ℕ → List (Fin d) × ℕ
  | 0 => ([], 0)
  | 1 => (List.finRange d, 0)
  | 2 => (List.finRange d, 0)
  | m + 1 =>
    if hm : m + 1 ≤ 3 then
      if hd : 3 ≤ d then
        let v0 : Fin d := ⟨0, by omega⟩
        let v1 : Fin d := ⟨1, by omega⟩
        let v2 : Fin d := ⟨2, by omega⟩
        let c01_2 := cmiEst v0 v1 v2
        let c02_1 := cmiEst v0 v2 v1
        let c12_0 := cmiEst v1 v2 v0
        let init :=
          if c02_1 ≤ c01_2 ∧ c02_1 ≤ c12_0 then [v0, v1, v2]
          else if c01_2 ≤ c02_1 ∧ c01_2 ≤ c12_0 then [v0, v2, v1]
          else [v1, v0, v2]
        (init, 3)
      else
        ([], 0)
    else
      if hm_le : m < d then
        let prev := repairedChainOrderAux d cmiEst ε m
        let step := chainInsertStep cmiEst ε prev.1 ⟨m, hm_le⟩
        (step.1, prev.2 + step.2)
      else
        repairedChainOrderAux d cmiEst ε m

/-- **Repaired chain ordering algorithm** (repaired Algorithm `\ref{alg:markov_chain}` +
Algorithm `\ref{alg:ternary}`): orders the vertices `Fin d` along the underlying chain. -/
def repairedChainOrder (d : ℕ) (cmiEst : Fin d → Fin d → Fin d → ℝ) (ε : ℝ) : List (Fin d) :=
  if d ≤ 2 then List.finRange d else (repairedChainOrderAux d cmiEst ε d).1

/-- Total number of CMI queries executed by `repairedChainOrder d cmiEst ε`. -/
def repairedChainOrderQueries (d : ℕ) (cmiEst : Fin d → Fin d → Fin d → ℝ) (ε : ℝ) : ℕ :=
  if d ≤ 2 then 0 else (repairedChainOrderAux d cmiEst ε d).2

/-- Consecutive unordered edge pairs along a vertex ordering `xs : List (Fin d)`. -/
def chainEdgeList {d : ℕ} : List (Fin d) → List (Sym2 (Fin d))
  | [] => []
  | [_] => []
  | a :: b :: rest => s(a, b) :: chainEdgeList (b :: rest)

/-- Simple graph on `Fin d` formed by connecting consecutive elements of `xs : List (Fin d)`. -/
def chainGraphOfOrder {d : ℕ} (xs : List (Fin d)) : SimpleGraph (Fin d) := by
  classical exact SimpleGraph.fromEdgeSet ((chainEdgeList xs).toFinset : Set (Sym2 (Fin d)))

/-- Adjacency characterization for `chainGraphOfOrder`. -/
@[simp]
lemma chainGraphOfOrder_adj {d : ℕ} (xs : List (Fin d)) (u v : Fin d) :
    (chainGraphOfOrder xs).Adj u v ↔ s(u, v) ∈ chainEdgeList xs ∧ u ≠ v := by
  rw [chainGraphOfOrder]
  simp

private lemma repairedChainOrderAux_base_eq (d : ℕ) (cmiEst : Fin d → Fin d → Fin d → ℝ) (ε : ℝ)
    (hd : 3 ≤ d) :
    repairedChainOrderAux d cmiEst ε 3 =
      (let v0 : Fin d := ⟨0, by omega⟩
       let v1 : Fin d := ⟨1, by omega⟩
       let v2 : Fin d := ⟨2, by omega⟩
       let c01_2 := cmiEst v0 v1 v2
       let c02_1 := cmiEst v0 v2 v1
       let c12_0 := cmiEst v1 v2 v0
       let init :=
         if c02_1 ≤ c01_2 ∧ c02_1 ≤ c12_0 then [v0, v1, v2]
         else if c01_2 ≤ c02_1 ∧ c01_2 ≤ c12_0 then [v0, v2, v1]
         else [v1, v0, v2]
       (init, 3)) := by
  rw [repairedChainOrderAux.eq_4 d cmiEst ε 2]
  · rw [dite_eq_left (by omega : 2 + 1 ≤ 3), dite_eq_left hd]
  · omega
  · omega

private lemma repairedChainOrderAux_succ_eq (d : ℕ) (cmiEst : Fin d → Fin d → Fin d → ℝ) (ε : ℝ)
    {m : ℕ} (hm3 : 3 ≤ m) (hmd : m < d) :
    repairedChainOrderAux d cmiEst ε (m + 1) =
      (let prev := repairedChainOrderAux d cmiEst ε m
       let step := chainInsertStep cmiEst ε prev.1 ⟨m, hmd⟩
       (step.1, prev.2 + step.2)) := by
  rw [repairedChainOrderAux.eq_4 d cmiEst ε m]
  · rw [dite_eq_right (by omega : ¬ (m + 1 ≤ 3)), dite_eq_left hmd]
  · omega
  · omega

private lemma repairedChainOrderAux_len_and_queries (d : ℕ)
    (cmiEst : Fin d → Fin d → Fin d → ℝ) (ε : ℝ) :
    ∀ m : ℕ, 3 ≤ m → m ≤ d →
      (repairedChainOrderAux d cmiEst ε m).1.length = m ∧
      (repairedChainOrderAux d cmiEst ε m).2 ≤ 3 + (m - 3) * (2 + Nat.clog 2 d)
  | 0, hm, _ => by omega
  | 1, hm, _ => by omega
  | 2, hm, _ => by omega
  | m + 1, hm, hmd => by
    rcases eq_or_lt_of_le hm with h3 | hm3
    · have hm_eq : m = 2 := by omega
      subst hm_eq
      rw [repairedChainOrderAux_base_eq d cmiEst ε hmd]
      refine ⟨?_, by simp⟩
      dsimp only
      split_ifs <;> simp
    · have hm3' : 3 ≤ m := by omega
      have hmd' : m ≤ d := by omega
      have hm_lt : m < d := hmd
      obtain ⟨ih_len, ih_q⟩ := repairedChainOrderAux_len_and_queries d cmiEst ε m hm3' hmd'
      rw [repairedChainOrderAux_succ_eq d cmiEst ε hm3' hm_lt]
      dsimp only [chainInsertStep]
      set prev := repairedChainOrderAux d cmiEst ε m
      set j : Fin d := ⟨m, hm_lt⟩
      split_ifs with h1 h2
      · refine ⟨by simp [ih_len], ?_⟩
        calc prev.2 + 1
            ≤ (3 + (m - 3) * (2 + Nat.clog 2 d)) + 1 := by omega
          _ ≤ 3 + (m + 1 - 3) * (2 + Nat.clog 2 d) := by
              rw [show m + 1 - 3 = (m - 3) + 1 by omega, add_mul, one_mul]; omega
      · refine ⟨by simp [ih_len], ?_⟩
        calc prev.2 + 2
            ≤ (3 + (m - 3) * (2 + Nat.clog 2 d)) + 2 := by omega
          _ ≤ 3 + (m + 1 - 3) * (2 + Nat.clog 2 d) := by
              rw [show m + 1 - 3 = (m - 3) + 1 by omega, add_mul, one_mul]; omega
      · set res := chainBinarySearchAux cmiEst ε prev.1 j 0 (prev.1.length - 1)
        have hlt_len : 0 < prev.1.length - 1 := by omega
        have hq_le : res.2 ≤ Nat.clog 2 (prev.1.length - 1 - 0) :=
          chainBinarySearchQueries_le cmiEst ε prev.1 j hlt_len
        have hclog_le : Nat.clog 2 (prev.1.length - 1 - 0) ≤ Nat.clog 2 d :=
          Nat.clog_mono_right 2 (by omega)
        have hlen_ins : (prev.1.take (res.1 + 1) ++ [j] ++ prev.1.drop (res.1 + 1)).length =
            m + 1 := by
          simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop,
            ih_len]
          omega
        refine ⟨hlen_ins, ?_⟩
        calc prev.2 + (2 + res.2)
            ≤ (3 + (m - 3) * (2 + Nat.clog 2 d)) + (2 + Nat.clog 2 d) := by omega
          _ = 3 + (m + 1 - 3) * (2 + Nat.clog 2 d) := by
              rw [show m + 1 - 3 = (m - 3) + 1 by omega]; ring

/-- **Total CMI query bound for `repairedChainOrder`**: for `d ≥ 3`, the total number of CMI
queries is at most `3 + (d - 3) * (2 + Nat.clog 2 d)` (and `0` for `d ≤ 2`). -/
theorem repairedChainOrderQueries_le (d : ℕ) (cmiEst : Fin d → Fin d → Fin d → ℝ) (ε : ℝ) :
    repairedChainOrderQueries d cmiEst ε ≤
      if d ≤ 2 then 0 else 3 + (d - 3) * (2 + Nat.clog 2 d) := by
  rw [repairedChainOrderQueries]
  split_ifs with hd
  · exact le_rfl
  · exact (repairedChainOrderAux_len_and_queries d cmiEst ε d (by omega) le_rfl).2

/-- Pointwise characterization of membership in `chainEdgeList xs`. -/
lemma mem_chainEdgeList_iff {d : ℕ} :
    ∀ (xs : List (Fin d)) (e : Sym2 (Fin d)),
      e ∈ chainEdgeList xs ↔ ∃ (i : ℕ) (h1 : i < xs.length) (h2 : i + 1 < xs.length),
        e = s(xs[i], xs[i + 1])
  | [], e => by simp [chainEdgeList]
  | [a], e => by simp [chainEdgeList]
  | a :: b :: rest, e => by
    rw [chainEdgeList, List.mem_cons, mem_chainEdgeList_iff (b :: rest) e]
    constructor
    · rintro (rfl | ⟨i, h1, h2, rfl⟩)
      · exact ⟨0, by simp, by simp, rfl⟩
      · refine ⟨i + 1, ?_, ?_, rfl⟩ <;> simp at h1 h2 ⊢ <;> omega
    · rintro ⟨i, h1, h2, rfl⟩
      rcases i with _ | i
      · exact Or.inl rfl
      · refine Or.inr ⟨i, ?_, ?_, rfl⟩ <;> simp at h1 h2 ⊢ <;> omega

private lemma pairwise_fin_val_eq {d : ℕ} {xs : List (Fin d)} (hlen : xs.length = d)
    (f : Fin d → Fin d) (hSorted : xs.Pairwise (fun a b ↦ f a < f b)) :
    ∀ (i : ℕ) (hi : i < xs.length), (f xs[i] : ℕ) = i := by
  have hge : ∀ (i : ℕ) (hi : i < xs.length), i ≤ (f xs[i] : ℕ) := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < xs.length := Nat.lt_of_succ_lt hk
      have hlt : f xs[k] < f xs[k + 1] := pairwise_lt_getElem hSorted (Nat.lt_succ_self k) hk
      have ihk := ih hk'
      rw [Fin.lt_def] at hlt
      omega
  have hle_rev : ∀ (k : ℕ) (i : ℕ) (hi : i + k < xs.length),
      (f xs[i] : ℕ) + k ≤ (f xs[i + k] : ℕ) := by
    intro k
    induction k with
    | zero => intro i _; simp
    | succ k ih =>
      intro i hik
      have hik' : i + k < xs.length := by omega
      have hlt : f xs[i + k] < f xs[i + (k + 1)] :=
        pairwise_lt_getElem hSorted (by omega) hik
      have ihk := ih i hik'
      rw [Fin.lt_def] at hlt
      omega
  intro i hi
  have h1 := hge i hi
  have hd_pos : 0 < d := by omega
  have hlast_lt : d - 1 < xs.length := by omega
  have h2 := hle_rev (d - 1 - i) i (by omega)
  have hidx_eq : xs[i + (d - 1 - i)]'(by omega) = xs[d - 1]'hlast_lt := by
    congr 1; omega
  rw [hidx_eq] at h2
  have hlast_bound : (f xs[d - 1] : ℕ) < d := (f xs[d - 1]).isLt
  omega

private lemma pairwise_insert_after {d : ℕ} (f : Fin d ≃ Fin d) {xs : List (Fin d)}
    (hSorted : xs.Pairwise (fun a b ↦ f a < f b)) {j : Fin d} {ℓ : ℕ}
    (h1 : ℓ < xs.length) (h2 : ℓ + 1 < xs.length)
    (hLow : f xs[ℓ] < f j) (hHigh : f j < f xs[ℓ + 1]) :
    (xs.take (ℓ + 1) ++ [j] ++ xs.drop (ℓ + 1)).Pairwise (fun a b ↦ f a < f b) := by
  have hL : (xs.take (ℓ + 1)).Pairwise (fun a b ↦ f a < f b) :=
    hSorted.sublist (List.take_sublist _ _)
  have hR : (xs.drop (ℓ + 1)).Pairwise (fun a b ↦ f a < f b) :=
    hSorted.sublist (List.drop_sublist _ _)
  have hAllL : ∀ x ∈ xs.take (ℓ + 1), f x < f j := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take]
    have hm' : m ≤ ℓ := by rw [List.length_take] at hm; omega
    rcases eq_or_lt_of_le hm' with rfl | hml
    · exact hLow
    · exact lt_trans (pairwise_lt_getElem hSorted hml h1) hLow
  have hAllR : ∀ y ∈ xs.drop (ℓ + 1), f j < f y := by
    intro y hy
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hy
    have hm' : ℓ + 1 + m < xs.length := by rw [List.length_drop] at hm; omega
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [List.getElem_drop]; exact hHigh
    · rw [List.getElem_drop]
      exact lt_trans hHigh (pairwise_lt_getElem hSorted (by omega) hm')
  rw [List.append_assoc, List.pairwise_append]
  refine ⟨hL, List.pairwise_cons.mpr ⟨hAllR, hR⟩, fun x hx y hy ↦ ?_⟩
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hAllL x hx
  · exact lt_trans (hAllL x hx) (hAllR y hy)

private lemma pairwise_three {α : Type*} {r : α → α → Prop} {a b c : α}
    (hab : r a b) (hac : r a c) (hbc : r b c) : ([a, b, c] : List α).Pairwise r := by
  refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_,
    List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_singleton r c⟩⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hab
    · obtain rfl := List.mem_singleton.mp hx; exact hac
  · obtain rfl := List.mem_singleton.mp hx; exact hbc

private lemma mem_three_iff_val_lt {d : ℕ} {a b c : Fin d}
    (ha : (a : ℕ) < 3) (hb : (b : ℕ) < 3) (hc : (c : ℕ) < 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (v : Fin d) :
    v ∈ ([a, b, c] : List (Fin d)) ↔ (v : ℕ) < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨by rintro (rfl | rfl | rfl) <;> assumption, fun hv ↦ ?_⟩
  have hab' : a.1 ≠ b.1 := Fin.val_injective.ne hab
  have hac' : a.1 ≠ c.1 := Fin.val_injective.ne hac
  have hbc' : b.1 ≠ c.1 := Fin.val_injective.ne hbc
  by_cases h1 : v = a
  · exact Or.inl h1
  · by_cases h2 : v = b
    · exact Or.inr (Or.inl h2)
    · have h1' : v.1 ≠ a.1 := Fin.val_injective.ne h1
      have h2' : v.1 ≠ b.1 := Fin.val_injective.ne h2
      exact Or.inr (Or.inr (Fin.ext (by omega)))

private lemma repairedChainOrderAux_inv {d : ℕ} {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {hT : T.IsTree} {root : Fin d}
    (hTS : IsTreeStructured p T hT root) (e : T ≃g SimpleGraph.pathGraph d)
    (he02 : ∀ hd : 3 ≤ d, e ⟨0, by omega⟩ < e ⟨2, by omega⟩) {ε : ℝ}
    (hMargin : ∀ i' j' k' : Fin d, i' ≠ j' → j' ≠ k' → i' ≠ k' →
      |(mutualInfoRV (fun x : Fin d → α ↦ x i') (fun x : Fin d → α ↦ x j')
          hTS.1.toPMF.toMeasure).toReal -
        (mutualInfoRV (fun x : Fin d → α ↦ x j') (fun x : Fin d → α ↦ x k')
          hTS.1.toPMF.toMeasure).toReal| ≥ ε)
    (cmiEst : Fin d → Fin d → Fin d → ℝ)
    (hEst : ∀ a b c : Fin d, a ≠ b → b ≠ c → a ≠ c →
      |cmiEst a b c - condMutualInfoRVReal (fun x : Fin d → α ↦ x a)
        (fun x : Fin d → α ↦ x b) (fun x : Fin d → α ↦ x c) hTS.1.toPMF.toMeasure| < ε / 2) :
    ∀ m : ℕ, 3 ≤ m → m ≤ d →
      let xs := (repairedChainOrderAux d cmiEst ε m).1
      xs.length = m ∧
      xs.Pairwise (fun a b ↦ e a < e b) ∧
      ∀ v : Fin d, v ∈ xs ↔ (v : ℕ) < m
  | 0, hm, _ => by omega
  | 1, hm, _ => by omega
  | 2, hm, _ => by omega
  | m + 1, hm, hmd => by
    rcases eq_or_lt_of_le hm with h3 | hm3
    · have hm_eq : m = 2 := by omega
      subst hm_eq
      rw [repairedChainOrderAux_base_eq d cmiEst ε hmd]
      let v0 : Fin d := ⟨0, by omega⟩
      let v1 : Fin d := ⟨1, by omega⟩
      let v2 : Fin d := ⟨2, by omega⟩
      have h02 := he02 hmd
      have h01_ne : v0 ≠ v1 := by simp [v0, v1, Fin.ext_iff]
      have h12_ne : v1 ≠ v2 := by simp [v1, v2, Fin.ext_iff]
      have h02_ne : v0 ≠ v2 := by simp [v0, v2, Fin.ext_iff]
      have err012 := hEst v0 v1 v2 h01_ne h12_ne h02_ne
      have err021 := hEst v0 v2 v1 h02_ne h12_ne.symm h01_ne
      have err120 := hEst v1 v2 v0 h12_ne h02_ne.symm h01_ne.symm
      rcases lt_trichotomy (e v1) (e v0) with h10 | h10 | h01
      · have h12 : e v1 < e v2 := h10.trans h02
        obtain ⟨hc0, _, _⟩ := IsChainGraph.condMutualInfo_chain_triple hTS e hMargin h10 h02
        have h_c12_0 : cmiEst v1 v2 v0 < ε / 2 := by
          rw [hc0, sub_zero] at err120; exact (abs_lt.mp err120).2
        have h_c01_2 : ε / 2 < cmiEst v0 v1 v2 := by
          have hc_comm : condMutualInfoRVReal (fun x : Fin d → α ↦ x v0)
              (fun x : Fin d → α ↦ x v1) (fun x : Fin d → α ↦ x v2) hTS.1.toPMF.toMeasure =
              condMutualInfoRVReal (fun x : Fin d → α ↦ x v1)
              (fun x : Fin d → α ↦ x v0) (fun x : Fin d → α ↦ x v2) hTS.1.toPMF.toMeasure :=
            condMutualInfoRVReal_comm Measurable.of_discrete.aemeasurable
              Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          rw [hc_comm] at err012
          linarith [(abs_lt.mp err012).1]
        have h_c02_1 : ε / 2 < cmiEst v0 v2 v1 := by
          have hc_comm : condMutualInfoRVReal (fun x : Fin d → α ↦ x v0)
              (fun x : Fin d → α ↦ x v2) (fun x : Fin d → α ↦ x v1) hTS.1.toPMF.toMeasure =
              condMutualInfoRVReal (fun x : Fin d → α ↦ x v2)
              (fun x : Fin d → α ↦ x v0) (fun x : Fin d → α ↦ x v1) hTS.1.toPMF.toMeasure :=
            condMutualInfoRVReal_comm Measurable.of_discrete.aemeasurable
              Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          rw [hc_comm] at err021
          linarith [(abs_lt.mp err021).1]
        have hf1 : ¬ (cmiEst v0 v2 v1 ≤ cmiEst v0 v1 v2 ∧ cmiEst v0 v2 v1 ≤ cmiEst v1 v2 v0) :=
          fun ⟨_, h⟩ ↦ by linarith
        have hf2 : ¬ (cmiEst v0 v1 v2 ≤ cmiEst v0 v2 v1 ∧ cmiEst v0 v1 v2 ≤ cmiEst v1 v2 v0) :=
          fun ⟨_, h⟩ ↦ by linarith
        dsimp only
        rw [ite_eq_right hf1, ite_eq_right hf2]
        exact ⟨rfl, pairwise_three h10 h12 h02,
          mem_three_iff_val_lt (by simp) (by simp) (by simp) h01_ne.symm h12_ne h02_ne⟩
      · exact absurd h10 (fun heq ↦ h01_ne (e.injective heq.symm))
      · rcases lt_trichotomy (e v1) (e v2) with h12 | h12 | h21
        · obtain ⟨hc0, _, _⟩ := IsChainGraph.condMutualInfo_chain_triple hTS e hMargin h01 h12
          have h_c02_1 : cmiEst v0 v2 v1 < ε / 2 := by
            rw [hc0, sub_zero] at err021; exact (abs_lt.mp err021).2
          have h_c01_2 : ε / 2 < cmiEst v0 v1 v2 := by linarith [(abs_lt.mp err012).1]
          have h_c12_0 : ε / 2 < cmiEst v1 v2 v0 := by linarith [(abs_lt.mp err120).1]
          have ht1 : cmiEst v0 v2 v1 ≤ cmiEst v0 v1 v2 ∧ cmiEst v0 v2 v1 ≤ cmiEst v1 v2 v0 :=
            ⟨by linarith, by linarith⟩
          dsimp only
          rw [ite_eq_left ht1]
          exact ⟨rfl, pairwise_three h01 h02 h12,
            mem_three_iff_val_lt (by simp) (by simp) (by simp) h01_ne h02_ne h12_ne⟩
        · exact absurd h12 (fun heq ↦ h12_ne (e.injective heq))
        · obtain ⟨hc0, _, _⟩ := IsChainGraph.condMutualInfo_chain_triple hTS e hMargin h02 h21
          have h_c01_2 : cmiEst v0 v1 v2 < ε / 2 := by
            rw [hc0, sub_zero] at err012; exact (abs_lt.mp err012).2
          have h_c02_1 : ε / 2 < cmiEst v0 v2 v1 := by linarith [(abs_lt.mp err021).1]
          have h_c12_0 : ε / 2 < cmiEst v1 v2 v0 := by
            have hc_comm : condMutualInfoRVReal (fun x : Fin d → α ↦ x v1)
                (fun x : Fin d → α ↦ x v2) (fun x : Fin d → α ↦ x v0) hTS.1.toPMF.toMeasure =
                condMutualInfoRVReal (fun x : Fin d → α ↦ x v2)
                (fun x : Fin d → α ↦ x v1) (fun x : Fin d → α ↦ x v0) hTS.1.toPMF.toMeasure :=
              condMutualInfoRVReal_comm Measurable.of_discrete.aemeasurable
                Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
            rw [hc_comm] at err120
            linarith [(abs_lt.mp err120).1]
          have hf1 : ¬ (cmiEst v0 v2 v1 ≤ cmiEst v0 v1 v2 ∧ cmiEst v0 v2 v1 ≤ cmiEst v1 v2 v0) :=
            fun ⟨h, _⟩ ↦ by linarith
          have ht2 : cmiEst v0 v1 v2 ≤ cmiEst v0 v2 v1 ∧ cmiEst v0 v1 v2 ≤ cmiEst v1 v2 v0 :=
            ⟨by linarith, by linarith⟩
          dsimp only
          rw [ite_eq_right hf1, ite_eq_left ht2]
          exact ⟨rfl, pairwise_three h02 h01 h21,
            mem_three_iff_val_lt (by simp) (by simp) (by simp) h02_ne h01_ne h12_ne.symm⟩
    · have hm3' : 3 ≤ m := by omega
      have hmd' : m ≤ d := by omega
      have hm_lt : m < d := hmd
      obtain ⟨ih_len, ih_sort, ih_mem⟩ :=
        repairedChainOrderAux_inv hTS e he02 hMargin cmiEst hEst m hm3' hmd'
      rw [repairedChainOrderAux_succ_eq d cmiEst ε hm3' hm_lt]
      dsimp only [chainInsertStep]
      set prev := repairedChainOrderAux d cmiEst ε m
      set xs := prev.1
      set j : Fin d := ⟨m, hm_lt⟩
      have hj_not_mem : j ∉ xs := fun hj ↦ by have h := (ih_mem j).mp hj; simp [j] at h
      have h0_len : 0 < xs.length := by omega
      have hlast_len : xs.length - 1 < xs.length := by omega
      have hr_eq : xs[0]?.getD j = xs[0] :=
        by rw [List.getElem?_eq_getElem h0_len, Option.getD_some]
      have hp_eq : xs[xs.length - 1]?.getD j = xs[xs.length - 1] := by
        rw [List.getElem?_eq_getElem hlast_len, Option.getD_some]
      set r := xs[0]
      set p := xs[xs.length - 1]
      have hrp_lt : e r < e p := pairwise_lt_getElem ih_sort (by omega) hlast_len
      have hrp_ne : r ≠ p := fun heq ↦ absurd (congrArg e heq) (ne_of_lt hrp_lt)
      have hrj_ne : r ≠ j := fun heq ↦ hj_not_mem (heq ▸ List.getElem_mem h0_len)
      have hpj_ne : p ≠ j := fun heq ↦ hj_not_mem (heq ▸ List.getElem_mem hlast_len)
      have err_jpr := hEst j p r hpj_ne.symm hrp_ne.symm hrj_ne.symm
      have err_rjp := hEst r j p hrj_ne hpj_ne.symm hrp_ne
      rw [hr_eq, hp_eq]
      rcases lt_trichotomy (e j) (e r) with hjr | hjr | hrj
      · obtain ⟨hc0, _, _⟩ := IsChainGraph.condMutualInfo_chain_triple hTS e hMargin hjr hrp_lt
        have htest : cmiEst j p r ≤ ε / 2 := by
          rw [hc0, sub_zero] at err_jpr; exact le_of_lt (abs_lt.mp err_jpr).2
        rw [ite_eq_left htest]
        refine ⟨by simp [ih_len], ?_, fun v ↦ ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun x hx ↦ ?_, ih_sort⟩
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
          rcases Nat.eq_zero_or_pos idx with rfl | hidx_pos
          · exact hjr
          · exact hjr.trans (pairwise_lt_getElem ih_sort hidx_pos hidx)
        · rw [List.mem_cons, ih_mem v, Fin.ext_iff]
          dsimp only [j]; omega
      · exact absurd hjr (fun heq ↦ hrj_ne (e.injective heq.symm))
      · rcases lt_trichotomy (e j) (e p) with hjp | hjp | hpj
        · obtain ⟨_, hc_rjp, hc_jpr⟩ :=
            IsChainGraph.condMutualInfo_chain_triple hTS e hMargin hrj hjp
          have htest1 : ¬ (cmiEst j p r ≤ ε / 2) :=
            not_le_of_gt (by linarith [(abs_lt.mp err_jpr).1])
          have htest2 : ¬ (cmiEst r j p ≤ ε / 2) :=
            not_le_of_gt (by linarith [(abs_lt.mp err_rjp).1])
          rw [ite_eq_right htest1, ite_eq_right htest2]
          set res := chainBinarySearchAux cmiEst ε xs j 0 (xs.length - 1)
          have hspec := chainBinarySearch_spec hTS e hMargin cmiEst hEst xs ih_sort j hj_not_mem
            (by omega : 0 < xs.length - 1) hlast_len hrj hjp
          change _ ∧ res.1 + 1 ≤ xs.length - 1 ∧ _ at hspec
          have h1_len : res.1 < xs.length := by omega
          have h2_len : res.1 + 1 < xs.length := by omega
          obtain ⟨hLow, hHigh⟩ := hspec.2.2 h1_len h2_len
          refine ⟨?_, pairwise_insert_after e.toEquiv ih_sort h1_len h2_len hLow hHigh, ?_⟩
          · simp only [List.length_append, List.length_singleton, List.length_take,
              List.length_drop, ih_len]
            omega
          · intro v
            have hsplit : xs.take (res.1 + 1) ++ xs.drop (res.1 + 1) = xs :=
              List.take_append_drop (res.1 + 1) xs
            simp only [List.mem_append, List.mem_singleton]
            constructor
            · rintro ((hv | rfl) | hv)
              · exact Nat.lt_succ_of_lt ((ih_mem v).mp (List.mem_of_mem_take hv))
              · simp [j]
              · exact Nat.lt_succ_of_lt ((ih_mem v).mp (List.mem_of_mem_drop hv))
            · intro hv
              have hvm : (v : ℕ) < m ∨ (v : ℕ) = m := by omega
              rcases hvm with hlt | heq
              · have hvxs : v ∈ xs := (ih_mem v).mpr hlt
                rw [← hsplit, List.mem_append] at hvxs
                rcases hvxs with hv1 | hv2
                · exact Or.inl (Or.inl hv1)
                · exact Or.inr hv2
              · exact Or.inl (Or.inr (Fin.ext heq))
        · exact absurd hjp (fun heq ↦ hpj_ne (e.injective heq.symm))
        · obtain ⟨hc0, hc_rpj, hc_pjr⟩ :=
            IsChainGraph.condMutualInfo_chain_triple hTS e hMargin hrp_lt hpj
          have hc_jpr_comm : condMutualInfoRVReal (fun x : Fin d → α ↦ x j)
              (fun x : Fin d → α ↦ x p) (fun x : Fin d → α ↦ x r) hTS.1.toPMF.toMeasure =
              condMutualInfoRVReal (fun x : Fin d → α ↦ x p)
              (fun x : Fin d → α ↦ x j) (fun x : Fin d → α ↦ x r) hTS.1.toPMF.toMeasure :=
            condMutualInfoRVReal_comm Measurable.of_discrete.aemeasurable
              Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          rw [hc_jpr_comm] at err_jpr
          have htest1 : ¬ (cmiEst j p r ≤ ε / 2) :=
            not_le_of_gt (by linarith [(abs_lt.mp err_jpr).1])
          have htest2 : cmiEst r j p ≤ ε / 2 := by
            rw [hc0, sub_zero] at err_rjp; exact le_of_lt (abs_lt.mp err_rjp).2
          rw [ite_eq_right htest1, ite_eq_left htest2]
          refine ⟨by simp [ih_len], ?_, fun v ↦ ?_⟩
          · rw [List.pairwise_append]
            refine ⟨ih_sort, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
            rw [List.mem_singleton] at hy; subst hy
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
            rcases eq_or_lt_of_le (by omega : idx ≤ xs.length - 1) with rfl | hlt
            · exact hpj
            · exact (pairwise_lt_getElem ih_sort hlt hlast_len).trans hpj
          · rw [List.mem_append, List.mem_singleton, ih_mem v, Fin.ext_iff]
            dsimp only [j]; omega

/-- **Correctness of `repairedChainOrder`**: if `p` is tree-structured on any chain graph `T`
(`IsChainGraph T`), the MI-difference margin is at least `ε > 0`, and every CMI estimate on
distinct triples has error `< ε / 2`, then `repairedChainOrder d cmiEst ε` is a permutation of
`Fin d` whose path graph `chainGraphOfOrder (repairedChainOrder d cmiEst ε)` equals `T`. -/
theorem repairedChainOrder_correct {d : ℕ} {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} (hChain : IsChainGraph T)
    {root : Fin d} (hTS : IsTreeStructured p T hChain.isTree root) {ε : ℝ} (_ : 0 < ε)
    (hMargin : ∀ i' j' k' : Fin d, i' ≠ j' → j' ≠ k' → i' ≠ k' →
      |(mutualInfoRV (fun x : Fin d → α ↦ x i') (fun x : Fin d → α ↦ x j')
          hTS.1.toPMF.toMeasure).toReal -
        (mutualInfoRV (fun x : Fin d → α ↦ x j') (fun x : Fin d → α ↦ x k')
          hTS.1.toPMF.toMeasure).toReal| ≥ ε)
    (cmiEst : Fin d → Fin d → Fin d → ℝ)
    (hEst : ∀ a b c : Fin d, a ≠ b → b ≠ c → a ≠ c →
      |cmiEst a b c - condMutualInfoRVReal (fun x : Fin d → α ↦ x a)
        (fun x : Fin d → α ↦ x b) (fun x : Fin d → α ↦ x c) hTS.1.toPMF.toMeasure| < ε / 2) :
    (repairedChainOrder d cmiEst ε).length = d ∧
    (repairedChainOrder d cmiEst ε).Nodup ∧
    chainGraphOfOrder (repairedChainOrder d cmiEst ε) = T := by
  classical
  obtain ⟨_, ⟨e₀⟩⟩ := (isChainGraph_iff_nonempty_iso_pathGraph T).mp hChain
  by_cases hd : d ≤ 2
  · rw [repairedChainOrder, ite_eq_left hd]
    refine ⟨List.length_finRange, List.nodup_finRange d, ?_⟩
    rcases Nat.lt_trichotomy d 2 with hd1 | rfl | hd2
    · let _ : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.mpr (by omega)
      ext u v
      obtain rfl := Subsingleton.elim u v
      simp
    · ext u v
      rw [chainGraphOfOrder, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset]
      have h_path2 : ∀ a b : Fin 2, (SimpleGraph.pathGraph 2).Adj a b ↔ a ≠ b := by decide
      have h_chain2 : ∀ a b : Fin 2,
          (s(a, b) ∈ chainEdgeList (List.finRange 2) ∧ a ≠ b) ↔ a ≠ b := by decide
      rw [h_chain2 u v, ← e₀.map_adj_iff, h_path2 (e₀ u) (e₀ v)]
      exact e₀.injective.ne_iff.symm
    · exact absurd hd (not_le_of_gt hd2)
  · have hd3 : 3 ≤ d := by omega
    let e : T ≃g SimpleGraph.pathGraph d :=
      if h : e₀ ⟨0, by omega⟩ < e₀ ⟨2, by omega⟩ then e₀
      else e₀.trans (TauCeti.pathGraphRevIso d)
    have he02 : ∀ hd' : 3 ≤ d, e ⟨0, by omega⟩ < e ⟨2, by omega⟩ := fun hd' ↦ by
      dsimp only [e]
      split_ifs with h
      · exact h
      · have hne : e₀ ⟨0, by omega⟩ ≠ e₀ ⟨2, by omega⟩ :=
          e₀.injective.ne (by simp [Fin.ext_iff])
        have hgt : e₀ ⟨2, by omega⟩ < e₀ ⟨0, by omega⟩ := lt_of_le_of_ne (not_lt.mp h) hne.symm
        simp only [RelIso.trans_apply, TauCeti.pathGraphRevIso_apply, Fin.lt_def, Fin.val_rev] at *
        omega
    obtain ⟨hlen, hsort, _⟩ :=
      repairedChainOrderAux_inv hTS e he02 hMargin cmiEst hEst d hd3 le_rfl
    rw [repairedChainOrder, ite_eq_right hd]
    set xs := (repairedChainOrderAux d cmiEst ε d).1
    have hnodup : xs.Nodup :=
      hsort.imp (fun {a b} hab heq ↦ absurd (heq ▸ hab) (lt_irrefl _))
    have hval := pairwise_fin_val_eq hlen (fun x ↦ e x) hsort
    refine ⟨hlen, hnodup, ?_⟩
    ext u v
    rw [chainGraphOfOrder, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset,
      mem_chainEdgeList_iff, ← e.map_adj_iff, pathGraph_adj]
    constructor
    · rintro ⟨⟨i, h1, h2, heq⟩, huv⟩
      have hi_eq := hval i h1
      have hi1_eq := hval (i + 1) h2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; omega
      · right; omega
    · rintro (h | h)
      · have huv : u ≠ v := fun heq ↦ by subst heq; omega
        refine ⟨⟨(e u).1, by omega, by omega, ?_⟩, huv⟩
        have hidx1 : xs[(e u).1]'(by omega) = u := by
          apply e.injective; ext; exact hval (e u).1 (by omega)
        have hidx2 : xs[(e u).1 + 1]'(by omega) = v := by
          apply e.injective; ext; rw [hval ((e u).1 + 1) (by omega)]; omega
        rw [hidx1, hidx2]
      · have huv : u ≠ v := fun heq ↦ by subst heq; omega
        refine ⟨⟨(e v).1, by omega, by omega, ?_⟩, huv⟩
        have hidx1 : xs[(e v).1]'(by omega) = v := by
          apply e.injective; ext; exact hval (e v).1 (by omega)
        have hidx2 : xs[(e v).1 + 1]'(by omega) = u := by
          apply e.injective; ext; rw [hval ((e v).1 + 1) (by omega)]; omega
        rw [hidx1, hidx2, Sym2.eq_swap]

end RepairedChainReconstruction

/-! ### 2. Repaired Star-Graph Center & Structure Reconstruction (`alg:star`) -/

section RepairedStarReconstruction

/-- Argmax over a nonempty list `best :: xs` with respect to objective `f : α → ℝ`. -/
def argmaxList {α : Type*} (f : α → ℝ) : α → List α → α
  | best, [] => best
  | best, x :: xs => argmaxList f (if f best < f x then x else best) xs

lemma argmaxList_mem {α : Type*} (f : α → ℝ) {S : Set α} :
    ∀ (best : α) (xs : List α), best ∈ S → (∀ x ∈ xs, x ∈ S) → argmaxList f best xs ∈ S
  | best, [], hbest, _ => hbest
  | best, x :: xs, hbest, hxs => by
    rw [argmaxList]
    refine argmaxList_mem f _ xs ?_ (fun y hy ↦ hxs y (List.mem_cons_of_mem x hy))
    split_ifs
    · exact hxs x List.mem_cons_self
    · exact hbest

lemma le_argmaxList {α : Type*} (f : α → ℝ) :
    ∀ (best : α) (xs : List α),
      f best ≤ f (argmaxList f best xs) ∧ ∀ x ∈ xs, f x ≤ f (argmaxList f best xs)
  | best, [] => ⟨le_rfl, fun _ hx ↦ absurd hx (List.not_mem_nil)⟩
  | best, x :: xs => by
    rw [argmaxList]
    set next := if f best < f x then x else best
    have ih := le_argmaxList f next xs
    have hb : f best ≤ f next := by dsimp [next]; split_ifs with h <;> linarith
    have hx : f x ≤ f next := by dsimp [next]; split_ifs with h <;> linarith
    refine ⟨hb.trans ih.1, fun y hy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.trans ih.1
    · exact ih.2 y hy

/-- **Repaired star-center reconstruction** (Algorithm `\ref{alg:star}`, Lines 1–5): starting from
initial vertex `i₀ : Fin d`, finds `k = argmax_{j ≠ i₀} miEst i₀ j` and selects whichever of `i₀`
and `k` has larger incident mutual information sum. -/
def repairedStarCenter {d : ℕ} (miEst : Fin d → Fin d → ℝ) (i₀ : Fin d) : Fin d :=
  if d ≤ 2 then i₀
  else
    let others := (Finset.univ.erase i₀).toList
    let k := match others with
      | [] => i₀
      | x :: xs => argmaxList (miEst i₀) x xs
    if (∑ j ∈ Finset.univ.erase k, miEst k j) < (∑ j ∈ Finset.univ.erase i₀, miEst i₀ j)
    then i₀ else k

/-- Star graph reconstructed from `repairedStarCenter miEst i₀`. -/
def repairedStarGraph {d : ℕ} (miEst : Fin d → Fin d → ℝ) (i₀ : Fin d) : SimpleGraph (Fin d) :=
  SimpleGraph.starGraph (repairedStarCenter miEst i₀)

/-- Number of pair mutual-information queries evaluated by `repairedStarCenter`: `0` when `d ≤ 2`
and `2 * (d - 1)` when `3 ≤ d`. -/
def repairedStarQueries (d : ℕ) : ℕ :=
  if d ≤ 2 then 0 else 2 * (d - 1)

/-- Query bound for `repairedStarCenter`: at most `2 * (d - 1) ≤ 2 * d` pair MI queries. -/
theorem repairedStarQueries_le (d : ℕ) : repairedStarQueries d ≤ 2 * d := by
  rw [repairedStarQueries]
  split_ifs <;> omega

private lemma sum_erase_sub_sum_erase {d : ℕ} (f : Fin d → Fin d → ℝ) {a b : Fin d}
    (hab : a ≠ b) :
    (∑ j ∈ Finset.univ.erase a, f a j) - (∑ j ∈ Finset.univ.erase b, f b j) =
      (f a b - f b a) +
        ∑ j ∈ (Finset.univ.erase a).erase b, (f a j - f b j) := by
  have hb_in : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have ha_in : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
  have herase_eq : (Finset.univ.erase b).erase a = (Finset.univ.erase a).erase b := by
    ext j; simp only [Finset.mem_erase]; tauto
  rw [← Finset.add_sum_erase (Finset.univ.erase a) (f a) hb_in,
    ← Finset.add_sum_erase (Finset.univ.erase b) (f b) ha_in, herase_eq, Finset.sum_sub_distrib]
  ring

private lemma star_sum_lt_center {d : ℕ} {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {cStar : Fin d}
    (hStar : IsStarGraph T cStar) {root : Fin d}
    (hTS : IsTreeStructured p T hStar.isTree root) {ε : ℝ}
    (hMargin : ∀ i' j' k' : Fin d, i' ≠ j' → j' ≠ k' → i' ≠ k' →
      |(mutualInfoRV (fun x : Fin d → α ↦ x i') (fun x : Fin d → α ↦ x j')
          hTS.1.toPMF.toMeasure).toReal -
        (mutualInfoRV (fun x : Fin d → α ↦ x j') (fun x : Fin d → α ↦ x k')
          hTS.1.toPMF.toMeasure).toReal| ≥ ε)
    (miEst : Fin d → Fin d → ℝ)
    (hEst : ∀ u v : Fin d, u ≠ v →
      |miEst u v - (mutualInfoRV (fun x : Fin d → α ↦ x u) (fun x : Fin d → α ↦ x v)
        hTS.1.toPMF.toMeasure).toReal| < ε / 4)
    (hd3 : 3 ≤ d) {w : Fin d} (hw : w ≠ cStar) :
    (∑ j ∈ Finset.univ.erase w, miEst w j) <
      (∑ j ∈ Finset.univ.erase cStar, miEst cStar j) := by
  let P := hTS.1.toPMF.toMeasure
  have hR_card : ((Finset.univ.erase cStar).erase w).card = d - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩),
      Finset.card_erase_of_mem (Finset.mem_univ cStar), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase cStar).erase w).card)
  have herr_cw := hEst cStar w hw.symm
  have herr_wc := hEst w cStar hw
  have hcomm_cw : (mutualInfoRV (fun x : Fin d → α ↦ x cStar) (fun x : Fin d → α ↦ x w) P).toReal =
      (mutualInfoRV (fun x : Fin d → α ↦ x w) (fun x : Fin d → α ↦ x cStar) P).toReal :=
    congrArg ENNReal.toReal
      (mutualInfoRV_comm Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable)
  have hpair_gt : -(ε / 2) < miEst cStar w - miEst w cStar := by
    have h1 := (abs_lt.mp herr_cw).1
    have h2 := (abs_lt.mp herr_wc).2
    linarith
  have hterm_gt : ∀ j ∈ (Finset.univ.erase cStar).erase w,
      ε / 2 < miEst cStar j - miEst w j := fun j hj ↦ by
    rw [Finset.mem_erase] at hj
    have hj_ne_c : j ≠ cStar := (Finset.mem_erase.mp hj.2).1
    have hj_ne_w : j ≠ w := hj.1
    have hsep := (hStar.mutualInfo_center_sub_leaf hTS hj_ne_c hw hj_ne_w).2 ε hMargin
    have hcomm_wj : (mutualInfoRV (fun x : Fin d → α ↦ x w) (fun x : Fin d → α ↦ x j) P).toReal =
        (mutualInfoRV (fun x : Fin d → α ↦ x j) (fun x : Fin d → α ↦ x w) P).toReal :=
      congrArg ENNReal.toReal
        (mutualInfoRV_comm Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable)
    have h1 := (abs_lt.mp (hEst cStar j hj_ne_c.symm)).1
    have h2 := (abs_lt.mp (hEst w j hj_ne_w.symm)).2
    linarith
  have hsum_gt : ε / 2 < ∑ j ∈ (Finset.univ.erase cStar).erase w, (miEst cStar j - miEst w j) := by
    rw [← Finset.add_sum_erase _ _ hj₀]
    have hj₀_gt := hterm_gt j₀ hj₀
    have hrest_nn : 0 ≤ ∑ j ∈ ((Finset.univ.erase cStar).erase w).erase j₀,
        (miEst cStar j - miEst w j) :=
      Finset.sum_nonneg fun j hj ↦
        le_of_lt ((hterm_gt j (Finset.mem_of_mem_erase hj)).trans' (by
          have hpos : 0 < ε := by
            have := (abs_lt.mp herr_cw).1; have := (abs_lt.mp herr_cw).2; linarith
          positivity))
    linarith
  have hdiff := sum_erase_sub_sum_erase miEst hw.symm
  linarith

/-- **Star center recovery (`repairedStarCenter_correct`)**: for any $d \ge 3$, star graph
`hStar : IsStarGraph T cStar`, tree-structured `hTS : IsTreeStructured p T hStar.isTree root`,
MI-difference margin `ε > 0`, and pair-MI estimates with error `< ε / 4`,
`repairedStarCenter miEst i₀ = cStar` for every starting vertex `i₀ : Fin d`. -/
theorem repairedStarCenter_correct {d : ℕ} (hd3 : 3 ≤ d) {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {cStar : Fin d}
    (hStar : IsStarGraph T cStar) {root : Fin d}
    (hTS : IsTreeStructured p T hStar.isTree root) {ε : ℝ} (_ : 0 < ε)
    (hMargin : ∀ i' j' k' : Fin d, i' ≠ j' → j' ≠ k' → i' ≠ k' →
      |(mutualInfoRV (fun x : Fin d → α ↦ x i') (fun x : Fin d → α ↦ x j')
          hTS.1.toPMF.toMeasure).toReal -
        (mutualInfoRV (fun x : Fin d → α ↦ x j') (fun x : Fin d → α ↦ x k')
          hTS.1.toPMF.toMeasure).toReal| ≥ ε)
    (miEst : Fin d → Fin d → ℝ)
    (hEst : ∀ u v : Fin d, u ≠ v →
      |miEst u v - (mutualInfoRV (fun x : Fin d → α ↦ x u) (fun x : Fin d → α ↦ x v)
        hTS.1.toPMF.toMeasure).toReal| < ε / 4)
    (i₀ : Fin d) :
    repairedStarCenter miEst i₀ = cStar := by
  rw [repairedStarCenter, ite_eq_right (by omega : ¬ (d ≤ 2))]
  have hne_list : (Finset.univ.erase i₀).toList ≠ [] := by
    intro hemp
    have hcard := congrArg List.length hemp
    rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin, List.length_nil] at hcard
    omega
  obtain ⟨x, xs, hcons⟩ := List.ne_nil_iff_exists_cons.mp hne_list
  have hcons' : (Finset.univ.erase i₀).toList = x :: xs := hcons
  set k : Fin d := match (Finset.univ.erase i₀).toList with
    | [] => i₀
    | y :: ys => argmaxList (miEst i₀) y ys
  have hk_eq : k = argmaxList (miEst i₀) x xs := by simp [k, hcons']
  have hk_mem : k ∈ (Finset.univ.erase i₀ : Set (Fin d)) := by
    rw [hk_eq]
    refine argmaxList_mem (miEst i₀) x xs ?_ (fun y hy ↦ ?_)
    · rw [Finset.mem_coe, ← Finset.mem_toList, hcons']; exact List.mem_cons_self
    · rw [Finset.mem_coe, ← Finset.mem_toList, hcons']; exact List.mem_cons_of_mem x hy
  have hk_ne : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_coe.mp hk_mem)).1
  by_cases hi₀ : i₀ = cStar
  · subst hi₀
    have hlt := star_sum_lt_center hStar hTS hMargin miEst hEst hd3 hk_ne
    exact ite_eq_left hlt
  · have hc_mem : cStar ∈ (Finset.univ.erase i₀).toList :=
      Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨Ne.symm hi₀, Finset.mem_univ cStar⟩)
    have hle_k : miEst i₀ cStar ≤ miEst i₀ k := by
      rw [hk_eq]
      rw [hcons'] at hc_mem
      rcases List.mem_cons.mp hc_mem with hxc | hc_xs
      · rw [hxc]; exact (le_argmaxList (miEst i₀) x xs).1
      · exact (le_argmaxList (miEst i₀) x xs).2 cStar hc_xs
    have hk_c : k = cStar := by
      by_contra hkc
      have hsep := (hStar.mutualInfo_center_sub_leaf hTS hi₀ hkc hk_ne.symm).2 ε hMargin
      have h1 := (abs_lt.mp (hEst i₀ cStar hi₀)).1
      have h2 := (abs_lt.mp (hEst i₀ k hk_ne.symm)).2
      have hcomm : (mutualInfoRV (fun x : Fin d → α ↦ x i₀) (fun x : Fin d → α ↦ x cStar)
          hTS.1.toPMF.toMeasure).toReal =
          (mutualInfoRV (fun x : Fin d → α ↦ x cStar) (fun x : Fin d → α ↦ x i₀)
          hTS.1.toPMF.toMeasure).toReal :=
        congrArg ENNReal.toReal
          (mutualInfoRV_comm Measurable.of_discrete.aemeasurable
            Measurable.of_discrete.aemeasurable)
      linarith
    subst hk_c
    have hlt := star_sum_lt_center hStar hTS hMargin miEst hEst hd3 hi₀
    exact ite_eq_right (not_lt_of_gt hlt)

/-- **Star graph recovery (`repairedStarGraph_correct`)**: for any $d \ge 1$, star graph
`hStar : IsStarGraph T cStar`, tree-structured `hTS : IsTreeStructured p T hStar.isTree root`,
MI-difference margin `ε > 0`, and pair-MI estimates with error `< ε / 4`,
`repairedStarGraph miEst i₀ = T` for every starting vertex `i₀ : Fin d`. -/
theorem repairedStarGraph_correct {d : ℕ} {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : (Fin d → α) → ℝ} {T : SimpleGraph (Fin d)} {cStar : Fin d}
    (hStar : IsStarGraph T cStar) {root : Fin d}
    (hTS : IsTreeStructured p T hStar.isTree root) {ε : ℝ} (hε : 0 < ε)
    (hMargin : ∀ i' j' k' : Fin d, i' ≠ j' → j' ≠ k' → i' ≠ k' →
      |(mutualInfoRV (fun x : Fin d → α ↦ x i') (fun x : Fin d → α ↦ x j')
          hTS.1.toPMF.toMeasure).toReal -
        (mutualInfoRV (fun x : Fin d → α ↦ x j') (fun x : Fin d → α ↦ x k')
          hTS.1.toPMF.toMeasure).toReal| ≥ ε)
    (miEst : Fin d → Fin d → ℝ)
    (hEst : ∀ u v : Fin d, u ≠ v →
      |miEst u v - (mutualInfoRV (fun x : Fin d → α ↦ x u) (fun x : Fin d → α ↦ x v)
        hTS.1.toPMF.toMeasure).toReal| < ε / 4)
    (i₀ : Fin d) :
    repairedStarGraph miEst i₀ = T := by
  rw [repairedStarGraph, (isStarGraph_iff_eq_starGraph T cStar).mp hStar]
  by_cases hd : d ≤ 2
  · have hctr : repairedStarCenter miEst i₀ = i₀ := by
      rw [repairedStarCenter, ite_eq_left hd]
    rw [hctr]
    rcases Nat.lt_trichotomy d 2 with hd1 | rfl | hd2
    · let _ : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.mpr (by omega)
      rw [Subsingleton.elim i₀ cStar]
    · ext u v
      simp only [SimpleGraph.starGraph_adj]
      omega
    · exact absurd hd (not_le_of_gt hd2)
  · rw [repairedStarCenter_correct (by omega) hStar hTS hε hMargin miEst hEst i₀]

end RepairedStarReconstruction

end Papers.arxiv_2305_07751
end
