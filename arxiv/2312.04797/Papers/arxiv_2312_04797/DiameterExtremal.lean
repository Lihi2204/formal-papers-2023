module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Distribution of
   signless Laplacian eigenvalues and graph invariants", arXiv:2312.04797,
   https://arxiv.org/abs/2312.04797, DOI: https://doi.org/10.1016/j.laa.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SignlessSpectra
public import Papers.arxiv_2312_04797.EquitableAndDiamThree

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Positivity

/-!
# Canonical Graph Spectra Bridges and Extremal Diameter Eigenvalue Bounds

This module formalizes parts (i)–(iii) of Lemma `\label{Cn}` and the extremal diameter family
multiplicity and eigenvalue bounds of
`arXiv:2312.04797` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_04797.range_signlessLapEigenvalues_cycleGraph`,
  `Papers.arxiv_2312_04797.signlessLapEigenvalues_pathGraph_lt_four`,
  `Papers.arxiv_2312_04797.signlessLapEigenvalues_top_deleteEdges_eq_and_lt`,
  `Papers.arxiv_2312_04797.signlessLapEigenvalueCount_top_deleteEdges_Ico`:
  bridges to the signless Laplacian spectra of $C_n$, $P_n$, and $K_n - e$.
* `Papers.arxiv_2312_04797.signlessLapEigenvalueCount_graphGndt_ge`: lower bound
  $m_{G_{n, d, t}}[0, n - d + 1) \ge d$ for `2 ≤ t ≤ d ≤ n - 3`.
* `Papers.arxiv_2312_04797.signlessLapEigenvalue_four_graphGndra_lt_four`: upper bound
  $q_5(G_{n, n - 3, t, 1}) < 4$ for `6 ≤ n` and `2 ≤ t ≤ n`.
* `Papers.arxiv_2312_04797.signlessLapEigenvalueCount_graphGndra_ge`: lower bound
  $m_{G_{n, d, t, a}}[0, n - d + 1) \ge d$ for `2 ≤ t ≤ d - 1 ≤ n - 4` and `1 ≤ a ≤ n - d - 2`.

## Source correspondence

* `main.tex` lines 150–192 (`\label{Cn}`(i)–(iii)) and
  lines 264–336.

## Formalization Notes

None for the statements formalized here; the proofs cover boundary regimes (`d = 2` in
`\label{gndt}`, `t ≥ n - 3` in `\label{gndra}`, and `d ∈ {n - 4, n - 3}` in `\label{gndr}`)
omitted in the preprint's prose.
-/

public section

namespace Papers.arxiv_2312_04797

open SimpleGraph Matrix
open scoped Finset

/-! ### 1. Bridges for Lemma `\label{Cn}`(i)–(iii) -/

/-- Signless Laplacian spectrum of the cycle graph `cycleGraph n` (`3 ≤ n`). -/
theorem range_signlessLapEigenvalues_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    Set.range (SimpleGraph.cycleGraph n).signlessLapEigenvalues =
      {μ : ℝ | ∃ j : Fin n, μ = 2 + 2 * Real.cos (2 * (j.val : ℝ) * Real.pi / (n : ℝ))} :=
  SimpleGraph.range_signlessLapEigenvalues_cycleGraph hn

/-- Every signless Laplacian eigenvalue of `pathGraph n` is strictly less than `4`. -/
theorem signlessLapEigenvalues_pathGraph_lt_four {n : ℕ} (i : Fin (Fintype.card (Fin n))) :
    (SimpleGraph.pathGraph n).signlessLapEigenvalues i < 4 :=
  SimpleGraph.signlessLapEigenvalues_pathGraph_lt_four n i

/-- On `K_V - {u, v}` with `5 ≤ |V|` and `u ≠ v`, the interior eigenvalues `q_{|V| - 4}` and
`q_{|V| - 3}` (1-indexed $q_{n - 3}, q_{n - 2}$) equal `|V| - 2`, while the smallest eigenvalue
`q_{|V| - 1}` is strictly less than `|V| - 2`. -/
theorem signlessLapEigenvalues_top_deleteEdges_eq_and_lt {V : Type*} [Fintype V] {u v : V}
    (huv : u ≠ v) (hn : 5 ≤ Fintype.card V) :
    ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).signlessLapEigenvalues
        ⟨Fintype.card V - 4, by omega⟩ = (Fintype.card V : ℝ) - 2 ∧
      ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).signlessLapEigenvalues
        ⟨Fintype.card V - 3, by omega⟩ = (Fintype.card V : ℝ) - 2 ∧
      ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).signlessLapEigenvalues
        ⟨Fintype.card V - 1, by omega⟩ < (Fintype.card V : ℝ) - 2 :=
  ⟨SimpleGraph.signlessLapEigenvalues_top_deleteEdges_singleton_eq huv (by omega) (by omega),
    SimpleGraph.signlessLapEigenvalues_top_deleteEdges_singleton_eq huv (by omega) (by omega),
    SimpleGraph.signlessLapEigenvalues_top_deleteEdges_singleton_last_lt huv (by omega)⟩

/-- For `u ≠ v` and `3 ≤ |V|`, `K_V - {u, v}` has `1` signless Laplacian eigenvalue in
`[0, |V| - 2)`. -/
theorem signlessLapEigenvalueCount_top_deleteEdges_Ico {V : Type*} [Fintype V] {u v : V}
    (huv : u ≠ v) (hn : 3 ≤ Fintype.card V) :
    ((⊤ : SimpleGraph V).deleteEdges {s(u, v)}).signlessLapEigenvalueCount
      (Set.Ico 0 ((Fintype.card V : ℝ) - 2)) = 1 :=
  SimpleGraph.signlessLapEigenvalueCount_top_deleteEdges_singleton_Ico_zero_card_sub_two huv hn

/-! ### 2. Private Multiplicity-Transfer and Decomposition Helpers -/

private lemma le_count_Ico_zero_of_eig_lt {V : Type*} [Fintype V] (G : SimpleGraph V) {c : ℝ}
    {m k : ℕ} (hm : m < Fintype.card V) (hk : k ≤ Fintype.card V - m)
    (hlt : G.signlessLapEigenvalues ⟨m, hm⟩ < c) :
    k ≤ G.signlessLapEigenvalueCount (Set.Ico 0 c) := by
  have hk' : Fintype.card V - m ≤ G.signlessLapEigenvalueCount (Set.Ico 0 c) := by
    rw [G.le_signlessLapEigenvalueCount_Ico_zero_iff (by omega)]
    exact ⟨Nat.sub_le _ _, by convert hlt using 2; ext; dsimp; omega⟩
  exact hk.trans hk'

private lemma eig_lt_of_le_count_Ico_zero {V : Type*} [Fintype V] (G : SimpleGraph V) {c : ℝ}
    {m : ℕ} (hm : m < Fintype.card V)
    (hcnt : Fintype.card V - m ≤ G.signlessLapEigenvalueCount (Set.Ico 0 c)) :
    G.signlessLapEigenvalues ⟨m, hm⟩ < c := by
  rw [G.le_signlessLapEigenvalueCount_Ico_zero_iff (by omega)] at hcnt
  convert hcnt.2 using 2; ext; dsimp; omega

private lemma count_Ico_zero_of_deleteEdges {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {S : Finset (Sym2 V)}
    (e : G.deleteEdges (S : Set (Sym2 V)) ≃g H) {c : ℝ} {m : ℕ}
    (hms : m + S.card < Fintype.card V)
    (hH : Fintype.card W - m ≤ H.signlessLapEigenvalueCount (Set.Ico 0 c)) :
    Fintype.card V - (m + S.card) ≤ G.signlessLapEigenvalueCount (Set.Ico 0 c) := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hdeig : (G.deleteEdges (S : Set (Sym2 V))).signlessLapEigenvalues ⟨m, by omega⟩ < c := by
    rw [e.signlessLapEigenvalues_eq]
    convert eig_lt_of_le_count_Ico_zero H (by omega) hH using 2; ext; rfl
  exact le_count_Ico_zero_of_eig_lt G hms le_rfl
    ((G.signlessLapEigenvalues_add_le_deleteEdges S hms).trans_lt hdeig)

private lemma pathGraph_count_Ico_zero (r : ℕ) {c : ℝ} (hc : 4 ≤ c) :
    (SimpleGraph.pathGraph r).signlessLapEigenvalueCount (Set.Ico 0 c) = r := by
  classical
  rw [signlessLapEigenvalueCount_def, Finset.filter_true_of_mem]
  · simp
  · intro i _; exact ⟨(SimpleGraph.pathGraph r).signlessLapEigenvalues_nonneg i,
      (SimpleGraph.signlessLapEigenvalues_pathGraph_lt_four r i).trans_le hc⟩

private lemma top_deleteEdge_count_Ico_zero_ge {m : ℕ} (hm : 3 ≤ m) (u v : Fin m)
    (huv : u ≠ v) {c : ℝ} (hc : (m : ℝ) - 2 < c) :
    m - 1 ≤ ((⊤ : SimpleGraph (Fin m)).deleteEdges {s(u, v)}).signlessLapEigenvalueCount
      (Set.Ico 0 c) := by
  have h1 : ((⊤ : SimpleGraph (Fin m)).deleteEdges {s(u, v)}).signlessLapEigenvalues
      ⟨1, by simp; omega⟩ < c := by
    have heq := SimpleGraph.signlessLapEigenvalues_top_deleteEdges_singleton_eq huv
      (j := 1) le_rfl (by simp; omega)
    simp only [Fintype.card_fin] at heq; linarith
  exact le_count_Ico_zero_of_eig_lt _ (by simp; omega) (by simp) h1

private lemma gndra_three_two_count_Ico_zero_ge {n' a : ℕ} (hn' : 7 ≤ n') (ha1 : 1 ≤ a)
    (ha2 : a ≤ n' - 5) {c : ℝ} (hc : (n' : ℝ) - 3 < c) :
    5 ≤ (graphGndra n' 3 2 a).signlessLapEigenvalueCount (Set.Ico 0 c) := by
  have h5 : (graphGndra n' 3 2 a).signlessLapEigenvalues ⟨n' - 5, by simp; omega⟩ < c := by
    rw [(signlessLapEigenvalues_graphGndra_three_two hn' ha1 ha2).1]; exact hc
  exact le_count_Ico_zero_of_eig_lt _ (by simp; omega) (by simp; omega) h5

private lemma gndra_six_count_of_eq {m : ℕ} (hm : m = 6) :
    4 ≤ (graphGndra m 3 2 1).signlessLapEigenvalueCount (Set.Ico 0 4) := by
  subst hm
  have h2 : (graphGndra 6 3 2 1).signlessLapEigenvalues ⟨2, by decide⟩ < 4 := by
    rw [signlessLapEigenvalues_graphGndra_six_three_two_one.1]; norm_num
  exact le_count_Ico_zero_of_eig_lt _ (by decide) (by decide) h2

private def graphIsoOfEq {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) : G₁ ≃g G₂ :=
  h ▸ SimpleGraph.Iso.refl

private def graphGndtRevTwoIso {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n - 1) :
    graphGndt n d d ≃g graphGndt n d 2 :=
  (graphIsoOfEq (congrArg (graphGndt n d) (by omega))).trans (graphGndtRevIso hdn hd2)

private def graphGndraRevTwoIso {n d a : ℕ} (hd3 : 3 ≤ d) (hdn : d < n) (ha : a ≤ n - d - 1) :
    graphGndra n d (d - 1) a ≃g graphGndra n d 2 (n - d - 1 - a) :=
  (graphIsoOfEq (congrArg₂ (graphGndra n d) (by omega) (by omega))).trans
    (graphGndraRevIso hdn (by omega) (by omega))

private lemma count_Ico_zero_of_deleteOne {W : Type*} [Fintype W] {n : ℕ}
    {G : SimpleGraph (Fin n)} {H : SimpleGraph W} {u v : Fin n} (e : G.deleteEdges {s(u, v)} ≃g H)
    {c : ℝ} {m : ℕ} (hm : m + 1 < n)
    (hH : Fintype.card W - m ≤ H.signlessLapEigenvalueCount (Set.Ico 0 c)) :
    n - (m + 1) ≤ G.signlessLapEigenvalueCount (Set.Ico 0 c) := by
  have hG := count_Ico_zero_of_deleteEdges (S := ({s(u, v)} : Finset _)) (by simpa using e)
    (by simp [hm]) hH
  simpa using hG

private lemma count_Ico_zero_of_deleteTwo {W : Type*} [Fintype W] {n : ℕ}
    {G : SimpleGraph (Fin n)} {H : SimpleGraph W} {u₁ v₁ u₂ v₂ : Fin n}
    (e : G.deleteEdges {s(u₁, v₁), s(u₂, v₂)} ≃g H) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    {c : ℝ} {m : ℕ} (hm : m + 2 < n)
    (hH : Fintype.card W - m ≤ H.signlessLapEigenvalueCount (Set.Ico 0 c)) :
    n - (m + 2) ≤ G.signlessLapEigenvalueCount (Set.Ico 0 c) := by
  have hG := count_Ico_zero_of_deleteEdges (S := {s(u₁, v₁), s(u₂, v₂)}) (by simpa using e)
    (by rw [Finset.card_pair hne, Fintype.card_fin]; exact hm) hH
  rwa [Finset.card_pair hne, Fintype.card_fin] at hG

/-! ### 3. Lemma `\label{gndt}` -/

/-- Lower bound on `[0, n - d + 1)` signless Laplacian eigenvalue multiplicity of $G_{n, d, t}$
for `2 ≤ t ≤ d ≤ n - 3`. -/
theorem signlessLapEigenvalueCount_graphGndt_ge {n d t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ d)
    (hdn : d ≤ n - 3) :
    d ≤ (graphGndt n d t).signlessLapEigenvalueCount (Set.Ico 0 ((n : ℝ) - (d : ℝ) + 1)) := by
  by_cases hd2 : d = 2
  · subst hd2; obtain rfl : t = 2 := by omega
    obtain ⟨e⟩ := graphGndt_two_two_iso (n := n) (by omega)
    rw [e.signlessLapEigenvalueCount_eq]
    have hcnt := top_deleteEdge_count_Ico_zero_ge (m := n) (by omega) ⟨0, by omega⟩
      ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (c := (n : ℝ) - ((2 : ℕ) : ℝ) + 1) (by norm_num)
    exact (by omega : 2 ≤ n - 1).trans hcnt
  · have hd3 : 3 ≤ d := by omega
    have h4le : (4 : ℝ) ≤ (n : ℝ) - (d : ℝ) + 1 := by
      have : (d : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast (show d + 3 ≤ n by omega)
      linarith
    have hcore_lt : ((n - d + 2 : ℕ) : ℝ) - 2 < (n : ℝ) - (d : ℝ) + 1 := by
      have : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show d ≤ n by omega)
      rw [Nat.cast_add, Nat.cast_sub (show d ≤ n by omega)]; push_cast; linarith
    wlog ht_ne_d : t ≠ d generalizing t
    · obtain rfl : t = d := by omega
      rw [(graphGndtRevTwoIso (by omega) (by omega)).signlessLapEigenvalueCount_eq]
      exact this (by omega) (by omega) (by omega)
    have hK := top_deleteEdge_count_Ico_zero_ge (m := n - d + 2) (by omega) ⟨0, by omega⟩
      ⟨2, by omega⟩ (by simp [Fin.ext_iff]) hcore_lt
    by_cases ht2' : t = 2
    · subst ht2'
      obtain ⟨e⟩ := graphGndt_deleteEdge_two_iso (n := n) (d := d) hd3 hdn
      have hG := count_Ico_zero_of_deleteOne (m := 1) e (by omega) <| by
        rw [signlessLapEigenvalueCount_sum, pathGraph_count_Ico_zero (d - 2) h4le]
        simp only [Fintype.card_sum, Fintype.card_fin]; omega
      omega
    · obtain ⟨e⟩ := graphGndt_deleteTwoEdges_iso (n := n) (d := d) (t := t)
        (by omega) (by omega) hdn
      have hG := count_Ico_zero_of_deleteTwo (m := 1) e (by simp [Fin.ext_iff]; omega)
        (by omega) <| by
        rw [signlessLapEigenvalueCount_sum, signlessLapEigenvalueCount_sum,
          pathGraph_count_Ico_zero (t - 2) h4le, pathGraph_count_Ico_zero (d - t) h4le]
        simp only [Fintype.card_sum, Fintype.card_fin]; omega
      omega

/-! ### 4. Lemma `\label{gndra}` -/

/-- For `6 ≤ n` and `2 ≤ t ≤ n`, the fifth largest signless Laplacian eigenvalue `q_4`
(1-indexed $q_5$) of $G_{n, n - 3, t, 1}$ is strictly less than `4`. -/
theorem signlessLapEigenvalue_four_graphGndra_lt_four {n t : ℕ} (hn : 6 ≤ n) (ht1 : 2 ≤ t)
    (ht2 : t ≤ n) :
    (graphGndra n (n - 3) t 1).signlessLapEigenvalues ⟨4, by simp; omega⟩ < 4 := by
  by_cases hnt : n - 3 ≤ t
  · have hgndt : n - 3 ≤ (graphGndt n (n - 3) 2).signlessLapEigenvalueCount (Set.Ico 0 4) := by
      have h := signlessLapEigenvalueCount_graphGndt_ge (n := n) (d := n - 3) (t := 2)
        le_rfl (by omega) le_rfl
      rwa [show ((n : ℝ) - ((n - 3 : ℕ) : ℝ) + 1) = 4 by rw [Nat.cast_sub (by omega)]; norm_num]
        at h
    have hlt3 : (graphGndt n (n - 3) 2).signlessLapEigenvalues ⟨3, by simp; omega⟩ < 4 :=
      eig_lt_of_le_count_Ico_zero _ (m := 3) (by simp; omega) (by simpa using hgndt)
    have hiso := graphGndtRevTwoIso (n := n) (d := n - 3) (by omega) (by omega)
    have hmono := SimpleGraph.signlessLapEigenvalues_mono
      (graphGndra_sub_three_le_graphGndt (n := n) (t := t) hnt) ⟨3, by simp; omega⟩
    have hanti := (graphGndra n (n - 3) t 1).signlessLapEigenvalues_antitone
      (show (⟨3, by simp; omega⟩ : Fin (Fintype.card (Fin n))) ≤ ⟨4, by simp; omega⟩ by simp)
    rw [hiso.signlessLapEigenvalues_eq, show Fin.cast (Fintype.card_congr hiso.toEquiv)
      ⟨3, by simp; omega⟩ = ⟨3, by simp; omega⟩ from Fin.ext rfl] at hmono
    exact hanti.trans_lt (hmono.trans_lt hlt3)
  · by_cases hn6 : n = 6
    · subst hn6; obtain rfl : t = 2 := by omega
      exact signlessLapEigenvalues_graphGndra_six_three_two_one.2.2.2
    · wlog htn4 : t ≠ n - 4 generalizing t
      · obtain rfl : t = n - 4 := by omega
        have hiso := graphGndraRevTwoIso (n := n) (d := n - 3) (a := 1)
          (by omega) (by omega) (by omega)
        have h2 := this (t := 2) (by omega) (by omega) (by omega) (by omega)
        rw [show (n - 3) - 1 = n - 4 by omega,
          show n - (n - 3) - 1 - 1 = 1 by omega] at hiso
        rwa [hiso.signlessLapEigenvalues_eq, show Fin.cast (Fintype.card_congr hiso.toEquiv)
          ⟨4, by simp; omega⟩ = ⟨4, by simp; omega⟩ from Fin.ext rfl]
      have h6c := gndra_six_count_of_eq (show n - (n - 3) + 3 = 6 by omega)
      by_cases ht2' : t = 2
      · subst ht2'
        obtain ⟨e⟩ := graphGndra_deleteEdge_two_iso (n := n) (d := n - 3) (a := 1)
          (by omega) le_rfl
        have hG := count_Ico_zero_of_deleteOne (m := 3) e (by omega) <| by
          rw [signlessLapEigenvalueCount_sum, pathGraph_count_Ico_zero _ le_rfl]
          simp only [Fintype.card_sum, Fintype.card_fin]; omega
        exact eig_lt_of_le_count_Ico_zero _ (m := 4) (by simp; omega)
          (by rw [Fintype.card_fin]; omega)
      · obtain ⟨e⟩ := graphGndra_deleteTwoEdges_iso (n := n) (d := n - 3) (t := t) (a := 1)
          (by omega) (by omega) le_rfl
        have hG := count_Ico_zero_of_deleteTwo (m := 2) e (by simp [Fin.ext_iff]; omega)
          (by omega) <| by
          rw [signlessLapEigenvalueCount_sum, signlessLapEigenvalueCount_sum,
            pathGraph_count_Ico_zero _ le_rfl, pathGraph_count_Ico_zero _ le_rfl]
          simp only [Fintype.card_sum, Fintype.card_fin]; omega
        exact eig_lt_of_le_count_Ico_zero _ (m := 4) (by simp; omega)
          (by rw [Fintype.card_fin]; omega)

/-! ### 5. Auxiliary Graph `gndrLeftGraph` and Spectral Bound for `\label{gndr}` -/

private def gndrLeftGraph (t : ℕ) : SimpleGraph (Fin (t + 3)) where
  Adj i j :=
    (i.val ≤ t ∧ j.val ≤ t ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
    (i.val = t + 1 ∧ ((t - 2 ≤ j.val ∧ j.val ≤ t) ∨ j.val = t + 2)) ∨
    (j.val = t + 1 ∧ ((t - 2 ≤ i.val ∧ i.val ≤ t) ∨ i.val = t + 2)) ∨
    (i.val = t + 2 ∧ ((t - 1 ≤ j.val ∧ j.val ≤ t) ∨ j.val = t + 1)) ∨
    (j.val = t + 2 ∧ ((t - 1 ≤ i.val ∧ i.val ≤ t) ∨ i.val = t + 1))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hi, hj, hp⟩ | h1 | h2 | h3 | h4
    exacts [.inl ⟨hj, hi, hp.symm⟩, .inr (.inr (.inl h1)), .inr (.inl h2),
      .inr (.inr (.inr (.inr h3))), .inr (.inr (.inr (.inl h4)))]⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _, _⟩ | _ | _ | _ | _ <;> omega⟩

@[simp]
private lemma gndrLeftGraph_adj (t : ℕ) (i j : Fin (t + 3)) :
    (gndrLeftGraph t).Adj i j ↔
      (i.val ≤ t ∧ j.val ≤ t ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
      (i.val = t + 1 ∧ ((t - 2 ≤ j.val ∧ j.val ≤ t) ∨ j.val = t + 2)) ∨
      (j.val = t + 1 ∧ ((t - 2 ≤ i.val ∧ i.val ≤ t) ∨ i.val = t + 2)) ∨
      (i.val = t + 2 ∧ ((t - 1 ≤ j.val ∧ j.val ≤ t) ∨ j.val = t + 1)) ∨
      (j.val = t + 2 ∧ ((t - 1 ≤ i.val ∧ i.val ≤ t) ∨ i.val = t + 1)) := Iff.rfl

private instance instDecidableRelGndrLeftGraphAdj (t : ℕ) :
    DecidableRel (gndrLeftGraph t).Adj :=
  fun i j ↦ decidable_of_iff _ (gndrLeftGraph_adj t i j).symm

private noncomputable def gndrLeftSplitEquiv (n t : ℕ) (ht1 : 3 ≤ t) (ht2 : t ≤ n - 5) :
    Fin (t + 3) ⊕ Fin (n - t - 3) ≃ Fin n :=
  let f : Fin (t + 3) ⊕ Fin (n - t - 3) → Fin n
    | .inl x => if x.val ≤ t then ⟨x.val, by omega⟩
        else if x.val = t + 1 then ⟨n - 2, by omega⟩ else ⟨n - 1, by omega⟩
    | .inr y => ⟨t + 1 + y.val, by omega⟩
  Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun p q hpq ↦ by
    rcases p with x | x <;> rcases q with y | y <;> dsimp only [f] at hpq
    · split_ifs at hpq <;> simp only [Fin.ext_iff] at hpq <;>
        exact congrArg Sum.inl (Fin.ext (by omega))
    · split_ifs at hpq <;> simp only [Fin.ext_iff] at hpq <;> omega
    · split_ifs at hpq <;> simp only [Fin.ext_iff] at hpq <;> omega
    · simp only [Fin.ext_iff] at hpq; exact congrArg Sum.inr (Fin.ext (by omega)),
    by simp; omega⟩

private def deleteEdgesSumTwoIso {A B V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    {G₁ : SimpleGraph A} {G₂ : SimpleGraph B} (e : A ⊕ B ≃ V)
    (hll : ∀ x y : A, G₁.Adj x y ↔ G.Adj (e (.inl x)) (e (.inl y)) ∧
      s(e (.inl x), e (.inl y)) ∉ S)
    (hlr : ∀ (x : A) (y : B), G.Adj (e (.inl x)) (e (.inr y)) → s(e (.inl x), e (.inr y)) ∈ S)
    (hrr : ∀ x y : B, G₂.Adj x y ↔ G.Adj (e (.inr x)) (e (.inr y)) ∧
      s(e (.inr x), e (.inr y)) ∉ S) :
    G.deleteEdges S ≃g G₁ ⊕g G₂ where
  toEquiv := e.symm
  map_rel_iff' {u v} := by
    obtain ⟨p, rfl⟩ := e.surjective u; obtain ⟨q, rfl⟩ := e.surjective v
    simp only [Equiv.symm_apply_apply]
    rcases p with x | x <;> rcases q with y | y
    · rw [sum_adj_inl, deleteEdges_adj]; exact hll x y
    · simp only [not_adj_sum_inl_inr, deleteEdges_adj, false_iff, not_and, not_not]; exact hlr x y
    · rw [SimpleGraph.adj_comm (G₁ ⊕g G₂), SimpleGraph.adj_comm (G.deleteEdges S)]
      simp only [not_adj_sum_inl_inr, deleteEdges_adj, false_iff, not_and, not_not]; exact hlr y x
    · rw [sum_adj_inr, deleteEdges_adj]; exact hrr x y

private lemma graphGndra_sub_three_deleteTwoEdges_iso {n t : ℕ} (ht1 : 3 ≤ t) (ht2 : t ≤ n - 5) :
    Nonempty (((graphGndra n (n - 3) t 1).deleteEdges
        {s(⟨t, by omega⟩, ⟨t + 1, by omega⟩),
         s(⟨t + 1, by omega⟩, ⟨n - 1, by omega⟩)}) ≃g
      (gndrLeftGraph t ⊕g SimpleGraph.pathGraph (n - t - 3))) := by
  let e := gndrLeftSplitEquiv n t ht1 ht2
  let S : Set (Sym2 (Fin n)) :=
    {s(⟨t, by omega⟩, ⟨t + 1, by omega⟩), s(⟨t + 1, by omega⟩, ⟨n - 1, by omega⟩)}
  have hinl (z : Fin (t + 3)) : (e (.inl z)).val =
      if z.val ≤ t then z.val else if z.val = t + 1 then n - 2 else n - 1 := by
    simp only [e, gndrLeftSplitEquiv, Equiv.ofBijective_apply]; split_ifs <;> rfl
  have hinr (z : Fin (n - t - 3)) : (e (.inr z)).val = t + 1 + z.val := by
    simp [e, gndrLeftSplitEquiv]
  have hgt (z : Fin (t + 3)) (hz : ¬z.val ≤ t) : n - 2 ≤ (e (.inl z)).val := by
    have := hinl z; split_ifs at this <;> omega
  refine ⟨deleteEdgesSumTwoIso e (fun x y ↦ ?_) (fun x y hadj ↦ ?_) (fun x y ↦ ?_)⟩
  · have hx := hinl x; have hy := hinl y
    have hnot : s(e (.inl x), e (.inl y)) ∉ S := by
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, hx, hy]
      split_ifs <;> omega
    rw [and_iff_left hnot, gndrLeftGraph_adj]
    by_cases hxt : x.val ≤ t <;> by_cases hyt : y.val ≤ t
    · simp only [hxt, hyt, ↓reduceIte] at hx hy
      rw [graphGndra_adj_of_le_le (by omega) (by omega)]; omega
    · have := hgt y hyt; simp only [hxt, hyt, ↓reduceIte] at hx hy
      rw [graphGndra_adj_of_le_gt (by omega) (by omega)]; split_ifs at hy <;> omega
    · have := hgt x hxt; simp only [hxt, hyt, ↓reduceIte] at hx hy
      rw [SimpleGraph.adj_comm (graphGndra n (n - 3) t 1),
        graphGndra_adj_of_le_gt (by omega) (by omega)]; split_ifs at hx <;> omega
    · have := hgt x hxt; have := hgt y hyt; simp only [hxt, hyt, ↓reduceIte] at hx hy
      rw [graphGndra_adj_of_gt_gt (by omega) (by omega), ne_eq, Fin.ext_iff]
      split_ifs at hx hy <;> omega
  · have hx := hinl x; have hy := hinr y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, hx, hy]
    by_cases hxt : x.val ≤ t
    · simp only [hxt, ↓reduceIte] at hx ⊢
      rw [graphGndra_adj_of_le_le (by omega) (by omega)] at hadj; omega
    · have := hgt x hxt; simp only [hxt, ↓reduceIte] at hx ⊢
      rw [SimpleGraph.adj_comm (graphGndra n (n - 3) t 1),
        graphGndra_adj_of_le_gt (by omega) (by omega)] at hadj
      split_ifs at hx ⊢ <;> rcases hadj with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  · have hx := hinr x; have hy := hinr y
    have hnot : s(e (.inr x), e (.inr y)) ∉ S := by
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, hx, hy]
      omega
    rw [and_iff_left hnot, pathGraph_adj, graphGndra_adj_of_le_le (by omega) (by omega)]; omega

private lemma ite_or_of_disj {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬(P ∧ Q)) (c : ℝ) :
    (if P ∨ Q then c else 0) = (if P then c else 0) + (if Q then c else 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all

private lemma sum_eq_and_mem {V : Type*} [Fintype V] [DecidableEq V]
    (a : V) (s : Finset V) (g : V → V → ℝ) :
    (∑ i : V, ∑ j : V, if i = a ∧ j ∈ s then g i j else 0) = ∑ j ∈ s, g a j := by
  rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp [Finset.sum_ite_mem]

private lemma gndrLeftGraph_sum_ite {t : ℕ} (ht : 3 ≤ t) (g : Fin (t + 3) → Fin (t + 3) → ℝ)
    (hgsym : ∀ i j, g i j = g j i) :
    (∑ i : Fin (t + 3), ∑ j : Fin (t + 3), if (gndrLeftGraph t).Adj i j then g i j else 0) =
      (∑ i : Fin (t + 3), ∑ j : Fin (t + 3),
        if i.val ≤ t ∧ j.val ≤ t ∧ i.val + 1 = j.val then g i j else 0) +
      (∑ i : Fin (t + 3), ∑ j : Fin (t + 3),
        if i.val ≤ t ∧ j.val ≤ t ∧ j.val + 1 = i.val then g i j else 0) +
      2 * (g ⟨t + 1, by omega⟩ ⟨t - 2, by omega⟩ + g ⟨t + 1, by omega⟩ ⟨t - 1, by omega⟩ +
        g ⟨t + 1, by omega⟩ ⟨t, by omega⟩ + g ⟨t + 1, by omega⟩ ⟨t + 2, by omega⟩ +
        g ⟨t + 2, by omega⟩ ⟨t - 1, by omega⟩ + g ⟨t + 2, by omega⟩ ⟨t, by omega⟩) := by
  let u : Fin (t + 3) := ⟨t + 1, by omega⟩; let w : Fin (t + 3) := ⟨t + 2, by omega⟩
  let vt2 : Fin (t + 3) := ⟨t - 2, by omega⟩; let vt1 : Fin (t + 3) := ⟨t - 1, by omega⟩
  let vt : Fin (t + 3) := ⟨t, by omega⟩
  let su : Finset (Fin (t + 3)) := {vt2, vt1, vt, w}; let sw : Finset (Fin (t + 3)) := {vt1, vt}
  have hsu (z : Fin (t + 3)) : z ∈ su ↔ (t - 2 ≤ z.val ∧ z.val ≤ t) ∨ z.val = t + 2 := by
    simp only [su, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, vt2, vt1, vt, w]; omega
  have hsw (z : Fin (t + 3)) : z ∈ sw ↔ t - 1 ≤ z.val ∧ z.val ≤ t := by
    simp only [sw, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, vt1, vt]; omega
  have hsplit : ∀ i j : Fin (t + 3),
      (if (gndrLeftGraph t).Adj i j then g i j else 0) =
        (if i.val ≤ t ∧ j.val ≤ t ∧ i.val + 1 = j.val then g i j else 0) +
        (if i.val ≤ t ∧ j.val ≤ t ∧ j.val + 1 = i.val then g i j else 0) +
        (if i = u ∧ j ∈ su then g i j else 0) + (if j = u ∧ i ∈ su then g i j else 0) +
        (if i = w ∧ j ∈ sw then g i j else 0) + (if j = w ∧ i ∈ sw then g i j else 0) := by
    intro i j
    have hmem : (gndrLeftGraph t).Adj i j ↔
        ((i.val ≤ t ∧ j.val ≤ t ∧ i.val + 1 = j.val) ∨
          (i.val ≤ t ∧ j.val ≤ t ∧ j.val + 1 = i.val)) ∨
        (((i = u ∧ j ∈ su) ∨ (j = u ∧ i ∈ su)) ∨ ((i = w ∧ j ∈ sw) ∨ (j = w ∧ i ∈ sw))) := by
      rw [gndrLeftGraph_adj]; simp only [hsu, hsw, Fin.ext_iff, u, w]; omega
    rw [if_congr hmem rfl rfl, ite_or_of_disj (by simp only [hsu, hsw, Fin.ext_iff, u, w]; omega),
      ite_or_of_disj (by omega),
      ite_or_of_disj (by simp only [hsu, hsw, Fin.ext_iff, u, w]; omega),
      ite_or_of_disj (by simp only [hsu, Fin.ext_iff, u]; omega),
      ite_or_of_disj (by simp only [hsw, Fin.ext_iff, w]; omega)]
    ring
  have hcomm (a : Fin (t + 3)) (s : Finset (Fin (t + 3))) :
      (∑ i : Fin (t + 3), ∑ j : Fin (t + 3), if j = a ∧ i ∈ s then g i j else 0) =
        ∑ i ∈ s, g a i := by
    rw [Finset.sum_comm]; simpa only [hgsym] using sum_eq_and_mem a s fun i j ↦ g j i
  simp only [hsplit, Finset.sum_add_distrib, sum_eq_and_mem, hcomm]
  rw [Finset.sum_insert (by simp [Fin.ext_iff, vt2, vt1, vt, w]; omega),
    Finset.sum_insert (by simp [Fin.ext_iff, vt1, vt, w]; omega),
    Finset.sum_pair (by simp [Fin.ext_iff, vt, w]),
    Finset.sum_pair (by simp [Fin.ext_iff, vt1, vt]; omega)]
  change _ = _ + _ + 2 * (g u vt2 + g u vt1 + g u vt + g u w + g w vt1 + g w vt)
  ring

private lemma four_mul_dot_sub_gndrLeft_quad {t : ℕ} (ht : 3 ≤ t) (x : Fin (t + 3) → ℝ)
    (hx : x ⟨t - 1, by omega⟩ + x ⟨t + 1, by omega⟩ = 0) :
    4 * (x ⬝ᵥ x) - x ⬝ᵥ ((gndrLeftGraph t).signlessLapMatrix ℝ *ᵥ x) =
      2 * (x ⟨0, by omega⟩) ^ 2 +
        (∑ i : Fin (t - 2), (x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩) ^ 2) +
        2 * (x ⟨t - 1, by omega⟩) ^ 2 + (x ⟨t, by omega⟩ - x ⟨t + 2, by omega⟩) ^ 2 := by
  rw [SimpleGraph.dotProduct_signlessLapMatrix_mulVec]
  let xv : ℕ → ℝ := fun k ↦ if hk : k < t + 3 then x ⟨k, hk⟩ else 0
  have hxv (k : ℕ) (hk : k < t + 3) : x ⟨k, hk⟩ = xv k := by simp [xv, hk]
  let u : Fin (t + 3) := ⟨t + 1, by omega⟩; let w : Fin (t + 3) := ⟨t + 2, by omega⟩
  let vt2 : Fin (t + 3) := ⟨t - 2, by omega⟩; let vt1 : Fin (t + 3) := ⟨t - 1, by omega⟩
  let vt : Fin (t + 3) := ⟨t, by omega⟩
  have hxu : x u = -x vt1 := by change x ⟨t + 1, _⟩ = -x ⟨t - 1, _⟩; linarith
  have hdot : x ⬝ᵥ x = (∑ i ∈ Finset.range (t - 2), (xv i) ^ 2) +
      (x vt2) ^ 2 + (x vt1) ^ 2 + (x vt) ^ 2 + (x u) ^ 2 + (x w) ^ 2 := by
    rw [dotProduct, Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
      show x i * x i = (xv i.val) ^ 2 by simp only [sq, hxv i.val i.isLt]]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (xv k) ^ 2),
      show t + 3 = (t - 2) + 1 + 1 + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [vt2, vt1, vt, u, w, hxv (t - 2) (by omega), hxv (t - 1) (by omega),
      hxv t (by omega), hxv (t + 1) (by omega), hxv (t + 2) (by omega),
      show t - 2 + 1 = t - 1 by omega, show t - 2 + 1 + 1 = t by omega,
      show t - 2 + 1 + 1 + 1 = t + 1 by omega, show t - 2 + 1 + 1 + 1 + 1 = t + 2 by omega]
  let g : Fin (t + 3) → Fin (t + 3) → ℝ := fun i j ↦ (x i + x j) ^ 2
  have hgsym : ∀ i j, g i j = g j i := fun i j ↦ by simp [g, add_comm]
  have hPfwd : (∑ i : Fin (t + 3), ∑ j : Fin (t + 3),
      if i.val ≤ t ∧ j.val ≤ t ∧ i.val + 1 = j.val then g i j else 0) =
      ∑ k ∈ Finset.range t, (xv k + xv (k + 1)) ^ 2 := by
    have hrow : ∀ i : Fin (t + 3), (∑ j : Fin (t + 3),
        if i.val ≤ t ∧ j.val ≤ t ∧ i.val + 1 = j.val then g i j else 0) =
        if i.val < t then (xv i.val + xv (i.val + 1)) ^ 2 else 0 := fun i ↦ by
      by_cases hi : i.val < t
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
        · simp [g, hxv i.val i.isLt, hxv (i.val + 1) (by omega),
            show i.val ≤ t by omega, show i.val + 1 ≤ t by omega]
        · intro j _ hj; simp only [ite_eq_right_iff]
          intro ⟨_, _, heq⟩; exact absurd (Fin.ext heq.symm) hj
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
        exact Finset.sum_eq_zero fun j _ ↦ by simp only [ite_eq_right_iff]; intro ⟨_, _, _⟩; omega
    simp_rw [hrow, Fin.sum_univ_eq_sum_range (fun k ↦
      if k < t then (xv k + xv (k + 1)) ^ 2 else 0)]
    rw [show t + 3 = t + 1 + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    simp only [Nat.lt_irrefl, ↓reduceIte, show ¬t + 1 < t by omega, show ¬t + 2 < t by omega,
      add_zero]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
  have hPbwd : (∑ i : Fin (t + 3), ∑ j : Fin (t + 3),
      if i.val ≤ t ∧ j.val ≤ t ∧ j.val + 1 = i.val then g i j else 0) =
      ∑ k ∈ Finset.range t, (xv k + xv (k + 1)) ^ 2 := by
    rw [Finset.sum_comm, ← hPfwd]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦
      if_congr (by tauto) (hgsym x y) rfl
  have hrange : (∑ k ∈ Finset.range t, (xv k + xv (k + 1)) ^ 2) =
      (∑ k ∈ Finset.range (t - 2), (xv k + xv (k + 1)) ^ 2) +
        (x vt2 + x vt1) ^ 2 + (x vt1 + x vt) ^ 2 := by
    conv_lhs =>
      rw [show t = (t - 2) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [vt2, vt1, vt, hxv (t - 2) (by omega), hxv (t - 1) (by omega), hxv t (by omega),
      show t - 2 + 1 = t - 1 by omega, show t - 1 + 1 = t by omega]
  have hsum_adj : (∑ i : Fin (t + 3), ∑ j : Fin (t + 3),
      if (gndrLeftGraph t).Adj i j then g i j else 0) / 2 =
      (∑ k ∈ Finset.range (t - 2), (xv k + xv (k + 1)) ^ 2) + (x vt2 + x vt1) ^ 2 +
        (x vt1 + x vt) ^ 2 + g u vt2 + g u vt1 + g u vt + g u w + g w vt1 + g w vt := by
    rw [gndrLeftGraph_sum_ite ht g hgsym, hPfwd, hPbwd, hrange]; ring
  have hfin_rhs : (∑ i : Fin (t - 2), (x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩) ^ 2) =
      ∑ k ∈ Finset.range (t - 2), (xv k - xv (k + 1)) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (xv k - xv (k + 1)) ^ 2) (t - 2)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hxv i.val (by omega), hxv (i.val + 1) (by omega)]
  have hdiff : 4 * (∑ k ∈ Finset.range (t - 2), (xv k) ^ 2) -
      (∑ k ∈ Finset.range (t - 2), (xv k + xv (k + 1)) ^ 2) -
      (∑ k ∈ Finset.range (t - 2), (xv k - xv (k + 1)) ^ 2) =
      2 * (x ⟨0, by omega⟩) ^ 2 - 2 * (x vt2) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun k _ ↦ show 4 * (xv k) ^ 2 - (xv k + xv (k + 1)) ^ 2 -
      (xv k - xv (k + 1)) ^ 2 = 2 * (xv k) ^ 2 - 2 * (xv (k + 1)) ^ 2 by ring]
    rw [Finset.sum_range_sub' (fun k ↦ 2 * (xv k) ^ 2) (t - 2),
      hxv 0 (by omega), hxv (t - 2) (by omega)]
  change 4 * (x ⬝ᵥ x) - (∑ i, ∑ j, if (gndrLeftGraph t).Adj i j then g i j else 0) / 2 = _
  rw [hsum_adj, hdot, hfin_rhs]; dsimp only [g, vt1, vt, w] at *; rw [hxu]
  linear_combination hdiff

private lemma gndrLeftGraph_neighborFinset_pred {t : ℕ} (ht : 3 ≤ t) :
    (gndrLeftGraph t).neighborFinset ⟨t - 1, by omega⟩ =
      {⟨t - 2, by omega⟩, ⟨t, by omega⟩, ⟨t + 1, by omega⟩, ⟨t + 2, by omega⟩} := by
  ext j; simp only [mem_neighborFinset, gndrLeftGraph_adj, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]; omega

private lemma gndrLeft_two_eigenvectors_lt_four {t : ℕ} (ht : 3 ≤ t)
    {v₀ v₁ : Fin (t + 3) → ℝ} {lam0 lam1 : ℝ}
    (hv0 : (gndrLeftGraph t).signlessLapMatrix ℝ *ᵥ v₀ = lam0 • v₀)
    (hv1 : (gndrLeftGraph t).signlessLapMatrix ℝ *ᵥ v₁ = lam1 • v₁)
    (hv00 : v₀ ⬝ᵥ v₀ = 1) (hv11 : v₁ ⬝ᵥ v₁ = 1) (hv01 : v₀ ⬝ᵥ v₁ = 0)
    (hlam0 : 4 ≤ lam0) (hlam1 : 4 ≤ lam1) : False := by
  have hv10 : v₁ ⬝ᵥ v₀ = 0 := by rw [dotProduct_comm, hv01]
  let a₀ : ℝ := v₀ ⟨t - 1, by omega⟩ + v₀ ⟨t + 1, by omega⟩
  let a₁ : ℝ := v₁ ⟨t - 1, by omega⟩ + v₁ ⟨t + 1, by omega⟩
  let c₀ : ℝ := if a₀ = 0 then 1 else a₁
  let c₁ : ℝ := if a₀ = 0 then 0 else -a₀
  have hc_pos : 0 < c₀ ^ 2 + c₁ ^ 2 := by
    dsimp only [c₀, c₁]; split_ifs with ha
    · norm_num
    · linarith only [sq_pos_of_ne_zero ha, sq_nonneg a₁]
  have hca : c₀ * a₀ + c₁ * a₁ = 0 := by
    dsimp only [c₀, c₁]; split_ifs with ha <;> [simp [ha]; ring]
  let x : Fin (t + 3) → ℝ := c₀ • v₀ + c₁ • v₁
  have hx_sum : x ⟨t - 1, by omega⟩ + x ⟨t + 1, by omega⟩ = 0 := by
    dsimp only [a₀, a₁] at hca
    dsimp only [x]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith only [hca]
  have hx_dot : x ⬝ᵥ x = c₀ ^ 2 + c₁ ^ 2 := by
    simp only [x, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hv00, hv11, hv01, hv10]; ring
  have hQx :
      (gndrLeftGraph t).signlessLapMatrix ℝ *ᵥ x = (c₀ * lam0) • v₀ + (c₁ * lam1) • v₁ := by
    simp only [x, Matrix.mulVec_add, Matrix.mulVec_smul, hv0, hv1, smul_smul]
  have hxQx : x ⬝ᵥ ((gndrLeftGraph t).signlessLapMatrix ℝ *ᵥ x) =
      lam0 * c₀ ^ 2 + lam1 * c₁ ^ 2 := by
    rw [hQx]; simp only [x, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hv00, hv11, hv01, hv10]; ring
  have hid := four_mul_dot_sub_gndrLeft_quad ht x hx_sum
  have hsum_nn : 0 ≤ ∑ i : Fin (t - 2),
      (x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have heq0 : 4 * (x ⬝ᵥ x) - x ⬝ᵥ ((gndrLeftGraph t).signlessLapMatrix ℝ *ᵥ x) = 0 :=
    le_antisymm (by rw [hx_dot, hxQx]; nlinarith only [hlam0, hlam1, sq_nonneg c₀, sq_nonneg c₁])
      (by rw [hid]; positivity)
  have hlam_zero : (lam0 - 4) * c₀ ^ 2 + (lam1 - 4) * c₁ ^ 2 = 0 := by
    rw [hx_dot, hxQx] at heq0; linarith only [heq0]
  have hmul (c lam : ℝ) (h : (lam - 4) * c ^ 2 = 0) : c * lam = 4 * c :=
    (mul_eq_zero.mp h).elim (fun e ↦ by rw [sub_eq_zero.mp e]; ring)
      (fun e ↦ by rw [sq_eq_zero_iff.mp e]; ring)
  have hc0_mul : c₀ * lam0 = 4 * c₀ := hmul c₀ lam0 <| by
    nlinarith only [hlam_zero, mul_nonneg (sub_nonneg.mpr hlam0) (sq_nonneg c₀),
      mul_nonneg (sub_nonneg.mpr hlam1) (sq_nonneg c₁)]
  have hc1_mul : c₁ * lam1 = 4 * c₁ := hmul c₁ lam1 <| by
    nlinarith only [hlam_zero, mul_nonneg (sub_nonneg.mpr hlam0) (sq_nonneg c₀),
      mul_nonneg (sub_nonneg.mpr hlam1) (sq_nonneg c₁)]
  have hQx_eq : (gndrLeftGraph t).signlessLapMatrix ℝ *ᵥ x = (4 : ℝ) • x := by
    rw [hQx, hc0_mul, hc1_mul]; ext k; simp [x]; ring
  rw [heq0] at hid
  have hx0 : x ⟨0, by omega⟩ = 0 := sq_eq_zero_iff.mp <| by
    linarith only [hid, hsum_nn, sq_nonneg (x ⟨0, by omega⟩), sq_nonneg (x ⟨t - 1, by omega⟩),
      sq_nonneg (x ⟨t, by omega⟩ - x ⟨t + 2, by omega⟩)]
  have hxt1 : x ⟨t - 1, by omega⟩ = 0 := sq_eq_zero_iff.mp <| by
    linarith only [hid, hsum_nn, sq_nonneg (x ⟨0, by omega⟩), sq_nonneg (x ⟨t - 1, by omega⟩),
      sq_nonneg (x ⟨t, by omega⟩ - x ⟨t + 2, by omega⟩)]
  have hxu0 : x ⟨t + 1, by omega⟩ = 0 := by linarith only [hx_sum, hxt1]
  have hxtw : x ⟨t, by omega⟩ = x ⟨t + 2, by omega⟩ := sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    linarith only [hid, hsum_nn, sq_nonneg (x ⟨0, by omega⟩), sq_nonneg (x ⟨t - 1, by omega⟩),
      sq_nonneg (x ⟨t, by omega⟩ - x ⟨t + 2, by omega⟩)]
  have hsum0 : ∑ i : Fin (t - 2), (x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩) ^ 2 = 0 := by
    rw [hx0, hxt1, hxtw] at hid; linarith only [hid]
  have hpath0 : ∀ (k : ℕ) (hk : k ≤ t - 2), x ⟨k, by omega⟩ = 0 := fun k ↦ by
    induction k with
    | zero => intro _; exact hx0
    | succ k ih =>
      intro hk
      have hk' := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0
        ⟨k, by omega⟩ (Finset.mem_univ _)
      linarith only [ih (by omega), sub_eq_zero.mp (sq_eq_zero_iff.mp hk')]
  have hrow := congrFun hQx_eq ⟨t - 1, by omega⟩
  rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hxt1, mul_zero, zero_add,
    mul_zero, gndrLeftGraph_neighborFinset_pred ht,
    Finset.sum_insert (by simp [Fin.ext_iff]; omega), Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_pair (by simp [Fin.ext_iff]), hpath0 (t - 2) le_rfl, hxu0, ← hxtw] at hrow
  have hxt0 : x ⟨t, by omega⟩ = 0 := by linarith only [hrow]
  have hxw0 : x ⟨t + 2, by omega⟩ = 0 := by linarith only [hxtw, hxt0]
  have hx_all (k : Fin (t + 3)) : x k = 0 := by
    by_cases hk : k.val ≤ t - 2
    · simpa using hpath0 k.val hk
    · rcases (by omega : k.val = t - 1 ∨ k.val = t ∨ k.val = t + 1 ∨ k.val = t + 2) with
        h | h | h | h
      · rw [show k = ⟨t - 1, by omega⟩ from Fin.ext h]; exact hxt1
      · rw [show k = ⟨t, by omega⟩ from Fin.ext h]; exact hxt0
      · rw [show k = ⟨t + 1, by omega⟩ from Fin.ext h]; exact hxu0
      · rw [show k = ⟨t + 2, by omega⟩ from Fin.ext h]; exact hxw0
  have hdot0 : x ⬝ᵥ x = 0 := Finset.sum_eq_zero fun k _ ↦ by simp [hx_all k]
  linarith only [hc_pos, hx_dot, hdot0]

private lemma signlessLapEigenvalue_one_gndrLeftGraph_lt_four {t : ℕ} (ht : 3 ≤ t) :
    (gndrLeftGraph t).signlessLapEigenvalues ⟨1, by simp⟩ < 4 := by
  by_contra! hge
  let G := gndrLeftGraph t
  let Q := G.signlessLapMatrix ℝ
  have hQ : Q.IsHermitian := G.isHermitian_signlessLapMatrix ℝ
  let eCard : Fin (Fintype.card (Fin (t + 3))) ≃ Fin (t + 3) :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let i₀ : Fin (Fintype.card (Fin (t + 3))) := ⟨0, by simp⟩
  let i₁ : Fin (Fintype.card (Fin (t + 3))) := ⟨1, by simp⟩
  let b := hQ.eigenvectorBasis
  have hv_eig (i) : Q *ᵥ ⇑(b (eCard i)) = G.signlessLapEigenvalues i • ⇑(b (eCard i)) := by
    simpa [Q, G.signlessLapEigenvalues_apply, Matrix.IsHermitian.eigenvalues, eCard] using
      hQ.mulVec_eigenvectorBasis (eCard i)
  have hnorm (j : Fin (t + 3)) : ⇑(b j) ⬝ᵥ ⇑(b j) = 1 := by
    have h2 : inner ℝ (b j) (b j) = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h2; simpa [star_trivial] using h2
  have horth : ⇑(b (eCard i₀)) ⬝ᵥ ⇑(b (eCard i₁)) = 0 := by
    have hij : eCard i₀ ≠ eCard i₁ := eCard.injective.ne (by simp [i₀, i₁, Fin.ext_iff])
    have h : inner ℝ (b (eCard i₀)) (b (eCard i₁)) = 0 := b.orthonormal.2 hij
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    simpa [star_trivial] using h
  exact gndrLeft_two_eigenvectors_lt_four ht (hv_eig i₀) (hv_eig i₁) (hnorm _) (hnorm _) horth
    (hge.trans (G.signlessLapEigenvalues_antitone (by simp [i₀]))) hge

/-! ### 6. Lemma `\label{gndr}` -/

/-- Lower bound on `[0, n - d + 1)` signless Laplacian eigenvalue multiplicity of
$G_{n, d, t, a}$ for `2 ≤ t ≤ d - 1 ≤ n - 4` and `1 ≤ a ≤ n - d - 2`. -/
theorem signlessLapEigenvalueCount_graphGndra_ge {n d t a : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ d - 1)
    (hdn : d - 1 ≤ n - 4) (ha1 : 1 ≤ a) (ha2 : a ≤ n - d - 2) :
    d ≤ (graphGndra n d t a).signlessLapEigenvalueCount (Set.Ico 0 ((n : ℝ) - (d : ℝ) + 1)) := by
  have hd3 : 3 ≤ d := by omega
  have hdn' : d ≤ n - 3 := by omega
  by_cases hd_eq3 : d = 3
  · subst hd_eq3; obtain rfl : t = 2 := by omega
    by_cases hn6 : n = 6
    · subst hn6; obtain rfl : a = 1 := by omega
      rw [show ((6 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) + 1 = 4 by norm_num]
      exact le_trans (by decide) (gndra_six_count_of_eq rfl)
    · rw [show ((n : ℝ) - ((3 : ℕ) : ℝ) + 1) = (n : ℝ) - 2 by push_cast; ring]
      exact le_trans (by omega)
        (gndra_three_two_count_Ico_zero_ge (n' := n) (by omega) ha1 (by omega) (by linarith))
  · have hd4 : 4 ≤ d := by omega
    by_cases hdn4 : d ≤ n - 4
    · have h4le : (4 : ℝ) ≤ (n : ℝ) - (d : ℝ) + 1 := by
        have : (d : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast (show d + 4 ≤ n by omega)
        linarith
      have hc_gt : ((n - d + 3 : ℕ) : ℝ) - 3 < (n : ℝ) - (d : ℝ) + 1 := by
        have : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show d ≤ n by omega)
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; linarith
      wlog ht_ne : t ≠ d - 1 generalizing t a
      · obtain rfl : t = d - 1 := by omega
        rw [(graphGndraRevTwoIso hd3 (by omega) (by omega)).signlessLapEigenvalueCount_eq]
        exact this (by omega) (by omega) (by omega) (by omega) (by omega)
      have hcore := gndra_three_two_count_Ico_zero_ge (n' := n - d + 3) (a := a)
        (by omega) ha1 (by omega) hc_gt
      by_cases ht2' : t = 2
      · subst ht2'
        obtain ⟨e⟩ := graphGndra_deleteEdge_two_iso (n := n) (d := d) (a := a) hd4 hdn'
        have hG := count_Ico_zero_of_deleteOne (m := n - d - 2) e (by omega) <| by
          rw [signlessLapEigenvalueCount_sum, pathGraph_count_Ico_zero (d - 3) h4le]
          simp only [Fintype.card_sum, Fintype.card_fin]; omega
        omega
      · obtain ⟨e⟩ := graphGndra_deleteTwoEdges_iso (n := n) (d := d) (t := t) (a := a)
          (by omega) (by omega) hdn'
        have hG := count_Ico_zero_of_deleteTwo (m := n - d - 2) e
          (by simp [Fin.ext_iff]; omega) (by omega) <| by
          rw [signlessLapEigenvalueCount_sum, signlessLapEigenvalueCount_sum,
            pathGraph_count_Ico_zero (t - 2) h4le, pathGraph_count_Ico_zero (d - t - 1) h4le]
          simp only [Fintype.card_sum, Fintype.card_fin]; omega
        omega
    · obtain rfl : d = n - 3 := by omega
      obtain rfl : a = 1 := by omega
      have hn7 : 7 ≤ n := by omega
      rw [show (n : ℝ) - ((n - 3 : ℕ) : ℝ) + 1 = 4 by rw [Nat.cast_sub (by omega)]; norm_num]
      wlog ht_ne : t ≠ (n - 3) - 1 generalizing t
      · obtain rfl : t = (n - 3) - 1 := by omega
        have hiso := graphGndraRevTwoIso (n := n) (d := n - 3) (a := 1)
          (by omega) (by omega) (by omega)
        rw [show n - (n - 3) - 1 - 1 = 1 by omega] at hiso
        rw [hiso.signlessLapEigenvalueCount_eq]
        exact this (by omega) (by omega) (by omega)
      by_cases ht2' : t = 2
      · subst ht2'
        obtain ⟨e⟩ := graphGndra_deleteEdge_two_iso (n := n) (d := n - 3) (a := 1) hd4 le_rfl
        have h6c := gndra_six_count_of_eq (show n - (n - 3) + 3 = 6 by omega)
        have hG := count_Ico_zero_of_deleteOne (m := 2) e (by omega) <| by
          rw [signlessLapEigenvalueCount_sum, pathGraph_count_Ico_zero _ le_rfl]
          simp only [Fintype.card_sum, Fintype.card_fin]; omega
        omega
      · obtain ⟨e⟩ := graphGndra_sub_three_deleteTwoEdges_iso (n := n) (t := t)
          (by omega) (by omega)
        have hleft := le_count_Ico_zero_of_eig_lt (gndrLeftGraph t) (m := 1) (k := t + 2)
          (by simp) (by simp) (signlessLapEigenvalue_one_gndrLeftGraph_lt_four (by omega))
        have hG := count_Ico_zero_of_deleteTwo (m := 1) e
          (by simp [Fin.ext_iff]; omega) (by omega) <| by
          rw [signlessLapEigenvalueCount_sum, pathGraph_count_Ico_zero (n - t - 3) le_rfl]
          simp only [Fintype.card_sum, Fintype.card_fin]; omega
        omega

end Papers.arxiv_2312_04797
