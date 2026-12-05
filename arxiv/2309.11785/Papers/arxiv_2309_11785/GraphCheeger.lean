module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Kamei, "Cheeger type inequalities
   for high dimensional simplicial complexes", arXiv:2309.11785,
   https://arxiv.org/abs/2309.11785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11785.Defs

import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger.Basic
import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger.CheegerInequality
import PaperLib.Combinatorics.SpectralGraph.BoxProduct
import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Graph Cheeger Inequalities

Graph-level Cheeger inequalities used as the foundation for the simplicial-complex bounds in
Satoshi Kamei, *Cheeger type inequalities for high dimensional simplicial complexes*
(`arXiv:2309.11785`), all proved under standard Lean axioms:

* Comparison between the Hoory–Linial–Wigderson edge-expansion constant $\varphi(G)$ and the
  normalized graph Cheeger constant $h(G)$: `hlwExpansionConst_le_graphCheegerConst` and
  `graphCheegerConst_le_two_mul_hlwExpansionConst`.
* Disconnected regular graphs satisfy $\lambda = d$:
  `adjSecondLargestEigenvalue_eq_degree_of_not_connected`.
* Alon–Milman / Tanner lower bound $d - \lambda \le h(G)$ for any $d$-regular finite graph:
  `graphCheeger_lower_bound_of_regular`.
* Hoory–Linial–Wigderson Cheeger inequality
  $(d - \lambda)/2 \le \varphi(G) \le \sqrt{2 d (d - \lambda)}$: `hlw_cheeger_inequality`.
* Graph Cheeger inequality $d - \lambda \le h(G) \le 2 \sqrt{2 d (d - \lambda)}$:
  `theorem_2_2`.
-/

public section

namespace Papers.arxiv_2309_11785

open SimpleGraph
open scoped Matrix

/-! ### Comparison Between `hlwExpansionConst` and `graphCheegerConst` -/

private theorem hlwCutRatio_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    0 ≤ hlwCutRatio G A := by
  rw [hlwCutRatio_def]
  positivity

private theorem hlwCutRatio_image_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    ((fun A ↦ hlwCutRatio G A) ''
      {A : Finset V | 0 < A.card ∧ 2 * A.card ≤ Fintype.card V}).Nonempty := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨hlwCutRatio G {v}, {v}, ?_, rfl⟩
  simp only [Set.mem_ofPred_eq, Finset.card_singleton]
  omega

private theorem hlwExpansionConst_le_hlwCutRatio {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}
    (hA_pos : 0 < A.card) (hA_half : 2 * A.card ≤ Fintype.card V) :
    hlwExpansionConst G ≤ hlwCutRatio G A := by
  have hV : 2 ≤ Fintype.card V := by omega
  rw [hlwExpansionConst_def]
  simp only [hV, ↓reduceIte]
  apply csInf_le
  · exact ⟨0, fun r ⟨B, _, hr⟩ ↦ hr ▸ hlwCutRatio_nonneg G B⟩
  · exact ⟨A, ⟨hA_pos, hA_half⟩, rfl⟩

private theorem graphCutRatio_eq_mul_hlwCutRatio {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    graphCutRatio G A = ((Fintype.card V : ℝ) / (Aᶜ.card : ℝ)) * hlwCutRatio G A := by
  rw [graphCutRatio_def, hlwCutRatio_def]
  ring

/-- The Hoory–Linial–Wigderson edge-expansion constant is at most the graph Cheeger constant:
`φ(G) ≤ h(G)`. -/
theorem hlwExpansionConst_le_graphCheegerConst {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V) :
    hlwExpansionConst G ≤ graphCheegerConst G := by
  classical
  obtain ⟨A, hA_pos, hA_lt, hA_eq⟩ := exists_minimizer_graphCheegerConst G hV
  have hB : ∃ B : Finset V, 0 < B.card ∧ 2 * B.card ≤ Fintype.card V ∧
      graphCutRatio G B = graphCheegerConst G := by
    by_cases hhalf : 2 * A.card ≤ Fintype.card V
    · exact ⟨A, hA_pos, hhalf, hA_eq⟩
    · refine ⟨Aᶜ, ?_, ?_, ?_⟩
      · rw [Finset.card_compl]; omega
      · rw [Finset.card_compl]; omega
      · rw [graphCutRatio_compl, hA_eq]
  obtain ⟨B, hB_pos, hB_half, hB_eq⟩ := hB
  have hBc_pos : (0 : ℝ) < (Bᶜ.card : ℝ) := by
    rw [Finset.card_compl]
    exact Nat.cast_pos.mpr (by omega)
  have hBc_le : (Bᶜ.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact Nat.cast_le.mpr (Finset.card_le_univ Bᶜ)
  have hratio_ge : (1 : ℝ) ≤ (Fintype.card V : ℝ) / (Bᶜ.card : ℝ) :=
    (one_le_div hBc_pos).mpr hBc_le
  calc
    hlwExpansionConst G ≤ hlwCutRatio G B := hlwExpansionConst_le_hlwCutRatio G hB_pos hB_half
    _ = 1 * hlwCutRatio G B := (one_mul _).symm
    _ ≤ ((Fintype.card V : ℝ) / (Bᶜ.card : ℝ)) * hlwCutRatio G B :=
      mul_le_mul_of_nonneg_right hratio_ge (hlwCutRatio_nonneg G B)
    _ = graphCutRatio G B := (graphCutRatio_eq_mul_hlwCutRatio G B).symm
    _ = graphCheegerConst G := hB_eq

/-- The graph Cheeger constant is at most twice the Hoory–Linial–Wigderson edge-expansion
constant: `h(G) ≤ 2 * φ(G)`. -/
theorem graphCheegerConst_le_two_mul_hlwExpansionConst {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V) :
    graphCheegerConst G ≤ 2 * hlwExpansionConst G := by
  classical
  have hhalf : graphCheegerConst G / 2 ≤ hlwExpansionConst G := by
    rw [hlwExpansionConst_def]
    simp only [hV, ↓reduceIte]
    refine le_csInf (hlwCutRatio_image_nonempty G hV) ?_
    rintro r ⟨A, ⟨hA_pos, hA_half⟩, rfl⟩
    have hA_lt : A.card < Fintype.card V := by omega
    have hBc_pos : (0 : ℝ) < (Aᶜ.card : ℝ) := by
      rw [Finset.card_compl]
      exact Nat.cast_pos.mpr (by omega)
    have hV_le : (Fintype.card V : ℝ) ≤ 2 * (Aᶜ.card : ℝ) := by
      have hnat : Fintype.card V ≤ 2 * Aᶜ.card := by
        rw [Finset.card_compl]; omega
      exact_mod_cast hnat
    have hratio_le : (Fintype.card V : ℝ) / (Aᶜ.card : ℝ) ≤ 2 :=
      (div_le_iff₀ hBc_pos).mpr hV_le
    have hcut : graphCheegerConst G ≤ 2 * hlwCutRatio G A :=
      calc
        graphCheegerConst G ≤ graphCutRatio G A :=
          graphCheegerConst_le_graphCutRatio G hA_pos hA_lt
        _ = ((Fintype.card V : ℝ) / (Aᶜ.card : ℝ)) * hlwCutRatio G A :=
          graphCutRatio_eq_mul_hlwCutRatio G A
        _ ≤ 2 * hlwCutRatio G A :=
          mul_le_mul_of_nonneg_right hratio_le (hlwCutRatio_nonneg G A)
    linarith
  linarith

/-! ### Spectral Helpers for Regular Graphs -/

private theorem degree_eq_of_isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} [DecidableRel G.Adj] (h : ∃ _ : G.LocallyFinite, G.IsRegularOfDegree d) :
    G.IsRegularOfDegree d := by
  rcases h with ⟨_, hreg⟩
  intro v
  convert hreg v

private theorem one_le_degree_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hconn : G.Connected)
    (hV : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) :
    1 ≤ d := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn.preconnected u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ =>
    have hdeg : 1 ≤ G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G u w).mpr hadj⟩
    have hdu : G.degree u = d := hreg u
    omega

private theorem adjMatrix_mulVec_indicator_closed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (S : Finset V) (hclosed : ∀ u v, G.Adj u v → (u ∈ S ↔ v ∈ S)) :
    G.adjMatrix ℝ *ᵥ (fun v : V ↦ if v ∈ S then (1 : ℝ) else 0) =
      (d : ℝ) • (fun v : V ↦ if v ∈ S then (1 : ℝ) else 0) := by
  ext v
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hv : v ∈ S
  · have hsum :
        (∑ w : V, (if G.Adj v w then (1 : ℝ) else 0) * (if w ∈ S then (1 : ℝ) else 0)) =
          ∑ w ∈ G.neighborFinset v, (1 : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset v))]
      · refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
        have hwS : w ∈ S := (hclosed v w hadj).mp hv
        simp [hadj, hwS]
      · intro w _ hwn
        have hnadj : ¬ G.Adj v w := by
          simpa [SimpleGraph.mem_neighborFinset] using hwn
        simp [hnadj]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree,
      hreg v]
    simp [hv]
  · have hzero :
        (∑ w : V, (if G.Adj v w then (1 : ℝ) else 0) * (if w ∈ S then (1 : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hadj : G.Adj v w
      · have hwS : w ∉ S := fun h ↦ hv ((hclosed v w hadj).mpr h)
        simp [hadj, hwS]
      · simp [hadj]
    rw [hzero]
    simp [hv]

private theorem adjSecondLargestEigenvalue_eq_degree_of_not_connected_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hV : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) (hnotconn : ¬ G.Connected) :
    adjSecondLargestEigenvalue G = d := by
  classical
  let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  rw [adjSecondLargestEigenvalue_def G hV]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos_nat
  · have hmat_zero : G.adjMatrix ℝ = 0 := by
      ext u v
      have hnadj : ¬ G.Adj u v := by
        intro hadj
        have hpos : 0 < (G.neighborFinset u).card :=
          Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr hadj⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u] at hpos
        omega
      simp [SimpleGraph.adjMatrix_apply, hnadj]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let j : V := e ⟨1, hV⟩
    have heig : G.adjMatrix ℝ *ᵥ ⇑(hA.eigenvectorBasis j) =
        hA.eigenvalues j • ⇑(hA.eigenvectorBasis j) :=
      hA.mulVec_eigenvectorBasis j
    have heig0 : (0 : V → ℝ) = hA.eigenvalues j • ⇑(hA.eigenvectorBasis j) := by
      rw [← Matrix.zero_mulVec (⇑(hA.eigenvectorBasis j)), ← hmat_zero, heig]
    have hnorm : ‖hA.eigenvectorBasis j‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j
    have hne : (⇑(hA.eigenvectorBasis j) : V → ℝ) ≠ 0 := by
      intro h0
      have hv0 : hA.eigenvectorBasis j = 0 := PiLp.ext fun v ↦ congr_fun h0 v
      simp [hv0] at hnorm
    have hval0 : hA.eigenvalues j = 0 :=
      (smul_eq_zero.mp heig0.symm).resolve_right hne
    have hj : hA.eigenvalues j = hA.eigenvalues₀ ⟨1, hV⟩ := by
      simp only [Matrix.IsHermitian.eigenvalues, j, e, Equiv.symm_apply_apply]
    rw [← hj, hval0, Nat.cast_zero]
  · have hd1 : 1 ≤ d := hd_pos_nat
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos_nat
    have hupper : hA.eigenvalues₀ ⟨1, hV⟩ ≤ (d : ℝ) := by
      have h1 := (abs_le.mp (G.abs_eigenvalues₀_normAdjMatrix_le_one hreg hd1 ⟨1, hV⟩)).2
      rw [G.eigenvalues₀_normAdjMatrix_eq hd_pos ⟨1, hV⟩, div_le_one hd_pos] at h1
      exact h1
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    let C : Finset V := Finset.univ.filter fun v ↦ G.Reachable v₀ v
    have hv0_mem : v₀ ∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, SimpleGraph.Reachable.refl v₀⟩
    have hCc_ne : Cᶜ.Nonempty := by
      by_contra hCc_empty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hCc_empty
      have hpre : G.Preconnected := fun u w ↦ by
        have hu : G.Reachable v₀ u :=
          (Finset.mem_filter.mp (hCc_empty.symm ▸ Finset.mem_univ u)).2
        have hw : G.Reachable v₀ w :=
          (Finset.mem_filter.mp (hCc_empty.symm ▸ Finset.mem_univ w)).2
        exact hu.symm.trans hw
      exact hnotconn ⟨hpre⟩
    obtain ⟨v₁, hv1_compl⟩ := hCc_ne
    have hv1_not : v₁ ∉ C := Finset.mem_compl.mp hv1_compl
    have hclosed : ∀ u w, G.Adj u w → (u ∈ C ↔ w ∈ C) := by
      intro u w hadj
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
    have hclosed_compl : ∀ u w, G.Adj u w → (u ∈ Cᶜ ↔ w ∈ Cᶜ) := by
      intro u w hadj
      simp only [Finset.mem_compl, hclosed u w hadj]
    let u₁ : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v : V ↦ if v ∈ C then (1 : ℝ) else 0)
    let u₂ : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v : V ↦ if v ∈ Cᶜ then (1 : ℝ) else 0)
    have hu₁_mem : u₁ ∈ G.adjEuclideanEigenspace (d : ℝ) := by
      rw [G.mem_adjEuclideanEigenspace_iff]
      exact adjMatrix_mulVec_indicator_closed hreg C hclosed
    have hu₂_mem : u₂ ∈ G.adjEuclideanEigenspace (d : ℝ) := by
      rw [G.mem_adjEuclideanEigenspace_iff]
      exact adjMatrix_mulVec_indicator_closed hreg Cᶜ hclosed_compl
    let vec : Fin 2 → G.adjEuclideanEigenspace (d : ℝ) := ![⟨u₁, hu₁_mem⟩, ⟨u₂, hu₂_mem⟩]
    have hli : LinearIndependent ℝ vec := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hval : g 0 • u₁ + g 1 • u₂ = 0 := by
        have := congr_arg Subtype.val hg
        simpa [vec, Fin.sum_univ_two] using this
      have hg0 : g 0 = 0 := by
        have h0 := congr_arg (fun z : EuclideanSpace ℝ V ↦ z v₀) hval
        simpa [u₁, u₂, hv0_mem] using h0
      have hg1 : g 1 = 0 := by
        have h1 := congr_arg (fun z : EuclideanSpace ℝ V ↦ z v₁) hval
        simpa [u₁, u₂, hv1_not] using h1
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
    have hfinrank : 2 ≤ Module.finrank ℝ (G.adjEuclideanEigenspace (d : ℝ)) := by
      simpa using hli.fintype_card_le_finrank
    have hcount :
        2 ≤ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
          hA.eigenvalues₀ i = (d : ℝ)).card := by
      rw [G.finrank_adjEuclideanEigenspace_eq_count_roots, hA.roots_charpoly_eq_eigenvalues₀,
        Multiset.count_map] at hfinrank
      have heq :
          Multiset.filter (fun a ↦ (d : ℝ) = (RCLike.ofReal ∘ hA.eigenvalues₀) a) Finset.univ.val =
            (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
              hA.eigenvalues₀ i = (d : ℝ)).val := by
        rw [Finset.filter_val]
        exact Multiset.filter_congr fun i _ ↦ by simp [eq_comm]
      rw [heq] at hfinrank
      exact hfinrank
    have hexists : ∃ j : Fin (Fintype.card V), 1 ≤ j.val ∧ hA.eigenvalues₀ j = (d : ℝ) := by
      by_contra hno
      push Not at hno
      have hsub :
          (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ hA.eigenvalues₀ i = (d : ℝ)) ⊆
            {⟨0, by omega⟩} := by
        intro i hi
        have heq : hA.eigenvalues₀ i = (d : ℝ) := (Finset.mem_filter.mp hi).2
        have hi0 : i.val < 1 := by
          by_contra hge
          exact hno i (by omega) heq
        exact Finset.mem_singleton.mpr (Fin.ext (by change i.val = 0; omega))
      have hle1 :
          (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ hA.eigenvalues₀ i = (d : ℝ)).card ≤
            1 := by
        simpa using Finset.card_le_card hsub
      omega
    obtain ⟨j, hj1, hj_eq⟩ := hexists
    have hlower : (d : ℝ) ≤ hA.eigenvalues₀ ⟨1, hV⟩ := by
      rw [← hj_eq]
      exact hA.eigenvalues₀_antitone (show (⟨1, hV⟩ : Fin (Fintype.card V)) ≤ j from hj1)
    exact le_antisymm hupper hlower

/-- For any disconnected `d`-regular finite graph on at least `2` vertices, the second largest
eigenvalue of its adjacency matrix equals `d`. -/
theorem adjSecondLargestEigenvalue_eq_degree_of_not_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} [G.LocallyFinite]
    (hV : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) (hnotconn : ¬ G.Connected) :
    adjSecondLargestEigenvalue G = d := by
  classical
  exact adjSecondLargestEigenvalue_eq_degree_of_not_connected_aux hV
    (degree_eq_of_isRegularOfDegree ⟨inferInstance, hreg⟩) hnotconn

/-! ### Lower Bound for Regular Graphs -/

private theorem edgeCutCount_eq_card_edgeBoundaryFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    G.edgeCutCount A = (G.edgeBoundaryFinset A).card := by
  rw [SimpleGraph.edgeCutCount_eq_card_filter,
    SimpleGraph.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ (⟨p.1, p.2⟩ : (v : V) × V)) ?_ ?_ ?_
  · intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hp2, hadj⟩
    exact Finset.mem_sigma.mpr
      ⟨hp1, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G p.1 p.2).mpr hadj, hp2⟩⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congr_arg Sigma.fst h) (by simpa using congr_arg Sigma.snd h)
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
    rcases Finset.mem_sdiff.mp hq2 with ⟨hadj, hnot⟩
    refine ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1, hnot, ?_⟩, rfl⟩
    exact (SimpleGraph.mem_neighborFinset G q.1 q.2).mp hadj

private theorem graphCheeger_lower_bound_of_connected_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hconn : G.Connected) (hV : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) :
    (d : ℝ) - adjSecondLargestEigenvalue G ≤ graphCheegerConst G := by
  classical
  have hd1 : 1 ≤ d := one_le_degree_of_connected hconn hV hreg
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  refine le_graphCheegerConst G hV fun A hA_pos hA_lt ↦ ?_
  have hA_ne : A.Nonempty := Finset.card_pos.mp hA_pos
  have hA_univ : A ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ] at hA_lt
    exact lt_irrefl _ hA_lt
  have hcut := G.one_sub_second_eig_le_cut_ratio hconn hreg hd1 hV hA_ne hA_univ
  dsimp only at hcut
  rw [G.eigenvalues₀_normAdjMatrix_eq hd_pos ⟨1, hV⟩,
    ← adjSecondLargestEigenvalue_def G hV,
    edgeCutCount_eq_card_edgeBoundaryFinset] at hcut
  have hcompl_cast : (Aᶜ.card : ℝ) = (Fintype.card V : ℝ) - (A.card : ℝ) := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ A)]
  have hmul := mul_le_mul_of_nonneg_left hcut hd_pos.le
  have hlhs :
      (d : ℝ) * (1 - adjSecondLargestEigenvalue G / (d : ℝ)) =
        (d : ℝ) - adjSecondLargestEigenvalue G := by
    field_simp [hd_pos.ne']
  have hrhs :
      (d : ℝ) * ((Fintype.card V : ℝ) * ((G.edgeBoundaryFinset A).card : ℝ) /
        ((d : ℝ) * (A.card : ℝ) * ((Fintype.card V : ℝ) - (A.card : ℝ)))) =
        graphCutRatio G A := by
    rw [graphCutRatio_def, hcompl_cast]
    field_simp [hd_pos.ne']
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Alon–Milman / Tanner Cheeger lower bound for any `d`-regular finite graph on at least `2`
vertices: `d - λ ≤ h(G)`. -/
theorem graphCheeger_lower_bound_of_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} [G.LocallyFinite]
    (hV : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) :
    (d : ℝ) - adjSecondLargestEigenvalue G ≤ graphCheegerConst G := by
  by_cases hconn : G.Connected
  · classical
    exact graphCheeger_lower_bound_of_connected_regular hconn hV
      (degree_eq_of_isRegularOfDegree ⟨inferInstance, hreg⟩)
  · rw [adjSecondLargestEigenvalue_eq_degree_of_not_connected hV hreg hconn, sub_self]
    exact graphCheegerConst_nonneg G

/-! ### Hoory–Linial–Wigderson Cheeger Inequality and Graph Cheeger Theorem -/

private theorem hlwExpansionConst_le_mul_edgeCheegerConstant {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hV : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) :
    hlwExpansionConst G ≤ (d : ℝ) * PaperLib.SimpleGraph.edgeCheegerConstant G := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  obtain ⟨S, hS_ne, hSc_ne, hS_eq⟩ :=
    PaperLib.SimpleGraph.exists_finset_cheegerCutRatio_eq_edgeCheegerConstant G hV
  have hA : ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
      PaperLib.SimpleGraph.cheegerCutRatio G A =
        PaperLib.SimpleGraph.edgeCheegerConstant G := by
    by_cases hhalf : 2 * S.card ≤ Fintype.card V
    · exact ⟨S, hS_ne.card_pos, hhalf, hS_eq⟩
    · refine ⟨Sᶜ, hSc_ne.card_pos, ?_, ?_⟩
      · rw [Finset.card_compl]; omega
      · rw [PaperLib.SimpleGraph.cheegerCutRatio_compl, hS_eq]
  obtain ⟨A, hA_pos, hA_half, hA_eq⟩ := hA
  have hA_le_Ac : A.card ≤ Aᶜ.card := by
    rw [Finset.card_compl]; omega
  have hvol_min :
      min (PaperLib.SimpleGraph.volume G A) (PaperLib.SimpleGraph.volume G Aᶜ) =
        A.card * d := by
    rw [PaperLib.SimpleGraph.IsRegularOfDegree.volume_eq hreg A,
      PaperLib.SimpleGraph.IsRegularOfDegree.volume_eq hreg Aᶜ]
    exact min_eq_left (Nat.mul_le_mul_right d hA_le_Ac)
  have hcut_eq : (d : ℝ) * PaperLib.SimpleGraph.cheegerCutRatio G A = hlwCutRatio G A := by
    rw [PaperLib.SimpleGraph.cheegerCutRatio_def, ← Nat.cast_min, hvol_min, hlwCutRatio_def]
    push_cast
    field_simp [hd_pos.ne']
  calc
    hlwExpansionConst G ≤ hlwCutRatio G A := hlwExpansionConst_le_hlwCutRatio G hA_pos hA_half
    _ = (d : ℝ) * PaperLib.SimpleGraph.cheegerCutRatio G A := hcut_eq.symm
    _ = (d : ℝ) * PaperLib.SimpleGraph.edgeCheegerConstant G := by rw [hA_eq]

private theorem algebraicConnectivity_eq_sub_adjSecondLargestEigenvalue {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hconn : G.Connected) (hV : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) :
    G.algebraicConnectivity = (d : ℝ) - adjSecondLargestEigenvalue G := by
  classical
  have hd1 : 1 ≤ d := one_le_degree_of_connected hconn hV hreg
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have : Nonempty V := hconn.nonempty
  let hA := Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i₀ : V := e ⟨0, Fintype.card_pos⟩
  let i₁ : V := e ⟨1, hV⟩
  have hlap : G.lapMatrix ℝ = (d : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
    ext u v
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, hreg u]
  have hb_eig : ∀ i : V,
      G.lapMatrix ℝ *ᵥ ⇑(hA.eigenvectorBasis i) =
        ((d : ℝ) - hA.eigenvalues i) • ⇑(hA.eigenvectorBasis i) := by
    intro i
    rw [hlap, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hA.mulVec_eigenvectorBasis i, sub_smul]
  have heig0 : hA.eigenvalues i₀ = (d : ℝ) := by
    have h0 : hA.eigenvalues i₀ = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      simp only [Matrix.IsHermitian.eigenvalues, i₀, e, Equiv.symm_apply_apply]
    have hnorm0 := G.eigenvalues₀_zero_normAdjMatrix_eq_one hreg hd1
    rw [G.eigenvalues₀_normAdjMatrix_eq hd_pos ⟨0, Fintype.card_pos⟩,
      div_eq_iff hd_pos.ne', one_mul] at hnorm0
    rw [h0, hnorm0]
  have hmem0 : hA.eigenvectorBasis i₀ ∈ G.adjEuclideanEigenspace (d : ℝ) := by
    rw [G.mem_adjEuclideanEigenspace_iff, ← heig0]
    exact hA.mulVec_eigenvectorBasis i₀
  rw [hconn.adjEuclideanEigenspace_degree_eq_span_one hreg] at hmem0
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem0
  have hb_const : ∀ x : V, hA.eigenvectorBasis i₀ x = c := by
    intro x
    have hx := congr_arg (fun z : EuclideanSpace ℝ V ↦ z x) hc.symm
    simpa using hx
  have heig1 : hA.eigenvalues i₁ = adjSecondLargestEigenvalue G := by
    rw [adjSecondLargestEigenvalue_def G hV]
    simp only [Matrix.IsHermitian.eigenvalues, i₁, e, Equiv.symm_apply_apply]
  have hmin : ∀ i : V, i ≠ i₀ →
      (d : ℝ) - adjSecondLargestEigenvalue G ≤ (d : ℝ) - hA.eigenvalues i := by
    intro i hi
    have hne0 : e.symm i ≠ ⟨0, Fintype.card_pos⟩ := by
      intro h
      apply hi
      calc i = e (e.symm i) := (e.apply_symm_apply i).symm
        _ = i₀ := congr_arg e h
    have hge1 : (⟨1, hV⟩ : Fin (Fintype.card V)) ≤ e.symm i := by
      change 1 ≤ (e.symm i).val
      have hne_val : (e.symm i).val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      omega
    have hle : hA.eigenvalues i ≤ adjSecondLargestEigenvalue G := by
      rw [adjSecondLargestEigenvalue_def G hV]
      exact hA.eigenvalues₀_antitone hge1
    linarith
  have hi1_ne : i₁ ≠ i₀ := by
    intro h
    have := e.injective h
    simp [Fin.ext_iff] at this
  exact G.algebraicConnectivity_eq_of_orthonormalBasis hA.eigenvectorBasis
    (fun i ↦ (d : ℝ) - hA.eigenvalues i) i₀ ((d : ℝ) - adjSecondLargestEigenvalue G)
    hb_eig hb_const hmin ⟨i₁, hi1_ne, by rw [heig1]⟩

private theorem hlw_cheeger_upper_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hconn : G.Connected) (hV : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) :
    hlwExpansionConst G ≤ Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - adjSecondLargestEigenvalue G)) := by
  classical
  have hd1 : 1 ≤ d := one_le_degree_of_connected hconn hV hreg
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hphi_nonneg : 0 ≤ hlwExpansionConst G := by
    rw [hlwExpansionConst_def]
    simp only [hV, ↓reduceIte]
    exact Real.sInf_nonneg fun r ⟨A, _, hr⟩ ↦ hr ▸ hlwCutRatio_nonneg G A
  have hphi_le : hlwExpansionConst G ≤ (d : ℝ) * PaperLib.SimpleGraph.edgeCheegerConstant G :=
    hlwExpansionConst_le_mul_edgeCheegerConstant hV hreg hd1
  have hcheeg :
      PaperLib.SimpleGraph.edgeCheegerConstant G ^ 2 / 2 <
        PaperLib.SimpleGraph.normLapSecondEigenvalue G :=
    PaperLib.SimpleGraph.Connected.half_sq_edgeCheegerConstant_lt_normLapSecondEigenvalue
      hconn hV
  have hnormlap :
      PaperLib.SimpleGraph.normLapSecondEigenvalue G =
        ((d : ℝ) - adjSecondLargestEigenvalue G) / (d : ℝ) := by
    rw [PaperLib.SimpleGraph.IsRegularOfDegree.normLapSecondEigenvalue_eq_div hreg hV hd1,
      algebraicConnectivity_eq_sub_adjSecondLargestEigenvalue hconn hV hreg]
  have hsq_le :
      (hlwExpansionConst G) ^ 2 ≤
        2 * (d : ℝ) * ((d : ℝ) - adjSecondLargestEigenvalue G) := by
    have h1 :
        (hlwExpansionConst G) ^ 2 ≤
          ((d : ℝ) * PaperLib.SimpleGraph.edgeCheegerConstant G) ^ 2 :=
      pow_le_pow_left₀ hphi_nonneg hphi_le 2
    have h2 :
        PaperLib.SimpleGraph.edgeCheegerConstant G ^ 2 ≤
          2 * (((d : ℝ) - adjSecondLargestEigenvalue G) / (d : ℝ)) := by
      rw [← hnormlap]
      linarith
    have h3 :
        ((d : ℝ) * PaperLib.SimpleGraph.edgeCheegerConstant G) ^ 2 ≤
          (d : ℝ) ^ 2 * (2 * (((d : ℝ) - adjSecondLargestEigenvalue G) / (d : ℝ))) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have h4 :
        (d : ℝ) ^ 2 * (2 * (((d : ℝ) - adjSecondLargestEigenvalue G) / (d : ℝ))) =
          2 * (d : ℝ) * ((d : ℝ) - adjSecondLargestEigenvalue G) := by
      field_simp [hd_pos.ne']
    linarith
  exact Real.le_sqrt_of_sq_le hsq_le

/-- Hoory–Linial–Wigderson Cheeger inequality for a connected `d`-regular finite graph on at least
`2` vertices: `(d - λ) / 2 ≤ φ(G) ≤ √(2 * d * (d - λ))`. -/
theorem hlw_cheeger_inequality {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} [G.LocallyFinite]
    (hconn : G.Connected) (hV : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) :
    ((d : ℝ) - adjSecondLargestEigenvalue G) / 2 ≤ hlwExpansionConst G ∧
      hlwExpansionConst G ≤ Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - adjSecondLargestEigenvalue G)) := by
  constructor
  · have h1 := graphCheeger_lower_bound_of_regular hV hreg
    have h2 := graphCheegerConst_le_two_mul_hlwExpansionConst G hV
    linarith
  · classical
    exact hlw_cheeger_upper_bound hconn hV (degree_eq_of_isRegularOfDegree ⟨inferInstance, hreg⟩)

/-- Graph Cheeger inequality for a connected `d`-regular finite graph on at least `2` vertices:
`d - λ ≤ h(G) ≤ 2 * √(2 * d * (d - λ))`. -/
theorem theorem_2_2 {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} [G.LocallyFinite]
    (hconn : G.Connected) (hV : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) :
    (d : ℝ) - adjSecondLargestEigenvalue G ≤ graphCheegerConst G ∧
      graphCheegerConst G ≤
        2 * Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - adjSecondLargestEigenvalue G)) := by
  refine ⟨graphCheeger_lower_bound_of_regular hV hreg, ?_⟩
  have h1 := graphCheegerConst_le_two_mul_hlwExpansionConst G hV
  have h2 := (hlw_cheeger_inequality hconn hV hreg).2
  linarith

end Papers.arxiv_2309_11785
