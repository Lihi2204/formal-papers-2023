module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "Extremal
   problems for the eccentricity matrices of complements of trees", arXiv:2301.01708 (v1),
   https://arxiv.org/abs/2301.01708. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01708.Defs

import Mathlib.Tactic.Linter.Style
import PaperLib.Combinatorics.DistanceSpectrum.Barbell
import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum

/-!
# Complements of Trees, Diameter $\ge 4$ Identity, and the Spectrum of $(T_{n,3}^{a,b})^c$

This module formalizes the foundational structural and spectral results for complements of finite
trees from Sections 1 and 2 of Iswar Mahato and M. Rajesh Kannan, *Extremal problems for the
eccentricity matrices of complements of trees* (`arXiv:2301.01708v1`), in Lean with standard
axioms:

1. **Connectedness of complements of trees**: for any finite tree $T$ on $n \ge 2$ vertices (in
   particular $n \ge 4$), $T^c$ is connected if and only if $\mathrm{diam}(T) \ge 3$, and if and
   only if $T$ is not isomorphic to $K_{1, n - 1}$.
2. **Exact identity $\mathcal{E}(T^c) = 2 A(T)$ for $\mathrm{diam}(T) \ge 4$**: for every finite
   tree $T$ with $\mathrm{diam}(T) \ge 4$, $\mathcal{E}(T^c) = 2 A(T)$, inducing exact identities
   for all ordered eigenvalues, spectrum multisets, spectral radii, second largest eigenvalues,
   least eigenvalues, and eccentricity/adjacency energies, together with bipartite origin symmetry
   $\xi_{n + 1 - i}(T^c) = -\xi_i(T^c)$ for every tree of diameter at least $3$.
3. **Diameter-$3$ entrywise bound and exact spectrum of $(T_{n,3}^{a,b})^c$**: exact block formula
   for $\mathcal{E}((T_{n,3}^{a,b})^c)$, entrywise inequality $2 A(T) \le \mathcal{E}(T^c)$ for
   all finite trees of diameter $3$, and complete closed-form formulas for the characteristic
   polynomial, spectrum multiset, ordered eigenvalues, spectral radius, second largest eigenvalue,
   least eigenvalue, and eccentricity energy of $(T_{n,3}^{a,b})^c$.

## Main declarations

- **Connectedness of $T^c$**: `compl_connected_iff_three_le_diam`,
  `compl_connected_iff_not_iso_starGraph`, `connected_compl_endStarTree`.
- **Diameter $\ge 4$ complement identities**: `eccMatrix_compl_eq_two_smul_adjMatrix`,
  `eccEigenvalues_compl_eq_two_smul_adjEigenvalues`, `eccSpectrumMultiset_compl_eq_map_two_mul`,
  `eccSpectralRadius_compl_eq_two_mul_adjSpectralRadius`,
  `eccSecondEigenvalue_compl_eq_two_mul_adjSecondEigenvalue`, `eccLeastEigenvalue_compl_eq_two_mul`,
  `eccEnergy_compl_eq_two_mul_energy`.
- **Diameter-$3$ block matrix & spectrum**: `treeT3Part`, `treeT3InterBlock`,
  `eccMatrix_compl_endStarTree_three_apply`, `eccMatrix_compl_endStarTree_three_eq_ite`,
  `two_smul_adjMatrix_le_eccMatrix_compl_endStarTree_three`,
  `two_smul_adjMatrix_le_eccMatrix_compl_of_diam_eq_three`, `treeT3PosRoot1`, `treeT3PosRoot2`,
  `treeT3QuotientMatrix`, `isEquitableMatrixPartition_treeT3Part`,
  `charpoly_eccMatrix_compl_endStarTree_three`, `eccSpectrumMultiset_compl_endStarTree_three`,
  `eccSpectrumMultiset_compl_treeT3_of_add_eq`, `eccEigenvalues_compl_endStarTree_three`,
  `eccEigenvalues_compl_endStarTree_three_rev`, `eccSpectralRadius_compl_endStarTree_three`,
  `eccSecondEigenvalue_compl_endStarTree_three`, `eccLeastEigenvalue_compl_endStarTree_three`,
  `eccEnergy_compl_endStarTree_three`, `eccEigenvalues_compl_rev_of_three_le_diam`,
  `eccLeastEigenvalue_compl_eq_neg_eccSpectralRadius`.

## Source correspondence

- Section 1 (`24-12-22.tex`, lines 66–77): `compl_connected_iff_three_le_diam`,
  `compl_connected_iff_not_iso_starGraph`, `eccMatrix_compl_eq_two_smul_adjMatrix`,
  `two_smul_adjMatrix_le_eccMatrix_compl_endStarTree_three`,
  `two_smul_adjMatrix_le_eccMatrix_compl_of_diam_eq_three`.
- Section 2, Lemma 2.1 (`24-12-22.tex`, lines 115–159): `treeT3PosRoot1`, `treeT3PosRoot2`,
  `charpoly_eccMatrix_compl_endStarTree_three`, `eccSpectrumMultiset_compl_endStarTree_three`,
  `eccSpectrumMultiset_compl_treeT3_of_add_eq`, `eccSpectralRadius_compl_endStarTree_three`,
  `eccSecondEigenvalue_compl_endStarTree_three`, `eccLeastEigenvalue_compl_endStarTree_three`,
  `eccEnergy_compl_endStarTree_three`.

## Formalization notes

None in the scope of this module.
-/

public section

open SimpleGraph Polynomial
open scoped Matrix

namespace Papers.arxiv_2301_01708

/-! ### 1. Connectedness of Complements of Trees -/

section Connectedness

private lemma isTree_dist_three_of_chain {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x₀ x₁ x₂ x₃ : V} (h01 : T.Adj x₀ x₁) (h12 : T.Adj x₁ x₂) (h23 : T.Adj x₂ x₃)
    (h02 : x₀ ≠ x₂) (h13 : x₁ ≠ x₃) :
    T.dist x₀ x₃ = 3 := by
  let w : T.Walk x₀ x₃ := Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil))
  have hchain : List.IsChain (· ≠ ·) w.edges := by
    simp only [w, Walk.edges_cons, Walk.edges_nil, List.isChain_cons_cons, List.isChain_singleton,
      and_true, ne_eq, Sym2.eq_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h01.ne h1.1) h02,
      fun h ↦ h.elim (fun h1 ↦ h12.ne h1.1) h13⟩
  have hpath : w.IsPath := (hT.isAcyclic.isPath_iff_isChain w).mpr hchain
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist x₀ x₃
  have heq : q = w :=
    (hT.existsUnique_path x₀ x₃).unique (q.isPath_of_length_eq_dist hq) hpath
  rw [← hq, heq]
  rfl

private lemma isTree_exists_universal_of_diam_le_two {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam ≤ 2) :
    ∃ r : V, T.IsUniversal r := by
  have : Nonempty V := hT.connected.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨r⟩ := ‹Nonempty V›
    exact ⟨r, fun v hv ↦ absurd (Subsingleton.elim r v) hv⟩
  · have hed : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT.connected
    have hd_pos : 0 < T.diam := hT.connected.diam_pos
    rcases (show T.diam = 1 ∨ T.diam = 2 by omega) with hd1 | hd2
    · rw [diam_eq_one] at hd1
      obtain ⟨r⟩ := ‹Nonempty V›
      exact ⟨r, fun v hv ↦ by rw [hd1]; exact (top_adj r v).mpr hv⟩
    · obtain ⟨u, w, p, hp_len, hp_path⟩ := hT.connected.exists_walk_length_eq_diam
      rw [hd2] at hp_len
      let r : V := p.getVert 1
      have hu0 : p.getVert 0 = u := Walk.getVert_zero p
      have hw2 : p.getVert 2 = w := by rw [← hp_len, Walk.getVert_length]
      have hur : T.Adj u r := by simpa [hu0, r] using p.adj_getVert_succ (by omega : 0 < p.length)
      have hrw : T.Adj r w := by simpa [r, hw2] using p.adj_getVert_succ (by omega : 1 < p.length)
      have hnodup := hp_path.support_nodup
      have huw_ne : u ≠ w := by
        intro heq
        have h0 : (0 : ℕ) < p.support.length := by rw [Walk.length_support, hp_len]; omega
        have h2 : (2 : ℕ) < p.support.length := by rw [Walk.length_support, hp_len]; omega
        have hget : p.support[0] = p.support[2] := by
          simpa [Walk.support_getElem_eq_getVert, hu0, hw2] using heq
        exact (by omega : 0 ≠ 2) ((List.Nodup.getElem_inj_iff hnodup).mp hget)
      refine ⟨r, fun x hxr ↦ ?_⟩
      have hdx_le : T.dist r x ≤ 2 := (dist_le_diam hed).trans hd
      have hdx_pos : 0 < T.dist r x := hT.connected.pos_dist_of_ne hxr
      rcases (show T.dist r x = 1 ∨ T.dist r x = 2 by omega) with h1 | h2
      · exact dist_eq_one_iff_adj.mp h1
      · obtain ⟨q, hq_len⟩ := hT.connected.exists_walk_length_eq_dist r x
        rw [h2] at hq_len
        let y : V := q.getVert 1
        have hry : T.Adj r y := by
          simpa [Walk.getVert_zero q, y] using q.adj_getVert_succ (by omega : 0 < q.length)
        have hyx : T.Adj y x := by
          simpa [y, show q.getVert 2 = x by rw [← hq_len, Walk.getVert_length]] using
            q.adj_getVert_succ (by omega : 1 < q.length)
        exfalso
        by_cases hyu : y = u
        · have hry' : T.Adj r u := hyu ▸ hry
          have hyx' : T.Adj u x := hyu ▸ hyx
          have hd3 := isTree_dist_three_of_chain hT hrw.symm hry' hyx' huw_ne.symm hxr
          have hle := dist_le_diam hed (u := w) (v := x)
          omega
        · have hd3 := isTree_dist_three_of_chain hT hur hry hyx (Ne.symm hyu) hxr
          have hle := dist_le_diam hed (u := u) (v := x)
          omega

private lemma isTree_not_isUniversal_of_three_le_diam {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 3 ≤ T.diam) (r : V) :
    ¬ T.IsUniversal r := by
  intro huniv
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
  have h1 : T.dist u r ≤ 1 := by
    by_cases hur : u = r
    · subst hur; simp
    · exact (dist_eq_one_iff_adj.mpr (huniv (Ne.symm hur)).symm).le
  have h2 : T.dist r v ≤ 1 := by
    by_cases hrv : r = v
    · subst hrv; simp
    · exact (dist_eq_one_iff_adj.mpr (huniv hrv)).le
  have htri := (hT.connected u r).dist_triangle_left v
  omega

private lemma isTree_compl_dist_le_three_of_three_le_diam {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 3 ≤ T.diam) (u v : V) :
    ∃ w : Tᶜ.Walk u v, w.length ≤ 3 := by
  classical
  by_cases huv_eq : u = v
  · subst huv_eq; exact ⟨Walk.nil, by simp⟩
  · by_cases huv : T.Adj u v
    · have hnu := isTree_not_isUniversal_of_three_le_diam hT hd u
      have hnv := isTree_not_isUniversal_of_three_le_diam hT hd v
      rw [IsUniversal] at hnu hnv
      push Not at hnu hnv
      obtain ⟨x, hxu, hnux⟩ := hnu
      obtain ⟨y, hyv, hnvy⟩ := hnv
      have hxv : x ≠ v := fun h ↦ hnux (h ▸ huv)
      have hyu : y ≠ u := fun h ↦ hnvy (h ▸ huv.symm)
      by_cases htxv : T.Adj v x
      · by_cases htyu : T.Adj u y
        · have hxy_ne : x ≠ y := fun h ↦ by
            subst h
            exact hT.isAcyclic.cliqueFree_three {u, v, x}
              (is3Clique_triple_iff.mpr ⟨huv, htyu, htxv⟩)
          have hnxy : ¬ T.Adj x y := fun hxy ↦ by
            have hd3 := isTree_dist_three_of_chain hT htyu.symm huv htxv (Ne.symm hyv) hxu
            have hd1 : T.dist y x = 1 := dist_eq_one_iff_adj.mpr hxy.symm
            omega
          have hc1 : Tᶜ.Adj u x := (compl_adj _ _ _).mpr ⟨hxu, hnux⟩
          have hc2 : Tᶜ.Adj x y := (compl_adj _ _ _).mpr ⟨hxy_ne, hnxy⟩
          have hc3 : Tᶜ.Adj y v := (compl_adj _ _ _).mpr ⟨Ne.symm hyv, fun h ↦ hnvy h.symm⟩
          exact ⟨Walk.cons hc1 (Walk.cons hc2 (Walk.cons hc3 Walk.nil)), by simp⟩
        · have hc1 : Tᶜ.Adj u y := (compl_adj _ _ _).mpr ⟨Ne.symm hyu, htyu⟩
          have hc2 : Tᶜ.Adj y v := (compl_adj _ _ _).mpr ⟨Ne.symm hyv, fun h ↦ hnvy h.symm⟩
          exact ⟨Walk.cons hc1 (Walk.cons hc2 Walk.nil), by simp⟩
      · have hc1 : Tᶜ.Adj u x := (compl_adj _ _ _).mpr ⟨hxu, hnux⟩
        have hc2 : Tᶜ.Adj x v := (compl_adj _ _ _).mpr ⟨hxv, fun h ↦ htxv h.symm⟩
        exact ⟨Walk.cons hc1 (Walk.cons hc2 Walk.nil), by simp⟩
    · exact ⟨Walk.cons ((compl_adj _ _ _).mpr ⟨huv_eq, huv⟩) Walk.nil, by simp⟩

/-- For any finite tree `T` on at least `2` vertices (in particular, `4 ≤ Fintype.card V`), `Tᶜ` is
connected if and only if `3 ≤ T.diam`. -/
theorem compl_connected_iff_three_le_diam {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 2 ≤ Fintype.card V) :
    Tᶜ.Connected ↔ 3 ≤ T.diam := by
  have : Nonempty V := hT.connected.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun hconn ↦ ?_, fun hd ↦ ?_⟩
  · by_contra! hd
    obtain ⟨r, hr⟩ := isTree_exists_universal_of_diam_le_two hT (by omega)
    obtain ⟨v, hvr⟩ := exists_ne r
    obtain ⟨w⟩ := hconn r v
    cases w with
    | nil => exact hvr rfl
    | @cons _ y _ hadj _ =>
      rw [compl_adj] at hadj
      exact hadj.2 (hr hadj.1)
  · refine ⟨fun u v ↦ ?_⟩
    obtain ⟨w, _⟩ := isTree_compl_dist_le_three_of_three_le_diam hT hd u v
    exact ⟨w⟩

/-- For any finite tree `T` with `2 ≤ Fintype.card V` (in particular, `4 ≤ Fintype.card V`), `Tᶜ` is
connected if and only if `T` is not isomorphic to $K_{1, |V| - 1}$ (`canonicalStarGraph
(Fintype.card V - 1)`). -/
theorem compl_connected_iff_not_iso_starGraph {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 2 ≤ Fintype.card V) :
    Tᶜ.Connected ↔
      ¬ Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1)) := by
  rw [compl_connected_iff_three_le_diam hT hV, canonicalStarGraph_def]
  refine ⟨fun hd ⟨φ⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · have huniv : T.IsUniversal (φ.symm none) := by
      intro x hx
      have hne : φ x ≠ none := fun h ↦ hx (by simpa using (congrArg φ.symm h).symm)
      exact φ.map_adj_iff.mp (by simp [starGraph_adj, Ne.symm hne])
    exact isTree_not_isUniversal_of_three_le_diam hT hd (φ.symm none) huniv
  · by_contra! hd
    apply hnot
    obtain ⟨r, hr⟩ := isTree_exists_universal_of_diam_le_two hT (by omega)
    classical
    have heq : T = SimpleGraph.starGraph r :=
      eq_starGraph_of_isUniversal_of_cliqueFree_three hr hT.isAcyclic.cliqueFree_three
    have hcard_sub : Fintype.card {x : V // x ≠ r} = Fintype.card V - 1 := by
      simp [Fintype.card_subtype_compl]
    let eSub : {x : V // x ≠ r} ≃ Fin (Fintype.card V - 1) := Fintype.equivFinOfCardEq hcard_sub
    let eOpt : V ≃ Option (Fin (Fintype.card V - 1)) :=
      { toFun := fun x ↦ if hx : x = r then none else some (eSub ⟨x, hx⟩)
        invFun := fun o ↦ match o with
          | none => r
          | some i => (eSub.symm i).1
        left_inv := fun x ↦ by by_cases hx : x = r <;> simp [hx]
        right_inv := fun o ↦ by
          cases o with
          | none => simp
          | some i => simp [(eSub.symm i).2] }
    refine ⟨{ toEquiv := eOpt, map_rel_iff' := ?_ }⟩
    intro u v
    change (starGraph none).Adj (eOpt u) (eOpt v) ↔ T.Adj u v
    rw [heq, starGraph_adj, starGraph_adj]
    by_cases hu : u = r <;> by_cases hv : v = r
    · subst hu hv; simp [eOpt]
    · subst hu; simp [eOpt, hv, Ne.symm hv]
    · subst hv; simp [eOpt, hu]
    · simp [eOpt, hu, hv]

/-- Whenever `3 ≤ d`, `(endStarTree d a b)ᶜ` is connected. -/
theorem connected_compl_endStarTree {d : ℕ} (hd : 3 ≤ d) (a b : ℕ) :
    (endStarTree d a b)ᶜ.Connected := by
  have hcard : 2 ≤ Fintype.card (EndStarVertex d a b) := by rw [card_endStarVertex]; omega
  rw [compl_connected_iff_three_le_diam (isTree_endStarTree d a b) hcard,
    diam_endStarTree (by omega) a b]
  exact hd

end Connectedness

/-! ### 2. Diameter $\ge 4$: $\mathcal{E}(T^c) = 2 A(T)$ and Spectral Consequences -/

section DiamGeFour

private lemma isTree_compl_dist_adj_eq_two_of_four_le_diam {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 4 ≤ T.diam) {u v : V} (huv : T.Adj u v) :
    Tᶜ.dist u v = 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hT.connected.nonempty
  have hcard : 2 ≤ Fintype.card V := by
    have hle := hT.connected.diam_le_card_sub_one
    omega
  have hconn_c : Tᶜ.Connected := (compl_connected_iff_three_le_diam hT hcard).mpr (by omega)
  have hex : ∃ w : V, w ≠ u ∧ w ≠ v ∧ ¬ T.Adj u w ∧ ¬ T.Adj v w := by
    by_contra! hall
    obtain ⟨x, y, hxy_diam⟩ := T.exists_dist_eq_diam
    have hstep : ∀ z : V, (z = u ∨ T.Adj u z) ∨ (z = v ∨ T.Adj v z) := by
      intro z
      by_cases hzu : z = u
      · exact Or.inl (Or.inl hzu)
      by_cases hzv : z = v
      · exact Or.inr (Or.inl hzv)
      by_cases huz : T.Adj u z
      · exact Or.inl (Or.inr huz)
      · exact Or.inr (Or.inr (hall z hzu hzv huz))
    have hdu : ∀ z : V, z = u ∨ T.Adj u z → T.dist z u ≤ 1 := by
      rintro z (rfl | hz)
      · simp
      · exact (dist_eq_one_iff_adj.mpr hz.symm).le
    have hdv : ∀ z : V, z = v ∨ T.Adj v z → T.dist z v ≤ 1 := by
      rintro z (rfl | hz)
      · simp
      · exact (dist_eq_one_iff_adj.mpr hz.symm).le
    have hdxy_le : T.dist x y ≤ 3 := by
      rcases hstep x with hx | hx <;> rcases hstep y with hy | hy
      · have t1 := (hT.connected x u).dist_triangle_left y
        have h1 := hdu x hx
        have h2 : T.dist u y ≤ 1 := by rw [T.dist_comm]; exact hdu y hy
        omega
      · have t1 := (hT.connected x u).dist_triangle_left y
        have t2 := (hT.connected u v).dist_triangle_left y
        have huv1 : T.dist u v = 1 := dist_eq_one_iff_adj.mpr huv
        have h1 := hdu x hx
        have h2 : T.dist v y ≤ 1 := by rw [T.dist_comm]; exact hdv y hy
        omega
      · have t1 := (hT.connected x v).dist_triangle_left y
        have t2 := (hT.connected v u).dist_triangle_left y
        have hvu1 : T.dist v u = 1 := dist_eq_one_iff_adj.mpr huv.symm
        have h1 := hdv x hx
        have h2 : T.dist u y ≤ 1 := by rw [T.dist_comm]; exact hdu y hy
        omega
      · have t1 := (hT.connected x v).dist_triangle_left y
        have h1 := hdv x hx
        have h2 : T.dist v y ≤ 1 := by rw [T.dist_comm]; exact hdv y hy
        omega
    omega
  obtain ⟨w, hwu, hwv, hnuw, hnvw⟩ := hex
  have hc1 : Tᶜ.Adj u w := (compl_adj _ _ _).mpr ⟨Ne.symm hwu, hnuw⟩
  have hc2 : Tᶜ.Adj w v := (compl_adj _ _ _).mpr ⟨hwv, fun h ↦ hnvw h.symm⟩
  have hle2 : Tᶜ.dist u v ≤ 2 := SimpleGraph.dist_le (Walk.cons hc1 (Walk.cons hc2 Walk.nil))
  have hpos : 0 < Tᶜ.dist u v := hconn_c.pos_dist_of_ne huv.ne
  have hne1 : Tᶜ.dist u v ≠ 1 :=
    fun h1 ↦ ((compl_adj _ _ _).mp (dist_eq_one_iff_adj.mp h1)).2 huv
  omega

private lemma isTree_compl_eccent_eq_two_of_four_le_diam {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 4 ≤ T.diam) (u : V) :
    Tᶜ.eccent u = 2 := by
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : 2 ≤ Fintype.card V := by
    have hle := hT.connected.diam_le_card_sub_one
    omega
  have hconn_c : Tᶜ.Connected := (compl_connected_iff_three_le_diam hT hcard).mpr (by omega)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z, hzu⟩ := exists_ne u
  obtain ⟨p⟩ := hT.connected u z
  have hex_adj : ∃ v : V, T.Adj u v := by
    cases p with
    | nil => exact absurd rfl hzu.symm
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨v₀, hv₀⟩ := hex_adj
  refine le_antisymm ?_ ?_
  · rw [eccent_le_iff]
    intro v
    rw [← (hconn_c u v).coe_dist_eq_edist]
    by_cases huv_eq : u = v
    · subst huv_eq; simp
    · by_cases huv : T.Adj u v
      · rw [isTree_compl_dist_adj_eq_two_of_four_le_diam hT hd huv]; norm_num
      · have hc : Tᶜ.Adj u v := (compl_adj _ _ _).mpr ⟨huv_eq, huv⟩
        rw [dist_eq_one_iff_adj.mpr hc]; norm_num
  · calc
      (2 : ℕ∞) = (Tᶜ.dist u v₀ : ℕ∞) := by
        rw [isTree_compl_dist_adj_eq_two_of_four_le_diam hT hd hv₀]; norm_num
      _ = Tᶜ.edist u v₀ := (hconn_c u v₀).coe_dist_eq_edist
      _ ≤ Tᶜ.eccent u := edist_le_eccent

/-- **Diameter $\ge 4$ complement eccentricity identity**: for any finite tree `T` with
`4 ≤ T.diam`, the eccentricity matrix of `Tᶜ` equals `(2 : ℝ) • T.adjMatrix ℝ`. -/
theorem eccMatrix_compl_eq_two_smul_adjMatrix {V : Type*} [Finite V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hd : 4 ≤ T.diam) :
    eccMatrix Tᶜ = (2 : ℝ) • T.adjMatrix ℝ := by
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : 2 ≤ Fintype.card V := by
    have hle := hT.connected.diam_le_card_sub_one
    omega
  have hconn_c : Tᶜ.Connected := (compl_connected_iff_three_le_diam hT hcard).mpr (by omega)
  ext u v
  rw [eccMatrix_apply_of_connected hconn_c, isTree_compl_eccent_eq_two_of_four_le_diam hT hd u,
    isTree_compl_eccent_eq_two_of_four_le_diam hT hd v, min_self, ← (hconn_c u v).coe_dist_eq_edist,
    Matrix.smul_apply, adjMatrix_apply, smul_eq_mul]
  by_cases huv : T.Adj u v
  · rw [isTree_compl_dist_adj_eq_two_of_four_le_diam hT hd huv]
    simp [huv]
  · by_cases huv_eq : u = v
    · subst huv_eq; simp
    · have hc : Tᶜ.Adj u v := (compl_adj _ _ _).mpr ⟨huv_eq, huv⟩
      rw [dist_eq_one_iff_adj.mpr hc]
      simp [huv]

private lemma charpoly_two_smul_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((2 : ℝ) • G.adjMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (2 * G.adjEigenvalues i)) := by
  have hscale : ((2 : ℝ) • G.adjMatrix ℝ).charpoly =
      (2 : ℝ) ^ Fintype.card V • ((G.adjMatrix ℝ).charpoly.comp (Polynomial.C (2⁻¹ : ℝ) * X)) := by
    let φ : ℝ[X] →+* ℝ[X] := Polynomial.compRingHom (Polynomial.C (2⁻¹ : ℝ) * Polynomial.X)
    have hmat : ((2 : ℝ) • G.adjMatrix ℝ).charmatrix =
        (Polynomial.C (2 : ℝ)) • (φ.mapMatrix (G.adjMatrix ℝ).charmatrix) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul,
          RingHom.mapMatrix_apply, Matrix.map_apply, φ, Polynomial.coe_compRingHom,
          Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub]
        rw [← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
        congr 2; norm_num
      · simp only [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.smul_apply, smul_eq_mul,
          RingHom.mapMatrix_apply, Matrix.map_apply, φ, Polynomial.coe_compRingHom,
          Polynomial.neg_comp, Polynomial.C_comp]
        rw [← Polynomial.C_neg, ← Polynomial.C_neg, ← Polynomial.C_mul, mul_neg]
    rw [Matrix.charpoly, hmat, Matrix.det_smul, ← φ.map_det, ← Matrix.charpoly]
    simp [φ, Polynomial.smul_eq_C_mul]
  rw [hscale, G.charpoly_adjMatrix_real_eq_prod, Polynomial.prod_comp, Polynomial.smul_eq_C_mul]
  have hpow : Polynomial.C ((2 : ℝ) ^ Fintype.card V) =
      ∏ _i : Fin (Fintype.card V), Polynomial.C (2 : ℝ) := by
    simp [← map_pow]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, ← mul_assoc,
    ← Polynomial.C_mul]
  norm_num

/-- For any finite tree `T` with `4 ≤ T.diam`, `eccEigenvalues Tᶜ = (2 : ℝ) • T.adjEigenvalues`. -/
theorem eccEigenvalues_compl_eq_two_smul_adjEigenvalues {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hd : 4 ≤ T.diam) :
    eccEigenvalues Tᶜ = (2 : ℝ) • T.adjEigenvalues := by
  refine eccEigenvalues_eq_of_antitone_of_roots_eq
    (fun i j hij ↦ mul_le_mul_of_nonneg_left (T.adjEigenvalues_antitone hij) (by positivity)) ?_
  rw [eccMatrix_compl_eq_two_smul_adjMatrix hT hd, charpoly_two_smul_adjMatrix,
    Polynomial.roots_prod]
  · simp_rw [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rfl
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _

/-- For any finite tree `T` with `4 ≤ T.diam`, `eccSpectrumMultiset Tᶜ` equals
`T.spectrumMultiset.map (2 * ·)`. -/
theorem eccSpectrumMultiset_compl_eq_map_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hd : 4 ≤ T.diam) :
    eccSpectrumMultiset Tᶜ = T.spectrumMultiset.map (2 * ·) := by
  rw [eccSpectrumMultiset_eq_map_eccEigenvalues,
    eccEigenvalues_compl_eq_two_smul_adjEigenvalues hT hd,
    T.spectrumMultiset_eq_map_adjEigenvalues, Multiset.map_map]
  rfl

/-- For any finite tree `T` with `4 ≤ T.diam`, `eccSpectralRadius Tᶜ = 2 * T.adjSpectralRadius`. -/
theorem eccSpectralRadius_compl_eq_two_mul_adjSpectralRadius {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hd : 4 ≤ T.diam) :
    eccSpectralRadius Tᶜ = 2 * T.adjSpectralRadius := by
  rw [eccSpectralRadius_def, eccEigenvalues_compl_eq_two_smul_adjEigenvalues hT hd,
    Pi.smul_apply, smul_eq_mul, T.adjSpectralRadius_eq_adjEigenvalues_zero]

/-- For any finite tree `T` with `4 ≤ T.diam`,
`eccSecondEigenvalue Tᶜ = 2 * adjSecondEigenvalue T`. -/
theorem eccSecondEigenvalue_compl_eq_two_mul_adjSecondEigenvalue {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hd : 4 ≤ T.diam) :
    eccSecondEigenvalue Tᶜ = 2 * adjSecondEigenvalue T := by
  rw [eccSecondEigenvalue_def, adjSecondEigenvalue_def,
    eccEigenvalues_compl_eq_two_smul_adjEigenvalues hT hd, Pi.smul_apply, smul_eq_mul]

/-- For any finite tree `T` with `4 ≤ T.diam`,
`eccLeastEigenvalue Tᶜ = 2 * T.adjEigenvalues ⟨Fintype.card V - 1, _⟩`. -/
theorem eccLeastEigenvalue_compl_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hd : 4 ≤ T.diam) :
    eccLeastEigenvalue Tᶜ =
      2 * T.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [eccLeastEigenvalue_def, eccEigenvalues_compl_eq_two_smul_adjEigenvalues hT hd,
    Pi.smul_apply, smul_eq_mul]

/-- For any finite tree `T` with `4 ≤ T.diam`, `eccEnergy Tᶜ = 2 * T.energy`. -/
theorem eccEnergy_compl_eq_two_mul_energy {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hd : 4 ≤ T.diam) :
    eccEnergy Tᶜ = 2 * T.energy := by
  rw [eccEnergy_def, T.energy_def, eccEigenvalues_compl_eq_two_smul_adjEigenvalues hT hd,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (zero_lt_two' ℝ)]

end DiamGeFour

/-! ### 3. Diameter $3$: Exact Block Matrix, Entrywise Bound, and Spectrum of $(T_{n,3}^{a,b})^c$ -/

section DiamThreeSpectrum

/-- Canonical four-cell equitable partition of `EndStarVertex 3 a b` into
`U = {u₁, …, u_a, v₀}` (`0`), `{v₁}` (`1`), `{v₂}` (`2`), and `W = {v₃, w₁, …, w_b}` (`3`). -/
@[expose, nolint defsWithUnderscore] def treeT3Part (a b : ℕ) : EndStarVertex 3 a b → Fin 4
  | .leftLeaf _ => 0
  | .spine ⟨0, _⟩ => 0
  | .spine ⟨1, _⟩ => 1
  | .spine ⟨2, _⟩ => 2
  | .spine ⟨3, _⟩ => 3
  | .rightLeaf _ => 3

/-- Inter-block matrix of $\mathcal{E}((T_{n,3}^{a,b})^c)$ with respect to `treeT3Part`. -/
@[nolint defsWithUnderscore]
def treeT3InterBlock : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 2, 0, 0;
     2, 0, 3, 0;
     0, 3, 0, 2;
     0, 0, 2, 0]

private lemma compl_endStarTree_three_dist (a b : ℕ) (u v : EndStarVertex 3 a b) :
    (endStarTree 3 a b)ᶜ.dist u v =
      if u = v then 0
      else if (u = .spine 1 ∧ v = .spine 2) ∨ (u = .spine 2 ∧ v = .spine 1) then 3
      else if (endStarTree 3 a b).Adj u v then 2
      else 1 := by
  have hconn_c : (endStarTree 3 a b)ᶜ.Connected :=
    connected_compl_endStarTree (by decide : 3 ≤ 3) a b
  by_cases huv_eq : u = v
  · subst huv_eq; simp
  · simp only [huv_eq, ↓reduceIte]
    by_cases h12 : (u = .spine 1 ∧ v = .spine 2) ∨ (u = .spine 2 ∧ v = .spine 1)
    · simp only [h12, ↓reduceIte]
      have hwalk3 : (endStarTree 3 a b)ᶜ.dist (.spine 1) (.spine 2) = 3 := by
        have hc1 : (endStarTree 3 a b)ᶜ.Adj (.spine 1) (.spine 3) :=
          (compl_adj _ _ _).mpr ⟨by simp, by simp [pathGraph_adj]⟩
        have hc2 : (endStarTree 3 a b)ᶜ.Adj (.spine 3) (.spine 0) :=
          (compl_adj _ _ _).mpr ⟨by simp, by simp [pathGraph_adj]⟩
        have hc3 : (endStarTree 3 a b)ᶜ.Adj (.spine 0) (.spine 2) :=
          (compl_adj _ _ _).mpr ⟨by simp, by simp [pathGraph_adj]⟩
        have hle3 : (endStarTree 3 a b)ᶜ.dist (.spine 1) (.spine 2) ≤ 3 :=
          SimpleGraph.dist_le (Walk.cons hc1 (Walk.cons hc2 (Walk.cons hc3 Walk.nil)))
        obtain ⟨q, hq⟩ := hconn_c.exists_walk_length_eq_dist (.spine 1) (.spine 2)
        have hge3 : 3 ≤ q.length := by
          cases q with
          | @cons _ z _ hadj1 rest =>
            cases rest with
            | nil =>
              rw [compl_adj] at hadj1
              exact absurd (by simp [pathGraph_adj] : (endStarTree 3 a b).Adj (.spine 1) (.spine 2))
                hadj1.2
            | @cons _ _ _ hadj2 rest2 =>
              cases rest2 with
              | nil =>
                exfalso
                rw [compl_adj] at hadj1 hadj2
                cases z with
                | spine i =>
                  fin_cases i
                  · exact hadj1.2 (by simp [pathGraph_adj])
                  · exact hadj1.1 rfl
                  · exact hadj2.1 rfl
                  · exact hadj2.2 (by simp [pathGraph_adj])
                | leftLeaf j => exact hadj1.2 (by simp)
                | rightLeaf k => exact hadj2.2 (by simp)
              | cons _ _ => simp
        omega
      rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hwalk3
      · rw [(endStarTree 3 a b)ᶜ.dist_comm]; exact hwalk3
    · simp only [h12, ↓reduceIte]
      by_cases hadj : (endStarTree 3 a b).Adj u v
      · simp only [hadj, ↓reduceIte]
        have hpos : 0 < (endStarTree 3 a b)ᶜ.dist u v := hconn_c.pos_dist_of_ne huv_eq
        have hne1 : (endStarTree 3 a b)ᶜ.dist u v ≠ 1 :=
          fun h1 ↦ ((compl_adj _ _ _).mp (dist_eq_one_iff_adj.mp h1)).2 hadj
        have hc_s0_s2 : (endStarTree 3 a b)ᶜ.Adj (.spine 0) (.spine 2) :=
          (compl_adj _ _ _).mpr ⟨by simp, by simp [pathGraph_adj]⟩
        have hc_s0_s3 : (endStarTree 3 a b)ᶜ.Adj (.spine 0) (.spine 3) :=
          (compl_adj _ _ _).mpr ⟨by simp, by simp [pathGraph_adj]⟩
        have hc_s1_s3 : (endStarTree 3 a b)ᶜ.Adj (.spine 1) (.spine 3) :=
          (compl_adj _ _ _).mpr ⟨by simp, by simp [pathGraph_adj]⟩
        have hle2 : (endStarTree 3 a b)ᶜ.dist u v ≤ 2 := by
          cases u <;> cases v <;> simp only [endStarTree_adj_spine_spine,
            endStarTree_adj_leftLeaf_spine, endStarTree_adj_spine_leftLeaf,
            endStarTree_adj_rightLeaf_spine, endStarTree_adj_spine_rightLeaf,
            not_endStarTree_adj_leftLeaf_leftLeaf, not_endStarTree_adj_leftLeaf_rightLeaf,
            not_endStarTree_adj_rightLeaf_leftLeaf, not_endStarTree_adj_rightLeaf_rightLeaf] at hadj
          · rename_i i₁ i₂
            fin_cases i₁ <;> fin_cases i₂ <;> dsimp at h12 hadj ⊢
            · exact absurd rfl hadj.ne
            · exact SimpleGraph.dist_le (Walk.cons hc_s0_s3 (Walk.cons hc_s1_s3.symm Walk.nil))
            · exfalso; simp [pathGraph_adj] at hadj
            · exfalso; simp [pathGraph_adj] at hadj
            · exact SimpleGraph.dist_le (Walk.cons hc_s1_s3 (Walk.cons hc_s0_s3.symm Walk.nil))
            · exact absurd rfl hadj.ne
            · exfalso; exact h12 (Or.inl ⟨rfl, rfl⟩)
            · exfalso; simp [pathGraph_adj] at hadj
            · exfalso; simp [pathGraph_adj] at hadj
            · exfalso; exact h12 (Or.inr ⟨rfl, rfl⟩)
            · exact absurd rfl hadj.ne
            · exact SimpleGraph.dist_le (Walk.cons hc_s0_s2.symm (Walk.cons hc_s0_s3 Walk.nil))
            · exfalso; simp [pathGraph_adj] at hadj
            · exfalso; simp [pathGraph_adj] at hadj
            · exact SimpleGraph.dist_le (Walk.cons hc_s0_s3.symm (Walk.cons hc_s0_s2 Walk.nil))
            · exact absurd rfl hadj.ne
          · rename_i i j
            subst hadj
            have hc2 : (endStarTree 3 a b)ᶜ.Adj (.spine 3) (.leftLeaf j) :=
              (compl_adj _ _ _).mpr ⟨by simp, by simp⟩
            exact SimpleGraph.dist_le (Walk.cons hc_s1_s3 (Walk.cons hc2 Walk.nil))
          · rename_i i k
            subst hadj
            have hc2 : (endStarTree 3 a b)ᶜ.Adj (.spine 0) (.rightLeaf k) :=
              (compl_adj _ _ _).mpr ⟨by simp, by simp⟩
            exact SimpleGraph.dist_le (Walk.cons hc_s0_s2.symm (Walk.cons hc2 Walk.nil))
          · rename_i j i
            subst hadj
            have hc1 : (endStarTree 3 a b)ᶜ.Adj (.leftLeaf j) (.spine 3) :=
              (compl_adj _ _ _).mpr ⟨by simp, by simp⟩
            exact SimpleGraph.dist_le (Walk.cons hc1 (Walk.cons hc_s1_s3.symm Walk.nil))
          · rename_i k i
            subst hadj
            have hc1 : (endStarTree 3 a b)ᶜ.Adj (.rightLeaf k) (.spine 0) :=
              (compl_adj _ _ _).mpr ⟨by simp, by simp⟩
            exact SimpleGraph.dist_le (Walk.cons hc1 (Walk.cons hc_s0_s2 Walk.nil))
        omega
      · simp only [hadj, ↓reduceIte]
        exact dist_eq_one_iff_adj.mpr ((compl_adj _ _ _).mpr ⟨huv_eq, hadj⟩)

private lemma compl_endStarTree_three_eccent (a b : ℕ) (u : EndStarVertex 3 a b) :
    (endStarTree 3 a b)ᶜ.eccent u =
      if u = .spine 1 ∨ u = .spine 2 then 3 else 2 := by
  have hconn_c : (endStarTree 3 a b)ᶜ.Connected :=
    connected_compl_endStarTree (by decide : 3 ≤ 3) a b
  by_cases hu : u = .spine 1 ∨ u = .spine 2
  · simp only [hu, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · rw [eccent_le_iff]
      intro v
      rw [← (hconn_c u v).coe_dist_eq_edist, compl_endStarTree_three_dist]
      split_ifs <;> norm_num
    · rcases hu with rfl | rfl
      · calc
          (3 : ℕ∞) = ((endStarTree 3 a b)ᶜ.dist (.spine 1) (.spine 2) : ℕ∞) := by
            rw [compl_endStarTree_three_dist]; norm_num
          _ = (endStarTree 3 a b)ᶜ.edist (.spine 1) (.spine 2) := (hconn_c _ _).coe_dist_eq_edist
          _ ≤ (endStarTree 3 a b)ᶜ.eccent (.spine 1) := edist_le_eccent
      · calc
          (3 : ℕ∞) = ((endStarTree 3 a b)ᶜ.dist (.spine 2) (.spine 1) : ℕ∞) := by
            rw [compl_endStarTree_three_dist]; norm_num
          _ = (endStarTree 3 a b)ᶜ.edist (.spine 2) (.spine 1) := (hconn_c _ _).coe_dist_eq_edist
          _ ≤ (endStarTree 3 a b)ᶜ.eccent (.spine 2) := edist_le_eccent
  · simp only [hu, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · rw [eccent_le_iff]
      intro v
      have hnot12 : ¬ ((u = .spine 1 ∧ v = .spine 2) ∨ (u = .spine 2 ∧ v = .spine 1)) := by
        rintro (⟨h1, _⟩ | ⟨h2, _⟩) <;> exact hu (by tauto)
      rw [← (hconn_c u v).coe_dist_eq_edist, compl_endStarTree_three_dist]
      simp only [hnot12, ↓reduceIte]
      split_ifs <;> norm_num
    · have hex_adj : ∃ v : EndStarVertex 3 a b, (endStarTree 3 a b).Adj u v := by
        cases u with
        | spine i =>
          fin_cases i
          · exact ⟨.spine 1, by simp [pathGraph_adj]⟩
          · exact absurd (Or.inl rfl) hu
          · exact absurd (Or.inr rfl) hu
          · exact ⟨.spine 2, by simp [pathGraph_adj]⟩
        | leftLeaf j => exact ⟨.spine 1, by simp⟩
        | rightLeaf k => exact ⟨.spine 2, by simp⟩
      obtain ⟨v, huv⟩ := hex_adj
      have hnot12 : ¬ ((u = .spine 1 ∧ v = .spine 2) ∨ (u = .spine 2 ∧ v = .spine 1)) := by
        rintro (⟨h1, _⟩ | ⟨h2, _⟩) <;> exact hu (by tauto)
      calc
        (2 : ℕ∞) = ((endStarTree 3 a b)ᶜ.dist u v : ℕ∞) := by
          rw [compl_endStarTree_three_dist]
          simp [huv.ne, hnot12, huv]
        _ = (endStarTree 3 a b)ᶜ.edist u v := (hconn_c u v).coe_dist_eq_edist
        _ ≤ (endStarTree 3 a b)ᶜ.eccent u := edist_le_eccent

/-- **Exact block formula for $\mathcal{E}((T_{n,3}^{a,b})^c)$**: for all `u, v :
EndStarVertex 3 a b`, `eccMatrix (endStarTree 3 a b)ᶜ u v` equals
`treeT3InterBlock (treeT3Part a b u) (treeT3Part a b v)`. -/
theorem eccMatrix_compl_endStarTree_three_apply (a b : ℕ) (u v : EndStarVertex 3 a b) :
    eccMatrix (endStarTree 3 a b)ᶜ u v =
      treeT3InterBlock (treeT3Part a b u) (treeT3Part a b v) := by
  have hconn_c := connected_compl_endStarTree (by decide : 3 ≤ 3) a b
  rw [eccMatrix_apply_of_connected hconn_c, ← (hconn_c u v).coe_dist_eq_edist,
    compl_endStarTree_three_eccent, compl_endStarTree_three_eccent, compl_endStarTree_three_dist]
  cases u with
  | spine i₁ =>
    cases v with
    | spine i₂ =>
      fin_cases i₁ <;> fin_cases i₂ <;> norm_num [treeT3Part, treeT3InterBlock, pathGraph_adj]
    | leftLeaf j₂ =>
      fin_cases i₁ <;> norm_num [treeT3Part, treeT3InterBlock]
    | rightLeaf k₂ =>
      fin_cases i₁ <;> norm_num [treeT3Part, treeT3InterBlock]
  | leftLeaf j₁ =>
    cases v with
    | spine i₂ =>
      fin_cases i₂ <;> norm_num [treeT3Part, treeT3InterBlock]
    | leftLeaf j₂ =>
      by_cases hj : j₁ = j₂ <;> norm_num [hj, treeT3Part, treeT3InterBlock]
    | rightLeaf k₂ =>
      norm_num [treeT3Part, treeT3InterBlock]
  | rightLeaf k₁ =>
    cases v with
    | spine i₂ =>
      fin_cases i₂ <;> norm_num [treeT3Part, treeT3InterBlock]
    | leftLeaf j₂ =>
      norm_num [treeT3Part, treeT3InterBlock]
    | rightLeaf k₂ =>
      by_cases hk : k₁ = k₂ <;> norm_num [hk, treeT3Part, treeT3InterBlock]

/-- Explicit casewise formula for `eccMatrix (endStarTree 3 a b)ᶜ u v`: `3` between `v₁` and `v₂`,
`2` on all other edges of `endStarTree 3 a b`, and `0` elsewhere. -/
theorem eccMatrix_compl_endStarTree_three_eq_ite (a b : ℕ) (u v : EndStarVertex 3 a b) :
    eccMatrix (endStarTree 3 a b)ᶜ u v =
      if (u = .spine 1 ∧ v = .spine 2) ∨ (u = .spine 2 ∧ v = .spine 1) then 3
      else if (endStarTree 3 a b).Adj u v then 2
      else 0 := by
  rw [eccMatrix_compl_endStarTree_three_apply]
  cases u with
  | spine i₁ =>
    cases v with
    | spine i₂ =>
      fin_cases i₁ <;> fin_cases i₂ <;> simp [treeT3Part, treeT3InterBlock, pathGraph_adj]
    | leftLeaf _ => fin_cases i₁ <;> simp [treeT3Part, treeT3InterBlock]
    | rightLeaf _ => fin_cases i₁ <;> simp [treeT3Part, treeT3InterBlock]
  | leftLeaf _ =>
    cases v with
    | spine i₂ => fin_cases i₂ <;> simp [treeT3Part, treeT3InterBlock]
    | leftLeaf _ => simp [treeT3Part, treeT3InterBlock]
    | rightLeaf _ => simp [treeT3Part, treeT3InterBlock]
  | rightLeaf _ =>
    cases v with
    | spine i₂ => fin_cases i₂ <;> simp [treeT3Part, treeT3InterBlock]
    | leftLeaf _ => simp [treeT3Part, treeT3InterBlock]
    | rightLeaf _ => simp [treeT3Part, treeT3InterBlock]

/-- **Diameter-$3$ entrywise lower bound**: `2 * (endStarTree 3 a b).adjMatrix ℝ u v ≤
eccMatrix (endStarTree 3 a b)ᶜ u v` for all vertices `u, v`. -/
theorem two_smul_adjMatrix_le_eccMatrix_compl_endStarTree_three (a b : ℕ)
    (u v : EndStarVertex 3 a b) :
    ((2 : ℝ) • (endStarTree 3 a b).adjMatrix ℝ) u v ≤ eccMatrix (endStarTree 3 a b)ᶜ u v := by
  rw [eccMatrix_compl_endStarTree_three_eq_ite, Matrix.smul_apply, adjMatrix_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- Entrywise lower bound `((2 : ℝ) • T.adjMatrix ℝ) u v ≤ eccMatrix Tᶜ u v` for any finite tree
`T` of diameter `3`. -/
theorem two_smul_adjMatrix_le_eccMatrix_compl_of_diam_eq_three {V : Type*} [Finite V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hd : T.diam = 3) (u v : V) :
    ((2 : ℝ) • T.adjMatrix ℝ) u v ≤ eccMatrix Tᶜ u v := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨a, b, -, -, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd
  have h1 : ((2 : ℝ) • T.adjMatrix ℝ) u v =
      ((2 : ℝ) • (endStarTree 3 a b).adjMatrix ℝ) (φ u) (φ v) := by
    simp [Matrix.smul_apply, adjMatrix_apply, φ.map_adj_iff]
  have h2 : eccMatrix Tᶜ u v = eccMatrix (endStarTree 3 a b)ᶜ (φ u) (φ v) := by
    let φc : Tᶜ ≃g (endStarTree 3 a b)ᶜ :=
      { toEquiv := φ.toEquiv
        map_rel_iff' := by simp [compl_adj, φ.map_adj_iff, φ.injective.eq_iff] }
    have hr := congrFun (congrFun (reindex_eccMatrix φc.symm) u) v
    exact hr.symm
  rw [h1, h2]
  exact two_smul_adjMatrix_le_eccMatrix_compl_endStarTree_three a b (φ u) (φ v)

/-- Largest positive $\mathcal{E}$-eigenvalue
$\sqrt{\frac{(4(a + b + 4) + 1) + \sqrt{(4(a + b + 4) + 1)^2 - 64(a + 1)(b + 1)}}{2}}$ of
$(T_{n,3}^{a,b})^c$. -/
@[nolint defsWithUnderscore]
noncomputable def treeT3PosRoot1 (a b : ℕ) : ℝ :=
  Real.sqrt
    (((4 * (a + b + 4 : ℝ) + 1) +
        Real.sqrt ((4 * (a + b + 4 : ℝ) + 1) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ))) / 2)

/-- Definitional unfolding of `treeT3PosRoot1`. -/
theorem treeT3PosRoot1_def (a b : ℕ) :
    treeT3PosRoot1 a b =
      Real.sqrt
        (((4 * (a + b + 4 : ℝ) + 1) +
            Real.sqrt ((4 * (a + b + 4 : ℝ) + 1) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ))) / 2) := by
  rfl

/-- Second largest positive $\mathcal{E}$-eigenvalue
$\sqrt{\frac{(4(a + b + 4) + 1) - \sqrt{(4(a + b + 4) + 1)^2 - 64(a + 1)(b + 1)}}{2}}$ of
$(T_{n,3}^{a,b})^c$. -/
@[nolint defsWithUnderscore]
noncomputable def treeT3PosRoot2 (a b : ℕ) : ℝ :=
  Real.sqrt
    (((4 * (a + b + 4 : ℝ) + 1) -
        Real.sqrt ((4 * (a + b + 4 : ℝ) + 1) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ))) / 2)

/-- Definitional unfolding of `treeT3PosRoot2`. -/
theorem treeT3PosRoot2_def (a b : ℕ) :
    treeT3PosRoot2 a b =
      Real.sqrt
        (((4 * (a + b + 4 : ℝ) + 1) -
            Real.sqrt ((4 * (a + b + 4 : ℝ) + 1) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ))) / 2) := by
  rfl

private lemma treeT3_disc_pos (a b : ℕ) :
    0 < (4 * (a + b + 4 : ℝ) + 1) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hid :
      (4 * (a + b + 4 : ℝ) + 1) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ) =
        16 * ((a : ℝ) - (b : ℝ)) ^ 2 + 72 * ((a : ℝ) + (b : ℝ)) + 225 := by
    ring
  rw [hid]
  nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]

private lemma treeT3_sqrt_disc_lt (a b : ℕ) :
    Real.sqrt ((4 * (a + b + 4 : ℝ) + 1) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ)) <
      4 * (a + b + 4 : ℝ) + 1 := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine (Real.sqrt_lt' (by linarith)).mpr ?_
  nlinarith

/-- Strict positivity `0 < treeT3PosRoot2 a b` for all `a, b : ℕ`. -/
theorem treeT3PosRoot2_pos (a b : ℕ) : 0 < treeT3PosRoot2 a b := by
  rw [treeT3PosRoot2_def]
  exact Real.sqrt_pos.mpr (by linarith [treeT3_sqrt_disc_lt a b])

/-- Strict separation `treeT3PosRoot2 a b < treeT3PosRoot1 a b` for all `a, b : ℕ`. -/
theorem treeT3PosRoot2_lt_treeT3PosRoot1 (a b : ℕ) :
    treeT3PosRoot2 a b < treeT3PosRoot1 a b := by
  rw [treeT3PosRoot2_def, treeT3PosRoot1_def]
  have hsqrt_pos :
      0 < Real.sqrt ((4 * (a + b + 4 : ℝ) + 1) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ)) :=
    Real.sqrt_pos.mpr (treeT3_disc_pos a b)
  exact Real.sqrt_lt_sqrt (by linarith [treeT3_sqrt_disc_lt a b]) (by linarith)

/-- Strict positivity `0 < treeT3PosRoot1 a b` for all `a, b : ℕ`. -/
theorem treeT3PosRoot1_pos (a b : ℕ) : 0 < treeT3PosRoot1 a b :=
  (treeT3PosRoot2_pos a b).trans (treeT3PosRoot2_lt_treeT3PosRoot1 a b)

private lemma sq_treeT3PosRoot1_add_sq_treeT3PosRoot2 (a b : ℕ) :
    treeT3PosRoot1 a b ^ 2 + treeT3PosRoot2 a b ^ 2 = 4 * (a + b + 4 : ℝ) + 1 := by
  have hlt := treeT3_sqrt_disc_lt a b
  have hpos := Real.sqrt_nonneg ((4 * (a + b + 4 : ℝ) + 1) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ))
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rw [treeT3PosRoot1_def, treeT3PosRoot2_def, Real.sq_sqrt (by linarith),
    Real.sq_sqrt (by linarith)]
  ring

private lemma sq_treeT3PosRoot1_mul_sq_treeT3PosRoot2 (a b : ℕ) :
    treeT3PosRoot1 a b ^ 2 * treeT3PosRoot2 a b ^ 2 = 16 * (a + 1 : ℝ) * (b + 1 : ℝ) := by
  have hdisc := (treeT3_disc_pos a b).le
  have hlt := treeT3_sqrt_disc_lt a b
  have hpos := Real.sqrt_nonneg ((4 * (a + b + 4 : ℝ) + 1) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ))
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rw [treeT3PosRoot1_def, treeT3PosRoot2_def, Real.sq_sqrt (by linarith),
    Real.sq_sqrt (by linarith)]
  set D := Real.sqrt ((4 * (a + b + 4 : ℝ) + 1) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ))
  have hdiff :
      ((4 * (a + b + 4 : ℝ) + 1 + D) / 2) * ((4 * (a + b + 4 : ℝ) + 1 - D) / 2) =
        ((4 * (a + b + 4 : ℝ) + 1) ^ 2 - D ^ 2) / 4 := by
    ring
  rw [hdiff, Real.sq_sqrt hdisc]
  ring

private lemma treeT3PosRoot1_mul_treeT3PosRoot2 (a b : ℕ) :
    treeT3PosRoot1 a b * treeT3PosRoot2 a b = 4 * Real.sqrt ((a + 1 : ℝ) * (b + 1 : ℝ)) := by
  have hprod_nn : 0 ≤ treeT3PosRoot1 a b * treeT3PosRoot2 a b :=
    mul_nonneg (treeT3PosRoot1_pos a b).le (treeT3PosRoot2_pos a b).le
  have hrhs_nn : 0 ≤ 4 * Real.sqrt ((a + 1 : ℝ) * (b + 1 : ℝ)) := by positivity
  rw [← Real.sqrt_sq hprod_nn, ← Real.sqrt_sq hrhs_nn]
  congr 1
  rw [mul_pow, sq_treeT3PosRoot1_mul_sq_treeT3PosRoot2, mul_pow,
    Real.sq_sqrt (by positivity)]
  ring

private def treeT3BlockSizes (a b : ℕ) : Fin 4 → ℕ := ![a + 1, 1, 1, b + 1]

private def treeT3SigmaEquiv (a b : ℕ) :
    (Σ i : Fin 4, Fin (treeT3BlockSizes a b i)) ≃ EndStarVertex 3 a b where
  toFun
    | ⟨⟨0, _⟩, k⟩ =>
      if hk : k.1 < a then .leftLeaf ⟨k.1, hk⟩ else .spine 0
    | ⟨⟨1, _⟩, _⟩ => .spine 1
    | ⟨⟨2, _⟩, _⟩ => .spine 2
    | ⟨⟨3, _⟩, k⟩ =>
      if hk : k.1 < b then .rightLeaf ⟨k.1, hk⟩ else .spine 3
  invFun
    | .leftLeaf j => ⟨0, ⟨j.1, by dsimp [treeT3BlockSizes]; omega⟩⟩
    | .spine ⟨0, _⟩ => ⟨0, ⟨a, by dsimp [treeT3BlockSizes]; omega⟩⟩
    | .spine ⟨1, _⟩ => ⟨1, ⟨0, by dsimp [treeT3BlockSizes]; omega⟩⟩
    | .spine ⟨2, _⟩ => ⟨2, ⟨0, by dsimp [treeT3BlockSizes]; omega⟩⟩
    | .spine ⟨3, _⟩ => ⟨3, ⟨b, by dsimp [treeT3BlockSizes]; omega⟩⟩
    | .rightLeaf k => ⟨3, ⟨k.1, by dsimp [treeT3BlockSizes]; omega⟩⟩
  left_inv
    | ⟨⟨0, _⟩, k⟩ => by
      by_cases hk : k.1 < a
      · simp [hk]
      · have hka : k.1 = a := by
          have := k.2; dsimp [treeT3BlockSizes] at this; omega
        simp only [hk, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hka.symm))
    | ⟨⟨1, _⟩, k⟩ => by
      have hk0 : k.1 = 0 := by
        have := k.2; dsimp [treeT3BlockSizes] at this; omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hk0.symm))
    | ⟨⟨2, _⟩, k⟩ => by
      have hk0 : k.1 = 0 := by
        have := k.2; dsimp [treeT3BlockSizes] at this; omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hk0.symm))
    | ⟨⟨3, _⟩, k⟩ => by
      by_cases hk : k.1 < b
      · simp [hk]
      · have hkb : k.1 = b := by
          have := k.2; dsimp [treeT3BlockSizes] at this; omega
        simp only [hk, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hkb.symm))
  right_inv
    | .leftLeaf j => by simp [j.2]
    | .spine ⟨0, _⟩ => by simp
    | .spine ⟨1, _⟩ => rfl
    | .spine ⟨2, _⟩ => rfl
    | .spine ⟨3, _⟩ => by simp
    | .rightLeaf k => by simp [k.2]

private lemma treeT3Part_treeT3SigmaEquiv (a b : ℕ)
    (s : Σ i : Fin 4, Fin (treeT3BlockSizes a b i)) :
    treeT3Part a b (treeT3SigmaEquiv a b s) = s.1 := by
  rcases s with ⟨i, k⟩
  fin_cases i
  · dsimp [treeT3SigmaEquiv]; split_ifs <;> rfl
  · rfl
  · rfl
  · dsimp [treeT3SigmaEquiv]; split_ifs <;> rfl

private lemma reindex_shiftedBlock_treeT3 (a b : ℕ) :
    Matrix.reindex (treeT3SigmaEquiv a b) (treeT3SigmaEquiv a b)
        (Matrix.shiftedBlockEquitableMatrix (treeT3BlockSizes a b) 0 0 treeT3InterBlock) =
      eccMatrix (endStarTree 3 a b)ᶜ := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.shiftedBlockEquitableMatrix_apply,
    eccMatrix_compl_endStarTree_three_apply]
  have hu : ((treeT3SigmaEquiv a b).symm u).1 = treeT3Part a b u := by
    conv_rhs => rw [← (treeT3SigmaEquiv a b).apply_symm_apply u, treeT3Part_treeT3SigmaEquiv]
  have hv : ((treeT3SigmaEquiv a b).symm v).1 = treeT3Part a b v := by
    conv_rhs => rw [← (treeT3SigmaEquiv a b).apply_symm_apply v, treeT3Part_treeT3SigmaEquiv]
  rw [hu, hv]
  have hdiag : ∀ i : Fin 4, treeT3InterBlock i i = 0 := fun i ↦ by
    fin_cases i <;> simp [treeT3InterBlock]
  by_cases huv : (treeT3SigmaEquiv a b).symm u = (treeT3SigmaEquiv a b).symm v
  · have huv' : u = v := (treeT3SigmaEquiv a b).symm.injective huv
    subst huv'
    simp [hdiag]
  · by_cases hpart : treeT3Part a b u = treeT3Part a b v
    · simp [huv, hpart, hdiag]
    · simp [huv, hpart]

/-- The $4 \times 4$ equitable quotient matrix $Q_1$ of $\mathcal{E}((T_{n,3}^{a,b})^c)$ associated
with `treeT3Part a b`. -/
@[nolint defsWithUnderscore]
def treeT3QuotientMatrix (a b : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 2, 0, 0;
     2 * (a + 1 : ℝ), 0, 3, 0;
     0, 3, 0, 2 * (b + 1 : ℝ);
     0, 0, 2, 0]

private lemma shiftedBlockEquitableQuotient_treeT3_eq (a b : ℕ) :
    Matrix.shiftedBlockEquitableQuotient (treeT3BlockSizes a b) 0 0 treeT3InterBlock =
      treeT3QuotientMatrix a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.shiftedBlockEquitableQuotient_apply, treeT3BlockSizes, treeT3InterBlock,
      treeT3QuotientMatrix] <;> ring

/-- `treeT3Part a b` is an equitable matrix partition of `eccMatrix (endStarTree 3 a b)ᶜ` with
quotient matrix `treeT3QuotientMatrix a b`. -/
theorem isEquitableMatrixPartition_treeT3Part (a b : ℕ) :
    IsEquitableMatrixPartition (treeT3Part a b) (eccMatrix (endStarTree 3 a b)ᶜ) ∧
      quotientMatrix (treeT3Part a b) (eccMatrix (endStarTree 3 a b)ᶜ) =
        treeT3QuotientMatrix a b := by
  have hsurj : Function.Surjective (treeT3Part a b) := by
    intro i
    fin_cases i
    · exact ⟨.spine 0, rfl⟩
    · exact ⟨.spine 1, rfl⟩
    · exact ⟨.spine 2, rfl⟩
    · exact ⟨.spine 3, rfl⟩
  refine isEquitableMatrixPartition_of_rowSum hsurj ?_
  intro u j
  have heq := Matrix.isEquitablePartition_shiftedBlockEquitableMatrix
    (treeT3BlockSizes a b) 0 0 treeT3InterBlock ((treeT3SigmaEquiv a b).symm u) j
  rw [shiftedBlockEquitableQuotient_treeT3_eq] at heq
  have hu : ((treeT3SigmaEquiv a b).symm u).1 = treeT3Part a b u := by
    conv_rhs => rw [← (treeT3SigmaEquiv a b).apply_symm_apply u, treeT3Part_treeT3SigmaEquiv]
  rw [← hu, ← heq, ← reindex_shiftedBlock_treeT3 a b]
  refine Finset.sum_equiv (treeT3SigmaEquiv a b).symm ?_ ?_
  · intro v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    conv_lhs => rw [← (treeT3SigmaEquiv a b).apply_symm_apply v, treeT3Part_treeT3SigmaEquiv]
  · intro v _
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma charpoly_treeT3QuotientMatrix (a b : ℕ) :
    (treeT3QuotientMatrix a b).charpoly =
      (X - C (treeT3PosRoot1 a b)) * (X + C (treeT3PosRoot1 a b)) *
        (X - C (treeT3PosRoot2 a b)) * (X + C (treeT3PosRoot2 a b)) := by
  have hdet :
      (treeT3QuotientMatrix a b).charpoly =
        X ^ 4 - C (4 * (a + b + 4 : ℝ) + 1) * X ^ 2 +
          C (16 * (a + 1 : ℝ) * (b + 1 : ℝ)) := by
    rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
      Fin.val_two, Fin.succAbove_zero]
    have h00 : (treeT3QuotientMatrix a b).charmatrix 0 0 = X := by
      simp [Matrix.charmatrix_apply_eq, treeT3QuotientMatrix]
    have h01 : (treeT3QuotientMatrix a b).charmatrix 0 1 = -C 2 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [treeT3QuotientMatrix]
    have h02 : (treeT3QuotientMatrix a b).charmatrix 0 2 = 0 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [treeT3QuotientMatrix]
    have h03 : (treeT3QuotientMatrix a b).charmatrix 0 3 = 0 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [treeT3QuotientMatrix]
    rw [h00, h01, h02, h03]
    simp only [zero_mul, mul_zero, add_zero]
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, Fin.succAbove, Fin.isValue, Fin.castSucc_lt_iff_succ_le]
    norm_num [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, treeT3QuotientMatrix]
    simp only [Polynomial.C_ofNat]
    ring
  have hrhs :
      (X - C (treeT3PosRoot1 a b)) * (X + C (treeT3PosRoot1 a b)) *
          (X - C (treeT3PosRoot2 a b)) * (X + C (treeT3PosRoot2 a b)) =
        X ^ 4 - C (treeT3PosRoot1 a b ^ 2 + treeT3PosRoot2 a b ^ 2) * X ^ 2 +
          C (treeT3PosRoot1 a b ^ 2 * treeT3PosRoot2 a b ^ 2) := by
    simp only [map_add, map_mul, map_pow]
    ring
  rw [hdet, hrhs, sq_treeT3PosRoot1_add_sq_treeT3PosRoot2,
    sq_treeT3PosRoot1_mul_sq_treeT3PosRoot2]

/-- **Characteristic polynomial of $\mathcal{E}((T_{n,3}^{a,b})^c)$**:
`(eccMatrix (endStarTree 3 a b)ᶜ).charpoly = X ^ (a + b) * (X - C r₁) * (X + C r₁) *
  (X - C r₂) * (X + C r₂)`. -/
theorem charpoly_eccMatrix_compl_endStarTree_three (a b : ℕ) :
    (eccMatrix (endStarTree 3 a b)ᶜ).charpoly =
      X ^ (a + b) * (X - C (treeT3PosRoot1 a b)) * (X + C (treeT3PosRoot1 a b)) *
        (X - C (treeT3PosRoot2 a b)) * (X + C (treeT3PosRoot2 a b)) := by
  have hp : ∀ i : Fin 4, 1 ≤ treeT3BlockSizes a b i := fun i ↦ by
    fin_cases i <;> simp [treeT3BlockSizes]
  rw [← reindex_shiftedBlock_treeT3 a b, Matrix.charpoly_reindex,
    Matrix.charpoly_shiftedBlockEquitableMatrix (treeT3BlockSizes a b) hp 0 0 treeT3InterBlock,
    shiftedBlockEquitableQuotient_treeT3_eq, charpoly_treeT3QuotientMatrix, Fin.prod_univ_four]
  have hs0 : treeT3BlockSizes a b 0 = a + 1 := rfl
  have hs1 : treeT3BlockSizes a b 1 = 1 := rfl
  have hs2 : treeT3BlockSizes a b 2 = 1 := rfl
  have hs3 : treeT3BlockSizes a b 3 = b + 1 := rfl
  rw [hs0, hs1, hs2, hs3]
  simp only [Pi.zero_apply, sub_zero, Polynomial.C_0, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    mul_one, pow_add]
  ring

/-- **$\mathcal{E}$-spectrum of $(T_{n,3}^{a,b})^c$**: the multiset of $\mathcal{E}$-eigenvalues of
`(endStarTree 3 a b)ᶜ` consists of `±treeT3PosRoot1 a b` and `±treeT3PosRoot2 a b` each with
multiplicity `1`, together with `0` with multiplicity `a + b`. -/
theorem eccSpectrumMultiset_compl_endStarTree_three (a b : ℕ) :
    eccSpectrumMultiset (endStarTree 3 a b)ᶜ =
      {treeT3PosRoot1 a b, -treeT3PosRoot1 a b, treeT3PosRoot2 a b, -treeT3PosRoot2 a b} +
        Multiset.replicate (a + b) 0 := by
  rw [eccSpectrumMultiset_def, charpoly_eccMatrix_compl_endStarTree_three]
  have h1 : (X - C (treeT3PosRoot1 a b) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : (X + C (treeT3PosRoot1 a b) : ℝ[X]) ≠ 0 := by
    rw [← sub_neg_eq_add, ← map_neg]; exact Polynomial.X_sub_C_ne_zero _
  have h3 : (X - C (treeT3PosRoot2 a b) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h4 : (X + C (treeT3PosRoot2 a b) : ℝ[X]) ≠ 0 := by
    rw [← sub_neg_eq_add, ← map_neg]; exact Polynomial.X_sub_C_ne_zero _
  have hx : (X ^ (a + b) : ℝ[X]) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx h1) h2) h3) h4),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hx h1) h2) h3),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hx h1) h2),
    Polynomial.roots_mul (mul_ne_zero hx h1)]
  have hplus1 : (X + C (treeT3PosRoot1 a b) : ℝ[X]).roots = {-treeT3PosRoot1 a b} := by
    rw [← sub_neg_eq_add, ← map_neg, Polynomial.roots_X_sub_C]
  have hplus2 : (X + C (treeT3PosRoot2 a b) : ℝ[X]).roots = {-treeT3PosRoot2 a b} := by
    rw [← sub_neg_eq_add, ← map_neg, Polynomial.roots_X_sub_C]
  rw [Polynomial.roots_pow, Polynomial.roots_X, Polynomial.roots_X_sub_C, hplus1,
    Polynomial.roots_X_sub_C, hplus2, Multiset.nsmul_singleton]
  abel

/-- Order-$n$ form of `eccSpectrumMultiset_compl_endStarTree_three` when `4 ≤ n` and
`a + b = n - 4`. -/
theorem eccSpectrumMultiset_compl_treeT3_of_add_eq {n a b : ℕ} (hn : 4 ≤ n) (hab : a + b = n - 4) :
    eccSpectrumMultiset (treeT3 a b)ᶜ =
      {Real.sqrt (((4 * (n : ℝ) + 1) +
          Real.sqrt ((4 * (n : ℝ) + 1) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ))) / 2),
       -Real.sqrt (((4 * (n : ℝ) + 1) +
          Real.sqrt ((4 * (n : ℝ) + 1) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ))) / 2),
       Real.sqrt (((4 * (n : ℝ) + 1) -
          Real.sqrt ((4 * (n : ℝ) + 1) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ))) / 2),
       -Real.sqrt (((4 * (n : ℝ) + 1) -
          Real.sqrt ((4 * (n : ℝ) + 1) ^ 2 - 64 * (a + 1 : ℝ) * (b + 1 : ℝ))) / 2)} +
        Multiset.replicate (n - 4) 0 := by
  have hn_real : (a + b + 4 : ℝ) = (n : ℝ) := by
    have hnat : a + b + 4 = n := by omega
    exact_mod_cast hnat
  rw [treeT3_def, eccSpectrumMultiset_compl_endStarTree_three, hab, treeT3PosRoot1_def,
    treeT3PosRoot2_def, hn_real]

private noncomputable def treeT3SortedEigenvalue (a b : ℕ)
    (i : Fin (Fintype.card (EndStarVertex 3 a b))) : ℝ :=
  if i.1 = 0 then treeT3PosRoot1 a b
  else if i.1 = 1 then treeT3PosRoot2 a b
  else if i.1 + 2 < Fintype.card (EndStarVertex 3 a b) then 0
  else if i.1 + 1 < Fintype.card (EndStarVertex 3 a b) then -treeT3PosRoot2 a b
  else -treeT3PosRoot1 a b

private lemma treeT3SortedEigenvalue_antitone (a b : ℕ) :
    Antitone (treeT3SortedEigenvalue a b) := by
  intro i j hij
  have hcard : Fintype.card (EndStarVertex 3 a b) = 4 + a + b := by rw [card_endStarVertex]
  have hi := i.2; have hj := j.2
  have hr2 := treeT3PosRoot2_pos a b
  have hr12 := treeT3PosRoot2_lt_treeT3PosRoot1 a b
  have hij_val : i.1 ≤ j.1 := hij
  dsimp only [treeT3SortedEigenvalue]
  split_ifs <;> first | linarith | omega

private lemma multiset_map_treeT3SortedEigenvalue (a b : ℕ) :
    Finset.univ.val.map (treeT3SortedEigenvalue a b) =
      {treeT3PosRoot1 a b, -treeT3PosRoot1 a b, treeT3PosRoot2 a b, -treeT3PosRoot2 a b} +
        Multiset.replicate (a + b) 0 := by
  have hcard : Fintype.card (EndStarVertex 3 a b) = a + b + 4 := by
    rw [card_endStarVertex]; omega
  let f : Fin (a + b + 4) → ℝ := fun i ↦
    if i.1 = 0 then treeT3PosRoot1 a b
    else if i.1 = 1 then treeT3PosRoot2 a b
    else if i.1 + 2 < a + b + 4 then 0
    else if i.1 + 1 < a + b + 4 then -treeT3PosRoot2 a b
    else -treeT3PosRoot1 a b
  have hcast :
      Finset.univ.val.map (treeT3SortedEigenvalue a b) =
        (Finset.univ : Finset (Fin (a + b + 4))).val.map f := by
    rw [Fin.univ_val_map, Fin.univ_val_map]
    congr 1
    refine List.ext_getElem (by simp [hcard]) fun k hk1 hk2 ↦ ?_
    simp only [List.getElem_ofFn, treeT3SortedEigenvalue, f]
    simp_rw [hcard]
  rw [hcast]
  let i0 : Fin (a + b + 4) := ⟨0, by omega⟩
  let i1 : Fin (a + b + 4) := ⟨1, by omega⟩
  let il2 : Fin (a + b + 4) := ⟨a + b + 2, by omega⟩
  let il1 : Fin (a + b + 4) := ⟨a + b + 3, by omega⟩
  let mid : Finset (Fin (a + b + 4)) :=
    Finset.univ.filter fun i ↦ 2 ≤ i.1 ∧ i.1 < a + b + 2
  have huniv :
      (Finset.univ : Finset (Fin (a + b + 4))) =
        insert i0 (insert i1 (insert il2 (insert il1 mid))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff, i0, i1, il2, il1, mid]
    have := i.2
    omega
  have hm0 : i0 ∉ insert i1 (insert il2 (insert il1 mid)) := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      i0, i1, il2, il1, mid]
    omega
  have hm1 : i1 ∉ insert il2 (insert il1 mid) := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      i1, il2, il1, mid]
    omega
  have hml2 : il2 ∉ insert il1 mid := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      il2, il1, mid]
    omega
  have hml1 : il1 ∉ mid := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, il1, mid]
    omega
  rw [huniv, Finset.insert_val_of_notMem hm0, Finset.insert_val_of_notMem hm1,
    Finset.insert_val_of_notMem hml2, Finset.insert_val_of_notMem hml1]
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons]
  have hf0 : f i0 = treeT3PosRoot1 a b := by simp [f, i0]
  have hf1 : f i1 = treeT3PosRoot2 a b := by simp [f, i1]
  have hfl2 : f il2 = -treeT3PosRoot2 a b := by simp [f, il2]
  have hfl1 : f il1 = -treeT3PosRoot1 a b := by simp [f, il1]
  have hmid_card : mid.card = a + b := by
    have heq : mid = Finset.image (fun k : Fin (a + b) ↦ (⟨k.1 + 2, by omega⟩ : Fin (a + b + 4)))
        Finset.univ := by
      ext i
      simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      refine ⟨fun ⟨h2, hlt⟩ ↦ ⟨⟨i.1 - 2, by omega⟩, by dsimp; omega⟩, ?_⟩
      rintro ⟨k, hk⟩
      have := k.2; omega
    rw [heq, Finset.card_image_of_injective _
      (fun x y h ↦ Fin.ext (by have := Fin.ext_iff.mp h; dsimp at this; omega)), Finset.card_fin]
  have hmid_map : mid.val.map f = Multiset.replicate (a + b) 0 := by
    rw [Multiset.eq_replicate]
    refine ⟨by rw [Multiset.card_map, ← Finset.card_def, hmid_card], fun x hx ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
    have himem : i ∈ mid := Finset.mem_def.mpr hi
    have hi' : 2 ≤ i.1 ∧ i.1 < a + b + 2 := (Finset.mem_filter.mp himem).2
    have h0 : i.1 ≠ 0 := by omega
    have h1 : i.1 ≠ 1 := by omega
    have h2 : i.1 + 2 < a + b + 4 := by omega
    dsimp only [f]
    simp only [h0, h1, h2, ↓reduceIte]
  rw [hf0, hf1, hfl2, hfl1, hmid_map]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

/-- Exact decreasingly sorted $\mathcal{E}$-eigenvalue tuple of `(endStarTree 3 a b)ᶜ`. -/
theorem eccEigenvalues_compl_endStarTree_three (a b : ℕ) :
    eccEigenvalues (endStarTree 3 a b)ᶜ =
      fun i ↦
        if i.1 = 0 then treeT3PosRoot1 a b
        else if i.1 = 1 then treeT3PosRoot2 a b
        else if i.1 + 2 < Fintype.card (EndStarVertex 3 a b) then 0
        else if i.1 + 1 < Fintype.card (EndStarVertex 3 a b) then -treeT3PosRoot2 a b
        else -treeT3PosRoot1 a b := by
  change eccEigenvalues (endStarTree 3 a b)ᶜ = treeT3SortedEigenvalue a b
  refine eccEigenvalues_eq_of_antitone_of_roots_eq (treeT3SortedEigenvalue_antitone a b) ?_
  rw [← eccSpectrumMultiset_def, eccSpectrumMultiset_compl_endStarTree_three,
    multiset_map_treeT3SortedEigenvalue]

/-- Origin symmetry of the ordered $\mathcal{E}$-eigenvalues of `(endStarTree 3 a b)ᶜ`. -/
theorem eccEigenvalues_compl_endStarTree_three_rev (a b : ℕ)
    (i : Fin (Fintype.card (EndStarVertex 3 a b))) :
    eccEigenvalues (endStarTree 3 a b)ᶜ (Fin.rev i) =
      -eccEigenvalues (endStarTree 3 a b)ᶜ i := by
  have hcard : 4 ≤ Fintype.card (EndStarVertex 3 a b) := by rw [card_endStarVertex]; omega
  have hi := i.2
  rw [eccEigenvalues_compl_endStarTree_three]
  simp only [Fin.val_rev]
  split_ifs <;> first | omega | ring

/-- Exact $\mathcal{E}$-spectral radius of `(endStarTree 3 a b)ᶜ`:
`eccSpectralRadius (endStarTree 3 a b)ᶜ = treeT3PosRoot1 a b`. -/
theorem eccSpectralRadius_compl_endStarTree_three (a b : ℕ) :
    eccSpectralRadius (endStarTree 3 a b)ᶜ = treeT3PosRoot1 a b := by
  rw [eccSpectralRadius_def, eccEigenvalues_compl_endStarTree_three]
  simp

/-- Exact second largest $\mathcal{E}$-eigenvalue of `(endStarTree 3 a b)ᶜ`:
`eccSecondEigenvalue (endStarTree 3 a b)ᶜ = treeT3PosRoot2 a b`. -/
theorem eccSecondEigenvalue_compl_endStarTree_three (a b : ℕ) :
    eccSecondEigenvalue (endStarTree 3 a b)ᶜ = treeT3PosRoot2 a b := by
  rw [eccSecondEigenvalue_def, eccEigenvalues_compl_endStarTree_three]
  simp

/-- Exact least $\mathcal{E}$-eigenvalue of `(endStarTree 3 a b)ᶜ`:
`eccLeastEigenvalue (endStarTree 3 a b)ᶜ = -treeT3PosRoot1 a b`. -/
theorem eccLeastEigenvalue_compl_endStarTree_three (a b : ℕ) :
    eccLeastEigenvalue (endStarTree 3 a b)ᶜ = -treeT3PosRoot1 a b := by
  rw [eccLeastEigenvalue_eq_rev_zero, eccEigenvalues_compl_endStarTree_three_rev,
    ← eccSpectralRadius_def, eccSpectralRadius_compl_endStarTree_three]

/-- Exact $\mathcal{E}$-energy of `(endStarTree 3 a b)ᶜ`:
`eccEnergy (endStarTree 3 a b)ᶜ = 2 * √(4(a + b + 4) + 1 + 8√((a + 1)(b + 1)))`. -/
theorem eccEnergy_compl_endStarTree_three (a b : ℕ) :
    eccEnergy (endStarTree 3 a b)ᶜ =
      2 * Real.sqrt (4 * (a + b + 4 : ℝ) + 1 + 8 * Real.sqrt ((a + 1 : ℝ) * (b + 1 : ℝ))) := by
  rw [eccEnergy_eq_sum_abs_eccSpectrumMultiset, eccSpectrumMultiset_compl_endStarTree_three]
  have hr1 := (treeT3PosRoot1_pos a b).le
  have hr2 := (treeT3PosRoot2_pos a b).le
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_replicate,
    abs_zero, Multiset.sum_replicate, smul_zero, add_zero, abs_neg, abs_of_nonneg hr1,
    abs_of_nonneg hr2]
  have hsum_eq :
      treeT3PosRoot1 a b + (treeT3PosRoot1 a b + (treeT3PosRoot2 a b + treeT3PosRoot2 a b)) =
        2 * (treeT3PosRoot1 a b + treeT3PosRoot2 a b) := by
    ring
  rw [hsum_eq]
  congr 1
  rw [← Real.sqrt_sq (add_nonneg hr1 hr2)]
  congr 1
  have hsq :
      (treeT3PosRoot1 a b + treeT3PosRoot2 a b) ^ 2 =
        (treeT3PosRoot1 a b ^ 2 + treeT3PosRoot2 a b ^ 2) +
          2 * (treeT3PosRoot1 a b * treeT3PosRoot2 a b) := by
    ring
  rw [hsq, sq_treeT3PosRoot1_add_sq_treeT3PosRoot2, treeT3PosRoot1_mul_treeT3PosRoot2]
  ring

/-- **Origin symmetry of $\mathcal{E}$-eigenvalues for all tree complements with $\mathrm{diam}(T)
\ge 3$**: for every finite tree `T` with `3 ≤ T.diam`,
`eccEigenvalues Tᶜ (Fin.rev i) = -eccEigenvalues Tᶜ i`. -/
theorem eccEigenvalues_compl_rev_of_three_le_diam {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 3 ≤ T.diam) (i : Fin (Fintype.card V)) :
    eccEigenvalues Tᶜ (Fin.rev i) = -eccEigenvalues Tᶜ i := by
  classical
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
  · obtain ⟨a, b, -, -, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd3
    let φc : Tᶜ ≃g (endStarTree 3 a b)ᶜ :=
      { toEquiv := φ.toEquiv
        map_rel_iff' := by simp [compl_adj, φ.map_adj_iff, φ.injective.eq_iff] }
    have hcard := Fintype.card_congr φc.toEquiv
    rw [eccEigenvalues_iso φc, Function.comp_apply, Function.comp_apply]
    have hrev : finCongr hcard (Fin.rev i) = Fin.rev (finCongr hcard i) := by
      ext; simp [Fin.rev, hcard]
    rw [hrev, eccEigenvalues_compl_endStarTree_three_rev]
  · rw [eccEigenvalues_compl_eq_two_smul_adjEigenvalues hT hd4, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, hT.isBipartite.adjEigenvalues_rev, mul_neg]

/-- **Universal identity $\xi_n(T^c) = -\xi_1(T^c)$ for complements of trees**: for every finite
tree `T` with `3 ≤ T.diam`, `eccLeastEigenvalue Tᶜ = -eccSpectralRadius Tᶜ`. -/
theorem eccLeastEigenvalue_compl_eq_neg_eccSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {T : SimpleGraph V} (hT : T.IsTree) (hd : 3 ≤ T.diam) :
    eccLeastEigenvalue Tᶜ = -eccSpectralRadius Tᶜ := by
  rw [eccLeastEigenvalue_eq_rev_zero, eccEigenvalues_compl_rev_of_three_le_diam hT hd,
    eccSpectralRadius_def]

end DiamThreeSpectrum

end Papers.arxiv_2301_01708
