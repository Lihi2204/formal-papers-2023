module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soňa Pavlíková, Daniel Ševčovič, Jozef
   Širáň, "Extreme and statistical properties of eigenvalue indices of simple connected graphs",
   arXiv:2306.06860, https://arxiv.org/abs/2306.06860, DOI:
   https://doi.org/10.1016/j.disc.2023.113635. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06860.SmallGraphEnergyCert
public import Papers.arxiv_2306_06860.MaxSpectralPowerSmall
public import PaperLib.Combinatorics.SimpleGraph.Energetic
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic

import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maximal Spectral Power for Small Orders and Hyperenergetic Witnesses (`m ≥ 8`)

Completes Proposition 2(b) (`paper-clean.tex:232-233, 577-609`) on arbitrary finite vertex types:

- Exact spectrum `{5, 1, -1, -1, -1, -1, -2}` and energy `12` of `joinCliqueDisjointK2 3`
  (`K_3 ∨ (K_2 ⊔ K_2)`).
- Sharp upper bound `spectralPower G ≤ 2 * (|V| - 1)` for all simple graphs on `1 ≤ |V| ≤ 7`
  vertices, with equality uniquely at `⊤` for `|V| ≤ 6`, and uniquely at `⊤` or
  `joinCliqueDisjointK2 3` for `|V| = 7`.
- Noncomplete hyperenergetic family `joinCliqueDisjointK2 (m - 4)` for all `m ≥ 8`, showing that no
  complete graph maximizes `spectralPower` for `m ≥ 8`.
- Explicit connected, noncomplete hyperenergetic witnesses for `m = 8, 9, 10` matching Table 2 and
  Figure 5 (`maxPowerGraph8`, `maxPowerGraph9`, and `SimpleGraph.petersenGraphᶜ`).

## Main declarations

- `roots_charpoly_adjMatrix_joinCliqueDisjointK2_three`,
  `adjEigenvalues_joinCliqueDisjointK2_three`: exact spectrum `{5, 1, -1, -1, -1, -1, -2}` of
  `K_3 ∨ (K_2 ⊔ K_2)`.
- `spectralPower_le_two_mul_sub_one_of_le_seven`: `spectralPower G ≤ 2 * (|V| - 1)` for
  `1 ≤ |V| ≤ 7`.
- `spectralPower_eq_two_mul_sub_one_iff_of_le_six`: unique maximizer `⊤` for `1 ≤ |V| ≤ 6`.
- `spectralPower_eq_twelve_iff_of_card_eq_seven`: exact maximizers `⊤` and `K_3 ∨ (K_2 ⊔ K_2)`
  for `|V| = 7`.
- `isHyperenergetic_joinCliqueDisjointK2`,
  `ne_top_of_maximizes_spectralPower_of_eight_le`: noncompleteness of maximizers for all `m ≥ 8`.
- `maxPowerGraph8`, `maxPowerGraph9`, `charpoly_adjMatrix_maxPowerGraph8`,
  `spectralPower_maxPowerGraph8_bounds`, `charpoly_adjMatrix_maxPowerGraph9`,
  `spectralPower_maxPowerGraph9`, `charpoly_adjMatrix_compl_petersenGraph`,
  `spectralPower_compl_petersenGraph`: Figure 5 hyperenergetic graphs on `m = 8, 9, 10` vertices.

## Source correspondence

- `paper-clean.tex:232-233, 577-609`: Proposition 2(b) and Figure 4–5
  / Table 2 extremal spectral power graphs.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial Finset

namespace Papers.arxiv_2306_06860

/-! ### 1. Exact Spectrum of `K_3 ∨ (K_2 ⊔ K_2)` and General-Vertex Proposition 2(b) (`|V| ≤ 7`) -/

section Prop2bSmallOrder

private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hconn : H.Connected) : G.Connected := by
  have : Nonempty V := ⟨e.symm hconn.nonempty.some⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨w⟩ := hconn (e u) (e v)
  have hw : G.Reachable (e.symm (e u)) (e.symm (e v)) := (w.map e.symm.toHom).reachable
  rwa [e.symm_apply_apply, e.symm_apply_apply] at hw

private def iso_compl_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    simp [SimpleGraph.compl_adj, e.map_rel_iff]

private def iso_compl_compl {V : Type*} (G : SimpleGraph V) : G ≃g Gᶜᶜ where
  toEquiv := Equiv.refl V
  map_rel_iff' := by
    intro a b
    simp

private def mapEquivIso {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.map e.toEmbedding where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦ by rw [← e.injective hx, ← e.injective hy]; exact hxy,
      fun hab ↦ ⟨a, b, hab, rfl, rfl⟩⟩

private lemma map_equiv_eq_top_iff {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G.map e.toEmbedding = ⊤ ↔ G = ⊤ := by
  constructor
  · intro htop
    ext a b
    have h1 : (G.map e.toEmbedding).Adj (e a) (e b) ↔
        (⊤ : SimpleGraph W).Adj (e a) (e b) := by
      rw [htop]
    simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply, SimpleGraph.top_adj, ne_eq,
      EmbeddingLike.apply_eq_iff_eq] at h1
    constructor
    · intro hab
      exact h1.mp ⟨a, b, hab, rfl, rfl⟩
    · intro hab
      obtain ⟨x, y, hxy, hx, hy⟩ := h1.mpr hab
      subst hx hy
      exact hxy
  · intro htop
    subst htop
    ext x y
    simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply, SimpleGraph.top_adj, ne_eq]
    exact ⟨fun ⟨a, b, hab, hx, hy⟩ ↦ by subst hx hy; exact fun h ↦ hab (e.injective h),
      fun hxy ↦ ⟨e.symm x, e.symm y, fun h ↦ hxy (by simpa using congrArg e h),
        e.apply_symm_apply x, e.apply_symm_apply y⟩⟩

private lemma adjEigenvalues_eq_of_roots_eq' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin (Fintype.card V) → ℝ)
    (hf : Antitone f) (hroots : (G.adjMatrix ℝ).charpoly.roots = Multiset.map f Finset.univ.val) :
    G.adjEigenvalues = f := by
  rw [G.adjEigenvalues_def]
  have hsort := G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
    show (RCLike.re : ℝ → ℝ) ∘ f = f from rfl, Multiset.coe_sort, List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hf.sortedGE_ofFn)] at hsort
  exact List.ofFn_inj.mp hsort.symm

/-- Exact root multiset `{5, 1, -1, -1, -1, -1, -2}` of `joinCliqueDisjointK2 3`. -/
theorem roots_charpoly_adjMatrix_joinCliqueDisjointK2_three :
    ((joinCliqueDisjointK2 3).adjMatrix ℝ).charpoly.roots =
      {(5 : ℝ), 1} + Multiset.replicate 4 (-1 : ℝ) + {-2} := by
  have hcp : ((joinCliqueDisjointK2 3).adjMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ 4 * (Polynomial.X - 1) *
        ((Polynomial.X - 5) * (Polynomial.X + 2)) := by
    rw [charpoly_adjMatrix_joinCliqueDisjointK2 (by omega) ℝ]
    push_cast
    ring
  have h1 : (Polynomial.X + (1 : ℝ[X])) ^ 4 ≠ 0 :=
    ((Polynomial.monic_X_add_C (1 : ℝ)).pow 4).ne_zero
  have h2 : Polynomial.X - (1 : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have h3 : Polynomial.X - (5 : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 5
  have h4 : Polynomial.X + (2 : ℝ[X]) ≠ 0 := (Polynomial.monic_X_add_C (2 : ℝ)).ne_zero
  rw [hcp, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_mul (mul_ne_zero h3 h4),
    show (Polynomial.X + (1 : ℝ[X])) ^ 4 = (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ 4 by
      simp [sub_neg_eq_add],
    show Polynomial.X - (1 : ℝ[X]) = Polynomial.X - Polynomial.C (1 : ℝ) by simp,
    show Polynomial.X - (5 : ℝ[X]) = Polynomial.X - Polynomial.C (5 : ℝ) by rw [map_ofNat],
    show Polynomial.X + (2 : ℝ[X]) = Polynomial.X - Polynomial.C (-2 : ℝ) by
      rw [map_neg, map_ofNat, sub_neg_eq_add],
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  ac_rfl

/-- Ordered adjacency eigenvalues of `joinCliqueDisjointK2 3` (`K_3 ∨ (K_2 ⊔ K_2)`):
`[5, 1, -1, -1, -1, -1, -2]` (`paper-clean.tex:582, 607`). -/
theorem adjEigenvalues_joinCliqueDisjointK2_three
    (i : Fin (Fintype.card (Fin 3 ⊕ (Fin 2 ⊕ Fin 2)))) :
    (joinCliqueDisjointK2 3).adjEigenvalues i =
      ![(5 : ℝ), 1, -1, -1, -1, -1, -2]
        ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (by decide)⟩ := by
  have hcard : Fintype.card (Fin 3 ⊕ (Fin 2 ⊕ Fin 2)) = 7 := by decide
  let f : Fin (Fintype.card (Fin 3 ⊕ (Fin 2 ⊕ Fin 2))) → ℝ := fun k ↦
    ![(5 : ℝ), 1, -1, -1, -1, -1, -2] ⟨k.1, Nat.lt_of_lt_of_eq k.isLt hcard⟩
  have hf_anti : Antitone f := by
    intro a b hab
    have hfin : (⟨a.1, Nat.lt_of_lt_of_eq a.isLt hcard⟩ : Fin 7) ≤
        ⟨b.1, Nat.lt_of_lt_of_eq b.isLt hcard⟩ := hab
    have hmono : ∀ x y : Fin 7, x ≤ y →
        ![(5 : ℝ), 1, -1, -1, -1, -1, -2] y ≤ ![(5 : ℝ), 1, -1, -1, -1, -1, -2] x := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all <;> norm_num at *
    exact hmono _ _ hfin
  have hroots : ((joinCliqueDisjointK2 3).adjMatrix ℝ).charpoly.roots =
      Multiset.map f Finset.univ.val := by
    rw [roots_charpoly_adjMatrix_joinCliqueDisjointK2_three]
    have hlist : List.ofFn f = [5, 1, -1, -1, -1, -1, -2] := by
      refine List.ext_getElem (by simp [hcard]) fun k hk1 _ ↦ ?_
      rw [List.length_ofFn, hcard] at hk1
      rw [List.getElem_ofFn]
      interval_cases k <;> rfl
    have hsplit : ([5, 1, -1, -1, -1, -1, -2] : List ℝ) =
        [5, 1] ++ List.replicate 4 (-1) ++ [-2] := rfl
    rw [Fin.univ_val_map, hlist, hsplit, ← Multiset.coe_add, ← Multiset.coe_add,
      Multiset.coe_replicate]
    rfl
  exact congrFun (adjEigenvalues_eq_of_roots_eq' _ f hf_anti hroots) i

/-- `spectralPower (joinCliqueDisjointK2 3) = 12`. -/
theorem spectralPower_joinCliqueDisjointK2_three :
    spectralPower (joinCliqueDisjointK2 3) = 12 := by
  rw [spectralPower_eq_energy, energy_joinCliqueDisjointK2_three]

/-- The complete graph `⊤ : SimpleGraph (Fin 7)` is not isomorphic to `joinCliqueDisjointK2 3`. -/
theorem not_nonempty_top_iso_joinCliqueDisjointK2_three :
    ¬ Nonempty ((⊤ : SimpleGraph (Fin 7)) ≃g joinCliqueDisjointK2 3) := by
  rintro ⟨e⟩
  have h1 : (⊤ : SimpleGraph (Fin 7)).Adj (e.symm (.inr (.inl 0))) (e.symm (.inr (.inr 0))) := by
    simp only [SimpleGraph.top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    decide
  have h2 := e.map_rel_iff.mpr h1
  rw [e.apply_symm_apply, e.apply_symm_apply] at h2
  simp at h2

private lemma energy_top_eq_two_mul_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (hm1 : 1 ≤ Fintype.card V) [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).energy = 2 * ((Fintype.card V : ℝ) - 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp hm1
  have h := SimpleGraph.energy_top_of_nonempty (V := V)
  exact (congrArg (fun inst ↦ @SimpleGraph.energy V _ _ ⊤ inst) (Subsingleton.elim _ _)).trans h

private lemma energy_top_fin7_eq_twelve [DecidableRel (⊤ : SimpleGraph (Fin 7)).Adj] :
    (⊤ : SimpleGraph (Fin 7)).energy = 12 := by
  have h := energy_top_eq_two_mul_sub_one (V := Fin 7) (by decide)
  rw [Fintype.card_fin] at h
  rw [h]
  norm_num

private lemma spectralPower_fin7_eq_twelve_iff (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] :
    G.energy ≤ 12 ∧ (G.energy = 12 ↔ G = ⊤ ∨ Nonempty (G ≃g joinCliqueDisjointK2 3)) := by
  classical
  have hle : G.energy ≤ 12 := by
    by_contra hgt
    push Not at hgt
    have hne : G ≠ ⊤ := by
      rintro rfl
      linarith [energy_top_fin7_eq_twelve]
    obtain ⟨h3, h8⟩ := compl_edgeFinset_card_bounds_fin7 G hgt.le hne
    obtain ⟨mask, hmem, ⟨hiso_c⟩⟩ := exists_canonMask_iso_of_edgeFinset_card_le_eight Gᶜ h8
    have hcard_c : (graphOfMask mask).edgeFinset.card = Gᶜ.edgeFinset.card :=
      (SimpleGraph.Iso.card_edgeFinset_eq hiso_c).symm
    have hmem' : mask ∈ canonMasks (graphOfMask mask).edgeFinset.card := hcard_c ▸ hmem
    have hc : Gᶜᶜ ≃g (graphOfMask mask)ᶜ := iso_compl_of_iso hiso_c
    have heq : G.energy = (graphOfMask mask)ᶜ.energy :=
      SimpleGraph.Iso.energy_eq ((iso_compl_compl G).trans hc)
    by_cases hspec : mask = complFourEdgesSpecialMask
    · subst hspec
      have hiso : G ≃g joinCliqueDisjointK2 3 :=
        ((iso_compl_compl G).trans hc).trans compl_graphOfMask_special_iso_joinCliqueDisjointK2.some
      have h12 : G.energy = 12 := by
        rw [SimpleGraph.Iso.energy_eq hiso, energy_joinCliqueDisjointK2_three]
      linarith
    · have hlt := energy_compl_graphOfMask_lt_twelve (hcard_c.symm ▸ h3) (hcard_c.symm ▸ h8)
        hmem' hspec
      linarith
  refine ⟨hle, ⟨fun h12 ↦ ?_, fun hdisj ↦ ?_⟩⟩
  · by_cases htop : G = ⊤
    · exact Or.inl htop
    · right
      obtain ⟨h3, h8⟩ := compl_edgeFinset_card_bounds_fin7 G h12.ge htop
      obtain ⟨mask, hmem, ⟨hiso_c⟩⟩ := exists_canonMask_iso_of_edgeFinset_card_le_eight Gᶜ h8
      have hcard_c : (graphOfMask mask).edgeFinset.card = Gᶜ.edgeFinset.card :=
        (SimpleGraph.Iso.card_edgeFinset_eq hiso_c).symm
      have hmem' : mask ∈ canonMasks (graphOfMask mask).edgeFinset.card := hcard_c ▸ hmem
      have hc : Gᶜᶜ ≃g (graphOfMask mask)ᶜ := iso_compl_of_iso hiso_c
      have heq : G.energy = (graphOfMask mask)ᶜ.energy :=
        SimpleGraph.Iso.energy_eq ((iso_compl_compl G).trans hc)
      by_cases hspec : mask = complFourEdgesSpecialMask
      · subst hspec
        exact ⟨((iso_compl_compl G).trans hc).trans
          compl_graphOfMask_special_iso_joinCliqueDisjointK2.some⟩
      · exfalso
        have hlt := energy_compl_graphOfMask_lt_twelve (hcard_c.symm ▸ h3) (hcard_c.symm ▸ h8)
          hmem' hspec
        linarith
  · rcases hdisj with rfl | he
    · exact energy_top_fin7_eq_twelve
    · obtain ⟨e⟩ := he
      rw [SimpleGraph.Iso.energy_eq e, energy_joinCliqueDisjointK2_three]

/-- **Proposition 2(b) upper bound (`1 ≤ |V| ≤ 7`)**: every finite simple graph `G` on
`1 ≤ |V| ≤ 7` vertices satisfies `spectralPower G ≤ 2 * (|V| - 1)`. -/
theorem spectralPower_le_two_mul_sub_one_of_le_seven {V : Type*} [Fintype V] [DecidableEq V]
    (hm1 : 1 ≤ Fintype.card V) (hm7 : Fintype.card V ≤ 7)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    spectralPower G ≤ 2 * ((Fintype.card V : ℝ) - 1) := by
  classical
  rw [spectralPower_eq_energy]
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  have hiso : G ≃g G' := mapEquivIso G e
  rw [hiso.energy_eq]
  rcases Nat.lt_or_eq_of_le hm7 with hm6 | h7
  · exact energy_le_two_mul_sub_one_of_le_six hm1 (by omega) G'
  · let e7 : Fin (Fintype.card V) ≃ Fin 7 := finCongr h7
    let G7 : SimpleGraph (Fin 7) := G'.map e7.toEmbedding
    have hiso7 : G' ≃g G7 := mapEquivIso G' e7
    rw [hiso7.energy_eq, show 2 * ((Fintype.card V : ℝ) - 1) = 12 by rw [h7]; norm_num]
    exact (spectralPower_fin7_eq_twelve_iff G7).1

/-- **Proposition 2(b) equality characterization (`1 ≤ |V| ≤ 6`)**: on `1 ≤ |V| ≤ 6` vertices,
`spectralPower G = 2 * (|V| - 1)` holds if and only if `G = ⊤`. -/
theorem spectralPower_eq_two_mul_sub_one_iff_of_le_six {V : Type*} [Fintype V] [DecidableEq V]
    (hm1 : 1 ≤ Fintype.card V) (hm6 : Fintype.card V ≤ 6)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    spectralPower G = 2 * ((Fintype.card V : ℝ) - 1) ↔ G = ⊤ := by
  classical
  rw [spectralPower_eq_energy]
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  have hiso : G ≃g G' := mapEquivIso G e
  rw [hiso.energy_eq, energy_eq_two_mul_sub_one_iff_of_le_six hm1 hm6 G']
  exact map_equiv_eq_top_iff G e

/-- **Proposition 2(b) equality characterization (`|V| = 7`)**: on `7` vertices,
`spectralPower G = 12` holds if and only if `G = ⊤` or `G ≃g joinCliqueDisjointK2 3`. -/
theorem spectralPower_eq_twelve_iff_of_card_eq_seven {V : Type*} [Fintype V] [DecidableEq V]
    (h7 : Fintype.card V = 7) (G : SimpleGraph V) [DecidableRel G.Adj] :
    spectralPower G = 12 ↔ G = ⊤ ∨ Nonempty (G ≃g joinCliqueDisjointK2 3) := by
  classical
  rw [spectralPower_eq_energy]
  let e : V ≃ Fin 7 := Fintype.equivFinOfCardEq h7
  let G7 : SimpleGraph (Fin 7) := G.map e.toEmbedding
  have hiso : G ≃g G7 := mapEquivIso G e
  rw [hiso.energy_eq, (spectralPower_fin7_eq_twelve_iff G7).2]
  constructor
  · rintro (htop | hh)
    · exact Or.inl ((map_equiv_eq_top_iff G e).mp htop)
    · obtain ⟨h⟩ := hh
      exact Or.inr ⟨hiso.trans h⟩
  · rintro (htop | hh)
    · exact Or.inl ((map_equiv_eq_top_iff G e).mpr htop)
    · obtain ⟨h⟩ := hh
      exact Or.inr ⟨hiso.symm.trans h⟩

/-- Every maximizing graph for `spectralPower` on `1 ≤ |V| ≤ 7` vertices is connected. -/
theorem connected_of_spectralPower_eq_two_mul_sub_one_of_le_seven
    {V : Type*} [Fintype V] [DecidableEq V] (hm1 : 1 ≤ Fintype.card V) (hm7 : Fintype.card V ≤ 7)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (heq : spectralPower G = 2 * ((Fintype.card V : ℝ) - 1)) : G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp hm1
  rcases Nat.lt_or_eq_of_le hm7 with hm6 | h7
  · rw [spectralPower_eq_two_mul_sub_one_iff_of_le_six hm1 (by omega) G] at heq
    subst heq
    exact SimpleGraph.connected_top
  · have h12 : spectralPower G = 12 := by rw [heq, h7]; norm_num
    rcases (spectralPower_eq_twelve_iff_of_card_eq_seven h7 G).mp h12 with rfl | he
    · exact SimpleGraph.connected_top
    · obtain ⟨e⟩ := he
      exact connected_of_iso e (connected_joinCliqueDisjointK2 (by decide))

end Prop2bSmallOrder

/-! ### 2. Hyperenergetic Family `joinCliqueDisjointK2 (m - 4)` for `m ≥ 8` -/

section Prop2bLargeOrder

/-- For all `4 ≤ a`, `joinCliqueDisjointK2 a` strictly beats `K_{a+4}` in spectral power:
`2 * (a + 3) < (joinCliqueDisjointK2 a).energy`. -/
theorem two_mul_sub_one_lt_energy_joinCliqueDisjointK2 {a : ℕ} (ha : 4 ≤ a) :
    2 * (((a + 4 : ℕ) : ℝ) - 1) < (joinCliqueDisjointK2 a).energy := by
  rw [energy_joinCliqueDisjointK2 (by omega)]
  have ha_r : (4 : ℝ) ≤ a := Nat.cast_le.mpr ha
  have hsq_lt : ((a : ℝ) + 4) ^ 2 < (a : ℝ) ^ 2 + 12 * a + 4 := by nlinarith
  have hsqrt : (a : ℝ) + 4 < Real.sqrt ((a : ℝ) ^ 2 + 12 * a + 4) :=
    Real.lt_sqrt_of_sq_lt hsq_lt
  push_cast
  linarith

/-- For all `4 ≤ a`, `joinCliqueDisjointK2 a` is hyperenergetic (`SimpleGraph.IsHyperenergetic`). -/
theorem isHyperenergetic_joinCliqueDisjointK2 {a : ℕ} (ha : 4 ≤ a) :
    (joinCliqueDisjointK2 a).IsHyperenergetic := by
  have : Nonempty (Fin a ⊕ (Fin 2 ⊕ Fin 2)) := ⟨.inl ⟨0, by omega⟩⟩
  rw [SimpleGraph.isHyperenergetic_iff_of_nonempty, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_sum, Fintype.card_fin]
  exact two_mul_sub_one_lt_energy_joinCliqueDisjointK2 ha

/-- On every finite vertex type `V` with `8 ≤ |V|`, there exists a connected noncomplete graph on
`V` that is hyperenergetic and strictly beats `K_{|V|}` in `spectralPower`. -/
theorem exists_connected_ne_top_hyperenergetic_of_eight_le
    {V : Type*} [Fintype V] [DecidableEq V] (hm8 : 8 ≤ Fintype.card V) :
    ∃ H : SimpleGraph V, H.Connected ∧ H ≠ ⊤ ∧
      ∃ (_ : DecidableRel H.Adj), H.IsHyperenergetic ∧
        2 * ((Fintype.card V : ℝ) - 1) < spectralPower H := by
  classical
  let a := Fintype.card V - 4
  have ha : 4 ≤ a := by omega
  let e : (Fin a ⊕ (Fin 2 ⊕ Fin 2)) ≃ V :=
    Fintype.equivOfCardEq (by simp [a]; omega)
  let H : SimpleGraph V := (joinCliqueDisjointK2 a).map e.toEmbedding
  have hiso : joinCliqueDisjointK2 a ≃g H := mapEquivIso (joinCliqueDisjointK2 a) e
  have hconn : H.Connected := connected_of_iso hiso.symm (connected_joinCliqueDisjointK2 (by omega))
  have hne : H ≠ ⊤ := by
    rw [ne_eq, map_equiv_eq_top_iff]
    exact joinCliqueDisjointK2_ne_top a
  let inst : DecidableRel H.Adj := inferInstance
  have hhyp : H.IsHyperenergetic :=
    (SimpleGraph.Iso.isHyperenergetic_iff hiso).mp (isHyperenergetic_joinCliqueDisjointK2 ha)
  have hgt : 2 * ((Fintype.card V : ℝ) - 1) < spectralPower H := by
    have : Nonempty V := hconn.nonempty
    rw [spectralPower_eq_energy]
    exact (SimpleGraph.isHyperenergetic_iff_of_nonempty H).mp hhyp
  exact ⟨H, hconn, hne, inst, hhyp, hgt⟩

/-- **Proposition 2(b) (`8 ≤ |V|`)**: no complete graph can maximize `spectralPower` among
connected graphs on `8 ≤ |V|` vertices. -/
theorem ne_top_of_maximizes_spectralPower_of_eight_le {V : Type*} [Fintype V] [DecidableEq V]
    (hm8 : 8 ≤ Fintype.card V) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected →
      spectralPower H ≤ spectralPower G) :
    G ≠ ⊤ := by
  obtain ⟨H, hconn, _, inst, _, hgt⟩ :=
    exists_connected_ne_top_hyperenergetic_of_eight_le hm8 (V := V)
  rintro rfl
  have htop : spectralPower (⊤ : SimpleGraph V) = 2 * ((Fintype.card V : ℝ) - 1) := by
    rw [spectralPower_eq_energy]
    exact energy_top_eq_two_mul_sub_one (by omega)
  have hle := @hmax H inst hconn
  linarith

end Prop2bLargeOrder

/-! ### 3. Integer Similarity Helper and Figure 5 Maximizers (`m = 8, 9, 10`) -/

section Figure5Witnesses

private def listMatGet (rows : List (List ℤ)) (i j : ℕ) : ℤ :=
  (rows.getD i []).getD j 0

private def listMatToInt {n : ℕ} (rows : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ listMatGet rows i.1 j.1

private lemma charpoly_eq_of_int_sim {n : ℕ} (A P Q B : Matrix (Fin n) (Fin n) ℤ) (s : ℤ)
    (hs : s ≠ 0) (hPQ : P * Q = s • 1) (hsim : Q * A * P = s • B) :
    (A.map (Int.castRingHom ℝ)).charpoly = (B.map (Int.castRingHom ℝ)).charpoly := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  have hf_map_mul : ∀ M N : Matrix (Fin n) (Fin n) ℤ, (M * N).map f = M.map f * N.map f := by
    intro M N
    ext i j
    simp [Matrix.mul_apply]
  have hf_map_smul : ∀ (c : ℤ) (M : Matrix (Fin n) (Fin n) ℤ),
      (c • M).map f = (c : ℝ) • M.map f := by
    intro c M
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, smul_eq_mul]
    simp [f]
  have hf_map_one : (1 : Matrix (Fin n) (Fin n) ℤ).map f = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [h, f, Matrix.one_apply]
  have hs_ne : (s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hs
  let Q' : Matrix (Fin n) (Fin n) ℝ := (s : ℝ)⁻¹ • Q.map f
  have hPQ' : P.map f * Q' = 1 := by
    dsimp [Q']
    rw [Matrix.mul_smul, ← hf_map_mul, hPQ, hf_map_smul, hf_map_one, smul_smul,
      inv_mul_cancel₀ hs_ne, one_smul]
  have hsim' : Q' * A.map f * P.map f = B.map f := by
    dsimp [Q']
    rw [Matrix.smul_mul, Matrix.smul_mul, ← hf_map_mul, ← hf_map_mul, hsim, hf_map_smul,
      smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
  rw [← hsim', Matrix.charpoly_mul_comm (Q' * A.map f) (P.map f), ← Matrix.mul_assoc, hPQ',
    Matrix.one_mul]

private lemma ivt_root_Ioo {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (hfa : f a < 0 ∧ 0 < f b ∨ 0 < f a ∧ f b < 0) :
    ∃ x ∈ Set.Ioo a b, f x = 0 := by
  rcases hfa with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab.le hf.continuousOn ⟨ha.le, hb.le⟩
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩, hfx⟩
  · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab.le hf.continuousOn ⟨hb.le, ha.le⟩
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩, hfx⟩

private lemma adjMatrix_real_eq_map_int {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Matrix V V ℤ) (hA : ∀ i j, A i j = if G.Adj i j then 1 else 0) :
    G.adjMatrix ℝ = A.map (Int.castRingHom ℝ) := by
  classical
  ext i j
  rw [Matrix.map_apply, SimpleGraph.adjMatrix_apply, hA i j]
  split_ifs <;> simp

private lemma charpoly_fromBlocks_zero₁₂_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A 0 C D).charpoly = A.charpoly * D.charpoly := by
  rw [Matrix.charpoly, Matrix.charpoly, Matrix.charpoly]
  have hcm : (Matrix.fromBlocks A 0 C D).charmatrix =
      Matrix.fromBlocks A.charmatrix 0 (-C.map Polynomial.C) D.charmatrix := by
    ext (i | i) (j | j) <;> simp [Matrix.charmatrix, Matrix.diagonal_apply]
  rw [hcm, Matrix.det_fromBlocks_zero₁₂]

private def minorDet3 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (c0 c1 c2 : Fin 4) : R :=
  M 1 c0 * (M 2 c1 * M 3 c2 - M 2 c2 * M 3 c1) -
    M 1 c1 * (M 2 c0 * M 3 c2 - M 2 c2 * M 3 c0) +
    M 1 c2 * (M 2 c0 * M 3 c1 - M 2 c1 * M 3 c0)

private lemma det_fin_four_expand {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det = M 0 0 * minorDet3 M 1 2 3 - M 0 1 * minorDet3 M 0 2 3 +
      M 0 2 * minorDet3 M 0 1 3 - M 0 3 * minorDet3 M 0 1 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hsa0 : (0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧
      (0 : Fin 4).succAbove 2 = 3 := by decide
  have hsa1 : (1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧
      (1 : Fin 4).succAbove 2 = 3 := by decide
  have hsa2 : (2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧
      (2 : Fin 4).succAbove 2 = 3 := by decide
  have hsa3 : (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧
      (3 : Fin 4).succAbove 2 = 2 := by decide
  have h0 : (M.submatrix Fin.succ (0 : Fin 4).succAbove).det = minorDet3 M 1 2 3 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, hsa0.1, hsa0.2.1, hsa0.2.2, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = 3 from rfl, minorDet3]
    ring
  have h1 : (M.submatrix Fin.succ (1 : Fin 4).succAbove).det = minorDet3 M 0 2 3 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, hsa1.1, hsa1.2.1, hsa1.2.2, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = 3 from rfl, minorDet3]
    ring
  have h2 : (M.submatrix Fin.succ (2 : Fin 4).succAbove).det = minorDet3 M 0 1 3 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, hsa2.1, hsa2.2.1, hsa2.2.2, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = 3 from rfl, minorDet3]
    ring
  have h3 : (M.submatrix Fin.succ (3 : Fin 4).succAbove).det = minorDet3 M 0 1 2 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, hsa3.1, hsa3.2.1, hsa3.2.2, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = 3 from rfl, minorDet3]
    ring
  rw [h0, h1, h2, h3]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one, neg_mul,
    show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
  ring

private lemma charmatrix_apply_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    M.charmatrix i j = (if i = j then Polynomial.X else 0) - Polynomial.C (M i j) := by
  by_cases h : i = j
  · subst h; simp [Matrix.charmatrix_apply_eq]
  · simp [Matrix.charmatrix_apply_ne, h]

/-! #### 3.1. Figure 5 Maximizer on `m = 8` Vertices (`Λ^{pow} ≈ 14.3253`) -/

private def rowsA8 : List (List ℤ) := [
  [0, 1, 1, 1, 1, 1, 0, 0],
  [1, 0, 1, 1, 1, 1, 0, 0],
  [1, 1, 0, 0, 1, 1, 1, 0],
  [1, 1, 0, 0, 1, 1, 0, 1],
  [1, 1, 1, 1, 0, 1, 1, 1],
  [1, 1, 1, 1, 1, 0, 1, 1],
  [0, 0, 1, 0, 1, 1, 0, 1],
  [0, 0, 0, 1, 1, 1, 1, 0]
]

private def rowsP8 : List (List ℤ) := [
  [1, 0, 0, 0, 1, 0, 0, 0],
  [-1, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 1, 0, 0, 1, 0, 0],
  [0, 0, -1, 0, 0, 1, 0, 0],
  [0, 1, 0, 0, 0, 0, 1, 0],
  [0, -1, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 1, 0, 0, 0, 1],
  [0, 0, 0, -1, 0, 0, 0, 1]
]

private def rowsQ8 : List (List ℤ) := [
  [1, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, -1, 0, 0],
  [0, 0, 1, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, -1],
  [1, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1]
]

private def rowsB8 : List (List ℤ) := [
  [-1, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 1, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 2, 2, 0],
  [0, 0, 0, 0, 2, 0, 2, 1],
  [0, 0, 0, 0, 2, 2, 1, 2],
  [0, 0, 0, 0, 0, 1, 2, 1]
]

/-- Noncomplete hyperenergetic `8`-vertex graph maximizing `spectralPower` in Figure 5
(`fig-graf-maxLambdaPower-8-9-10`, `paper-clean.tex:232, 592-607`) with `21` edges and universal
vertices `{4, 5}`. -/
def maxPowerGraph8 : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ s(u.1, v.1) ∉
    ([s(0, 6), s(0, 7), s(1, 6), s(1, 7), s(2, 3), s(2, 7), s(3, 6)] : List (Sym2 ℕ))
  symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, by rw [Sym2.eq_swap (a := v.1) (b := u.1)]; exact h⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Decidable adjacency instance for `maxPowerGraph8`. -/
instance instDecidableRelMaxPowerGraph8Adj : DecidableRel maxPowerGraph8.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ s(u.1, v.1) ∉
    ([s(0, 6), s(0, 7), s(1, 6), s(1, 7), s(2, 3), s(2, 7), s(3, 6)] : List (Sym2 ℕ))))

/-- `maxPowerGraph8` is connected (`vertex 4` is universal). -/
theorem connected_maxPowerGraph8 : maxPowerGraph8.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ x : Fin 8, maxPowerGraph8.Reachable 4 x := fun x ↦ by
    by_cases hx : x = 4
    · subst hx; exact SimpleGraph.Reachable.refl 4
    · exact SimpleGraph.Adj.reachable (by revert x hx; decide)
  exact (hreach u).symm.trans (hreach v)

/-- `maxPowerGraph8` is noncomplete (`0` and `6` are not adjacent). -/
theorem maxPowerGraph8_ne_top : maxPowerGraph8 ≠ ⊤ := by
  intro h
  have h1 : ¬ maxPowerGraph8.Adj 0 6 := by decide
  exact h1 (h ▸ (by simp : (⊤ : SimpleGraph (Fin 8)).Adj 0 6))

private lemma sim_int_maxPowerGraph8 :
    let A := listMatToInt (n := 8) rowsA8
    let P := listMatToInt (n := 8) rowsP8
    let Q := listMatToInt (n := 8) rowsQ8
    let B := listMatToInt (n := 8) rowsB8
    P * Q = (2 : ℤ) • 1 ∧ Q * A * P = (2 : ℤ) • B := by
  decide

private def equivFin8Block : Fin 2 ⊕ (Fin 2 ⊕ Fin 4) ≃ Fin 8 where
  toFun
    | .inl i => ⟨i.1, by omega⟩
    | .inr (.inl i) => ⟨2 + i.1, by omega⟩
    | .inr (.inr i) => ⟨4 + i.1, by omega⟩
  invFun k :=
    if h2 : k.1 < 2 then .inl ⟨k.1, h2⟩
    else if h4 : k.1 < 4 then .inr (.inl ⟨k.1 - 2, by omega⟩)
    else .inr (.inr ⟨k.1 - 4, by omega⟩)
  left_inv x := by
    rcases x with i | (i | i) <;> fin_cases i <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

/-- Exact characteristic polynomial of `maxPowerGraph8`:
`(X + 1) ^ 2 * (X ^ 2 + X - 1) * (X ^ 4 - 3 * X ^ 3 - 14 * X ^ 2 + X + 19)`. -/
theorem charpoly_adjMatrix_maxPowerGraph8 :
    (maxPowerGraph8.adjMatrix ℝ).charpoly =
      (Polynomial.X + 1) ^ 2 * (Polynomial.X ^ 2 + Polynomial.X - 1) *
        (Polynomial.X ^ 4 - 3 * Polynomial.X ^ 3 - 14 * Polynomial.X ^ 2 + Polynomial.X + 19) := by
  have hA : ∀ i j : Fin 8,
      listMatToInt (n := 8) rowsA8 i j = if maxPowerGraph8.Adj i j then 1 else 0 := by
    intro i j
    dsimp [listMatToInt]
    revert i j
    decide
  rw [adjMatrix_real_eq_map_int maxPowerGraph8 (listMatToInt rowsA8) hA]
  obtain ⟨hPQ, hsim⟩ := sim_int_maxPowerGraph8
  rw [charpoly_eq_of_int_sim (listMatToInt rowsA8) (listMatToInt rowsP8)
    (listMatToInt rowsQ8) (listMatToInt rowsB8) 2 (by decide) hPQ hsim]
  let B8 := (listMatToInt (n := 8) rowsB8).map (Int.castRingHom ℝ)
  let D2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ ↦ (-1 : ℝ))
  let M2 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ (listMatGet [[0, 1], [1, -1]] i.1 j.1 : ℝ)
  let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ (listMatGet [[1, 2, 2, 0], [2, 0, 2, 1], [2, 2, 1, 2], [0, 1, 2, 1]]
      i.1 j.1 : ℝ)
  have hre : Matrix.reindex equivFin8Block.symm equivFin8Block.symm B8 =
      Matrix.fromBlocks D2 0 0 (Matrix.fromBlocks M2 0 0 M4) := by
    ext x y
    rcases x with i | (i | i) <;> rcases y with j | (j | j) <;>
      fin_cases i <;> fin_cases j <;>
      simp [B8, D2, M2, M4, equivFin8Block, listMatToInt, listMatGet, rowsB8]
  rw [← Matrix.charpoly_reindex equivFin8Block.symm B8, hre,
    charpoly_fromBlocks_zero₁₂_eq, charpoly_fromBlocks_zero₁₂_eq]
  have hD2 : D2.charpoly = (Polynomial.X + 1) ^ 2 := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp [sub_neg_eq_add, sq]
  have hM2 : M2.charpoly = Polynomial.X ^ 2 + Polynomial.X - 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [charmatrix_apply_real, M2, Matrix.of_apply, listMatGet]
    norm_num
    ring
  have hM4 : M4.charpoly =
      Polynomial.X ^ 4 - 3 * Polynomial.X ^ 3 - 14 * Polynomial.X ^ 2 + Polynomial.X + 19 := by
    rw [Matrix.charpoly, det_fin_four_expand]
    simp only [minorDet3, charmatrix_apply_real, M4, Matrix.of_apply, listMatGet]
    norm_num
    simp only [map_ofNat]
    ring
  rw [hD2, hM2, hM4, mul_assoc]

/-- Tight rational bounds matching Table 2 (`max(Λ^{pow}) = 14.3253`) and hyperenergeticity for
`maxPowerGraph8`: `14.325 < spectralPower maxPowerGraph8 < 14.326` and `14 < spectralPower`. -/
theorem spectralPower_maxPowerGraph8_bounds :
    (14.325 : ℝ) < spectralPower maxPowerGraph8 ∧
      spectralPower maxPowerGraph8 < (14.326 : ℝ) ∧
      maxPowerGraph8.IsHyperenergetic := by
  let f2 : ℝ[X] := Polynomial.X ^ 2 + Polynomial.X - 1
  let f4 : ℝ[X] := Polynomial.X ^ 4 - 3 * Polynomial.X ^ 3 - 14 * Polynomial.X ^ 2 +
    Polynomial.X + 19
  have hf2_fac : f2 = (Polynomial.X - Polynomial.C ((-1 + Real.sqrt 5) / 2)) *
      (Polynomial.X - Polynomial.C ((-1 - Real.sqrt 5) / 2)) := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h1 : ((-1 + Real.sqrt 5) / 2) + ((-1 - Real.sqrt 5) / 2) = -1 := by ring
    have h2 : ((-1 + Real.sqrt 5) / 2) * ((-1 - Real.sqrt 5) / 2) = -1 := by
      rw [show ((-1 + Real.sqrt 5) / 2) * ((-1 - Real.sqrt 5) / 2) =
        (1 - Real.sqrt 5 ^ 2) / 4 by ring, h5]
      norm_num
    calc f2 = Polynomial.X ^ 2 - (Polynomial.C ((-1 + Real.sqrt 5) / 2) +
            Polynomial.C ((-1 - Real.sqrt 5) / 2)) * Polynomial.X +
            Polynomial.C ((-1 + Real.sqrt 5) / 2) * Polynomial.C ((-1 - Real.sqrt 5) / 2) := by
          rw [← map_add, ← map_mul, h1, h2]
          simp [f2]
          ring
      _ = _ := by ring
  have hf4_monic : f4.Monic := by
    rw [show f4 = Polynomial.X ^ 4 + (-3 * Polynomial.X ^ 3 - 14 * Polynomial.X ^ 2 +
        Polynomial.X + 19) by dsimp [f4]; ring]
    exact (Polynomial.monic_X_pow 4).add_of_left (by compute_degree!)
  have hf4_deg : f4.natDegree = 4 := by dsimp [f4]; compute_degree!
  have hf4_eval : ∀ x : ℝ, f4.eval x = x ^ 4 - 3 * x ^ 3 - 14 * x ^ 2 + x + 19 := fun x ↦ by
    dsimp [f4]; simp
  have hf4_cont : Continuous fun x : ℝ ↦ f4.eval x := f4.continuous
  obtain ⟨r1, hr1_ioo, hr1_ev⟩ := @ivt_root_Ioo _ hf4_cont (-1.8654) (-1.8653) (by norm_num)
    (Or.inr ⟨by rw [hf4_eval]; norm_num, by rw [hf4_eval]; norm_num⟩)
  obtain ⟨r2, hr2_ioo, hr2_ev⟩ := @ivt_root_Ioo _ hf4_cont (-1.6793) (-1.6792) (by norm_num)
    (Or.inl ⟨by rw [hf4_eval]; norm_num, by rw [hf4_eval]; norm_num⟩)
  obtain ⟨r3, hr3_ioo, hr3_ev⟩ := @ivt_root_Ioo _ hf4_cont 1.1176 1.1177 (by norm_num)
    (Or.inr ⟨by rw [hf4_eval]; norm_num, by rw [hf4_eval]; norm_num⟩)
  obtain ⟨r4, hr4_ioo, hr4_ev⟩ := @ivt_root_Ioo _ hf4_cont 5.4269 5.4270 (by norm_num)
    (Or.inl ⟨by rw [hf4_eval]; norm_num, by rw [hf4_eval]; norm_num⟩)
  have hf4_ne : f4 ≠ 0 := hf4_monic.ne_zero
  have hroots_sub : ({r1, r2, r3, r4} : Multiset ℝ) ≤ f4.roots := by
    refine (Multiset.le_iff_subset ?_).mpr fun x hx ↦ ?_
    · have h12 : r1 ≠ r2 := by linarith [hr1_ioo.2, hr2_ioo.1]
      have h13 : r1 ≠ r3 := by linarith [hr1_ioo.2, hr3_ioo.1]
      have h14 : r1 ≠ r4 := by linarith [hr1_ioo.2, hr4_ioo.1]
      have h23 : r2 ≠ r3 := by linarith [hr2_ioo.2, hr3_ioo.1]
      have h24 : r2 ≠ r4 := by linarith [hr2_ioo.2, hr4_ioo.1]
      have h34 : r3 ≠ r4 := by linarith [hr3_ioo.2, hr4_ioo.1]
      simp [h12, h13, h14, h23, h24, h34]
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact (Polynomial.mem_roots hf4_ne).mpr ‹_›
  have hf4_roots : f4.roots = {r1, r2, r3, r4} :=
    (Multiset.eq_of_le_of_card_le hroots_sub ((Polynomial.card_roots' f4).trans_eq
      (by rw [hf4_deg]; simp))).symm
  have hp1 : (Polynomial.X + (1 : ℝ[X])) ^ 2 ≠ 0 :=
    ((Polynomial.monic_X_add_C (1 : ℝ)).pow 2).ne_zero
  have hf2_ne : f2 ≠ 0 := by
    rw [hf2_fac]
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have hcp_eq : (maxPowerGraph8.adjMatrix ℝ).charpoly =
      ((Polynomial.X + 1) ^ 2 * f2) * f4 := charpoly_adjMatrix_maxPowerGraph8
  have hE : spectralPower maxPowerGraph8 =
      2 + Real.sqrt 5 + (|r1| + |r2| + |r3| + |r4|) := by
    rw [spectralPower_eq_energy, maxPowerGraph8.energy_eq_charpolyEnergy,
      Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul (mul_ne_zero hp1 hf2_ne) hf4_ne hcp_eq,
      Matrix.sum_abs_roots_mul hp1 hf2_ne]
    have h1sum : ((((Polynomial.X + (1 : ℝ[X])) ^ 2).roots).map abs).sum = 2 := by
      simpa [map_one] using Matrix.sum_map_abs_roots_X_add_C_pow (1 : ℝ) 2
    have hs5_gt : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h2sum : (f2.roots.map abs).sum = Real.sqrt 5 := by
      rw [hf2_fac, Polynomial.roots_mul
          (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton]
      rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
      ring
    have h4sum : (f4.roots.map abs).sum = |r1| + |r2| + |r3| + |r4| := by
      rw [hf4_roots]
      simp [Multiset.insert_eq_cons, add_assoc]
    rw [h1sum, h2sum, h4sum]
  have hr1_abs : 1.8653 < |r1| ∧ |r1| < 1.8654 := by
    rw [abs_of_neg (by linarith [hr1_ioo.2])]; constructor <;> linarith [hr1_ioo.1, hr1_ioo.2]
  have hr2_abs : 1.6792 < |r2| ∧ |r2| < 1.6793 := by
    rw [abs_of_neg (by linarith [hr2_ioo.2])]; constructor <;> linarith [hr2_ioo.1, hr2_ioo.2]
  have hr3_abs : 1.1176 < |r3| ∧ |r3| < 1.1177 := by
    rw [abs_of_pos (by linarith [hr3_ioo.1])]; constructor <;> linarith [hr3_ioo.1, hr3_ioo.2]
  have hr4_abs : 5.4269 < |r4| ∧ |r4| < 5.4270 := by
    rw [abs_of_pos (by linarith [hr4_ioo.1])]; constructor <;> linarith [hr4_ioo.1, hr4_ioo.2]
  have h5_lo : (2.2360 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h5_hi : Real.sqrt 5 < (2.2361 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlo : (14.325 : ℝ) < spectralPower maxPowerGraph8 := by rw [hE]; linarith
  have hhi : spectralPower maxPowerGraph8 < (14.326 : ℝ) := by rw [hE]; linarith
  have h14 : (14 : ℝ) < maxPowerGraph8.energy := by
    rw [← spectralPower_eq_energy]
    linarith
  have hhyp : maxPowerGraph8.IsHyperenergetic := by
    rw [SimpleGraph.isHyperenergetic_iff_of_nonempty, Fintype.card_fin]
    norm_num
    exact h14
  exact ⟨hlo, hhi, hhyp⟩

/-! #### 3.2. Figure 5 Maximizer on `m = 9` Vertices (`Λ^{pow} = 5 + 4√2 + √41 ≈ 17.0600`) -/

private def rowsA9 : List (List ℤ) := [
  [0, 1, 1, 1, 1, 0, 0, 0, 0],
  [1, 0, 0, 1, 1, 1, 1, 0, 0],
  [1, 0, 0, 1, 1, 0, 0, 1, 1],
  [1, 1, 1, 0, 0, 1, 0, 1, 0],
  [1, 1, 1, 0, 0, 0, 1, 0, 1],
  [0, 1, 0, 1, 0, 0, 1, 1, 0],
  [0, 1, 0, 0, 1, 1, 0, 1, 1],
  [0, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 0, 1, 0, 1, 0, 1, 1, 0]
]

private def rowsP9 : List (List ℤ) := [
  [0, 0, 0, 0, 0, 1, 0, 0, 0],
  [1, 1, 0, 1, 0, 0, 1, 0, 0],
  [1, -1, 0, -1, 0, 0, 1, 0, 0],
  [-1, 1, 0, -1, 0, 0, 1, 0, 0],
  [-1, -1, 0, 1, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 1],
  [0, 0, 0, 0, -1, 0, 0, 0, 1],
  [0, 0, -1, 0, 0, 0, 0, 1, 0]
]

private def rowsQ9 : List (List ℤ) := [
  [0, 1, 1, -1, -1, 0, 0, 0, 0],
  [0, 1, -1, 1, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 2, 0, 0, -2],
  [0, 1, -1, -1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 2, -2, 0],
  [4, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 1, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 2, 0, 0, 2],
  [0, 0, 0, 0, 0, 0, 2, 2, 0]
]

private def rowsB9 : List (List ℤ) := [
  [-2, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 2, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 2, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 4, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 1, 1],
  [0, 0, 0, 0, 0, 0, 2, 0, 2],
  [0, 0, 0, 0, 0, 0, 2, 2, 1]
]

/-- Noncomplete hyperenergetic `9`-vertex graph maximizing `spectralPower` in Figure 5
(`fig-graf-maxLambdaPower-8-9-10`, `paper-clean.tex:232, 594-607`) with `21` edges. -/
def maxPowerGraph9 : SimpleGraph (Fin 9) where
  Adj u v := u ≠ v ∧ s(u.1, v.1) ∈
    ([s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 3), s(1, 4), s(1, 5), s(1, 6),
      s(2, 3), s(2, 4), s(2, 7), s(2, 8), s(3, 5), s(3, 7), s(4, 6), s(4, 8),
      s(5, 6), s(5, 7), s(6, 7), s(6, 8), s(7, 8)] : List (Sym2 ℕ))
  symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, by rw [Sym2.eq_swap (a := v.1) (b := u.1)]; exact h⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Decidable adjacency instance for `maxPowerGraph9`. -/
instance instDecidableRelMaxPowerGraph9Adj : DecidableRel maxPowerGraph9.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ s(u.1, v.1) ∈
    ([s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 3), s(1, 4), s(1, 5), s(1, 6),
      s(2, 3), s(2, 4), s(2, 7), s(2, 8), s(3, 5), s(3, 7), s(4, 6), s(4, 8),
      s(5, 6), s(5, 7), s(6, 7), s(6, 8), s(7, 8)] : List (Sym2 ℕ))))

/-- `maxPowerGraph9` is connected (`0 → 1 → {5,6}`, `0 → 2 → {7,8}`). -/
theorem connected_maxPowerGraph9 : maxPowerGraph9.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ x : Fin 9, maxPowerGraph9.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide : maxPowerGraph9.Adj 0 1)
    · exact SimpleGraph.Adj.reachable (by decide : maxPowerGraph9.Adj 0 2)
    · exact SimpleGraph.Adj.reachable (by decide : maxPowerGraph9.Adj 0 3)
    · exact SimpleGraph.Adj.reachable (by decide : maxPowerGraph9.Adj 0 4)
    · exact (SimpleGraph.Adj.reachable (by decide : maxPowerGraph9.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : maxPowerGraph9.Adj 1 5))
    · exact (SimpleGraph.Adj.reachable (by decide : maxPowerGraph9.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : maxPowerGraph9.Adj 1 6))
    · exact (SimpleGraph.Adj.reachable (by decide : maxPowerGraph9.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide : maxPowerGraph9.Adj 2 7))
    · exact (SimpleGraph.Adj.reachable (by decide : maxPowerGraph9.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide : maxPowerGraph9.Adj 2 8))
  exact (hreach u).symm.trans (hreach v)

/-- `maxPowerGraph9` is noncomplete (`0` and `5` are not adjacent). -/
theorem maxPowerGraph9_ne_top : maxPowerGraph9 ≠ ⊤ := by
  intro h
  have h1 : ¬ maxPowerGraph9.Adj 0 5 := by decide
  exact h1 (h ▸ (by simp : (⊤ : SimpleGraph (Fin 9)).Adj 0 5))

private lemma sim_int_maxPowerGraph9 :
    let A := listMatToInt (n := 9) rowsA9
    let P := listMatToInt (n := 9) rowsP9
    let Q := listMatToInt (n := 9) rowsQ9
    let B := listMatToInt (n := 9) rowsB9
    P * Q = (4 : ℤ) • 1 ∧ Q * A * P = (4 : ℤ) • B := by
  decide

private def equivFin9Block : (Fin 1 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 4) ≃ Fin 9 where
  toFun
    | .inl (.inl _) => 0
    | .inl (.inr i) => ⟨1 + i.1, by omega⟩
    | .inr (.inl i) => ⟨3 + i.1, by omega⟩
    | .inr (.inr i) => ⟨5 + i.1, by omega⟩
  invFun k :=
    if h0 : k.1 = 0 then .inl (.inl 0)
    else if h3 : k.1 < 3 then .inl (.inr ⟨k.1 - 1, by omega⟩)
    else if h5 : k.1 < 5 then .inr (.inl ⟨k.1 - 3, by omega⟩)
    else .inr (.inr ⟨k.1 - 5, by omega⟩)
  left_inv x := by
    rcases x with (i | i) | (i | i) <;> fin_cases i <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

/-- Exact characteristic polynomial of `maxPowerGraph9`:
`(X - 1) * (X + 2) ^ 2 * (X ^ 2 - 2) ^ 2 * (X ^ 2 - 3 * X - 8)`. -/
theorem charpoly_adjMatrix_maxPowerGraph9 :
    (maxPowerGraph9.adjMatrix ℝ).charpoly =
      (Polynomial.X - 1) * (Polynomial.X + 2) ^ 2 * (Polynomial.X ^ 2 - 2) ^ 2 *
        (Polynomial.X ^ 2 - 3 * Polynomial.X - 8) := by
  have hA : ∀ i j : Fin 9,
      listMatToInt (n := 9) rowsA9 i j = if maxPowerGraph9.Adj i j then 1 else 0 := by
    intro i j
    dsimp [listMatToInt]
    revert i j
    decide
  rw [adjMatrix_real_eq_map_int maxPowerGraph9 (listMatToInt rowsA9) hA]
  obtain ⟨hPQ, hsim⟩ := sim_int_maxPowerGraph9
  rw [charpoly_eq_of_int_sim (listMatToInt rowsA9) (listMatToInt rowsP9)
    (listMatToInt rowsQ9) (listMatToInt rowsB9) 4 (by decide) hPQ hsim]
  let B9 := (listMatToInt (n := 9) rowsB9).map (Int.castRingHom ℝ)
  let M1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ (-2 : ℝ))
  let M2a : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ (listMatGet [[0, 1], [2, 0]] i.1 j.1 : ℝ)
  let M2b : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ (listMatGet [[0, 1], [2, -1]] i.1 j.1 : ℝ)
  let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ (listMatGet [[0, 4, 0, 0], [1, 2, 1, 1], [0, 2, 0, 2], [0, 2, 2, 1]]
      i.1 j.1 : ℝ)
  have hre : Matrix.reindex equivFin9Block.symm equivFin9Block.symm B9 =
      Matrix.fromBlocks (Matrix.fromBlocks M1 0 0 M2a) 0 0 (Matrix.fromBlocks M2b 0 0 M4) := by
    ext x y
    rcases x with (i | i) | (i | i) <;> rcases y with (j | j) | (j | j) <;>
      fin_cases i <;> fin_cases j <;>
      simp [B9, M1, M2a, M2b, M4, equivFin9Block, listMatToInt, listMatGet, rowsB9]
  rw [← Matrix.charpoly_reindex equivFin9Block.symm B9, hre,
    charpoly_fromBlocks_zero₁₂_eq, charpoly_fromBlocks_zero₁₂_eq,
    charpoly_fromBlocks_zero₁₂_eq]
  have hM1 : M1.charpoly = Polynomial.X + 2 := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_one]
    simp [sub_neg_eq_add, map_ofNat]
  have hM2a : M2a.charpoly = Polynomial.X ^ 2 - 2 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [charmatrix_apply_real, M2a, Matrix.of_apply, listMatGet]
    norm_num
    simp only [map_ofNat]
    ring
  have hM2b : M2b.charpoly = Polynomial.X ^ 2 + Polynomial.X - 2 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [charmatrix_apply_real, M2b, Matrix.of_apply, listMatGet]
    norm_num
    simp only [map_ofNat]
    ring
  have hM4 : M4.charpoly = (Polynomial.X ^ 2 - 2) * (Polynomial.X ^ 2 - 3 * Polynomial.X - 8) := by
    rw [Matrix.charpoly, det_fin_four_expand]
    simp only [minorDet3, charmatrix_apply_real, M4, Matrix.of_apply, listMatGet]
    norm_num
    simp only [map_ofNat]
    ring
  rw [hM1, hM2a, hM2b, hM4]
  ring

/-- Exact spectral power of `maxPowerGraph9`:
`spectralPower maxPowerGraph9 = 5 + 4 * √2 + √41`. -/
theorem spectralPower_maxPowerGraph9 :
    spectralPower maxPowerGraph9 = 5 + 4 * Real.sqrt 2 + Real.sqrt 41 := by
  let q1 : ℝ[X] := (Polynomial.X - 1) * (Polynomial.X + 2) ^ 2
  let q2 : ℝ[X] := (Polynomial.X ^ 2 - 2) ^ 2
  let q3 : ℝ[X] := Polynomial.X ^ 2 - 3 * Polynomial.X - 8
  have hq2_fac : q2 = ((Polynomial.X - Polynomial.C (Real.sqrt 2)) *
      (Polynomial.X + Polynomial.C (Real.sqrt 2))) ^ 2 := by
    have h2 : Polynomial.C (Real.sqrt 2) ^ 2 = (2 : ℝ[X]) := by
      rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
    have hid : Polynomial.X ^ 2 - (2 : ℝ[X]) =
        (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
          (Polynomial.X + Polynomial.C (Real.sqrt 2)) := by
      rw [← h2, sq_sub_sq]
      ring
    dsimp [q2]; rw [hid]
  have hq3_fac : q3 = (Polynomial.X - Polynomial.C ((3 + Real.sqrt 41) / 2)) *
      (Polynomial.X - Polynomial.C ((3 - Real.sqrt 41) / 2)) := by
    have h41 : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
    have h1 : (3 + Real.sqrt 41) / 2 + (3 - Real.sqrt 41) / 2 = 3 := by ring
    have h2 : (3 + Real.sqrt 41) / 2 * ((3 - Real.sqrt 41) / 2) = -8 := by
      rw [show (3 + Real.sqrt 41) / 2 * ((3 - Real.sqrt 41) / 2) =
        (9 - Real.sqrt 41 ^ 2) / 4 by ring, h41]
      norm_num
    calc q3 = Polynomial.X ^ 2 - (Polynomial.C ((3 + Real.sqrt 41) / 2) +
            Polynomial.C ((3 - Real.sqrt 41) / 2)) * Polynomial.X +
            Polynomial.C ((3 + Real.sqrt 41) / 2) * Polynomial.C ((3 - Real.sqrt 41) / 2) := by
          rw [← map_add, ← map_mul, h1, h2]
          simp [q3, map_neg, map_ofNat]
          ring
      _ = _ := by ring
  have hq1_ne : q1 ≠ 0 := mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    ((Polynomial.monic_X_add_C (2 : ℝ)).pow 2).ne_zero
  have hq2_ne : q2 ≠ 0 := by
    rw [hq2_fac]
    exact pow_ne_zero _ (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      ((Polynomial.monic_X_add_C (Real.sqrt 2)).ne_zero))
  have hq3_ne : q3 ≠ 0 := by
    rw [hq3_fac]
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have hcp : (maxPowerGraph9.adjMatrix ℝ).charpoly = q1 * (q2 * q3) := by
    rw [charpoly_adjMatrix_maxPowerGraph9]; dsimp [q1, q2, q3]; ring
  rw [spectralPower_eq_energy, maxPowerGraph9.energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul hq1_ne (mul_ne_zero hq2_ne hq3_ne) hcp,
    Matrix.sum_abs_roots_mul hq2_ne hq3_ne]
  have hs1 : (q1.roots.map abs).sum = 5 := by
    rw [show q1 = (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X + Polynomial.C (2 : ℝ)) ^ 2
        by simp [q1, map_ofNat],
      Matrix.sum_abs_roots_mul (Polynomial.X_sub_C_ne_zero _)
        ((Polynomial.monic_X_add_C (2 : ℝ)).pow 2).ne_zero,
      Polynomial.roots_X_sub_C, Matrix.sum_map_abs_roots_X_add_C_pow]
    norm_num
  have hs2 : (q2.roots.map abs).sum = 4 * Real.sqrt 2 := by
    rw [hq2_fac, Polynomial.roots_pow, Multiset.map_nsmul, Multiset.sum_nsmul,
      Matrix.sum_abs_roots_mul (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.monic_X_add_C (Real.sqrt 2)).ne_zero,
      Polynomial.roots_X_sub_C, show Polynomial.X + Polynomial.C (Real.sqrt 2) =
        Polynomial.X - Polynomial.C (-Real.sqrt 2) by simp [sub_neg_eq_add],
      Polynomial.roots_X_sub_C]
    simp only [Multiset.map_singleton, Multiset.sum_singleton, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg 2), nsmul_eq_mul]
    ring
  have h41_gt : (3 : ℝ) < Real.sqrt 41 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3 : (q3.roots.map abs).sum = Real.sqrt 41 := by
    rw [hq3_fac, Matrix.sum_abs_roots_mul (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp only [Multiset.map_singleton, Multiset.sum_singleton]
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
    ring
  rw [hs1, hs2, hs3, add_assoc]

/-- Tight rational bounds matching Table 2 (`max(Λ^{pow}) = 17.0600`) and hyperenergeticity for
`maxPowerGraph9`. -/
theorem spectralPower_maxPowerGraph9_bounds :
    (17.059 : ℝ) < spectralPower maxPowerGraph9 ∧
      spectralPower maxPowerGraph9 < (17.061 : ℝ) ∧
      maxPowerGraph9.IsHyperenergetic := by
  have h2_lo : (1.4142 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2_hi : Real.sqrt 2 < (1.4143 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h41_lo : (6.403 : ℝ) < Real.sqrt 41 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h41_hi : Real.sqrt 41 < (6.4032 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [spectralPower_maxPowerGraph9]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [SimpleGraph.isHyperenergetic_iff_of_nonempty, Fintype.card_fin, ← spectralPower_eq_energy,
    spectralPower_maxPowerGraph9]
  norm_num
  linarith

/-! #### 3.3. Figure 5 Maximizer on `m = 10` Vertices: Petersen Complement (`Λ^{pow} = 20`) -/

private def petEquivFin10 : Fin 5 × Bool ≃ Fin 10 where
  toFun x := ⟨2 * x.1.1 + if x.2 then 1 else 0, by cases x.2 <;> simp <;> omega⟩
  invFun k := (⟨k.1 / 2, by omega⟩, (k.1 % 2 == 1))
  left_inv x := by
    rcases x with ⟨i, b⟩
    fin_cases i <;> cases b <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

private def rowsP10 : List (List ℤ) := [
  [0, -1, 0, 1, -1, -1, 0, -2, -1, 1],
  [1, -1, 1, 1, -1, 0, -1, 1, 1, 1],
  [-1, 0, -1, -1, 0, 2, 1, 2, 1, 1],
  [-1, 0, 0, -1, 1, -1, -1, -1, -1, 1],
  [0, 1, -1, -1, 0, -2, -1, -1, 0, 1],
  [1, 0, 0, 0, 0, 1, 1, 0, -1, 1],
  [0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, 1],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 1],
  [0, 0, 0, 0, 1, 0, 0, 0, 1, 1]
]

private def rowsQ10 : List (List ℤ) := [
  [-5, 5, -5, -5, 5, 15, -5, -5, -5, 5],
  [-5, -5, -5, -5, 5, -5, 15, 5, 5, -5],
  [-5, 5, -5, 5, -5, -5, 5, 15, -5, -5],
  [5, -5, -5, -5, -5, -5, 5, -5, 15, 5],
  [-5, -5, -5, 5, -5, 5, -5, -5, 5, 15],
  [2, 2, 2, 2, -8, 2, 12, -8, -8, 2],
  [2, -8, 2, -8, 2, 2, -8, 12, 2, 2],
  [-8, 2, 2, 2, 2, 2, -8, 2, 12, -8],
  [2, 2, 2, -8, 2, -8, 2, 2, -8, 12],
  [3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
]

private def diag10List : List ℤ := [-2, -2, -2, -2, -2, 1, 1, 1, 1, 6]

private def rowsD10 : List (List ℤ) :=
  (List.finRange 10).map fun i ↦
    (List.finRange 10).map fun j ↦ if i == j then diag10List.getD i.1 0 else 0

private def adj10Bool (u v : Fin 10) : Bool :=
  (u != v) &&
    let i := u.1 / 2
    let b1 := u.1 % 2 == 1
    let j := v.1 / 2
    let b2 := v.1 % 2 == 1
    !match b1, b2 with
      | false, false => j == (i + 1) % 5 || i == (j + 1) % 5
      | true, true => j == (i + 2) % 5 || i == (j + 2) % 5
      | false, true => i == j
      | true, false => i == j

private def rowsA10 : List (List ℤ) :=
  (List.finRange 10).map fun i ↦
    (List.finRange 10).map fun j ↦ if adj10Bool i j then 1 else 0

/-- The complement of the Petersen graph (`SimpleGraph.petersenGraphᶜ`) is connected. -/
theorem connected_compl_petersenGraph : (SimpleGraph.petersenGraphᶜ).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ x : Fin 5 × Bool,
      (SimpleGraph.petersenGraphᶜ).Reachable (⟨0, by decide⟩, false) x := fun ⟨i, b⟩ ↦ by
    fin_cases i <;> cases b
    · exact SimpleGraph.Reachable.refl _
    · exact (SimpleGraph.Adj.reachable (by decide :
          (SimpleGraph.petersenGraphᶜ).Adj (0, false) (2, false))).trans
        (SimpleGraph.Adj.reachable (by decide :
          (SimpleGraph.petersenGraphᶜ).Adj (2, false) (0, true)))
    · exact (SimpleGraph.Adj.reachable (by decide :
          (SimpleGraph.petersenGraphᶜ).Adj (0, false) (3, false))).trans
        (SimpleGraph.Adj.reachable (by decide :
          (SimpleGraph.petersenGraphᶜ).Adj (3, false) (1, false)))
    · exact SimpleGraph.Adj.reachable (by decide :
          (SimpleGraph.petersenGraphᶜ).Adj (0, false) (1, true))
    · exact SimpleGraph.Adj.reachable (by decide :
          (SimpleGraph.petersenGraphᶜ).Adj (0, false) (2, false))
    · exact SimpleGraph.Adj.reachable (by decide :
          (SimpleGraph.petersenGraphᶜ).Adj (0, false) (2, true))
    · exact SimpleGraph.Adj.reachable (by decide :
          (SimpleGraph.petersenGraphᶜ).Adj (0, false) (3, false))
    · exact SimpleGraph.Adj.reachable (by decide :
          (SimpleGraph.petersenGraphᶜ).Adj (0, false) (3, true))
    · exact (SimpleGraph.Adj.reachable (by decide :
          (SimpleGraph.petersenGraphᶜ).Adj (0, false) (2, false))).trans
        (SimpleGraph.Adj.reachable (by decide :
          (SimpleGraph.petersenGraphᶜ).Adj (2, false) (4, false)))
    · exact SimpleGraph.Adj.reachable (by decide :
          (SimpleGraph.petersenGraphᶜ).Adj (0, false) (4, true))
  exact (hreach u).symm.trans (hreach v)

/-- `SimpleGraph.petersenGraphᶜ` is noncomplete. -/
theorem compl_petersenGraph_ne_top : SimpleGraph.petersenGraphᶜ ≠ ⊤ := by
  intro h
  have h1 : ¬ (SimpleGraph.petersenGraphᶜ).Adj (0, false) (0, true) := by decide
  have h2 : (⊤ : SimpleGraph (Fin 5 × Bool)).Adj (0, false) (0, true) := by simp
  exact h1 (h ▸ h2)

private lemma sim_int_compl_petersenGraph :
    let A := listMatToInt (n := 10) rowsA10
    let P := listMatToInt (n := 10) rowsP10
    let Q := listMatToInt (n := 10) rowsQ10
    let D := listMatToInt (n := 10) rowsD10
    P * Q = (30 : ℤ) • 1 ∧ Q * A * P = (30 : ℤ) • D := by
  decide

private lemma listMatToInt_rowsA10_eq (i j : Fin 10) :
    listMatToInt (n := 10) rowsA10 i j =
      if (SimpleGraph.petersenGraphᶜ).Adj (petEquivFin10.symm i) (petEquivFin10.symm j)
      then 1 else 0 := by
  dsimp [listMatToInt]
  revert i j
  decide

private lemma listMatToInt_rowsD10_int_eq (i j : Fin 10) :
    listMatToInt (n := 10) rowsD10 i j =
      Matrix.diagonal (fun k : Fin 10 ↦ diag10List.getD k.1 0) i j := by
  dsimp [listMatToInt, Matrix.diagonal]
  revert i j
  decide

private lemma listMatToInt_rowsD10_eq (i j : Fin 10) :
    (listMatToInt (n := 10) rowsD10).map (Int.castRingHom ℝ) i j =
      Matrix.diagonal (fun k : Fin 10 ↦ (diag10List.getD k.1 0 : ℝ)) i j := by
  rw [Matrix.map_apply, listMatToInt_rowsD10_int_eq]
  simp [Matrix.diagonal_apply]

/-- Exact characteristic polynomial of `SimpleGraph.petersenGraphᶜ` (`m = 10`):
`(X + 2) ^ 5 * (X - 1) ^ 4 * (X - 6)`. -/
theorem charpoly_adjMatrix_compl_petersenGraph
    [DecidableRel (SimpleGraph.petersenGraphᶜ).Adj] :
    ((SimpleGraph.petersenGraphᶜ).adjMatrix ℝ).charpoly =
      (Polynomial.X + 2) ^ 5 * (Polynomial.X - 1) ^ 4 * (Polynomial.X - 6) := by
  let G10 : SimpleGraph (Fin 10) := (SimpleGraph.petersenGraphᶜ).map petEquivFin10.toEmbedding
  let hiso : SimpleGraph.petersenGraphᶜ ≃g G10 :=
    mapEquivIso SimpleGraph.petersenGraphᶜ petEquivFin10
  rw [hiso.charpoly_adjMatrix_eq ℝ]
  have hA : ∀ i j : Fin 10,
      listMatToInt (n := 10) rowsA10 i j = if G10.Adj i j then 1 else 0 := by
    intro i j
    rw [listMatToInt_rowsA10_eq]
    have hiff : (SimpleGraph.petersenGraphᶜ).Adj (petEquivFin10.symm i)
        (petEquivFin10.symm j) ↔ G10.Adj i j := by
      simp only [G10, SimpleGraph.map_adj, Equiv.toEmbedding_apply]
      exact ⟨fun hab ↦ ⟨petEquivFin10.symm i, petEquivFin10.symm j, hab,
          petEquivFin10.apply_symm_apply i, petEquivFin10.apply_symm_apply j⟩,
        fun ⟨a, b, hab, ha, hb⟩ ↦ by
          rw [← petEquivFin10.symm_apply_apply a, ha,
            ← petEquivFin10.symm_apply_apply b, hb] at hab
          exact hab⟩
    simp [hiff]
  rw [adjMatrix_real_eq_map_int G10 (listMatToInt rowsA10) hA]
  obtain ⟨hPQ, hsim⟩ := sim_int_compl_petersenGraph
  rw [charpoly_eq_of_int_sim (listMatToInt rowsA10) (listMatToInt rowsP10)
    (listMatToInt rowsQ10) (listMatToInt rowsD10) 30 (by decide) hPQ hsim]
  have hD : (listMatToInt (n := 10) rowsD10).map (Int.castRingHom ℝ) =
      Matrix.diagonal (fun k : Fin 10 ↦ (diag10List.getD k.1 0 : ℝ)) := by
    ext i j
    exact listMatToInt_rowsD10_eq i j
  rw [hD, Matrix.charpoly_diagonal, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_succ, diag10List, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, mul_one,
    Int.cast_neg, Int.cast_ofNat, Int.cast_one, map_neg, map_one, map_ofNat]
  ring

/-- Exact spectral power of `SimpleGraph.petersenGraphᶜ` (`m = 10`):
`spectralPower SimpleGraph.petersenGraphᶜ = 20` (matching Table 2 and Figure 5). -/
theorem spectralPower_compl_petersenGraph
    [DecidableRel (SimpleGraph.petersenGraphᶜ).Adj] :
    spectralPower (SimpleGraph.petersenGraphᶜ) = 20 := by
  let p1 : ℝ[X] := (Polynomial.X + 2) ^ 5
  let p2 : ℝ[X] := (Polynomial.X - 1) ^ 4
  let p3 : ℝ[X] := Polynomial.X - 6
  have hp1 : p1 ≠ 0 := ((Polynomial.monic_X_add_C (2 : ℝ)).pow 5).ne_zero
  have hp2 : p2 ≠ 0 := ((Polynomial.monic_X_sub_C (1 : ℝ)).pow 4).ne_zero
  have hp3 : p3 ≠ 0 := Polynomial.X_sub_C_ne_zero 6
  have hcp : ((SimpleGraph.petersenGraphᶜ).adjMatrix ℝ).charpoly = p1 * (p2 * p3) := by
    rw [charpoly_adjMatrix_compl_petersenGraph]; dsimp [p1, p2, p3]; ring
  rw [spectralPower_eq_energy, SimpleGraph.energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul hp1 (mul_ne_zero hp2 hp3) hcp,
    Matrix.sum_abs_roots_mul hp2 hp3]
  have hs1 : (p1.roots.map abs).sum = 10 := by
    simpa [p1, map_ofNat] using
      (Matrix.sum_map_abs_roots_X_add_C_pow (2 : ℝ) 5).trans (by norm_num)
  have hs2 : (p2.roots.map abs).sum = 4 := by
    simpa [p2, map_one] using
      (Matrix.sum_map_abs_roots_X_sub_C_pow (1 : ℝ) 4).trans (by norm_num)
  have hs3 : (p3.roots.map abs).sum = 6 := by
    simpa [p3, map_ofNat, pow_one] using
      (Matrix.sum_map_abs_roots_X_sub_C_pow (6 : ℝ) 1).trans (by norm_num)
  rw [hs1, hs2, hs3]
  norm_num

/-- `SimpleGraph.petersenGraphᶜ` (`m = 10`) is hyperenergetic (`20 > 18`). -/
theorem isHyperenergetic_compl_petersenGraph
    [DecidableRel (SimpleGraph.petersenGraphᶜ).Adj] :
    (SimpleGraph.petersenGraphᶜ).IsHyperenergetic := by
  rw [SimpleGraph.isHyperenergetic_iff_of_nonempty, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, ← spectralPower_eq_energy, spectralPower_compl_petersenGraph]
  norm_num

end Figure5Witnesses

end Papers.arxiv_2306_06860
