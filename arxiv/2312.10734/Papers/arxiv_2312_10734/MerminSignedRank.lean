module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selman Ipek, Cihan Okay, "The degenerate
   vertices of the $2$-qubit $\Lambda$-polytope and their update rules", arXiv:2312.10734 (v1),
   https://arxiv.org/abs/2312.10734v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10734.MerminSignedGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vanishing of $b(G_u^\sigma)$ and Zaslavsky Rank Formulas for Mermin Constraints

This module proves that the signed half-edge incidence graph $G_u^\sigma$ has zero balanced
half-free connected components for every $u \in \mathrm{MP}$ (`b(G_u^\sigma) = 0`), and deduces
the exact linear-rank formulas for the reduced tight Mermin constraints $\hat{\mathcal{Z}}_u$
and the full tight Mermin constraints $\mathcal{Z}_u$, under standard Lean axioms.

## Main declarations

- `merminSignedGraph_balancedHalfFreeComponentCount_eq_zero`:
  for every $u \in \mathrm{MP}$, $b(G_u^\sigma) = 0$.
- `finrank_reducedActiveMermin_eq`:
  $\mathrm{rank}(N[\hat{\mathcal{Z}}_u]) = |\hat{\mathcal{Z}}_u|$.
- `finrank_activeHalfspaces_mermin_eq_add`:
  separation $\mathrm{rank}(N[\mathcal{Z}_u]) = |E_u| + |\hat{\mathcal{Z}}_u|$.

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Appendix B.2 (lines 2584–2672), Lemmas B.4 and
    B.5: vanishing of balanced half-free components $b(G_u^\sigma) = 0$
    and deterministic-edge rank separation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10734

open scoped Graph Matrix

@[simp] private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma detEdge_sign_of_active_merminVert {u : NonLocalVec} (hu : u ∈ merminPolytopeSet)
    (v : MerminVert u) {a : NonLocalPauli} (haI : a.1 ∈ nonLocalIsoSubspace (merminVertTri u v))
    (had : a ∈ detEdges u) :
    merminIncidenceCoeff v.1 a * u a = -1 := by
  have hle1 := card_detEdgesOnTriangle_merminVert_le_one u v
  have ha_tri : a ∈ triPaulis (merminVertTri u v) := (mem_triPaulis_iff _ _).mpr haI
  have ha_det_tri : a ∈ detEdgesOnTriangle u (merminVertTri u v) :=
    (mem_detEdgesOnTriangle_iff u _ a).mpr ⟨had, haI⟩
  have hdet_eq : detEdgesOnTriangle u (merminVertTri u v) = {a} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨ha_det_tri, fun b hb => ?_⟩
    exact Finset.card_le_one.mp hle1 b hb a ha_det_tri
  have hrest_lt : ∀ b ∈ triPaulis (merminVertTri u v), b ≠ a → |u b| < 1 := by
    intro b hb hba
    have hbd : b ∉ detEdges u := fun hm =>
      hba (Finset.mem_singleton.mp (hdet_eq ▸ (mem_detEdgesOnTriangle_iff u _ b).mpr
        ⟨hm, (mem_triPaulis_iff _ _).mp hb⟩))
    have hle := abs_apply_le_one_of_mem_merminPolytopeSet hu b
    rw [mem_detEdges_iff] at hbd
    exact lt_of_le_of_ne hle hbd
  obtain ⟨hlin, hexp⟩ := merminVert_lin_spec u v
  have hexp' := hexp u
  rw [hlin] at hexp'
  have hsum_tri : (∑ b : NonLocalPauli, merminIncidenceCoeff v.1 b * u b) =
      ∑ b ∈ triPaulis (merminVertTri u v), merminIncidenceCoeff v.1 b * u b := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro b _ hb
    have h0 : merminIncidenceCoeff v.1 b = 0 := by
      by_contra hnz
      exact hb ((mem_triPaulis_iff _ _).mpr ((merminIncidenceCoeff_ne_zero_iff u v b).mp hnz))
    simp [h0]
  rw [hsum_tri] at hexp'
  have hsplit := (Finset.add_sum_erase (triPaulis (merminVertTri u v))
    (fun b => merminIncidenceCoeff v.1 b * u b) ha_tri).symm
  rw [hsplit] at hexp'
  have hsum_rest_gt :
      -2 < ∑ b ∈ (triPaulis (merminVertTri u v)).erase a,
        merminIncidenceCoeff v.1 b * u b := by
    have hcard_er : ((triPaulis (merminVertTri u v)).erase a).card = 2 := by
      rw [Finset.card_erase_of_mem ha_tri, card_triPaulis]
    obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by omega :
      1 < ((triPaulis (merminVertTri u v)).erase a).card)
    have her_eq : (triPaulis (merminVertTri u v)).erase a = {b1, b2} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hb12, hcard_er])).symm
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [her_eq, Finset.sum_pair hb12]
    have hterm : ∀ b ∈ (triPaulis (merminVertTri u v)).erase a,
        -1 < merminIncidenceCoeff v.1 b * u b := by
      intro b hb
      have hb_tri := Finset.mem_of_mem_erase hb
      have hba := Finset.ne_of_mem_erase hb
      have hsq := merminIncidenceCoeff_sq_of_mem u v ((mem_triPaulis_iff _ _).mp hb_tri)
      have hpm : merminIncidenceCoeff v.1 b = 1 ∨ merminIncidenceCoeff v.1 b = -1 := by
        have h' : (merminIncidenceCoeff v.1 b - 1) * (merminIncidenceCoeff v.1 b + 1) = 0 := by
          linarith
        rcases mul_eq_zero.mp h' with h1 | h1 <;> [left; right] <;> linarith
      have hub := abs_lt.mp (hrest_lt b hb_tri hba)
      rcases hpm with hc | hc <;> rw [hc] <;> linarith
    linarith [hterm b1 hb1, hterm b2 hb2]
  have hau_sq : (merminIncidenceCoeff v.1 a * u a) ^ 2 = 1 := by
    rw [mul_pow, merminIncidenceCoeff_sq_of_mem u v haI, one_mul,
      ← sq_abs, (mem_detEdges_iff u a).mp had, one_pow]
  have hpm : merminIncidenceCoeff v.1 a * u a = 1 ∨ merminIncidenceCoeff v.1 a * u a = -1 := by
    have h' : (merminIncidenceCoeff v.1 a * u a - 1) *
        (merminIncidenceCoeff v.1 a * u a + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h1 | h1 <;> [left; right] <;> linarith
  rcases hpm with h1 | hm1
  · exfalso; linarith
  · exact hm1

private lemma triPaulis_explicit_eq (k : Fin 6) :
    ∃ a1 a2 a3 : NonLocalPauli,
      triPaulis k = {a1, a2, a3} ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧
      symplecticOmega a1.1 a2.1 = 0 ∧ a1.1 + a2.1 = a3.1 ∧
      pauliBeta a1.1 a2.1 = if k ∈ ({0, 1, 2} : Finset (Fin 6)) then 0 else 1 := by
  have hnl := isNonLocalMaxIsotropic_nonLocalIsoSubspace k
  have hmax := hnl.1
  let g := nonLocalIsoGen k
  have hIeq : nonLocalIsoSubspace k = {0, g.1, g.2, g.1 + g.2} := rfl
  have hg1I : g.1 ∈ nonLocalIsoSubspace k := by rw [hIeq]; simp
  have hg2I : g.2 ∈ nonLocalIsoSubspace k := by rw [hIeq]; simp
  have hg3I : g.1 + g.2 ∈ nonLocalIsoSubspace k := by rw [hIeq]; simp
  have hne_g : g.1 ≠ 0 ∧ g.2 ≠ 0 ∧ g.1 + g.2 ≠ 0 ∧ g.1 ≠ g.2 ∧
      pauliBeta g.1 g.2 = if k ∈ ({0, 1, 2} : Finset (Fin 6)) then 0 else 1 := by
    fin_cases k <;> decide
  let a1 : NonLocalPauli := ⟨g.1, hnl.2 g.1 hg1I hne_g.1⟩
  let a2 : NonLocalPauli := ⟨g.2, hnl.2 g.2 hg2I hne_g.2.1⟩
  let a3 : NonLocalPauli := ⟨g.1 + g.2, hnl.2 (g.1 + g.2) hg3I hne_g.2.2.1⟩
  have h12 : a1 ≠ a2 := fun h => hne_g.2.2.2.1 (congrArg Subtype.val h)
  have h13 : a1 ≠ a3 := fun h => hne_g.2.1 (add_left_cancel
    ((congrArg Subtype.val h).symm.trans (add_zero g.1).symm))
  have h23 : a2 ≠ a3 := fun h => hne_g.1 (add_right_cancel
    ((congrArg Subtype.val h).symm.trans (zero_add g.2).symm))
  refine ⟨a1, a2, a3, ?_, h12, h13, h23, hmax.2.2.1 g.1 hg1I g.2 hg2I, rfl, hne_g.2.2.2.2⟩
  ext p
  rw [mem_triPaulis_iff, hIeq]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h => h.elim (fun h0 => absurd h0 p.2.ne_zero) fun h1 =>
      h1.elim (fun e => Or.inl (Subtype.ext e)) fun h2 =>
        h2.elim (fun e => Or.inr (Or.inl (Subtype.ext e)))
          (fun e => Or.inr (Or.inr (Subtype.ext e))),
    fun h => h.elim (fun e => e ▸ Or.inr (Or.inl rfl)) fun h1 =>
      h1.elim (fun e => e ▸ Or.inr (Or.inr (Or.inl rfl)))
        (fun e => e ▸ Or.inr (Or.inr (Or.inr rfl)))⟩

private lemma prod_merminIncidenceCoeff_triPaulis (u : NonLocalVec) (v : MerminVert u) :
    (∏ a ∈ triPaulis (merminVertTri u v), merminIncidenceCoeff v.1 a) =
      if merminVertTri u v ∈ ({0, 1, 2} : Finset (Fin 6)) then 1 else -1 := by
  obtain ⟨a1, a2, a3, htri, h12, h13, h23, hω, hsum, hβ⟩ :=
    triPaulis_explicit_eq (merminVertTri u v)
  rw [htri, Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
    Finset.prod_singleton]
  have ha1 : a1.1 ∈ nonLocalIsoSubspace (merminVertTri u v) :=
    (mem_triPaulis_iff _ _).mp (htri ▸ by simp)
  have ha2 : a2.1 ∈ nonLocalIsoSubspace (merminVertTri u v) :=
    (mem_triPaulis_iff _ _).mp (htri ▸ by simp)
  have ha3 : a3.1 ∈ nonLocalIsoSubspace (merminVertTri u v) :=
    (mem_triPaulis_iff _ _).mp (htri ▸ by simp)
  rw [merminIncidenceCoeff_vert, merminIncidenceCoeff_vert, merminIncidenceCoeff_vert]
  simp only [ha1, ha2, ha3, ↓reduceIte]
  have hout := merminVertGamma_outcomeAssignment u v a1.1 ha1 a2.1 ha2 hω
  rw [hsum, hβ] at hout
  have hγ3 : merminVertGamma u v a3.1 = merminVertGamma u v a1.1 + merminVertGamma u v a2.1 +
      if merminVertTri u v ∈ ({0, 1, 2} : Finset (Fin 6)) then 0 else 1 := by
    have h20 : (2 : ZMod 2) = 0 := rfl
    have h11 : ∀ x : ZMod 2, x + x = 0 := fun x => by
      calc x + x = 2 * x := (two_mul x).symm
        _ = 0 := by rw [h20, zero_mul]
    calc merminVertGamma u v a3.1
        = ((if merminVertTri u v ∈ ({0, 1, 2} : Finset (Fin 6)) then (0 : ZMod 2) else 1) +
            merminVertGamma u v a3.1) +
            (if merminVertTri u v ∈ ({0, 1, 2} : Finset (Fin 6)) then 0 else 1) := by
          split_ifs
          · simp
          · rw [add_comm 1 (merminVertGamma u v a3.1), add_assoc, h11, add_zero]
      _ = _ := by rw [← hout]
  rw [hγ3, neg_one_pow_real_zmod2_add, neg_one_pow_real_zmod2_add]
  have hsq : ∀ x : ZMod 2, (-1 : ℝ) ^ x.val * (-1 : ℝ) ^ x.val = 1 := fun x => by
    rcases zmod2_cases x with rfl | rfl <;> simp
  calc (-1 : ℝ) ^ (merminVertGamma u v a1.1).val * ((-1 : ℝ) ^ (merminVertGamma u v a2.1).val *
          ((-1 : ℝ) ^ (merminVertGamma u v a1.1).val * (-1 : ℝ) ^ (merminVertGamma u v a2.1).val *
            (-1 : ℝ) ^ (if merminVertTri u v ∈ ({0, 1, 2} : Finset (Fin 6))
              then (0 : ZMod 2) else 1).val))
      = ((-1 : ℝ) ^ (merminVertGamma u v a1.1).val * (-1 : ℝ) ^ (merminVertGamma u v a1.1).val) *
          ((-1 : ℝ) ^ (merminVertGamma u v a2.1).val * (-1 : ℝ) ^ (merminVertGamma u v a2.1).val) *
          (-1 : ℝ) ^ (if merminVertTri u v ∈ ({0, 1, 2} : Finset (Fin 6))
            then (0 : ZMod 2) else 1).val := by ring
    _ = _ := by
      rw [hsq, hsq, one_mul, one_mul]
      split_ifs <;> simp

private lemma prod_det_tri_eq {u : NonLocalVec} (hu : u ∈ merminPolytopeSet) {k : Fin 6}
    (hsub : triPaulis k ⊆ detEdges u) :
    (∏ a ∈ triPaulis k, u a) = if k ∈ ({0, 1, 2} : Finset (Fin 6)) then 1 else -1 := by
  obtain ⟨a1, a2, a3, htri, h12, h13, h23, _, hsum, hβ⟩ := triPaulis_explicit_eq k
  have ha1 : a1 ∈ detEdges u := hsub (htri ▸ by simp)
  have ha2 : a2 ∈ detEdges u := hsub (htri ▸ by simp)
  have ha1I : a1.1 ∈ nonLocalIsoSubspace k := (mem_triPaulis_iff _ _).mp (htri ▸ by simp)
  have ha2I : a2.1 ∈ nonLocalIsoSubspace k := (mem_triPaulis_iff _ _).mp (htri ▸ by simp)
  obtain ⟨c, hc_eq, _, huc, _⟩ := detEdges_third_of_two_in_triangle hu h12 ha1I ha2I ha1 ha2
  have hca3 : c = a3 := Subtype.ext (hc_eq.trans hsum)
  rw [htri, Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
    Finset.prod_singleton, ← hca3, huc, ← neg_one_pow_detGamma ha1, ← neg_one_pow_detGamma ha2,
    ← neg_one_pow_real_zmod2_add, ← neg_one_pow_real_zmod2_add]
  have hsum_exp : detGamma u a1.1 + (detGamma u a2.1 +
      (detGamma u a1.1 + detGamma u a2.1 + pauliBeta a1.1 a2.1)) = pauliBeta a1.1 a2.1 := by
    have h20 : (2 : ZMod 2) = 0 := rfl; ring_nf; simp [h20]
  rw [hsum_exp, hβ]
  split_ifs <;> simp

private lemma card_detEdgesOnTriangle_mem {u : NonLocalVec} (hu : u ∈ merminPolytopeSet)
    (k : Fin 6) :
    (detEdgesOnTriangle u k).card ∈ ({0, 1, 3} : Set ℕ) := by
  have heq :
      detEdgesOnTriangle u k = (detEdges u).filter (fun a => a.1 ∈ nonLocalIsoSubspace k) := by
    ext a
    rw [mem_detEdgesOnTriangle_iff, Finset.mem_filter]
  rw [heq]
  exact card_detEdges_triangle_mem hu k

private lemma row_col_disj {r c : Fin 6} (hr : r ∈ ({0, 1, 2} : Finset (Fin 6)))
    (hc : c ∈ ({3, 4, 5} : Finset (Fin 6))) : r ≠ c := by
  intro heq; subst heq; revert hr hc; fin_cases r <;> decide

private noncomputable def rowOf (a : NonLocalPauli) : Fin 6 :=
  (Finset.card_eq_one.mp (card_triangles_of_nonLocalPauli a).2.1).choose

private noncomputable def colOf (a : NonLocalPauli) : Fin 6 :=
  (Finset.card_eq_one.mp (card_triangles_of_nonLocalPauli a).2.2).choose

private lemma rowOf_spec (a : NonLocalPauli) :
    rowOf a ∈ ({0, 1, 2} : Finset (Fin 6)) ∧
    colOf a ∈ ({3, 4, 5} : Finset (Fin 6)) ∧
    (∀ k : Fin 6, a ∈ triPaulis k ↔ k = rowOf a ∨ k = colOf a) ∧
    rowOf a ≠ colOf a := by
  have hr_eq := (Finset.card_eq_one.mp (card_triangles_of_nonLocalPauli a).2.1).choose_spec
  have hc_eq := (Finset.card_eq_one.mp (card_triangles_of_nonLocalPauli a).2.2).choose_spec
  have hr' : rowOf a ∈ ({0, 1, 2} : Finset (Fin 6)) ∧ a.1 ∈ nonLocalIsoSubspace (rowOf a) :=
    Finset.mem_filter.mp (hr_eq ▸ Finset.mem_singleton_self (rowOf a))
  have hc' : colOf a ∈ ({3, 4, 5} : Finset (Fin 6)) ∧ a.1 ∈ nonLocalIsoSubspace (colOf a) :=
    Finset.mem_filter.mp (hc_eq ▸ Finset.mem_singleton_self (colOf a))
  refine ⟨hr'.1, hc'.1, fun k => ⟨fun hk => ?_, fun hk => ?_⟩, row_col_disj hr'.1 hc'.1⟩
  · have hkI := (mem_triPaulis_iff _ _).mp hk
    have hsplit : k ∈ ({0, 1, 2} : Finset (Fin 6)) ∨ k ∈ ({3, 4, 5} : Finset (Fin 6)) := by
      fin_cases k <;> simp
    rcases hsplit with hkr | hkc
    · left; exact Finset.mem_singleton.mp (hr_eq ▸ Finset.mem_filter.mpr ⟨hkr, hkI⟩)
    · right; exact Finset.mem_singleton.mp (hc_eq ▸ Finset.mem_filter.mpr ⟨hkc, hkI⟩)
  · rcases hk with rfl | rfl
    · exact (mem_triPaulis_iff _ _).mpr hr'.2
    · exact (mem_triPaulis_iff _ _).mpr hc'.2

private lemma rowOf_eq_of_mem {a : NonLocalPauli} {r : Fin 6}
    (hr : r ∈ ({0, 1, 2} : Finset (Fin 6))) (ha : a ∈ triPaulis r) : rowOf a = r := by
  obtain ⟨_, hc0, htri, _⟩ := rowOf_spec a
  rcases (htri r).mp ha with h | h
  · exact h.symm
  · exact absurd rfl (row_col_disj (h ▸ hr) hc0)

private lemma colOf_eq_of_mem {a : NonLocalPauli} {c : Fin 6}
    (hc : c ∈ ({3, 4, 5} : Finset (Fin 6))) (ha : a ∈ triPaulis c) : colOf a = c := by
  obtain ⟨hr0, _, htri, _⟩ := rowOf_spec a
  rcases (htri c).mp ha with h | h
  · exact absurd h.symm (row_col_disj hr0 hc)
  · exact h.symm

private lemma exists_unique_rcEdge (r c : Fin 6) (hr : r ∈ ({0, 1, 2} : Finset (Fin 6)))
    (hc : c ∈ ({3, 4, 5} : Finset (Fin 6))) :
    ∃! a : NonLocalPauli, a ∈ triPaulis r ∧ a ∈ triPaulis c := by
  have hdec : ∀ r' c' : Fin 6, r' ∈ ({0, 1, 2} : Finset (Fin 6)) →
      c' ∈ ({3, 4, 5} : Finset (Fin 6)) →
      ((Finset.univ.filter (fun a : NonLocalPauli =>
        a.1 ∈ nonLocalIsoSubspace r' ∧ a.1 ∈ nonLocalIsoSubspace c')).card = 1) := by
    intro r' c'; fin_cases r' <;> fin_cases c' <;> decide
  have hcard : (triPaulis r ∩ triPaulis c).card = 1 := by
    convert hdec r c hr hc using 2
    ext a; simp [mem_triPaulis_iff]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  exact ⟨a, Finset.mem_inter.mp (ha ▸ Finset.mem_singleton_self a), fun b hb =>
    Finset.mem_singleton.mp (ha ▸ Finset.mem_inter.mpr hb)⟩

private noncomputable def rcEdge (r c : Fin 6) : NonLocalPauli :=
  if h : r ∈ ({0, 1, 2} : Finset (Fin 6)) ∧ c ∈ ({3, 4, 5} : Finset (Fin 6)) then
    (exists_unique_rcEdge r c h.1 h.2).choose
  else pXX

private lemma rcEdge_spec {r c : Fin 6} (hr : r ∈ ({0, 1, 2} : Finset (Fin 6)))
    (hc : c ∈ ({3, 4, 5} : Finset (Fin 6))) :
    rcEdge r c ∈ triPaulis r ∧ rcEdge r c ∈ triPaulis c ∧
      rowOf (rcEdge r c) = r ∧ colOf (rcEdge r c) = c := by
  have hs := (exists_unique_rcEdge r c hr hc).choose_spec.1
  have heq : rcEdge r c = (exists_unique_rcEdge r c hr hc).choose := by
    dsimp only [rcEdge]; simp [hr, hc]
  rw [heq]
  exact ⟨hs.1, hs.2, rowOf_eq_of_mem hr hs.1, colOf_eq_of_mem hc hs.2⟩

private lemma rcEdge_eq_of_mem {r c : Fin 6} {a : NonLocalPauli}
    (hr : r ∈ ({0, 1, 2} : Finset (Fin 6))) (hc : c ∈ ({3, 4, 5} : Finset (Fin 6)))
    (har : a ∈ triPaulis r) (hac : a ∈ triPaulis c) : rcEdge r c = a := by
  have heq : rcEdge r c = (exists_unique_rcEdge r c hr hc).choose := by
    dsimp only [rcEdge]; simp [hr, hc]
  rw [heq]
  exact ((exists_unique_rcEdge r c hr hc).choose_spec.2 a ⟨har, hac⟩).symm

private lemma balanced_component_in_six_triangles_false
    {u : NonLocalVec} (hu : u ∈ merminPolytopeSet)
    {c : (merminSignedGraph u).graph.ConnectedComponent}
    (hc : (merminSignedGraph u).IsBalancedHalfFreeComponent (merminHalfAttach u) c) :
    False := by
  classical
  obtain ⟨τ, hτ2, hτlink⟩ :=
    (SignedGraph.isBalancedComponent_iff_exists_potential (K := ℝ) (merminSignedGraph u) c).mp hc.1
  have hτ_pm : ∀ v : MerminVert u, v ∈ c.1.vertexSet → τ v = 1 ∨ τ v = -1 := fun v hv => by
    have h' : (τ v - 1) * (τ v + 1) = 0 := by linarith [hτ2 v hv]
    rcases mul_eq_zero.mp h' with h | h <;> [left; right] <;> linarith
  have hnd_closed : ∀ v : MerminVert u, v ∈ c.1.vertexSet →
      ∀ a ∈ triPaulis (merminVertTri u v), a ∉ detEdges u →
      ∃ w : MerminVert u, w ≠ v ∧ w ∈ c.1.vertexSet ∧
        a ∈ triPaulis (merminVertTri u w) := by
    intro v hv a ha hand
    have ha_v : v ∈ incVerts u a := by
      rw [mem_incVerts_iff, merminIncidenceCoeff_ne_zero_iff]
      exact (mem_triPaulis_iff _ _).mp ha
    have hle2 := card_incVerts_le_two u a
    by_cases h1 : (incVerts u a).card = 1
    · exfalso
      let he : MerminHalfEdge u := ⟨a, hand, h1⟩
      have hatt : merminHalfAttach u he = v := by
        have hm := Finset.ext_iff.mp (incVerts_merminHalfEdge_eq u he) v
        exact (Finset.mem_singleton.mp (hm.mp ha_v)).symm
      exact hc.2 he (hatt ▸ hv)
    · have hcard_pos : 0 < (incVerts u a).card := Finset.card_pos.mpr ⟨v, ha_v⟩
      have hgt1 : 1 < (incVerts u a).card := by omega
      obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Finset.one_lt_card.mp hgt1
      have hmem2 : incVerts u a = {w1, w2} := (Finset.eq_of_subset_of_card_le
        (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hw1
          · exact Finset.mem_singleton.mp hx' ▸ hw2)
        (by rw [Finset.card_pair hw12]; exact hle2)).symm
      have hv12 : v = w1 ∨ v = w2 := by
        have := hmem2 ▸ ha_v; simpa using this
      obtain ⟨w, hw_inc, hwv⟩ : ∃ w ∈ incVerts u a, w ≠ v := by
        rcases hv12 with rfl | rfl
        · exact ⟨w2, hw2, hw12.symm⟩
        · exact ⟨w1, hw1, hw12⟩
      obtain ⟨hlink, _, _⟩ := merminSignedGraph_isLink_and_sign hand hwv.symm ha_v hw_inc
      have hwV : w ∈ c.1.vertexSet := ((c.2.isClosedSubgraph.isLink_congr hv).mpr hlink).right_mem
      exact ⟨w, hwv, hwV, (mem_triPaulis_iff _ _).mpr
        ((merminIncidenceCoeff_ne_zero_iff u w a).mp ((mem_incVerts_iff u a w).mp hw_inc))⟩
  let Vfin : Finset (MerminVert u) := Finset.univ.filter (fun v => v ∈ c.1.vertexSet)
  have hV_ne : Vfin.Nonempty := by
    obtain ⟨v, hv⟩ := c.2.nonempty
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  let S : Finset (Fin 6) := Vfin.image (merminVertTri u)
  have hS_inj : ∀ k ∈ S, ∃! v ∈ Vfin, merminVertTri u v = k := fun k hk => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨v, ⟨hv, rfl⟩, fun w ⟨_, hwk⟩ => merminVertTri_injective u hwk⟩
  have hlink_eq : ∀ v w : MerminVert u, v ∈ c.1.vertexSet → w ∈ c.1.vertexSet → v ≠ w →
      ∀ a : NonLocalPauli, a ∉ detEdges u →
      a ∈ triPaulis (merminVertTri u v) → a ∈ triPaulis (merminVertTri u w) →
      τ v * merminIncidenceCoeff v.1 a + τ w * merminIncidenceCoeff w.1 a = 0 := by
    intro v w hv hw hvw a hand hav haw
    have hvi : v ∈ incVerts u a := by
      rw [mem_incVerts_iff, merminIncidenceCoeff_ne_zero_iff]; exact (mem_triPaulis_iff _ _).mp hav
    have hwi : w ∈ incVerts u a := by
      rw [mem_incVerts_iff, merminIncidenceCoeff_ne_zero_iff]; exact (mem_triPaulis_iff _ _).mp haw
    obtain ⟨hlink, _, hsign⟩ := merminSignedGraph_isLink_and_sign hand hvw hvi hwi
    have hτ := hτlink s(v, w) v w hlink hv
    by_cases hpos : (merminSignedGraph u).sign s(v, w) = .pos
    · have hadd := hsign.mp hpos
      have hvw_eq := hτ.mp hpos
      calc τ v * merminIncidenceCoeff v.1 a + τ w * merminIncidenceCoeff w.1 a
          = τ v * (merminIncidenceCoeff v.1 a + merminIncidenceCoeff w.1 a) := by
            rw [hvw_eq]; ring
        _ = 0 := by rw [hadd, mul_zero]
    · have hneg : merminIncidenceCoeff v.1 a + merminIncidenceCoeff w.1 a ≠ 0 :=
        mt hsign.mpr hpos
      have hsqv := merminIncidenceCoeff_sq_of_mem u v ((mem_triPaulis_iff _ _).mp hav)
      have hsqw := merminIncidenceCoeff_sq_of_mem u w ((mem_triPaulis_iff _ _).mp haw)
      have heq_coeff : merminIncidenceCoeff v.1 a = merminIncidenceCoeff w.1 a := by
        have hdiff : (merminIncidenceCoeff v.1 a - merminIncidenceCoeff w.1 a) *
            (merminIncidenceCoeff v.1 a + merminIncidenceCoeff w.1 a) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hneg)
      have hτne : τ v ≠ τ w := mt hτ.mpr hpos
      have hτadd : τ v + τ w = 0 := by
        have hdiff : (τ v - τ w) * (τ v + τ w) = 0 := by linarith [hτ2 v hv, hτ2 w hw]
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hτne)
      rw [heq_coeff, ← add_mul, hτadd, zero_mul]
  have hdeg1_det : ∀ v ∈ Vfin, ∀ a ∈ triPaulis (merminVertTri u v),
      (∀ w ∈ Vfin, w ≠ v → a ∉ triPaulis (merminVertTri u w)) → a ∈ detEdges u := by
    intro v hv a ha huniq
    by_contra hand
    obtain ⟨w, hwv, hwV, haw⟩ := hnd_closed v (Finset.mem_filter.mp hv).2 a ha hand
    exact huniq w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwV⟩) hwv haw
  have hS_no_two : ∀ k ∈ S,
      (triPaulis k \ (S.erase k).biUnion triPaulis).card ≤ 1 := by
    intro k hk
    obtain ⟨v, ⟨hv, rfl⟩, _⟩ := hS_inj k hk
    have hsub : triPaulis (merminVertTri u v) \
        (S.erase (merminVertTri u v)).biUnion triPaulis ⊆
        detEdgesOnTriangle u (merminVertTri u v) := by
      intro a ha
      rw [Finset.mem_sdiff, Finset.mem_biUnion] at ha
      refine (mem_detEdgesOnTriangle_iff u _ a).mpr ⟨hdeg1_det v hv a ha.1 fun w hw hwv haw => ?_,
        (mem_triPaulis_iff _ _).mp ha.1⟩
      refine ha.2 ⟨merminVertTri u w, Finset.mem_erase.mpr
        ⟨fun heq => hwv (merminVertTri_injective u heq), Finset.mem_image_of_mem _ hw⟩, haw⟩
    exact (Finset.card_le_card hsub).trans (card_detEdgesOnTriangle_merminVert_le_one u v)
  let R := S ∩ ({0, 1, 2} : Finset (Fin 6))
  let K := S ∩ ({3, 4, 5} : Finset (Fin 6))
  have h_rc_ge2 : (∀ k ∈ R, 2 ≤ K.card) ∧ (∀ k ∈ K, 2 ≤ R.card) := by
    have hsep : ∀ r ∈ ({0, 1, 2} : Finset (Fin 6)), ∀ c ∈ ({3, 4, 5} : Finset (Fin 6)),
        (triPaulis r ∩ triPaulis c).card = 1 := fun r hr c hc => by
      obtain ⟨a, ha, huniq⟩ := exists_unique_rcEdge r c hr hc
      exact Finset.card_eq_one.mpr ⟨a, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_inter.mpr ha, fun b hb => huniq b (Finset.mem_inter.mp hb)⟩⟩
    have hdisj_row : ∀ r1 r2 : Fin 6, r1 ∈ ({0, 1, 2} : Finset (Fin 6)) →
        r2 ∈ ({0, 1, 2} : Finset (Fin 6)) → r1 ≠ r2 →
        Disjoint (triPaulis r1) (triPaulis r2) :=
      fun r1 r2 hr1 hr2 hne => Finset.disjoint_left.mpr fun a ha1 ha2 =>
        hne ((rowOf_eq_of_mem hr1 ha1).symm.trans (rowOf_eq_of_mem hr2 ha2))
    have hdisj_col : ∀ c1 c2 : Fin 6, c1 ∈ ({3, 4, 5} : Finset (Fin 6)) →
        c2 ∈ ({3, 4, 5} : Finset (Fin 6)) → c1 ≠ c2 →
        Disjoint (triPaulis c1) (triPaulis c2) :=
      fun c1 c2 hc1 hc2 hne => Finset.disjoint_left.mpr fun a ha1 ha2 =>
        hne ((colOf_eq_of_mem hc1 ha1).symm.trans (colOf_eq_of_mem hc2 ha2))
    constructor
    · intro k hk
      have hkS := (Finset.mem_inter.mp hk).1
      have hkR := (Finset.mem_inter.mp hk).2
      have hcard3 := card_triPaulis k
      have hle1 := hS_no_two k hkS
      have hsub_inter : triPaulis k ∩ (S.erase k).biUnion triPaulis ⊆
          K.biUnion (fun c => triPaulis k ∩ triPaulis c) := by
        intro a ha
        rw [Finset.mem_inter, Finset.mem_biUnion] at ha
        obtain ⟨c, hc, hac⟩ := ha.2
        rw [Finset.mem_erase] at hc
        have hc_col : c ∈ ({3, 4, 5} : Finset (Fin 6)) := by
          by_contra hnot
          have hc_split : c ∈ ({0, 1, 2} : Finset (Fin 6)) ∨
              c ∈ ({3, 4, 5} : Finset (Fin 6)) := by
            fin_cases c <;> simp
          have hc_row := hc_split.resolve_right hnot
          exact Finset.disjoint_left.mp (hdisj_row k c hkR hc_row hc.1.symm) ha.1 hac
        exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_inter.mpr ⟨hc.2, hc_col⟩,
          Finset.mem_inter.mpr ⟨ha.1, hac⟩⟩
      have hcard_inter : 2 ≤ (triPaulis k ∩ (S.erase k).biUnion triPaulis).card := by
        have h := Finset.card_sdiff_add_card_inter (triPaulis k) ((S.erase k).biUnion triPaulis)
        omega
      have hcard_K : (K.biUnion (fun c => triPaulis k ∩ triPaulis c)).card ≤ K.card := by
        calc (K.biUnion (fun c => triPaulis k ∩ triPaulis c)).card
            ≤ ∑ c ∈ K, (triPaulis k ∩ triPaulis c).card := Finset.card_biUnion_le
          _ = ∑ _ ∈ K, 1 := Finset.sum_congr rfl fun c hc => hsep k hkR c (Finset.mem_inter.mp hc).2
          _ = K.card := by simp
      exact hcard_inter.trans ((Finset.card_le_card hsub_inter).trans hcard_K)
    · intro k hk
      have hkS := (Finset.mem_inter.mp hk).1
      have hkK := (Finset.mem_inter.mp hk).2
      have hcard3 := card_triPaulis k
      have hle1 := hS_no_two k hkS
      have hsub_inter : triPaulis k ∩ (S.erase k).biUnion triPaulis ⊆
          R.biUnion (fun r => triPaulis k ∩ triPaulis r) := by
        intro a ha
        rw [Finset.mem_inter, Finset.mem_biUnion] at ha
        obtain ⟨r, hr, har⟩ := ha.2
        rw [Finset.mem_erase] at hr
        have hr_row : r ∈ ({0, 1, 2} : Finset (Fin 6)) := by
          by_contra hnot
          have hr_split : r ∈ ({0, 1, 2} : Finset (Fin 6)) ∨
              r ∈ ({3, 4, 5} : Finset (Fin 6)) := by
            fin_cases r <;> simp
          have hr_col := hr_split.resolve_left hnot
          exact Finset.disjoint_left.mp (hdisj_col k r hkK hr_col hr.1.symm) ha.1 har
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_inter.mpr ⟨hr.2, hr_row⟩,
          Finset.mem_inter.mpr ⟨ha.1, har⟩⟩
      have hcard_inter : 2 ≤ (triPaulis k ∩ (S.erase k).biUnion triPaulis).card := by
        have h := Finset.card_sdiff_add_card_inter (triPaulis k) ((S.erase k).biUnion triPaulis)
        omega
      have hcard_R : (R.biUnion (fun r => triPaulis k ∩ triPaulis r)).card ≤ R.card := by
        calc (R.biUnion (fun r => triPaulis k ∩ triPaulis r)).card
            ≤ ∑ r ∈ R, (triPaulis k ∩ triPaulis r).card := Finset.card_biUnion_le
          _ = ∑ _ ∈ R, 1 := Finset.sum_congr rfl fun r hr => by
              rw [Finset.inter_comm]; exact hsep r (Finset.mem_inter.mp hr).2 k hkK
          _ = R.card := by simp
      exact hcard_inter.trans ((Finset.card_le_card hsub_inter).trans hcard_R)
  have hS_ne : S.Nonempty := hV_ne.image _
  have hR_ge2 : 2 ≤ R.card ∧ 2 ≤ K.card := by
    obtain ⟨k0, hk0⟩ := hS_ne
    have hsplit : k0 ∈ R ∨ k0 ∈ K := by
      have hmem : k0 ∈ ({0, 1, 2} : Finset (Fin 6)) ∨ k0 ∈ ({3, 4, 5} : Finset (Fin 6)) := by
        fin_cases k0 <;> simp
      rcases hmem with h | h <;> [left; right] <;> exact Finset.mem_inter.mpr ⟨hk0, h⟩
    rcases hsplit with hr0 | hk0'
    · have hK : 2 ≤ K.card := h_rc_ge2.1 k0 hr0
      obtain ⟨c0, hc0⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
      exact ⟨h_rc_ge2.2 c0 hc0, hK⟩
    · have hR : 2 ≤ R.card := h_rc_ge2.2 k0 hk0'
      obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      exact ⟨hR, h_rc_ge2.1 r0 hr0⟩
  have hR_le3 : R.card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have hK_le3 : K.card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  let vertOf : ∀ k ∈ S, MerminVert u := fun k hk => (hS_inj k hk).choose
  have vertOf_spec : ∀ k (hk : k ∈ S),
      vertOf k hk ∈ Vfin ∧ merminVertTri u (vertOf k hk) = k :=
    fun k hk => (hS_inj k hk).choose_spec.1
  have hdet_of_half : ∀ a : NonLocalPauli, a ∉ detEdges u →
      ((rowOf a ∈ R → colOf a ∈ K) ∧ (colOf a ∈ K → rowOf a ∈ R)) := fun a hand => by
    obtain ⟨hrR, hcK, htri_eq, _⟩ := rowOf_spec a
    refine ⟨fun hrS => ?_, fun hcS => ?_⟩
    · obtain ⟨v, hv, _⟩ := hS_inj (rowOf a) (Finset.mem_inter.mp hrS).1
      obtain ⟨w, hwv, hw, haw⟩ := hnd_closed v (Finset.mem_filter.mp hv.1).2 a
        (hv.2.symm ▸ (htri_eq _).mpr (Or.inl rfl)) hand
      have hwkS : merminVertTri u w ∈ S :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
      have hne_rc : merminVertTri u w ≠ rowOf a := fun h =>
        hwv (merminVertTri_injective u (h.trans hv.2.symm))
      rcases (htri_eq (merminVertTri u w)).mp haw with h1 | h2
      · exact absurd h1 hne_rc
      · exact Finset.mem_inter.mpr ⟨h2 ▸ hwkS, hcK⟩
    · obtain ⟨v, hv, _⟩ := hS_inj (colOf a) (Finset.mem_inter.mp hcS).1
      obtain ⟨w, hwv, hw, haw⟩ := hnd_closed v (Finset.mem_filter.mp hv.1).2 a
        (hv.2.symm ▸ (htri_eq _).mpr (Or.inr rfl)) hand
      have hwkS : merminVertTri u w ∈ S :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
      have hne_rc : merminVertTri u w ≠ colOf a := fun h =>
        hwv (merminVertTri_injective u (h.trans hv.2.symm))
      rcases (htri_eq (merminVertTri u w)).mp haw with h1 | h2
      · exact Finset.mem_inter.mpr ⟨h1 ▸ hwkS, hrR⟩
      · exact absurd h2 hne_rc
  -- Step 1: Linear potential sum forces ∑ k ∈ S0, τ(vertOf k) = 0 and ∏ k ∈ S0, τ = (-1)^(|S0|/2).
  let τk : Fin 6 → ℝ := fun k => if hk : k ∈ S then τ (vertOf k hk) else 0
  let coeffK : Fin 6 → NonLocalPauli → ℝ := fun k a =>
    if hk : k ∈ S then merminIncidenceCoeff (vertOf k hk).1 a else 0
  let S0 : Finset (Fin 6) := S.filter (fun k => detEdgesOnTriangle u k = ∅)
  let S1 : Finset (Fin 6) := S.filter (fun k => (detEdgesOnTriangle u k).Nonempty)
  have hS_part : S0 ∪ S1 = S ∧ Disjoint S0 S1 := by
    refine ⟨Finset.ext fun k => ?_, Finset.disjoint_filter.mpr fun k _ h1 h2 => ?_⟩
    · simp only [Finset.mem_union, Finset.mem_filter, S0, S1]
      exact ⟨fun h => h.elim And.left And.left, fun hk => by
        rcases Finset.eq_empty_or_nonempty (detEdgesOnTriangle u k) with h0 | hne
        · exact Or.inl ⟨hk, h0⟩
        · exact Or.inr ⟨hk, hne⟩⟩
    · rw [h1] at h2; exact Finset.not_nonempty_empty h2
  have hS1_card_eq_one : ∀ k ∈ S1, (detEdgesOnTriangle u k).card = 1 := fun k hk => by
    have hkS := (Finset.mem_filter.mp hk).1
    have hle := card_detEdgesOnTriangle_merminVert_le_one u (vertOf k hkS)
    rw [(vertOf_spec k hkS).2] at hle
    exact le_antisymm hle (Finset.card_pos.mpr (Finset.mem_filter.mp hk).2)
  have hsum_tau_zero : ∑ k ∈ S0, τk k = 0 := by
    have hlin_lhs : ∑ k ∈ S, τk k = -(∑ k ∈ S, ∑ a ∈ triPaulis k, τk k * coeffK k a * u a) := by
      have hterm : ∀ k ∈ S, τk k = -(∑ a ∈ triPaulis k, τk k * coeffK k a * u a) := fun k hk => by
        dsimp only [τk, coeffK]; simp only [hk, ↓reduceDIte]
        obtain ⟨hlin, hexp⟩ := merminVert_lin_spec u (vertOf k hk)
        have htri_sum : (∑ a ∈ triPaulis k, merminIncidenceCoeff (vertOf k hk).1 a * u a) = -1 := by
          rw [← hlin, hexp u, ← Finset.sum_subset (Finset.subset_univ (triPaulis k))]
          intro b _ hb
          have h0 : merminIncidenceCoeff (vertOf k hk).1 b = 0 := by
            by_contra hnz
            exact hb ((mem_triPaulis_iff _ _).mpr ((vertOf_spec k hk).2 ▸
              ((merminIncidenceCoeff_ne_zero_iff u (vertOf k hk) b).mp hnz)))
          simp [h0]
        calc τ (vertOf k hk) = -(τ (vertOf k hk) * (-1)) := by ring
          _ = -(τ (vertOf k hk) *
              ∑ a ∈ triPaulis k, merminIncidenceCoeff (vertOf k hk).1 a * u a) := by rw [htri_sum]
          _ = -(∑ a ∈ triPaulis k, τ (vertOf k hk) *
              merminIncidenceCoeff (vertOf k hk).1 a * u a) := by
              rw [Finset.mul_sum]; refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => by ring)
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    have hswap : (∑ k ∈ S, ∑ a ∈ triPaulis k, τk k * coeffK k a * u a) =
        ∑ a : NonLocalPauli, u a * (∑ k ∈ S with a ∈ triPaulis k, τk k * coeffK k a) := by
      have h1 : (∑ k ∈ S, ∑ a ∈ triPaulis k, τk k * coeffK k a * u a) =
          ∑ k ∈ S, ∑ a : NonLocalPauli,
            if a ∈ triPaulis k then τk k * coeffK k a * u a else 0 :=
        Finset.sum_congr rfl fun k _ => by
          rw [← Finset.sum_filter]; congr 1; ext a; simp
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    have hdet_rhs : (∑ a : NonLocalPauli, u a *
          (∑ k ∈ S with a ∈ triPaulis k, τk k * coeffK k a)) = -(∑ k ∈ S1, τk k) := by
      have hterm_a : ∀ a : NonLocalPauli, u a *
            (∑ k ∈ S with a ∈ triPaulis k, τk k * coeffK k a) =
          -(∑ k ∈ S with a ∈ detEdgesOnTriangle u k, τk k) := by
        intro a
        by_cases had : a ∈ detEdges u
        · have hsub : (∑ k ∈ S with a ∈ detEdgesOnTriangle u k, τk k) =
              ∑ k ∈ S with a ∈ triPaulis k, τk k := by
            refine Finset.sum_congr (Finset.ext fun k => ?_) fun k _ => rfl
            simp only [Finset.mem_filter, mem_detEdgesOnTriangle_iff, mem_triPaulis_iff]
            exact ⟨fun ⟨hk, _, hI⟩ => ⟨hk, hI⟩, fun ⟨hk, hI⟩ => ⟨hk, had, hI⟩⟩
          rw [hsub, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkS := (Finset.mem_filter.mp hk).1
          have haI := (mem_triPaulis_iff _ _).mp (Finset.mem_filter.mp hk).2
          have hsign := detEdge_sign_of_active_merminVert hu (vertOf k hkS)
            ((vertOf_spec k hkS).2.symm ▸ haI) had
          dsimp only [τk, coeffK]; simp only [hkS, ↓reduceDIte]
          calc u a * (τ (vertOf k hkS) * merminIncidenceCoeff (vertOf k hkS).1 a)
              = τ (vertOf k hkS) * (merminIncidenceCoeff (vertOf k hkS).1 a * u a) := by ring
            _ = -τ (vertOf k hkS) := by rw [hsign]; ring
        · have hempty : (S.filter (fun k => a ∈ detEdgesOnTriangle u k)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro k _ hmem; exact had ((mem_detEdgesOnTriangle_iff u k a).mp hmem).1
          rw [hempty, Finset.sum_empty, neg_zero]
          obtain ⟨hr0, hc0, htri_eq, hrc_ne⟩ := rowOf_spec a
          have hboth : (rowOf a ∈ S ∧ colOf a ∈ S) ∨ (rowOf a ∉ S ∧ colOf a ∉ S) := by
            by_cases hrS : rowOf a ∈ S
            · exact Or.inl ⟨hrS, (Finset.mem_inter.mp ((hdet_of_half a had).1
                (Finset.mem_inter.mpr ⟨hrS, hr0⟩))).1⟩
            · exact Or.inr ⟨hrS, fun hcS => hrS (Finset.mem_inter.mp ((hdet_of_half a had).2
                (Finset.mem_inter.mpr ⟨hcS, hc0⟩))).1⟩
          rcases hboth with ⟨hrS, hcS⟩ | ⟨hrS, hcS⟩
          · have hfilt : S.filter (fun k => a ∈ triPaulis k) = {rowOf a, colOf a} := by
              ext k; simp only [Finset.mem_filter, htri_eq, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨_, hk⟩ => hk, by
                rintro (rfl | rfl)
                · exact ⟨hrS, Or.inl rfl⟩
                · exact ⟨hcS, Or.inr rfl⟩⟩
            rw [hfilt, Finset.sum_pair hrc_ne]
            have hvr := vertOf_spec (rowOf a) hrS
            have hvc := vertOf_spec (colOf a) hcS
            have hne_v : vertOf (rowOf a) hrS ≠ vertOf (colOf a) hcS := fun h =>
              hrc_ne (hvr.2.symm.trans ((congrArg (merminVertTri u) h).trans hvc.2))
            have hsum0 := hlink_eq _ _ (Finset.mem_filter.mp hvr.1).2
              (Finset.mem_filter.mp hvc.1).2 hne_v a had
              (by rw [hvr.2]; exact (htri_eq _).mpr (Or.inl rfl))
              (by rw [hvc.2]; exact (htri_eq _).mpr (Or.inr rfl))
            have hτc :
                τk (rowOf a) * coeffK (rowOf a) a + τk (colOf a) * coeffK (colOf a) a = 0 := by
              dsimp only [τk, coeffK]; simp only [hrS, hcS, ↓reduceDIte]; exact hsum0
            rw [hτc, mul_zero]
          · have hempty2 : S.filter (fun k => a ∈ triPaulis k) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro k hk hk_tri
              rcases (htri_eq k).mp hk_tri with rfl | rfl
              · exact hrS hk
              · exact hcS hk
            rw [hempty2, Finset.sum_empty, mul_zero]
      rw [Finset.sum_congr rfl (fun a _ => hterm_a a), Finset.sum_neg_distrib]
      refine congrArg Neg.neg ?_
      have hswap2 : (∑ a : NonLocalPauli, ∑ k ∈ S with a ∈ detEdgesOnTriangle u k, τk k) =
          ∑ k ∈ S, ∑ a ∈ detEdgesOnTriangle u k, τk k := by
        have h1 : (∑ a : NonLocalPauli, ∑ k ∈ S with a ∈ detEdgesOnTriangle u k, τk k) =
            ∑ a : NonLocalPauli,
              ∑ k ∈ S, if a ∈ detEdgesOnTriangle u k then τk k else 0 :=
          Finset.sum_congr rfl fun a _ => by rw [Finset.sum_filter]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter]; congr 1; ext a; simp
      rw [hswap2, ← hS_part.1, Finset.sum_union hS_part.2]
      have hS0_zero : (∑ k ∈ S0, ∑ a ∈ detEdgesOnTriangle u k, τk k) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [(Finset.mem_filter.mp hk).2, Finset.sum_empty]
      have hS1_eq : (∑ k ∈ S1, ∑ a ∈ detEdgesOnTriangle u k, τk k) = ∑ k ∈ S1, τk k :=
        Finset.sum_congr rfl fun k hk => by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hS1_card_eq_one k hk)
          rw [ha, Finset.sum_singleton]
      rw [hS0_zero, zero_add, hS1_eq]
    have hfull : ∑ k ∈ S, τk k = ∑ k ∈ S1, τk k := by rw [hlin_lhs, hswap, hdet_rhs, neg_neg]
    rw [← hS_part.1, Finset.sum_union hS_part.2] at hfull
    linarith
  have hprod_S0 : Even S0.card ∧ (∏ k ∈ S0, τk k) = (-1 : ℝ) ^ (S0.card / 2) := by
    let S0pos := S0.filter (fun k => τk k = 1)
    let S0neg := S0.filter (fun k => τk k = -1)
    have hτ_k : ∀ k ∈ S0, τk k = 1 ∨ τk k = -1 := fun k hk => by
      have hkS := (Finset.mem_filter.mp hk).1
      dsimp only [τk]; simp only [hkS, ↓reduceDIte]
      exact hτ_pm _ (Finset.mem_filter.mp (vertOf_spec k hkS).1).2
    have hdisj : Disjoint S0pos S0neg := Finset.disjoint_filter.mpr fun k _ h1 h2 => by linarith
    have hunion : S0pos ∪ S0neg = S0 := Finset.ext fun k => by
      simp only [Finset.mem_union, Finset.mem_filter, S0pos, S0neg]
      exact ⟨fun h => h.elim And.left And.left, fun hk =>
        (hτ_k k hk).elim (fun h1 => Or.inl ⟨hk, h1⟩) (fun hm1 => Or.inr ⟨hk, hm1⟩)⟩
    have hcard_sum : S0.card = S0pos.card + S0neg.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hsum_rw : (S0pos.card : ℝ) - S0neg.card = 0 := by
      calc (S0pos.card : ℝ) - S0neg.card
          = ∑ _ ∈ S0pos, (1 : ℝ) + ∑ _ ∈ S0neg, (-1 : ℝ) := by simp; ring
        _ = ∑ k ∈ S0pos, τk k + ∑ k ∈ S0neg, τk k := by
            congr 1
            · exact Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2.symm
            · exact Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2.symm
        _ = ∑ k ∈ S0, τk k := by rw [← Finset.sum_union hdisj, hunion]
        _ = 0 := hsum_tau_zero
    have hcard_eq : S0pos.card = S0neg.card := by exact_mod_cast (sub_eq_zero.mp hsum_rw)
    have heven : Even S0.card := ⟨S0neg.card, by omega⟩
    refine ⟨heven, ?_⟩
    rw [show S0.card / 2 = S0neg.card by omega, ← hunion, Finset.prod_union hdisj]
    have hp1 : ∏ k ∈ S0pos, τk k = 1 := Finset.prod_eq_one fun k hk => (Finset.mem_filter.mp hk).2
    have hm1 : ∏ k ∈ S0neg, τk k = (-1 : ℝ) ^ S0neg.card := by
      calc ∏ k ∈ S0neg, τk k = ∏ _ ∈ S0neg, (-1 : ℝ) :=
            Finset.prod_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
        _ = (-1 : ℝ) ^ S0neg.card := Finset.prod_const (-1 : ℝ)
    rw [hp1, one_mul, hm1]
  -- Step 2: Product of `τk k * coeffK k a` over non-deterministic edges in S.
  let triSign : Fin 6 → ℝ := fun k => if k ∈ ({0, 1, 2} : Finset (Fin 6)) then 1 else -1
  let M : Finset NonLocalPauli :=
    Finset.univ.filter (fun a => a ∉ detEdges u ∧ rowOf a ∈ R ∧ colOf a ∈ K)
  let detEdgeOf : ∀ k ∈ S1, NonLocalPauli := fun k hk =>
    (Finset.card_eq_one.mp (hS1_card_eq_one k hk)).choose
  have detEdgeOf_spec : ∀ k (hk : k ∈ S1), detEdgesOnTriangle u k = {detEdgeOf k hk} :=
    fun k hk => (Finset.card_eq_one.mp (hS1_card_eq_one k hk)).choose_spec
  have hprod_lhs : (∏ k ∈ S, ∏ a ∈ triPaulis k \ detEdges u, τk k * coeffK k a) =
      (-1 : ℝ) ^ M.card := by
    have hpart_all : ∀ k ∈ S, (triPaulis k \ detEdges u) =
        M.filter (fun a => k = rowOf a ∨ k = colOf a) := fun k hk => by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, M]
      obtain ⟨hr0, hc0, htri_eq, _⟩ := rowOf_spec a
      rw [htri_eq k]
      refine ⟨fun ⟨hrc, hand⟩ => ?_, fun ⟨⟨hand, _, _⟩, hrc⟩ => ⟨hrc, hand⟩⟩
      have hk_rc : rowOf a ∈ R ∨ colOf a ∈ K := by
        rcases hrc with rfl | rfl
        · exact Or.inl (Finset.mem_inter.mpr ⟨hk, hr0⟩)
        · exact Or.inr (Finset.mem_inter.mpr ⟨hk, hc0⟩)
      refine ⟨⟨hand, ?_, ?_⟩, hrc⟩
      · exact hk_rc.elim id (hdet_of_half a hand).2
      · exact hk_rc.elim (hdet_of_half a hand).1 id
    have hrew : (∏ k ∈ S, ∏ a ∈ triPaulis k \ detEdges u, τk k * coeffK k a) =
        ∏ k ∈ S, ∏ a ∈ M, if k = rowOf a ∨ k = colOf a then τk k * coeffK k a else 1 :=
      Finset.prod_congr rfl fun k hk => by rw [hpart_all k hk, Finset.prod_filter]
    rw [hrew, Finset.prod_comm]
    calc ∏ a ∈ M, ∏ k ∈ S, (if k = rowOf a ∨ k = colOf a then τk k * coeffK k a else 1)
        = ∏ _ ∈ M, (-1 : ℝ) := Finset.prod_congr rfl fun a ha => ?_
      _ = (-1 : ℝ) ^ M.card := Finset.prod_const (-1 : ℝ)
    have haM := Finset.mem_filter.mp ha
    have hrS : rowOf a ∈ S := (Finset.mem_inter.mp haM.2.2.1).1
    have hcS : colOf a ∈ S := (Finset.mem_inter.mp haM.2.2.2).1
    obtain ⟨_, _, htri_eq, hrc_ne⟩ := rowOf_spec a
    have hsub2 : ({rowOf a, colOf a} : Finset (Fin 6)) ⊆ S := fun k hk =>
      (Finset.mem_insert.mp hk).elim (fun h => h ▸ hrS) (fun h => Finset.mem_singleton.mp h ▸ hcS)
    rw [← Finset.prod_subset hsub2]
    · rw [Finset.prod_pair hrc_ne,
        ite_eq_left_iff.mpr (fun h => absurd (Or.inl rfl) h),
        ite_eq_left_iff.mpr (fun h => absurd (Or.inr rfl) h)]
      have hvr := vertOf_spec (rowOf a) hrS
      have hvc := vertOf_spec (colOf a) hcS
      have hne_v : vertOf (rowOf a) hrS ≠ vertOf (colOf a) hcS := fun h =>
        hrc_ne (hvr.2.symm.trans ((congrArg (merminVertTri u) h).trans hvc.2))
      have hsum0 := hlink_eq _ _ (Finset.mem_filter.mp hvr.1).2
        (Finset.mem_filter.mp hvc.1).2 hne_v a haM.2.1
        (by rw [hvr.2]; exact (htri_eq _).mpr (Or.inl rfl))
        (by rw [hvc.2]; exact (htri_eq _).mpr (Or.inr rfl))
      have hsq_v : (τk (rowOf a) * coeffK (rowOf a) a) ^ 2 = 1 := by
        dsimp only [τk, coeffK]; simp only [hrS, ↓reduceDIte, mul_pow]
        rw [hτ2 _ (Finset.mem_filter.mp hvr.1).2, one_mul, merminIncidenceCoeff_sq_of_mem u
          (vertOf (rowOf a) hrS)
          (by rw [hvr.2]; exact (mem_triPaulis_iff _ _).mp ((htri_eq _).mpr (Or.inl rfl)))]
      have hneg : τk (colOf a) * coeffK (colOf a) a = -(τk (rowOf a) * coeffK (rowOf a) a) := by
        dsimp only [τk, coeffK] at hsq_v ⊢; simp only [hrS, hcS, ↓reduceDIte]; linarith
      rw [hneg]; linarith
    · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
  have hS1_factor : ∀ k (hk : k ∈ S1),
      (∏ a ∈ triPaulis k \ detEdges u, τk k * coeffK k a) = triSign k * (-u (detEdgeOf k hk)) := by
    intro k hk
    have hkS := (Finset.mem_filter.mp hk).1
    have hdet_eq := detEdgeOf_spec k hk
    have ha_det : detEdgeOf k hk ∈ detEdgesOnTriangle u k := hdet_eq ▸ Finset.mem_singleton_self _
    have ha_d := (mem_detEdgesOnTriangle_iff u k _).mp ha_det
    have ha_tri : detEdgeOf k hk ∈ triPaulis k := (mem_triPaulis_iff _ _).mpr ha_d.2
    have hsdiff : triPaulis k \ detEdges u = (triPaulis k).erase (detEdgeOf k hk) := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_erase]
      exact ⟨fun ⟨hat, hand⟩ => ⟨fun h => hand (h ▸ ha_d.1), hat⟩,
        fun ⟨hne, hat⟩ => ⟨hat, fun had => hne (Finset.mem_singleton.mp (hdet_eq ▸
          (mem_detEdgesOnTriangle_iff u k a).mpr ⟨had, (mem_triPaulis_iff _ _).mp hat⟩))⟩⟩
    rw [hsdiff, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem ha_tri, card_triPaulis]
    have hτsq : (τk k) ^ 2 = 1 := by
      dsimp only [τk]; simp only [hkS, ↓reduceDIte]
      exact hτ2 _ (Finset.mem_filter.mp (vertOf_spec k hkS).1).2
    rw [show (3 - 1 : ℕ) = 2 by omega, hτsq, one_mul]
    have hpt := prod_merminIncidenceCoeff_triPaulis u (vertOf k hkS)
    rw [(vertOf_spec k hkS).2] at hpt
    have hsplit := Finset.mul_prod_erase (triPaulis k)
      (fun a => merminIncidenceCoeff (vertOf k hkS).1 a) ha_tri
    have hcsign := detEdge_sign_of_active_merminVert hu (vertOf k hkS)
      ((vertOf_spec k hkS).2.symm ▸ ha_d.2) ha_d.1
    have husq : u (detEdgeOf k hk) ^ 2 = 1 := by
      rw [← sq_abs, (mem_detEdges_iff u _).mp ha_d.1, one_pow]
    have hcoeff_val : coeffK k (detEdgeOf k hk) = -u (detEdgeOf k hk) := by
      dsimp only [coeffK]; simp only [hkS, ↓reduceDIte]
      have hzero : (merminIncidenceCoeff (vertOf k hkS).1 (detEdgeOf k hk) +
          u (detEdgeOf k hk)) * u (detEdgeOf k hk) = 0 := by linear_combination hcsign + husq
      have hu0 : u (detEdgeOf k hk) ≠ 0 := fun h0 => by rw [h0] at husq; norm_num at husq
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hzero).resolve_right hu0)
    have hcoeff_sq : coeffK k (detEdgeOf k hk) ^ 2 = 1 := by rw [hcoeff_val, neg_sq, husq]
    have hprod_rest : (∏ a ∈ (triPaulis k).erase (detEdgeOf k hk), coeffK k a) =
        coeffK k (detEdgeOf k hk) * triSign k := by
      have h1 : coeffK k (detEdgeOf k hk) *
          (∏ a ∈ (triPaulis k).erase (detEdgeOf k hk), coeffK k a) = triSign k := by
        dsimp only [coeffK]; simp only [hkS, ↓reduceDIte]; exact hsplit.trans hpt
      calc ∏ a ∈ (triPaulis k).erase (detEdgeOf k hk), coeffK k a
          = coeffK k (detEdgeOf k hk) ^ 2 *
            ∏ a ∈ (triPaulis k).erase (detEdgeOf k hk), coeffK k a := by rw [hcoeff_sq, one_mul]
        _ = coeffK k (detEdgeOf k hk) * (coeffK k (detEdgeOf k hk) *
            ∏ a ∈ (triPaulis k).erase (detEdgeOf k hk), coeffK k a) := by ring
        _ = coeffK k (detEdgeOf k hk) * triSign k := by rw [h1]
    rw [hprod_rest, hcoeff_val]; ring
  have hprod_rhs : (∏ k ∈ S, ∏ a ∈ triPaulis k \ detEdges u, τk k * coeffK k a) =
      (∏ k ∈ S0, τk k) * (∏ k ∈ S, triSign k) * (-1 : ℝ) ^ S1.card *
        (∏ k ∈ S1.attach, u (detEdgeOf k.1 k.2)) := by
    have hS0_factor : ∀ k ∈ S0,
        (∏ a ∈ triPaulis k \ detEdges u, τk k * coeffK k a) = τk k * triSign k := fun k hk => by
      have hkS := (Finset.mem_filter.mp hk).1
      have hsdiff : triPaulis k \ detEdges u = triPaulis k := Finset.sdiff_eq_self_iff_disjoint.mpr
        (Finset.disjoint_left.mpr fun a ha had => Finset.notMem_empty a
          ((Finset.mem_filter.mp hk).2 ▸ (mem_detEdgesOnTriangle_iff u k a).mpr
            ⟨had, (mem_triPaulis_iff _ _).mp ha⟩))
      rw [hsdiff, Finset.prod_mul_distrib, Finset.prod_const, card_triPaulis]
      have hτsq : (τk k) ^ 2 = 1 := by
        dsimp only [τk]; simp only [hkS, ↓reduceDIte]
        exact hτ2 _ (Finset.mem_filter.mp (vertOf_spec k hkS).1).2
      rw [show (τk k) ^ 3 = τk k by calc (τk k) ^ 3 = (τk k) ^ 2 * τk k := by ring
        _ = τk k := by rw [hτsq, one_mul]]
      congr 1; dsimp only [coeffK]; simp only [hkS, ↓reduceDIte]
      have hpt := prod_merminIncidenceCoeff_triPaulis u (vertOf k hkS)
      rwa [(vertOf_spec k hkS).2] at hpt
    have h0 : (∏ k ∈ S0, ∏ a ∈ triPaulis k \ detEdges u, τk k * coeffK k a) =
        (∏ k ∈ S0, τk k) * (∏ k ∈ S0, triSign k) := by
      rw [Finset.prod_congr rfl hS0_factor, Finset.prod_mul_distrib]
    have h1 : (∏ k ∈ S1, ∏ a ∈ triPaulis k \ detEdges u, τk k * coeffK k a) =
        (∏ k ∈ S1, triSign k) * (-1 : ℝ) ^ S1.card *
          (∏ k ∈ S1.attach, u (detEdgeOf k.1 k.2)) := by
      rw [← Finset.prod_attach S1 (fun k => ∏ a ∈ triPaulis k \ detEdges u, τk k * coeffK k a)]
      have h1a : (∏ k ∈ S1.attach, ∏ a ∈ triPaulis k.1 \ detEdges u, τk k.1 * coeffK k.1 a) =
          ∏ k ∈ S1.attach, (triSign k.1 * ((-1 : ℝ) * u (detEdgeOf k.1 k.2))) :=
        Finset.prod_congr rfl fun k _ => by rw [hS1_factor k.1 k.2]; ring
      rw [h1a, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_attach, Finset.prod_attach S1 triSign]
      ring
    calc ∏ k ∈ S, ∏ a ∈ triPaulis k \ detEdges u, τk k * coeffK k a
        = (∏ k ∈ S0, ∏ a ∈ triPaulis k \ detEdges u, τk k * coeffK k a) *
          (∏ k ∈ S1, ∏ a ∈ triPaulis k \ detEdges u, τk k * coeffK k a) := by
          rw [← hS_part.1, Finset.prod_union hS_part.2]
      _ = (∏ k ∈ S0, τk k) * ((∏ k ∈ S0, triSign k) * (∏ k ∈ S1, triSign k)) *
          (-1 : ℝ) ^ S1.card * (∏ k ∈ S1.attach, u (detEdgeOf k.1 k.2)) := by
          rw [h0, h1]; ring
      _ = (∏ k ∈ S0, τk k) * (∏ k ∈ S, triSign k) * (-1 : ℝ) ^ S1.card *
          (∏ k ∈ S1.attach, u (detEdgeOf k.1 k.2)) := by
          rw [← Finset.prod_union hS_part.2, hS_part.1]
  -- Step 3: Evaluate (∏ k ∈ S, triSign k), M.card, and boundary det-edge product.
  have hS_split : R ∪ K = S ∧ Disjoint R K := by
    refine ⟨Finset.ext fun k => ?_, Finset.disjoint_left.mpr fun k hkR hkK =>
      row_col_disj (Finset.mem_inter.mp hkR).2 (Finset.mem_inter.mp hkK).2 rfl⟩
    simp only [Finset.mem_union, Finset.mem_inter, R, K]
    refine ⟨fun h => h.elim And.left And.left, fun hk => ?_⟩
    have hsplit : k ∈ ({0, 1, 2} : Finset (Fin 6)) ∨ k ∈ ({3, 4, 5} : Finset (Fin 6)) := by
      fin_cases k <;> simp
    exact hsplit.elim (fun h => Or.inl ⟨hk, h⟩) (fun h => Or.inr ⟨hk, h⟩)
  have hS_card : S.card = R.card + K.card := by
    rw [← hS_split.1, Finset.card_union_of_disjoint hS_split.2]
  have hprod_triSign : (∏ k ∈ S, triSign k) = (-1 : ℝ) ^ K.card := by
    rw [← hS_split.1, Finset.prod_union hS_split.2]
    have hR_one : ∏ k ∈ R, triSign k = 1 := Finset.prod_eq_one fun k hk => by
      dsimp only [triSign]; simp [(Finset.mem_inter.mp hk).2]
    have hK_neg : ∏ k ∈ K, triSign k = (-1 : ℝ) ^ K.card := by
      calc ∏ k ∈ K, triSign k = ∏ _ ∈ K, (-1 : ℝ) := Finset.prod_congr rfl fun k hk => by
            dsimp only [triSign]
            have hnot : k ∉ ({0, 1, 2} : Finset (Fin 6)) := fun h =>
              row_col_disj h (Finset.mem_inter.mp hk).2 rfl
            simp [hnot]
        _ = (-1 : ℝ) ^ K.card := Finset.prod_const (-1 : ℝ)
    rw [hR_one, one_mul, hK_neg]
  let E_in : Finset NonLocalPauli :=
    Finset.univ.filter (fun a => a ∈ detEdges u ∧ rowOf a ∈ R ∧ colOf a ∈ K)
  let allRC : Finset NonLocalPauli := Finset.univ.filter (fun a => rowOf a ∈ R ∧ colOf a ∈ K)
  have hM_card : M.card + E_in.card = R.card * K.card := by
    have hunion : M ∪ E_in = allRC := Finset.ext fun a => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, M, E_in, allRC]
      tauto
    have hdisj : Disjoint M E_in := Finset.disjoint_filter.mpr fun a _ h1 h2 => h1.1 h2.1
    have hcard_all : allRC.card = R.card * K.card := by
      have hbij : (R ×ˢ K).card = allRC.card := by
        refine Finset.card_bij (fun p _ => rcEdge p.1 p.2) (fun p hp => ?_)
          (fun p1 hp1 p2 hp2 heq => ?_) (fun a ha => ?_)
        · have hp' := Finset.mem_product.mp hp
          have hs := rcEdge_spec (Finset.mem_inter.mp hp'.1).2 (Finset.mem_inter.mp hp'.2).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2.1.symm ▸ hp'.1,
            hs.2.2.2.symm ▸ hp'.2⟩
        · have hp1' := Finset.mem_product.mp hp1
          have hp2' := Finset.mem_product.mp hp2
          have hs1 := rcEdge_spec (Finset.mem_inter.mp hp1'.1).2 (Finset.mem_inter.mp hp1'.2).2
          have hs2 := rcEdge_spec (Finset.mem_inter.mp hp2'.1).2 (Finset.mem_inter.mp hp2'.2).2
          exact Prod.ext (hs1.2.2.1.symm.trans (heq ▸ hs2.2.2.1))
            (hs1.2.2.2.symm.trans (heq ▸ hs2.2.2.2))
        · obtain ⟨_, hrR, hcK⟩ := Finset.mem_filter.mp ha
          exact ⟨(rowOf a, colOf a), Finset.mem_product.mpr ⟨hrR, hcK⟩,
            rcEdge_eq_of_mem (Finset.mem_inter.mp hrR).2 (Finset.mem_inter.mp hcK).2
              ((rowOf_spec a).2.2.1 _ |>.mpr (Or.inl rfl))
              ((rowOf_spec a).2.2.1 _ |>.mpr (Or.inr rfl))⟩
      rw [← hbij, Finset.card_product]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard_all]
  let S1_in : Finset (Fin 6) := S.filter (fun k => ∃ a ∈ E_in, a ∈ triPaulis k)
  let S1_out : Finset (Fin 6) := S.filter (fun k => ∀ a ∈ E_in, a ∉ triPaulis k) ∩ S1
  have hE_in_bij_row : ∀ a ∈ E_in, rowOf a ∈ S1 ∧ detEdgesOnTriangle u (rowOf a) = {a} := by
    intro a ha; have ha' := Finset.mem_filter.mp ha
    have ha_det : a ∈ detEdgesOnTriangle u (rowOf a) := (mem_detEdgesOnTriangle_iff u _ a).mpr
      ⟨ha'.2.1, (mem_triPaulis_iff _ _).mp ((rowOf_spec a).2.2.1 _ |>.mpr (Or.inl rfl))⟩
    have hrS1 : rowOf a ∈ S1 := Finset.mem_filter.mpr
      ⟨(Finset.mem_inter.mp ha'.2.2.1).1, ⟨a, ha_det⟩⟩
    exact ⟨hrS1, Finset.eq_singleton_iff_unique_mem.mpr ⟨ha_det, fun b hb =>
      Finset.card_le_one.mp ((hS1_card_eq_one _ hrS1) ▸ le_rfl) b hb a ha_det⟩⟩
  have hE_in_bij_col : ∀ a ∈ E_in, colOf a ∈ S1 ∧ detEdgesOnTriangle u (colOf a) = {a} := by
    intro a ha; have ha' := Finset.mem_filter.mp ha
    have ha_det : a ∈ detEdgesOnTriangle u (colOf a) := (mem_detEdgesOnTriangle_iff u _ a).mpr
      ⟨ha'.2.1, (mem_triPaulis_iff _ _).mp ((rowOf_spec a).2.2.1 _ |>.mpr (Or.inr rfl))⟩
    have hcS1 : colOf a ∈ S1 := Finset.mem_filter.mpr
      ⟨(Finset.mem_inter.mp ha'.2.2.2).1, ⟨a, ha_det⟩⟩
    exact ⟨hcS1, Finset.eq_singleton_iff_unique_mem.mpr ⟨ha_det, fun b hb =>
      Finset.card_le_one.mp ((hS1_card_eq_one _ hcS1) ▸ le_rfl) b hb a ha_det⟩⟩
  have hS1_in_eq : S1_in = E_in.image rowOf ∪ E_in.image colOf := by
    ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, S1_in]
    exact ⟨fun ⟨_, a, ha, hat⟩ => ((rowOf_spec a).2.2.1 k |>.mp hat).elim
        (fun h => Or.inl ⟨a, ha, h.symm⟩) (fun h => Or.inr ⟨a, ha, h.symm⟩),
      fun h => h.elim
        (fun ⟨a, ha, he⟩ => ⟨he ▸ (Finset.mem_inter.mp (Finset.mem_filter.mp ha).2.2.1).1,
          a, ha, he ▸ (rowOf_spec a).2.2.1 _ |>.mpr (Or.inl rfl)⟩)
        (fun ⟨a, ha, he⟩ => ⟨he ▸ (Finset.mem_inter.mp (Finset.mem_filter.mp ha).2.2.2).1,
          a, ha, he ▸ (rowOf_spec a).2.2.1 _ |>.mpr (Or.inr rfl)⟩)⟩
  have hS1_in_sub : S1_in ⊆ S1 := by
    rw [hS1_in_eq]
    intro k hk
    rcases Finset.mem_union.mp hk with hk1 | hk2
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk1; exact (hE_in_bij_row a ha).1
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk2; exact (hE_in_bij_col a ha).1
  have hS1_in_card : S1_in.card = 2 * E_in.card := by
    rw [hS1_in_eq, Finset.card_union_of_disjoint]
    · have hinj_r : Set.InjOn rowOf (E_in : Set NonLocalPauli) := fun a ha b hb heq =>
        Finset.singleton_injective ((heq ▸ (hE_in_bij_row a ha).2).symm.trans
          (hE_in_bij_row b hb).2)
      have hinj_c : Set.InjOn colOf (E_in : Set NonLocalPauli) := fun a ha b hb heq =>
        Finset.singleton_injective ((heq ▸ (hE_in_bij_col a ha).2).symm.trans
          (hE_in_bij_col b hb).2)
      rw [Finset.card_image_of_injOn hinj_r, Finset.card_image_of_injOn hinj_c, two_mul]
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hk1
      obtain ⟨b, _, heq⟩ := Finset.mem_image.mp hk2
      exact row_col_disj (rowOf_spec a).1 (rowOf_spec b).2.1 heq.symm
  have hS1_split : S1_in ∪ S1_out = S1 ∧ Disjoint S1_in S1_out := by
    refine ⟨Finset.ext fun k => ?_, Finset.disjoint_left.mpr fun k hk1 hk2 => ?_⟩
    · simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, S1_in, S1_out]
      constructor
      · rintro (⟨hkS, a, ha, hat⟩ | ⟨_, hkS1⟩)
        · exact hS1_in_sub (Finset.mem_filter.mpr ⟨hkS, a, ha, hat⟩)
        · exact hkS1
      · intro hkS1
        by_cases hex : ∃ a ∈ E_in, a ∈ triPaulis k
        · exact Or.inl ⟨(Finset.mem_filter.mp hkS1).1, hex⟩
        · push Not at hex; exact Or.inr ⟨⟨(Finset.mem_filter.mp hkS1).1, hex⟩, hkS1⟩
    · obtain ⟨_, a, ha, hat⟩ := Finset.mem_filter.mp hk1
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hk2).1).2 a ha hat
  have hprod_S1_in : (∏ k ∈ S1_in.attach, u (detEdgeOf k.1 (hS1_in_sub k.2))) = 1 := by
    let g_r : E_in → {k : Fin 6 // k ∈ S1_in} := fun a =>
      ⟨rowOf a.1, Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp a.2).2.2.1).1,
        a.1, a.2, (rowOf_spec a.1).2.2.1 _ |>.mpr (Or.inl rfl)⟩⟩
    let g_c : E_in → {k : Fin 6 // k ∈ S1_in} := fun a =>
      ⟨colOf a.1, Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp a.2).2.2.2).1,
        a.1, a.2, (rowOf_spec a.1).2.2.1 _ |>.mpr (Or.inr rfl)⟩⟩
    have hsplit_att : S1_in.attach = Finset.univ.image g_r ∪ Finset.univ.image g_c := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_attach, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, true_iff]
      obtain ⟨_, a, ha, hat⟩ := Finset.mem_filter.mp hk
      exact ((rowOf_spec a).2.2.1 k |>.mp hat).elim
        (fun h => Or.inl ⟨⟨a, ha⟩, Subtype.ext h.symm⟩)
        (fun h => Or.inr ⟨⟨a, ha⟩, Subtype.ext h.symm⟩)
    have hdisj_rc : Disjoint (Finset.univ.image g_r) (Finset.univ.image g_c) := by
      rw [Finset.disjoint_left]
      rintro ⟨k, _⟩ hk1 hk2
      obtain ⟨a, _, heq1⟩ := Finset.mem_image.mp hk1
      obtain ⟨b, _, heq2⟩ := Finset.mem_image.mp hk2
      have h1 : k = rowOf a.1 := (congrArg Subtype.val heq1).symm
      have h2 : k = colOf b.1 := (congrArg Subtype.val heq2).symm
      exact row_col_disj (rowOf_spec a.1).1 (rowOf_spec b.1).2.1 (h1.symm.trans h2)
    have hinj_gr : Function.Injective g_r := fun a b heq => by
      have hk : rowOf a.1 = rowOf b.1 := congrArg Subtype.val heq
      exact Subtype.ext (Finset.singleton_injective
        ((hk ▸ (hE_in_bij_row a.1 a.2).2).symm.trans (hE_in_bij_row b.1 b.2).2))
    have hinj_gc : Function.Injective g_c := fun a b heq => by
      have hk : colOf a.1 = colOf b.1 := congrArg Subtype.val heq
      exact Subtype.ext (Finset.singleton_injective
        ((hk ▸ (hE_in_bij_col a.1 a.2).2).symm.trans (hE_in_bij_col b.1 b.2).2))
    rw [hsplit_att, Finset.prod_union hdisj_rc, Finset.prod_image (fun x _ y _ h => hinj_gr h),
      Finset.prod_image (fun x _ y _ h => hinj_gc h)]
    have hgr_val : ∀ a : E_in, u (detEdgeOf (g_r a).1 (hS1_in_sub (g_r a).2)) = u a.1 :=
      fun a => congrArg u (Finset.singleton_injective
        ((detEdgeOf_spec (g_r a).1 (hS1_in_sub (g_r a).2)).symm.trans
          (hE_in_bij_row a.1 a.2).2))
    have hgc_val : ∀ a : E_in, u (detEdgeOf (g_c a).1 (hS1_in_sub (g_c a).2)) = u a.1 :=
      fun a => congrArg u (Finset.singleton_injective
        ((detEdgeOf_spec (g_c a).1 (hS1_in_sub (g_c a).2)).symm.trans
          (hE_in_bij_col a.1 a.2).2))
    rw [Finset.prod_congr rfl (fun a _ => hgr_val a),
      Finset.prod_congr rfl (fun a _ => hgc_val a), ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun a _ => ?_
    rw [← sq, ← sq_abs, (mem_detEdges_iff u _).mp (Finset.mem_filter.mp a.2).2.1, one_pow]
  let Rmiss := ({0, 1, 2} : Finset (Fin 6)) \ R
  let Kmiss := ({3, 4, 5} : Finset (Fin 6)) \ K
  have hRmiss_card : Rmiss.card = 3 - R.card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,
      show ({0, 1, 2} : Finset (Fin 6)).card = 3 by decide]
  have hKmiss_card : Kmiss.card = 3 - K.card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,
      show ({3, 4, 5} : Finset (Fin 6)).card = 3 by decide]
  have h_out_det : ∀ r ∈ ({0, 1, 2} : Finset (Fin 6)), ∀ c ∈ ({3, 4, 5} : Finset (Fin 6)),
      ((r ∈ R ∧ c ∈ Kmiss) ∨ (r ∈ Rmiss ∧ c ∈ K)) → rcEdge r c ∈ detEdges u := by
    intro r hr c hc hcase
    by_contra hand
    obtain ⟨_, _, hreq, hceq⟩ := rcEdge_spec hr hc
    rcases hcase with ⟨hrR, hcKm⟩ | ⟨hrRm, hcK⟩
    · exact (Finset.mem_sdiff.mp hcKm).2 (hceq ▸ (hdet_of_half _ hand).1 (hreq.symm ▸ hrR))
    · exact (Finset.mem_sdiff.mp hrRm).2 (hreq ▸ (hdet_of_half _ hand).2 (hceq.symm ▸ hcK))
  have hR_case :
      ∀ c0 ∈ Kmiss, (∀ r ∈ R, rcEdge r c0 ∈ detEdgesOnTriangle u r) ∧ (Kmiss = {c0}) := by
    intro c0 hc0
    have hc0' := Finset.mem_sdiff.mp hc0
    have hKcard2 : K.card = 2 := by
      have : 0 < Kmiss.card := Finset.card_pos.mpr ⟨c0, hc0⟩; omega
    refine ⟨fun r hr => ?_, Finset.eq_singleton_iff_unique_mem.mpr ⟨hc0, fun x hx =>
      Finset.card_le_one.mp (by omega : Kmiss.card ≤ 1) x hx c0 hc0⟩⟩
    have hr' := (Finset.mem_inter.mp hr).2
    exact (mem_detEdgesOnTriangle_iff u r _).mpr
      ⟨h_out_det r hr' c0 hc0'.1 (Or.inl ⟨hr, hc0⟩),
       (mem_triPaulis_iff _ _).mp (rcEdge_spec hr' hc0'.1).1⟩
  have hK_case :
      ∀ r0 ∈ Rmiss, (∀ c ∈ K, rcEdge r0 c ∈ detEdgesOnTriangle u c) ∧ (Rmiss = {r0}) := by
    intro r0 hr0
    have hr0' := Finset.mem_sdiff.mp hr0
    have hRcard2 : R.card = 2 := by
      have : 0 < Rmiss.card := Finset.card_pos.mpr ⟨r0, hr0⟩; omega
    refine ⟨fun c hc => ?_, Finset.eq_singleton_iff_unique_mem.mpr ⟨hr0, fun x hx =>
      Finset.card_le_one.mp (by omega : Rmiss.card ≤ 1) x hx r0 hr0⟩⟩
    have hc' := (Finset.mem_inter.mp hc).2
    exact (mem_detEdgesOnTriangle_iff u c _).mpr
      ⟨h_out_det r0 hr0'.1 c hc' (Or.inr ⟨hr0, hc⟩),
       (mem_triPaulis_iff _ _).mp (rcEdge_spec hr0'.1 hc').2.1⟩
  have hR_sub_out : ∀ c0 ∈ Kmiss, R ⊆ S1_out := fun c0 hc0 r hr => by
    have ha_det := (hR_case c0 hc0).1 r hr
    have hrS1 : r ∈ S1 := Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hr).1, ⟨rcEdge r c0, ha_det⟩⟩
    have hdet_eq : detEdgesOnTriangle u r = {rcEdge r c0} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨ha_det, fun b hb => Finset.card_le_one.mp ((hS1_card_eq_one r hrS1) ▸ le_rfl) b hb _ ha_det⟩
    have hno_in : ∀ b ∈ E_in, b ∉ triPaulis r := fun b hb hbt => by
      have hba : b = rcEdge r c0 := Finset.mem_singleton.mp (hdet_eq ▸
        (mem_detEdgesOnTriangle_iff u r b).mpr
          ⟨(Finset.mem_filter.mp hb).2.1, (mem_triPaulis_iff _ _).mp hbt⟩)
      have hcol := (rcEdge_spec (Finset.mem_inter.mp hr).2 (Finset.mem_sdiff.mp hc0).1).2.2.2
      exact (Finset.mem_sdiff.mp hc0).2 (hcol ▸ hba ▸ (Finset.mem_filter.mp hb).2.2.2)
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hr).1, hno_in⟩, hrS1⟩
  have hK_sub_out : ∀ r0 ∈ Rmiss, K ⊆ S1_out := fun r0 hr0 c hc => by
    have ha_det := (hK_case r0 hr0).1 c hc
    have hcS1 : c ∈ S1 := Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hc).1, ⟨rcEdge r0 c, ha_det⟩⟩
    have hdet_eq : detEdgesOnTriangle u c = {rcEdge r0 c} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨ha_det, fun b hb => Finset.card_le_one.mp ((hS1_card_eq_one c hcS1) ▸ le_rfl) b hb _ ha_det⟩
    have hno_in : ∀ b ∈ E_in, b ∉ triPaulis c := fun b hb hbt => by
      have hba : b = rcEdge r0 c := Finset.mem_singleton.mp (hdet_eq ▸
        (mem_detEdgesOnTriangle_iff u c b).mpr
          ⟨(Finset.mem_filter.mp hb).2.1, (mem_triPaulis_iff _ _).mp hbt⟩)
      have hrow := (rcEdge_spec (Finset.mem_sdiff.mp hr0).1 (Finset.mem_inter.mp hc).2).2.2.1
      exact (Finset.mem_sdiff.mp hr0).2 (hrow ▸ hba ▸ (Finset.mem_filter.mp hb).2.2.1)
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hc).1, hno_in⟩, hcS1⟩
  have hS1_out_sub : S1_out ⊆ R ∪ K := fun k hk => by
    rw [hS_split.1]; exact (Finset.mem_filter.mp (Finset.mem_inter.mp hk).2).1
  have h_no_R_out : Kmiss = ∅ → ∀ r ∈ R, r ∉ S1_out := fun hKm r hr hr_out => by
    have hrS1 := (Finset.mem_inter.mp hr_out).2
    have hno_in := (Finset.mem_filter.mp (Finset.mem_inter.mp hr_out).1).2
    have ha_d := (mem_detEdgesOnTriangle_iff u r _).mp
      (detEdgeOf_spec r hrS1 ▸ Finset.mem_singleton_self _)
    have ha_tri : detEdgeOf r hrS1 ∈ triPaulis r := (mem_triPaulis_iff _ _).mpr ha_d.2
    have hcK : colOf (detEdgeOf r hrS1) ∈ K := by
      by_contra hcnot
      have hmem : colOf (detEdgeOf r hrS1) ∈ Kmiss :=
        Finset.mem_sdiff.mpr ⟨(rowOf_spec (detEdgeOf r hrS1)).2.1, hcnot⟩
      rw [hKm] at hmem; exact Finset.notMem_empty _ hmem
    have hreq : rowOf (detEdgeOf r hrS1) = r :=
      rowOf_eq_of_mem (Finset.mem_inter.mp hr).2 ha_tri
    exact absurd ha_tri (hno_in _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ha_d.1, hreq.symm ▸ hr, hcK⟩))
  have h_no_K_out : Rmiss = ∅ → ∀ c ∈ K, c ∉ S1_out := fun hRm c hc hc_out => by
    have hcS1 := (Finset.mem_inter.mp hc_out).2
    have hno_in := (Finset.mem_filter.mp (Finset.mem_inter.mp hc_out).1).2
    have ha_d := (mem_detEdgesOnTriangle_iff u c _).mp
      (detEdgeOf_spec c hcS1 ▸ Finset.mem_singleton_self _)
    have ha_tri : detEdgeOf c hcS1 ∈ triPaulis c := (mem_triPaulis_iff _ _).mpr ha_d.2
    have hrR : rowOf (detEdgeOf c hcS1) ∈ R := by
      by_contra hrnot
      have hmem : rowOf (detEdgeOf c hcS1) ∈ Rmiss :=
        Finset.mem_sdiff.mpr ⟨(rowOf_spec (detEdgeOf c hcS1)).1, hrnot⟩
      rw [hRm] at hmem; exact Finset.notMem_empty _ hmem
    have hceq : colOf (detEdgeOf c hcS1) = c :=
      colOf_eq_of_mem (Finset.mem_inter.mp hc).2 ha_tri
    exact absurd ha_tri (hno_in _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ha_d.1, hrR, hceq.symm ▸ hc⟩))
  have hS1_out_eq : S1_out =
      (if Kmiss.Nonempty then R else ∅) ∪ (if Rmiss.Nonempty then K else ∅) := by
    ext k; constructor
    · intro hk
      rcases Finset.mem_union.mp (hS1_out_sub hk) with hkR | hkK
      · refine Finset.mem_union_left _ ?_
        by_cases hKm : Kmiss.Nonempty
        · simp [hKm, hkR]
        · exact absurd hk (h_no_R_out (Finset.not_nonempty_iff_eq_empty.mp hKm) k hkR)
      · refine Finset.mem_union_right _ ?_
        by_cases hRm : Rmiss.Nonempty
        · simp [hRm, hkK]
        · exact absurd hk (h_no_K_out (Finset.not_nonempty_iff_eq_empty.mp hRm) k hkK)
    · intro hk
      rcases Finset.mem_union.mp hk with hkR | hkK
      · split_ifs at hkR with hKm
        · obtain ⟨c0, hc0⟩ := hKm; exact hR_sub_out c0 hc0 hkR
        · exact absurd hkR (Finset.notMem_empty k)
      · split_ifs at hkK with hRm
        · obtain ⟨r0, hr0⟩ := hRm; exact hK_sub_out r0 hr0 hkK
        · exact absurd hkK (Finset.notMem_empty k)
  have hdisj_out : Disjoint (if Kmiss.Nonempty then R else ∅) (if Rmiss.Nonempty then K else ∅) :=
    hS_split.2.mono (by split_ifs <;> simp) (by split_ifs <;> simp)
  have hKm_c : (if Kmiss.Nonempty then R else ∅).card = R.card * Kmiss.card := by
    split_ifs with hKm
    · have ⟨c0, hc0⟩ := hKm; simp [(hR_case c0 hc0).2]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hKm]
  have hRm_c : (if Rmiss.Nonempty then K else ∅).card = K.card * Rmiss.card := by
    split_ifs with hRm
    · have ⟨r0, hr0⟩ := hRm; simp [(hK_case r0 hr0).2]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hRm]
  have hcard_out : S1_out.card = R.card * Kmiss.card + K.card * Rmiss.card := by
    rw [hS1_out_eq, Finset.card_union_of_disjoint hdisj_out, hKm_c, hRm_c]
  let g_det : Fin 6 → ℝ := fun k => if hk : k ∈ S1 then u (detEdgeOf k hk) else 1
  have hprod_att : ∀ (T : Finset (Fin 6)) (hT : T ⊆ S1),
      (∏ k ∈ T.attach, u (detEdgeOf k.1 (hT k.2))) = ∏ k ∈ T, g_det k := fun T hT =>
    (Finset.prod_congr rfl fun k _ => by simp only [g_det, hT k.2, ↓reduceDIte]).trans
      (Finset.prod_attach T g_det)
  have hprod_S1_out : (∏ k ∈ S1_out.attach,
      u (detEdgeOf k.1 (Finset.mem_inter.mp k.2).2)) = (-1 : ℝ) ^ Kmiss.card := by
    rw [hprod_att S1_out fun _ hk => (Finset.mem_inter.mp hk).2]
    have hR_prod : ∀ c0 ∈ Kmiss, (∏ r ∈ R, g_det r) = ∏ r ∈ R, u (rcEdge r c0) := fun c0 hc0 =>
      Finset.prod_congr rfl fun r hr => by
        have hrS1 := (Finset.mem_inter.mp (hR_sub_out c0 hc0 hr)).2
        simp only [g_det, hrS1, ↓reduceDIte]
        exact congrArg u (Finset.singleton_injective ((detEdgeOf_spec r hrS1).symm.trans
          (Finset.eq_singleton_iff_unique_mem.mpr ⟨(hR_case c0 hc0).1 r hr, fun b hb =>
            Finset.card_le_one.mp ((hS1_card_eq_one r hrS1) ▸ le_rfl) b hb _
              ((hR_case c0 hc0).1 r hr)⟩)))
    have hK_prod : ∀ r0 ∈ Rmiss, (∏ c ∈ K, g_det c) = ∏ c ∈ K, u (rcEdge r0 c) := fun r0 hr0 =>
      Finset.prod_congr rfl fun c hc => by
        have hcS1 := (Finset.mem_inter.mp (hK_sub_out r0 hr0 hc)).2
        simp only [g_det, hcS1, ↓reduceDIte]
        exact congrArg u (Finset.singleton_injective ((detEdgeOf_spec c hcS1).symm.trans
          (Finset.eq_singleton_iff_unique_mem.mpr ⟨(hK_case r0 hr0).1 c hc, fun b hb =>
            Finset.card_le_one.mp ((hS1_card_eq_one c hcS1) ▸ le_rfl) b hb _
              ((hK_case r0 hr0).1 c hc)⟩)))
    have hinj_Rc : ∀ c0 ∈ Kmiss, Set.InjOn (fun r => rcEdge r c0) (R : Set (Fin 6)) :=
      fun c0 hc0 r1 hr1 r2 hr2 heq =>
        (rcEdge_spec (Finset.mem_inter.mp hr1).2 (Finset.mem_sdiff.mp hc0).1).2.2.1.symm.trans
          ((congrArg rowOf heq).trans
            (rcEdge_spec (Finset.mem_inter.mp hr2).2 (Finset.mem_sdiff.mp hc0).1).2.2.1)
    have hinj_Kr : ∀ r0 ∈ Rmiss, Set.InjOn (fun c => rcEdge r0 c) (K : Set (Fin 6)) :=
      fun r0 hr0 c1 hc1 c2 hc2 heq =>
        (rcEdge_spec (Finset.mem_sdiff.mp hr0).1 (Finset.mem_inter.mp hc1).2).2.2.2.symm.trans
          ((congrArg colOf heq).trans
            (rcEdge_spec (Finset.mem_sdiff.mp hr0).1 (Finset.mem_inter.mp hc2).2).2.2.2)
    have hcol_full :
        ∀ c0 ∈ Kmiss, triPaulis c0 ⊆ detEdges u ∧ (∏ a ∈ triPaulis c0, u a) = -1 := by
      intro c0 hc0
      have hc0' := Finset.mem_sdiff.mp hc0
      have hsub_R : R.image (fun r => rcEdge r c0) ⊆ detEdgesOnTriangle u c0 := by
        intro a ha; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
        exact (mem_detEdgesOnTriangle_iff u c0 _).mpr
          ⟨((mem_detEdgesOnTriangle_iff u r _).mp ((hR_case c0 hc0).1 r hr)).1,
           (mem_triPaulis_iff _ _).mp (rcEdge_spec (Finset.mem_inter.mp hr).2 hc0'.1).2.1⟩
      have hcard_ge2 : 2 ≤ (detEdgesOnTriangle u c0).card :=
        hR_ge2.1.trans ((Finset.card_image_of_injOn (hinj_Rc c0 hc0)).symm ▸
          Finset.card_le_card hsub_R)
      have hcard3 : (detEdgesOnTriangle u c0).card = 3 := by
        have hm := card_detEdgesOnTriangle_mem hu c0
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; omega
      have hsub_full : triPaulis c0 ⊆ detEdges u := by
        have heq_tri : detEdgesOnTriangle u c0 = triPaulis c0 := Finset.eq_of_subset_of_card_le
          (fun a ha => (mem_triPaulis_iff _ _).mpr ((mem_detEdgesOnTriangle_iff u c0 a).mp ha).2)
          (by rw [card_triPaulis, hcard3])
        exact fun a ha => ((mem_detEdgesOnTriangle_iff u c0 a).mp (heq_tri.symm ▸ ha)).1
      have hcnot : c0 ∉ ({0, 1, 2} : Finset (Fin 6)) := fun h => row_col_disj h hc0'.1 rfl
      refine ⟨hsub_full, ?_⟩
      rw [prod_det_tri_eq hu hsub_full]; simp [hcnot]
    have hrow_full :
        ∀ r0 ∈ Rmiss, triPaulis r0 ⊆ detEdges u ∧ (∏ a ∈ triPaulis r0, u a) = 1 := by
      intro r0 hr0
      have hr0' := Finset.mem_sdiff.mp hr0
      have hsub_K : K.image (fun c => rcEdge r0 c) ⊆ detEdgesOnTriangle u r0 := by
        intro a ha; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
        exact (mem_detEdgesOnTriangle_iff u r0 _).mpr
          ⟨((mem_detEdgesOnTriangle_iff u c _).mp ((hK_case r0 hr0).1 c hc)).1,
           (mem_triPaulis_iff _ _).mp (rcEdge_spec hr0'.1 (Finset.mem_inter.mp hc).2).1⟩
      have hcard_ge2 : 2 ≤ (detEdgesOnTriangle u r0).card :=
        hR_ge2.2.trans ((Finset.card_image_of_injOn (hinj_Kr r0 hr0)).symm ▸
          Finset.card_le_card hsub_K)
      have hcard3 : (detEdgesOnTriangle u r0).card = 3 := by
        have hm := card_detEdgesOnTriangle_mem hu r0
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; omega
      have hsub_full : triPaulis r0 ⊆ detEdges u := by
        have heq_tri : detEdgesOnTriangle u r0 = triPaulis r0 := Finset.eq_of_subset_of_card_le
          (fun a ha => (mem_triPaulis_iff _ _).mpr ((mem_detEdgesOnTriangle_iff u r0 a).mp ha).2)
          (by rw [card_triPaulis, hcard3])
        exact fun a ha => ((mem_detEdgesOnTriangle_iff u r0 a).mp (heq_tri.symm ▸ ha)).1
      refine ⟨hsub_full, ?_⟩
      rw [prod_det_tri_eq hu hsub_full]; simp [hr0'.1]
    have htri_col_part : ∀ c0 ∈ Kmiss,
        triPaulis c0 = R.image (fun r => rcEdge r c0) ∪ Rmiss.image (fun r => rcEdge r c0) := by
      intro c0 hc0; have hc0' := Finset.mem_sdiff.mp hc0
      ext a; simp only [Finset.mem_union, Finset.mem_image]
      refine ⟨fun ha => ?_, fun h => h.elim
        (fun ⟨r, hr, he⟩ => he ▸ (rcEdge_spec (Finset.mem_inter.mp hr).2 hc0'.1).2.1)
        (fun ⟨r, hr, he⟩ => he ▸ (rcEdge_spec (Finset.mem_sdiff.mp hr).1 hc0'.1).2.1)⟩
      obtain ⟨hr0, _, htri_eq, _⟩ := rowOf_spec a
      have heq := rcEdge_eq_of_mem hr0 hc0'.1 ((htri_eq _).mpr (Or.inl rfl)) ha
      by_cases hrR : rowOf a ∈ R
      · exact Or.inl ⟨rowOf a, hrR, heq⟩
      · exact Or.inr ⟨rowOf a, Finset.mem_sdiff.mpr ⟨hr0, hrR⟩, heq⟩
    have htri_row_part : ∀ r0 ∈ Rmiss,
        triPaulis r0 = K.image (fun c => rcEdge r0 c) ∪ Kmiss.image (fun c => rcEdge r0 c) := by
      intro r0 hr0; have hr0' := Finset.mem_sdiff.mp hr0
      ext a; simp only [Finset.mem_union, Finset.mem_image]
      refine ⟨fun ha => ?_, fun h => h.elim
        (fun ⟨c, hc, he⟩ => he ▸ (rcEdge_spec hr0'.1 (Finset.mem_inter.mp hc).2).1)
        (fun ⟨c, hc, he⟩ => he ▸ (rcEdge_spec hr0'.1 (Finset.mem_sdiff.mp hc).1).1)⟩
      obtain ⟨_, hc0', htri_eq, _⟩ := rowOf_spec a
      have heq := rcEdge_eq_of_mem hr0'.1 hc0' ha ((htri_eq _).mpr (Or.inr rfl))
      by_cases hcK : colOf a ∈ K
      · exact Or.inl ⟨colOf a, hcK, heq⟩
      · exact Or.inr ⟨colOf a, Finset.mem_sdiff.mpr ⟨hc0', hcK⟩, heq⟩
    rw [hS1_out_eq, Finset.prod_union hdisj_out]
    by_cases hKm : Kmiss.Nonempty <;> by_cases hRm : Rmiss.Nonempty <;>
      simp only [hKm, hRm, ↓reduceIte]
    · obtain ⟨c0, hc0⟩ := hKm; obtain ⟨r0, hr0⟩ := hRm
      have hKm_eq := (hR_case c0 hc0).2; have hRm_eq := (hK_case r0 hr0).2
      rw [hR_prod c0 hc0, hK_prod r0 hr0, hKm_eq, Finset.card_singleton, pow_one]
      have hc0_part : (∏ a ∈ triPaulis c0, u a) =
          (∏ r ∈ R, u (rcEdge r c0)) * u (rcEdge r0 c0) := by
        have hdisj_cr : Disjoint (R.image (fun r => rcEdge r c0)) {rcEdge r0 c0} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_image]
          rintro ⟨r, hr, heq⟩
          have hr_eq : r = r0 := (rcEdge_spec (Finset.mem_inter.mp hr).2
            (Finset.mem_sdiff.mp hc0).1).2.2.1.symm.trans ((congrArg rowOf heq).trans
              (rcEdge_spec (Finset.mem_sdiff.mp hr0).1 (Finset.mem_sdiff.mp hc0).1).2.2.1)
          exact (Finset.mem_sdiff.mp hr0).2 (hr_eq ▸ hr)
        have htc := htri_col_part c0 hc0
        rw [hRm_eq, Finset.image_singleton] at htc
        conv_lhs => rw [htc]
        rw [Finset.prod_union hdisj_cr, Finset.prod_singleton, Finset.prod_image (hinj_Rc c0 hc0)]
      have hr0_part : (∏ a ∈ triPaulis r0, u a) =
          (∏ c ∈ K, u (rcEdge r0 c)) * u (rcEdge r0 c0) := by
        have hdisj_rk : Disjoint (K.image (fun c => rcEdge r0 c)) {rcEdge r0 c0} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_image]
          rintro ⟨c, hc, heq⟩
          have hc_eq : c = c0 := (rcEdge_spec (Finset.mem_sdiff.mp hr0).1
            (Finset.mem_inter.mp hc).2).2.2.2.symm.trans ((congrArg colOf heq).trans
              (rcEdge_spec (Finset.mem_sdiff.mp hr0).1 (Finset.mem_sdiff.mp hc0).1).2.2.2)
          exact (Finset.mem_sdiff.mp hc0).2 (hc_eq ▸ hc)
        have htr := htri_row_part r0 hr0
        rw [hKm_eq, Finset.image_singleton] at htr
        conv_lhs => rw [htr]
        rw [Finset.prod_union hdisj_rk, Finset.prod_singleton, Finset.prod_image (hinj_Kr r0 hr0)]
      have he_det : rcEdge r0 c0 ∈ detEdges u :=
        (hcol_full c0 hc0).1 (rcEdge_spec (Finset.mem_sdiff.mp hr0).1
          (Finset.mem_sdiff.mp hc0).1).2.1
      have he_sq : u (rcEdge r0 c0) ^ 2 = 1 := by
        rw [← sq_abs, (mem_detEdges_iff u _).mp he_det, one_pow]
      have hcf := (hcol_full c0 hc0).2; rw [hc0_part] at hcf
      have hrf := (hrow_full r0 hr0).2; rw [hr0_part] at hrf
      nlinarith [hcf, hrf, he_sq]
    · obtain ⟨c0, hc0⟩ := hKm
      have hRm0 := Finset.not_nonempty_iff_eq_empty.mp hRm
      rw [Finset.prod_empty, mul_one, hR_prod c0 hc0, (hR_case c0 hc0).2,
        Finset.card_singleton, pow_one]
      have htc := htri_col_part c0 hc0
      rw [hRm0, Finset.image_empty, Finset.union_empty] at htc
      have hcf := (hcol_full c0 hc0).2
      rwa [htc, Finset.prod_image (hinj_Rc c0 hc0)] at hcf
    · obtain ⟨r0, hr0⟩ := hRm
      have hKm0 := Finset.not_nonempty_iff_eq_empty.mp hKm
      rw [Finset.prod_empty, one_mul, hK_prod r0 hr0, hKm0, Finset.card_empty, pow_zero]
      have htr := htri_row_part r0 hr0
      rw [hKm0, Finset.image_empty, Finset.union_empty] at htr
      have hrf := (hrow_full r0 hr0).2
      rwa [htr, Finset.prod_image (hinj_Kr r0 hr0)] at hrf
    · rw [Finset.not_nonempty_iff_eq_empty.mp hKm, Finset.card_empty, pow_zero,
        Finset.prod_empty, one_mul]
  -- Step 4: Parity contradiction between (-1)^M.card and (-1)^(S0/2 + K + S1 + Kmiss).
  have hS1_card_full : S1.card = R.card * Kmiss.card + K.card * Rmiss.card + 2 * E_in.card := by
    rw [← hS1_split.1, Finset.card_union_of_disjoint hS1_split.2, hS1_in_card, hcard_out]; ring
  have hprod_S1_all : (∏ k ∈ S1.attach, u (detEdgeOf k.1 k.2)) = (-1 : ℝ) ^ Kmiss.card := by
    rw [hprod_att S1 Finset.Subset.rfl, ← hS1_split.1, Finset.prod_union hS1_split.2,
      ← hprod_att S1_in hS1_in_sub, ← hprod_att S1_out fun _ hk => (Finset.mem_inter.mp hk).2,
      hprod_S1_in, one_mul, hprod_S1_out]
  have heq_main := hprod_lhs.symm.trans hprod_rhs
  rw [hprod_S0.2, hprod_triSign, hprod_S1_all, ← pow_add, ← pow_add, ← pow_add] at heq_main
  have hS0_val : S0.card + S1.card = R.card + K.card := by
    rw [← Finset.card_union_of_disjoint hS_part.2, hS_part.1, hS_card]
  have hparity : (M.card + (S0.card / 2 + K.card + S1.card + Kmiss.card)) % 2 = 1 := by
    obtain ⟨t, ht⟩ := hprod_S0.1
    have h1 := hM_card; have h2 := hS1_card_full; have h3 := hS0_val
    have h4 := hRmiss_card; have h5 := hKmiss_card
    rcases (by omega : R.card = 2 ∨ R.card = 3) with hR | hR <;>
      rcases (by omega : K.card = 2 ∨ K.card = 3) with hK | hK <;>
      · simp only [hR, hK] at h1 h2 h3 h4 h5; omega
  have hneg_pow : ∀ n : ℕ, (-1 : ℝ) ^ n = if n % 2 = 0 then 1 else -1 := fun n => by
    rw [← Nat.div_add_mod n 2, pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow,
      one_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  have hmod : (S0.card / 2 + K.card + S1.card + Kmiss.card) % 2 = 1 - M.card % 2 := by omega
  rw [hneg_pow, hneg_pow] at heq_main
  rcases Nat.mod_two_eq_zero_or_one M.card with hM2 | hM2 <;>
    simp [hM2, hmod] at heq_main <;> norm_num at heq_main

/-- Every $u \in \mathrm{MP}$ has $b(G_u^\sigma) = 0$: the signed half-edge incidence graph
$G_u^\sigma$ has no balanced half-free connected components. -/
theorem merminSignedGraph_balancedHalfFreeComponentCount_eq_zero {u : NonLocalVec}
    (hu : u ∈ merminPolytopeSet) :
    (merminSignedGraph u).balancedHalfFreeComponentCount (merminHalfAttach u) = 0 := by
  rw [SignedGraph.balancedHalfFreeComponentCount_def]
  exact Nat.card_eq_zero.mpr
    (Or.inl ⟨fun ⟨_, hc⟩ => balanced_component_in_six_triangles_false hu hc⟩)

private lemma rank_merminNonDetMatrix_eq {u : NonLocalVec} (hu : u ∈ merminPolytopeSet) :
    (merminNonDetMatrix u).rank = (reducedActiveMermin u).card := by
  have h1 := rank_merminSignedHalfIncidenceMatrix_eq u
  rw [merminSignedGraph_balancedHalfFreeComponentCount_eq_zero hu, Nat.sub_zero] at h1
  have h2 := rank_merminSignedHalfIncidenceMatrix_le_nonDet u
  have h3 : (merminNonDetMatrix u).rank ≤ (reducedActiveMermin u).card := by
    calc (merminNonDetMatrix u).rank
        ≤ Fintype.card (MerminVert u) := Matrix.rank_le_card_height (merminNonDetMatrix u)
      _ = (reducedActiveMermin u).card := Fintype.card_coe _
  omega

private lemma linearIndependent_rows_merminNonDetMatrix {u : NonLocalVec}
    (hu : u ∈ merminPolytopeSet) :
    LinearIndependent ℝ (fun v : MerminVert u => merminNonDetMatrix u v) := by
  have hcard : Fintype.card (MerminVert u) =
      Set.finrank ℝ (Set.range (merminNonDetMatrix u).row) :=
    (Fintype.card_coe _).trans ((rank_merminNonDetMatrix_eq hu).symm.trans
      (Matrix.rank_eq_finrank_span_row (merminNonDetMatrix u)))
  simpa only [Matrix.row_def] using linearIndependent_iff_card_eq_finrank_span.mpr hcard

private lemma halfspaceLinSpan_reducedActiveMermin_eq (u : NonLocalVec) :
    halfspaceLinSpan (reducedActiveMermin u) =
      Submodule.span ℝ (Set.range (fun v : MerminVert u => v.1.lin)) := by
  rw [halfspaceLinSpan_def]
  apply le_antisymm
  · refine iSup₂_le fun h hh => ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨⟨h, hh⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.span_singleton_le_iff_mem]
    exact le_biSup (fun h : Convex.AffineHalfspace ℝ NonLocalVec => Submodule.span ℝ {h.lin}) v.2

/-- Lemma B.5: for every $u \in \mathrm{MP}$, the rank of `reducedActiveMermin u` equals its
cardinality, $\mathrm{rank}(N[\hat{\mathcal{Z}}_u]) = |\hat{\mathcal{Z}}_u|$. -/
theorem finrank_reducedActiveMermin_eq {u : NonLocalVec} (hu : u ∈ merminPolytopeSet) :
    Module.finrank ℝ (halfspaceLinSpan (reducedActiveMermin u)) =
      (reducedActiveMermin u).card := by
  classical
  have hlin_indep : LinearIndependent ℝ (fun v : MerminVert u => v.1.lin) := by
    have hrows := linearIndependent_rows_merminNonDetMatrix hu
    rw [Fintype.linearIndependent_iff] at hrows ⊢
    intro c hc v
    refine hrows c ?_ v
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      merminNonDetMatrix_apply]
    have heval := congrArg (fun f : NonLocalVec →ₗ[ℝ] ℝ => f (Pi.single a.1 (1 : ℝ))) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at heval
    simpa [merminIncidenceCoeff_apply] using heval
  rw [halfspaceLinSpan_reducedActiveMermin_eq, finrank_span_eq_card hlin_indep, Fintype.card_coe]

/-- Lemma B.4: for every $u \in \mathrm{MP}$, the active Mermin normal rank separates as
$\mathrm{rank}(N[\mathcal{Z}_u]) = |E_u| + |\hat{\mathcal{Z}}_u|$. -/
theorem finrank_activeHalfspaces_mermin_eq_add {u : NonLocalVec} (hu : u ∈ merminPolytopeSet) :
    Module.finrank ℝ (halfspaceLinSpan (Convex.activeHalfspaces merminHalfspaces u)) =
      (detEdges u).card + (reducedActiveMermin u).card := by
  classical
  rw [halfspaceLinSpan_activeHalfspaces_mermin_eq_sup hu]
  have hlin_det : LinearIndependent ℝ
      (fun a : detEdges u =>
        LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) a.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have heval := congrArg (fun f : NonLocalVec →ₗ[ℝ] ℝ => f (Pi.single a.1 (1 : ℝ))) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      LinearMap.zero_apply, smul_eq_mul] at heval
    have hsum : (∑ b : detEdges u, c b * (Pi.single a.1 (1 : ℝ) : NonLocalVec) b.1) = c a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Pi.single_eq_of_ne (Subtype.coe_ne_coe.mpr hba)]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    linarith
  have hspan_det :
      (⨆ a ∈ detEdges u,
        Submodule.span ℝ {LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) a}) =
      Submodule.span ℝ (Set.range (fun a : detEdges u =>
        LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) a.1)) := by
    apply le_antisymm
    · refine iSup₂_le fun a ha => ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      rw [SetLike.mem_coe, ← Submodule.span_singleton_le_iff_mem]
      exact le_biSup (fun b : NonLocalPauli => Submodule.span ℝ {LinearMap.proj b}) a.2
  have hdisj : Disjoint
      (⨆ a ∈ detEdges u,
        Submodule.span ℝ {LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) a})
      (halfspaceLinSpan (reducedActiveMermin u)) := by
    rw [Submodule.disjoint_def]
    intro f hf1 hf2
    rw [hspan_det, Finsupp.mem_span_range_iff_exists_finsupp] at hf1
    obtain ⟨cd, hcd⟩ := hf1
    rw [halfspaceLinSpan_reducedActiveMermin_eq,
      Finsupp.mem_span_range_iff_exists_finsupp] at hf2
    obtain ⟨cv, hcv⟩ := hf2
    have hcd_sum :
        (cd.sum fun i a =>
          a • LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) i.1) =
          ∑ i : detEdges u,
            cd i • LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) i.1 :=
      Finsupp.sum_fintype cd _ fun _ => zero_smul ℝ _
    have hcv_sum :
        (cv.sum fun i a => a • (i.1 : Convex.AffineHalfspace ℝ NonLocalVec).lin) =
          ∑ i : MerminVert u, cv i • i.1.lin :=
      Finsupp.sum_fintype cv _ fun _ => zero_smul ℝ _
    have hvanish : ∀ v : MerminVert u, cv v = 0 := by
      have hnonDet_zero : (∑ v : MerminVert u, cv v • merminNonDetMatrix u v) = 0 := by
        ext ⟨a, hand⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          merminNonDetMatrix_apply]
        have h1 : f (Pi.single a (1 : ℝ)) = 0 := by
          rw [← hcd, hcd_sum]
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hba : b.1 ≠ a := fun h => hand (h ▸ b.2)
          rw [Pi.single_eq_of_ne hba, mul_zero]
        have h2 : f (Pi.single a (1 : ℝ)) =
            ∑ v : MerminVert u, cv v * merminIncidenceCoeff v.1 a := by
          rw [← hcv, hcv_sum]
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun v _ => by rw [merminIncidenceCoeff_apply]
        linarith
      have hrows := linearIndependent_rows_merminNonDetMatrix hu
      rw [Fintype.linearIndependent_iff] at hrows
      exact hrows (fun v => cv v) hnonDet_zero
    rw [← hcv, hcv_sum]
    exact Finset.sum_eq_zero fun v _ => by rw [hvanish v, zero_smul]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (⨆ a ∈ detEdges u,
      Submodule.span ℝ {LinearMap.proj (R := ℝ) (φ := fun _ : NonLocalPauli => ℝ) a})
    (halfspaceLinSpan (reducedActiveMermin u))
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim
  rw [hdim, hspan_det, finrank_span_eq_card hlin_det, Fintype.card_coe,
    finrank_reducedActiveMermin_eq hu]

end Papers.arxiv_2312_10734
