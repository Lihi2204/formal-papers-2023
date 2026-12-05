module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.HardnessGadgetDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Perturbation Dichotomy on the Section 4.2 Subset Sum Gadget

Formalizes the shared perturbation dichotomy lemma `gadget_perturbation_dichotomy` for the
Section 4.2 (`thm:rep_prop_hard`, `fig:rep_prop_hard`) gadget graph: any non-extremal feasible
differential flow conforming with an alpha-tree having active edges contained in `{eVW, eVVi}`
and active vertices disjoint from `{s, t}` must induce an exact subset-sum partition
`∑ i ∈ S, xs[i] = β` with `eVW ∈ E_F`, `v, w ∈ V_F`, and `i ∈ S ↔ v_i ∈ V_F ↔ eVVi i ∉ E_F`.

## Main declarations

- `Papers.arxiv_2308_07396.SubsetSumGadget.gadget_perturbation_dichotomy`: shared soundness
  dichotomy for both the literal paper bounds and the repaired lower bounds.

## Source correspondence

Perturbation case analysis in the proof of `thm:rep_prop_hard` (Section 4.2) of
`Paper-Flows.tex`.

## Formalization notes

None directly proved here (used by `Papers.arxiv_2308_07396.HardnessGadget` for both the
literal bound disproof and the repaired reduction soundness proof).
-/

public section

namespace Papers.arxiv_2308_07396.SubsetSumGadget

open Matrix

private lemma gadget_fun_eq_zero {n : ℕ} (φ : Fin (n + 4) → ℝ)
    (h0 : φ (vV n) = 0) (h1 : φ (vW n) = 0) (h2 : φ (vS n) = 0) (h3 : φ (vT n) = 0)
    (hi : ∀ i : Fin n, φ (vI i) = 0) (u : Fin (n + 4)) : φ u = 0 := by
  match hu : u.1 with
  | 0 => exact (Fin.ext hu : u = vV n) ▸ h0
  | 1 => exact (Fin.ext hu : u = vW n) ▸ h1
  | 2 => exact (Fin.ext hu : u = vS n) ▸ h2
  | 3 => exact (Fin.ext hu : u = vT n) ▸ h3
  | k + 4 => exact (Fin.ext hu : u = vI ⟨k, by have := u.isLt; omega⟩) ▸ hi _

private lemma exists_cut_edge_of_connected {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V E} {S : Finset E}
    (hconn : (edgeInducedGraph G S).Connected) {U : Finset V}
    {u₀ v₀ : V} (hu₀ : u₀ ∈ U) (hv₀ : v₀ ∉ U) :
    ∃ u ∈ U, ∃ v ∉ U, ∃ e ∈ S,
      (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u) := by
  obtain ⟨p⟩ := hconn u₀ v₀
  induction p with
  | nil => exact absurd hu₀ hv₀
  | @cons a b c hab _ ih =>
    by_cases hb : b ∈ U
    · exact ih hb hv₀
    · rcases (edgeInducedGraph_adj G S a b).mp hab with ⟨_, e, he, hend⟩
      exact ⟨a, hu₀, b, hb, e, he, hend⟩

private lemma gadget_alpha_of_cut {n : ℕ}
    {G : Network (Fin (n + 4)) (Fin (2 * n + 4))}
    {F : AlphaForest (Fin (n + 4)) (Fin (2 * n + 4))}
    {α : F.vertexSet → Fin (2 * n + 4)}
    (hinc : ∀ w : F.vertexSet, α w ∉ F.edgeSet ∧ (G.src (α w) = w.1 ∨ G.dst (α w) = w.1))
    {e : Fin (2 * n + 4)} {u v : Fin (n + 4)} (hu : u ∈ F.vertexSet)
    (heS : e ∈ F.edgeSet ∪ Finset.univ.image α) (he_not : e ∉ F.edgeSet)
    (hv_not : v ∉ F.vertexSet)
    (hend : (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)) :
    α ⟨u, hu⟩ = e := by
  rcases Finset.mem_union.mp heS with heF | heImg
  · exact absurd heF he_not
  · rcases Finset.mem_image.mp heImg with ⟨w, _, hw⟩
    have hw_inc := (hinc w).2; rw [hw] at hw_inc
    rcases hend with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hw_inc with hw1 | hw1
    · rw [← hw]; exact congrArg α (Subtype.ext (hs.symm.trans hw1))
    · exact absurd (hw1.symm.trans hd ▸ w.2) hv_not
    · exact absurd (hw1.symm.trans hs ▸ w.2) hv_not
    · rw [← hw]; exact congrArg α (Subtype.ext (hd.symm.trans hw1))

private lemma gadget_perturbation_both_false (xs : List ℕ) (β : ℕ) (hβ : 1 ≤ β)
    {G : Network (Fin (xs.length + 4)) (Fin (2 * xs.length + 4))}
    (hsrc : G.src = gadgetSrc xs.length) (hdst : G.dst = gadgetDst xs.length)
    {F : AlphaForest (Fin (xs.length + 4)) (Fin (2 * xs.length + 4))}
    (hE_sub : ∀ e ∈ F.edgeSet, e = eVW xs.length ∨ ∃ i : Fin xs.length, e = eVVi i)
    (hV_sub : ∀ v ∈ F.vertexSet, v ≠ vS xs.length ∧ v ≠ vT xs.length)
    (hvV : vV xs.length ∈ F.vertexSet) (hvW : vW xs.length ∈ F.vertexSet)
    {α : F.vertexSet → Fin (2 * xs.length + 4)}
    (hinc : ∀ w : F.vertexSet, α w ∉ F.edgeSet ∧ (G.src (α w) = w.1 ∨ G.dst (α w) = w.1))
    (hconn : (edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α)).Connected)
    (hvI_edge : ∀ i : Fin xs.length,
      eVVi i ∈ F.edgeSet ∨ vI i ∈ F.vertexSet ∨ α ⟨vV xs.length, hvV⟩ = eVVi i)
    (φ : Fin (xs.length + 4) → ℝ) (hφ0 : φ (vV xs.length) = 0)
    (hg_ne : G.elasticityMatrixᵀ *ᵥ φ ≠ 0)
    (hgE : ∀ e ∈ F.edgeSet, (G.elasticityMatrixᵀ *ᵥ φ) e = 0)
    (hflow_vw : (G.elasticityMatrixᵀ *ᵥ φ) (eVW xs.length) = φ (vW xs.length))
    (hflow_vvi : ∀ i : Fin xs.length,
      (G.elasticityMatrixᵀ *ᵥ φ) (eVVi i) = (2 * (xs[i] : ℝ)) * φ (vI i))
    (hα_pos : ∀ i : Fin xs.length, (0 : ℝ) < xs[i])
    (hbal_vi : ∀ i : Fin xs.length, vI i ∈ F.vertexSet → φ (vI i) = φ (vT xs.length) / 2)
    (hbal_w : φ (vT xs.length) - φ (vW xs.length) -
      (φ (vW xs.length) + (φ (vW xs.length) - φ (vS xs.length))) = 0)
    (hbal_v : φ (vW xs.length) + (∑ i : Fin xs.length, 2 * (xs[i] : ℝ) * φ (vI i)) -
      (-(β : ℝ) * φ (vS xs.length)) = 0)
    (hboth : ∃ i₀ : Fin xs.length, eVVi i₀ ∈ F.edgeSet ∧ vI i₀ ∈ F.vertexSet) : False := by
  rcases hboth with ⟨i₀, he₀, hv₀⟩
  have hvi₀ : φ (vI i₀) = 0 := by
    have h0 := hgE (eVVi i₀) he₀; rw [hflow_vvi i₀] at h0
    exact (mul_eq_zero.mp h0).elim (fun h2 ↦ absurd h2 (by linarith only [hα_pos i₀])) id
  have ht0 : φ (vT xs.length) = 0 := by linarith only [hbal_vi i₀ hv₀, hvi₀]
  have hvi_of : ∀ i : Fin xs.length,
      (eVVi i ∈ F.edgeSet ∨ vI i ∈ F.vertexSet) → φ (vI i) = 0 := by
    rintro i (he | hv)
    · have h0 := hgE (eVVi i) he; rw [hflow_vvi i] at h0
      exact (mul_eq_zero.mp h0).elim (fun h2 ↦ absurd h2 (by linarith only [hα_pos i])) id
    · linarith only [hbal_vi i hv, ht0]
  have hφ_all : ∀ u : Fin (xs.length + 4), φ u = 0 := by
    by_cases hevw : eVW xs.length ∈ F.edgeSet
    · have hw0 : φ (vW xs.length) = 0 := by rw [← hflow_vw]; exact hgE (eVW xs.length) hevw
      have hs0 : φ (vS xs.length) = 0 := by linarith only [hbal_w, ht0, hw0]
      have hsum0 : (∑ i : Fin xs.length, 2 * (xs[i] : ℝ) * φ (vI i)) = 0 := by
        rw [hw0, hs0] at hbal_v; linarith only [hbal_v]
      have hvis0 : ∀ i : Fin xs.length, φ (vI i) = 0 := fun i ↦ by
        by_cases hαi : α ⟨vV xs.length, hvV⟩ = eVVi i
        · have hother : ∀ j : Fin xs.length, j ≠ i → φ (vI j) = 0 := fun j hne ↦
            (hvI_edge j).elim (fun h ↦ hvi_of j (Or.inl h)) fun h ↦
              h.elim (fun h' ↦ hvi_of j (Or.inr h'))
                fun hαj ↦ absurd (eVVi_injective xs.length (hαj.symm.trans hαi)) hne
          have hsingle : (∑ j : Fin xs.length, 2 * (xs[j] : ℝ) * φ (vI j)) =
              2 * (xs[i] : ℝ) * φ (vI i) := by
            rw [Finset.sum_eq_single i (fun j _ hne ↦ by rw [hother j hne, mul_zero])
              (fun hi ↦ absurd (Finset.mem_univ i) hi)]
          rw [hsingle] at hsum0
          exact (mul_eq_zero.mp hsum0).elim (fun h2 ↦ absurd h2 (by linarith only [hα_pos i])) id
        · exact (hvI_edge i).elim (fun h ↦ hvi_of i (Or.inl h)) fun h ↦
            h.elim (fun h' ↦ hvi_of i (Or.inr h')) (fun h' ↦ absurd h' hαi)
      exact gadget_fun_eq_zero φ hφ0 hw0 hs0 ht0 hvis0
    · set S_edge := F.edgeSet ∪ Finset.univ.image α
      have hnotF : ∀ e',
          (e' = eSV xs.length ∨ e' = eSW xs.length ∨ e' = eWT xs.length) → e' ∉ F.edgeSet := by
        intro e' he' hmem
        rcases hE_sub e' hmem with h | ⟨j, h⟩ <;> rcases he' with rfl | rfl | rfl <;>
          (have hv := congrArg Fin.val h; dsimp at hv; omega)
      have hvS_not : vS xs.length ∉ F.vertexSet := fun h ↦ (hV_sub _ h).1 rfl
      have hvT_not : vT xs.length ∉ F.vertexSet := fun h ↦ (hV_sub _ h).2 rfl
      have hαv_in : α ⟨vV xs.length, hvV⟩ = eSV xs.length ∨
          α ⟨vV xs.length, hvV⟩ = eVW xs.length := by
        obtain ⟨x, hx, _, _, e, heS, hend⟩ := exists_cut_edge_of_connected hconn
          (Finset.mem_singleton_self (vS xs.length))
          (by simp [Fin.ext_iff] : vV xs.length ∉ ({vS xs.length} : Finset _))
        rw [Finset.mem_singleton] at hx; subst hx
        have hes : e = eSV xs.length ∨ e = eSW xs.length := by
          have hinc_s : G.src e = vS xs.length ∨ G.dst e = vS xs.length :=
            hend.elim (fun p ↦ Or.inl p.1) (fun p ↦ Or.inr p.2)
          rw [hsrc, hdst] at hinc_s
          rcases edge_cases e with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
            rcases hinc_s with h | h <;> simp [Fin.ext_iff] at h <;>
            first | exact Or.inl rfl | exact Or.inr rfl
        by_cases hsv : eSV xs.length ∈ S_edge
        · exact Or.inl (gadget_alpha_of_cut hinc hvV hsv (hnotF _ (Or.inl rfl)) hvS_not
            (Or.inr ⟨by simp [hsrc], by simp [hdst]⟩))
        · have hsw : eSW xs.length ∈ S_edge :=
            hes.elim (fun h ↦ absurd (h ▸ heS) hsv) (fun h ↦ h ▸ heS)
          have hαw : α ⟨vW xs.length, hvW⟩ = eSW xs.length :=
            gadget_alpha_of_cut hinc hvW hsw (hnotF _ (Or.inr (Or.inl rfl))) hvS_not
              (Or.inr ⟨by simp [hsrc], by simp [hdst]⟩)
          obtain ⟨x, hx, y, hy, e', he'S, he'nd⟩ := exists_cut_edge_of_connected hconn
            (Finset.mem_insert_self (vS xs.length) {vW xs.length})
            (by simp [Fin.ext_iff] : vV xs.length ∉ ({vS xs.length, vW xs.length} : Finset _))
          have he'vw : e' = eVW xs.length := by
            have hx' : x = vS xs.length ∨ x = vW xs.length := by simpa using hx
            have hy' : y ≠ vS xs.length ∧ y ≠ vW xs.length := by simpa [not_or] using hy
            rcases edge_cases e' with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
            · rfl
            · exact absurd (gadget_alpha_of_cut hinc hvW he'S (hnotF _ (Or.inr (Or.inr rfl)))
                hvT_not (Or.inl ⟨by simp [hsrc], by simp [hdst]⟩))
                (by rw [hαw]; simp [Fin.ext_iff])
            · exact absurd he'S hsv
            · exfalso; rw [hsrc, hdst] at he'nd
              simp only [gadgetSrc_eSW, gadgetDst_eSW] at he'nd
              exact he'nd.elim (fun p ↦ hy'.2 p.2.symm) (fun p ↦ hy'.1 p.1.symm)
            all_goals
              exfalso; rw [hsrc, hdst] at he'nd
              rcases he'nd with ⟨h1, _⟩ | ⟨_, h1⟩ <;>
                rcases hx' with rfl | rfl <;> simp [Fin.ext_iff] at h1
          rw [he'vw] at he'S
          rcases Finset.mem_union.mp he'S with hF' | hImg
          · exact absurd hF' hevw
          · rcases Finset.mem_image.mp hImg with ⟨w, _, hw⟩
            have hw_inc := (hinc w).2
            rw [hw, hsrc, hdst, gadgetSrc_eVW, gadgetDst_eVW] at hw_inc
            rcases hw_inc with hv' | hw'
            · exact Or.inr (by rw [← hw]; exact congrArg α (Subtype.ext hv'))
            · have hweq : w = ⟨vW xs.length, hvW⟩ := Subtype.ext hw'.symm
              rw [hweq, hαw] at hw; exact absurd hw (by simp [Fin.ext_iff])
      have hvis0 : ∀ i : Fin xs.length, φ (vI i) = 0 := fun i ↦ by
        rcases hvI_edge i with hei | hvi | hαi
        · exact hvi_of i (Or.inl hei)
        · exact hvi_of i (Or.inr hvi)
        · exfalso; rcases hαv_in with h1 | h1 <;> rw [h1] at hαi <;>
            (have hv := congrArg Fin.val hαi; dsimp at hv; omega)
      have hsum0 : (∑ i : Fin xs.length, 2 * (xs[i] : ℝ) * φ (vI i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hvis0 i, mul_zero]
      have hw0 : φ (vW xs.length) = 0 := by
        have hβ1 : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
        have h1 : φ (vW xs.length) + (β : ℝ) * φ (vS xs.length) = 0 := by
          linarith only [hbal_v, hsum0]
        have h2 : φ (vS xs.length) = 3 * φ (vW xs.length) := by
          rw [ht0] at hbal_w; linarith only [hbal_w]
        rw [h2] at h1
        have h3 : (3 * (β : ℝ) + 1) * φ (vW xs.length) = 0 := by linarith only [h1]
        exact (mul_eq_zero.mp h3).elim (fun hc ↦ absurd hc (by linarith only [hβ1])) id
      have hs0 : φ (vS xs.length) = 0 := by linarith only [hbal_w, ht0, hw0]
      exact gadget_fun_eq_zero φ hφ0 hw0 hs0 ht0 hvis0
  exact hg_ne (funext fun e ↦ by
    simp only [G.elasticityMatrix_transpose_mulVec_apply, hφ_all _, sub_self, mul_zero,
      Pi.zero_apply])

private lemma gadget_perturbation_xor_sum (xs : List ℕ) (β : ℕ)
    {G : Network (Fin (xs.length + 4)) (Fin (2 * xs.length + 4))}
    {F : AlphaForest (Fin (xs.length + 4)) (Fin (2 * xs.length + 4))}
    (hsize : F.size = Fintype.card (Fin (xs.length + 4)) - 1)
    (hE_sub : ∀ e ∈ F.edgeSet, e = eVW xs.length ∨ ∃ i : Fin xs.length, e = eVVi i)
    (hV_sub : ∀ v ∈ F.vertexSet, v ≠ vS xs.length ∧ v ≠ vT xs.length)
    (hboth : ∀ i : Fin xs.length, eVVi i ∈ F.edgeSet → vI i ∉ F.vertexSet)
    (φ : Fin (xs.length + 4) → ℝ) (hφ0 : φ (vV xs.length) = 0)
    (hg_ne : G.elasticityMatrixᵀ *ᵥ φ ≠ 0)
    (hgE : ∀ e ∈ F.edgeSet, (G.elasticityMatrixᵀ *ᵥ φ) e = 0)
    (hflow_vw : (G.elasticityMatrixᵀ *ᵥ φ) (eVW xs.length) = φ (vW xs.length))
    (hflow_vvi : ∀ i : Fin xs.length,
      (G.elasticityMatrixᵀ *ᵥ φ) (eVVi i) = (2 * (xs[i] : ℝ)) * φ (vI i))
    (hα_pos : ∀ i : Fin xs.length, (0 : ℝ) < xs[i])
    (hbal_vi : ∀ i : Fin xs.length, vI i ∈ F.vertexSet → φ (vI i) = φ (vT xs.length) / 2)
    (hbal_w : φ (vT xs.length) - φ (vW xs.length) -
      (φ (vW xs.length) + (φ (vW xs.length) - φ (vS xs.length))) = 0)
    (hbal_v : φ (vW xs.length) + (∑ i : Fin xs.length, 2 * (xs[i] : ℝ) * φ (vI i)) -
      (-(β : ℝ) * φ (vS xs.length)) = 0) :
    ∃ S : Finset (Fin xs.length), (∑ i ∈ S, xs[i]) = β ∧ eVW xs.length ∈ F.edgeSet ∧
      (∀ i : Fin xs.length, i ∈ S ↔ vI i ∈ F.vertexSet) ∧
      (∀ i : Fin xs.length, i ∉ S ↔ eVVi i ∈ F.edgeSet) := by
  let S_e : Finset (Fin xs.length) := Finset.univ.filter fun i ↦ eVVi i ∈ F.edgeSet
  let S : Finset (Fin xs.length) := Finset.univ.filter fun i ↦ vI i ∈ F.vertexSet
  have hE_le : F.edgeSet.card ≤ (if eVW xs.length ∈ F.edgeSet then 1 else 0) + S_e.card := by
    let S1 : Finset (Fin (2 * xs.length + 4)) :=
      if eVW xs.length ∈ F.edgeSet then {eVW xs.length} else ∅
    have hsub : F.edgeSet ⊆ S1 ∪ S_e.image eVVi := fun e he ↦ by
      rcases hE_sub e he with rfl | ⟨i, rfl⟩
      · exact Finset.mem_union_left _ (by simp [S1, he])
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
    have hc1 : S1.card ≤ if eVW xs.length ∈ F.edgeSet then 1 else 0 := by
      dsimp only [S1]; split_ifs <;> simp
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hc1 Finset.card_image_le))
  have hV_le : F.vertexSet.card ≤ 2 + S.card := by
    have hsub : F.vertexSet ⊆ {vV xs.length, vW xs.length} ∪ S.image vI := fun w hw ↦ by
      have hst := hV_sub w hw
      match hw0 : w.1 with
      | 0 => exact Finset.mem_union_left _ (by
          rw [show w = vV xs.length from Fin.ext hw0]; exact Finset.mem_insert_self _ _)
      | 1 => exact Finset.mem_union_left _ (by
          rw [show w = vW xs.length from Fin.ext hw0]; simp)
      | 2 => exact absurd (Fin.ext hw0) hst.1
      | 3 => exact absurd (Fin.ext hw0) hst.2
      | k + 4 =>
        have hwi : w = vI ⟨k, by have := w.isLt; omega⟩ := Fin.ext hw0
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr
            ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi ▸ hw⟩, hwi.symm⟩)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two Finset.card_image_le))
  have hsz : F.edgeSet.card + F.vertexSet.card = xs.length + 3 := by
    have := hsize; rw [AlphaForest.size_def, Fintype.card_fin] at this; omega
  have hdisj : Disjoint S_e S := Finset.disjoint_left.mpr fun i hie hiv ↦
    hboth i (Finset.mem_filter.mp hie).2 (Finset.mem_filter.mp hiv).2
  have hsum_le : S_e.card + S.card ≤ xs.length := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa [Fintype.card_fin] using Finset.card_le_univ (S_e ∪ S)
  have hevw_in : eVW xs.length ∈ F.edgeSet := by
    by_contra hnot_vw
    rw [ite_eq_right hnot_vw] at hE_le; omega
  have hcard_univ : (S_e ∪ S).card = (Finset.univ : Finset (Fin xs.length)).card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin]
    rw [ite_eq_left hevw_in] at hE_le; omega
  have huniv : S_e ∪ S = Finset.univ := Finset.eq_univ_of_card _ hcard_univ
  have hS_iff : ∀ i : Fin xs.length, i ∈ S ↔ vI i ∈ F.vertexSet := fun i ↦ by simp [S]
  have hS_not_iff : ∀ i : Fin xs.length, i ∉ S ↔ eVVi i ∈ F.edgeSet := fun i ↦ by
    have h1 : i ∈ S_e ∨ i ∈ S := Finset.mem_union.mp (huniv ▸ Finset.mem_univ i)
    refine ⟨fun hnot ↦ (Finset.mem_filter.mp (h1.resolve_right hnot)).2, fun he hi ↦
      hboth i he ((hS_iff i).mp hi)⟩
  have hw0 : φ (vW xs.length) = 0 := by rw [← hflow_vw]; exact hgE (eVW xs.length) hevw_in
  have hs_eq : φ (vS xs.length) = -φ (vT xs.length) := by
    rw [hw0] at hbal_w; linarith only [hbal_w]
  have hvi_eq : ∀ i : Fin xs.length, φ (vI i) = if i ∈ S then φ (vT xs.length) / 2 else 0 :=
    fun i ↦ by
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]; exact hbal_vi i ((hS_iff i).mp hi)
    · rw [ite_eq_right hi]
      have h0 := hgE (eVVi i) ((hS_not_iff i).mp hi); rw [hflow_vvi i] at h0
      exact (mul_eq_zero.mp h0).elim (fun h2 ↦ absurd h2 (by linarith only [hα_pos i])) id
  have ht_ne : φ (vT xs.length) ≠ 0 := fun ht0 ↦ by
    have hφ_all : ∀ u : Fin (xs.length + 4), φ u = 0 :=
      gadget_fun_eq_zero φ hφ0 hw0 (by linarith only [hs_eq, ht0]) ht0 fun i ↦ by
        rw [hvi_eq i, ht0, zero_div, ite_self]
    exact hg_ne (funext fun e ↦ by
      simp only [G.elasticityMatrix_transpose_mulVec_apply, hφ_all _, sub_self, mul_zero,
        Pi.zero_apply])
  have hsum_vi : (∑ i : Fin xs.length, 2 * (xs[i] : ℝ) * φ (vI i)) =
      (∑ i ∈ S, (xs[i] : ℝ)) * φ (vT xs.length) := by
    calc (∑ i : Fin xs.length, 2 * (xs[i] : ℝ) * φ (vI i))
        = ∑ i : Fin xs.length, if i ∈ S then (xs[i] : ℝ) * φ (vT xs.length) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hvi_eq i]; split_ifs <;> ring
      _ = ∑ i ∈ S, (xs[i] : ℝ) * φ (vT xs.length) := by rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = (∑ i ∈ S, (xs[i] : ℝ)) * φ (vT xs.length) := (Finset.sum_mul _ _ _).symm
  have hbal_final : ((∑ i ∈ S, (xs[i] : ℝ)) - (β : ℝ)) * φ (vT xs.length) = 0 := by
    rw [hw0, hs_eq, hsum_vi] at hbal_v; linarith only [hbal_v]
  have hsub_real : (∑ i ∈ S, (xs[i] : ℝ)) = (β : ℝ) :=
    (mul_eq_zero.mp hbal_final).elim (fun hd ↦ by linarith only [hd]) (fun ht0 ↦ absurd ht0 ht_ne)
  exact ⟨S, by exact_mod_cast hsub_real, hevw_in, hS_iff, hS_not_iff⟩

/-- Soundness perturbation dichotomy on the Section 4.2 Subset Sum gadget: any non-extremal
feasible differential flow conforming with an alpha-tree having active edges in `{eVW, eVVi}` and
active vertices avoiding `{vS, vT}` witnesses `1 ≤ xs.length` and a subset `S` summing to `β`. -/
theorem gadget_perturbation_dichotomy (xs : List ℕ) (β : ℕ)
    (hxs : ∀ a ∈ xs, 1 ≤ a) (hβ : 1 ≤ β)
    {G : Network (Fin (xs.length + 4)) (Fin (2 * xs.length + 4))}
    (hsrc : G.src = gadgetSrc xs.length) (hdst : G.dst = gadgetDst xs.length)
    (hb : ∀ e, G.b e = (gadgetB xs β e : ℝ))
    {F : AlphaForest (Fin (xs.length + 4)) (Fin (2 * xs.length + 4))}
    {f : Fin (2 * xs.length + 4) → ℝ}
    (hf : f ∈ G.diffFlowPolytope) (hF : IsAlphaTree G F) (hconf : ConformsWith G F f)
    (hnot : f ∉ Set.extremePoints ℝ G.diffFlowPolytope)
    (hE_sub : ∀ e ∈ F.edgeSet, e = eVW xs.length ∨ ∃ i : Fin xs.length, e = eVVi i)
    (hV_sub : ∀ v ∈ F.vertexSet, v ≠ vS xs.length ∧ v ≠ vT xs.length) :
    1 ≤ xs.length ∧ ∃ S : Finset (Fin xs.length),
      (∑ i ∈ S, xs[i]) = β ∧ eVW xs.length ∈ F.edgeSet ∧
      vV xs.length ∈ F.vertexSet ∧ vW xs.length ∈ F.vertexSet ∧
      (∀ i : Fin xs.length, i ∈ S ↔ vI i ∈ F.vertexSet) ∧
      (∀ i : Fin xs.length, i ∉ S ↔ eVVi i ∈ F.edgeSet) := by
  have hdeg_vert : ∀ v ∈ F.vertexSet,
      3 ≤ (underlyingSimpleGraph G.src G.dst).degree v →
      v = vV xs.length ∨ v = vW xs.length := fun v hvF hdv ↦ by
    have hvST := hV_sub v hvF
    match hv : v.1 with
    | 0 => exact Or.inl (Fin.ext hv)
    | 1 => exact Or.inr (Fin.ext hv)
    | 2 => exact absurd (Fin.ext hv) hvST.1
    | 3 => exact absurd (Fin.ext hv) hvST.2
    | k + 4 =>
      exfalso; have hd2 := degree_vI_le_two (n := xs.length) ⟨k, by have := v.isLt; omega⟩
      have hvi : v = vI ⟨k, by have := v.isLt; omega⟩ := Fin.ext hv
      rw [hsrc, hdst, hvi] at hdv; omega
  have htwo_deg : ∃ u ∈ F.vertexSet, ∃ v ∈ F.vertexSet,
      3 ≤ (underlyingSimpleGraph G.src G.dst).degree u ∧
      3 ≤ (underlyingSimpleGraph G.src G.dst).degree v ∧ u ≠ v := by
    by_contra hno; push Not at hno
    exact hnot
      (extremePoint_of_isAlphaTree_conformsWith_at_most_one_deg_ge_three G hf hF hconf hno)
  rcases htwo_deg with ⟨u, huF, v, hvF, hdu, hdv, huv⟩
  have hV_mem : vV xs.length ∈ F.vertexSet ∧ vW xs.length ∈ F.vertexSet := by
    rcases hdeg_vert u huF hdu with rfl | rfl <;> rcases hdeg_vert v hvF hdv with rfl | rfl <;>
      first | exact absurd rfl huv | exact ⟨huF, hvF⟩ | exact ⟨hvF, huF⟩
  have hn_pos : 1 ≤ xs.length := by
    by_contra hn0
    have hdv_le : (underlyingSimpleGraph G.src G.dst).degree (vV xs.length) ≤ 2 := by
      rw [hsrc, hdst]
      have hcast : ∀ m, m = 0 →
          (underlyingSimpleGraph (gadgetSrc m) (gadgetDst m)).degree (vV m) ≤ 2 := by
        rintro _ rfl; exact degree_vV_zero_le_two
      exact hcast xs.length (by omega)
    rcases hdeg_vert u huF hdu with rfl | rfl <;> rcases hdeg_vert v hvF hdv with rfl | rfl <;>
      omega
  obtain ⟨g, _, hgdiff, hplus, hminus⟩ :=
    (not_mem_extremePoints_diffFlowPolytope_iff_exists_perturbation G hf).mp hnot
  rcases (Network.isDiffFlow_iff_exists_elasticity_mulVec G g).mp hgdiff with ⟨φ₀, rfl⟩
  let φ : Fin (xs.length + 4) → ℝ := fun u ↦ φ₀ u - φ₀ (vV xs.length)
  have hφ0 : φ (vV xs.length) = 0 := sub_self _
  have hg_eq : G.elasticityMatrixᵀ *ᵥ φ = G.elasticityMatrixᵀ *ᵥ φ₀ := by
    ext e; simp only [G.elasticityMatrix_transpose_mulVec_apply, φ]; ring
  have hg_ne : G.elasticityMatrixᵀ *ᵥ φ ≠ 0 := by rwa [hg_eq]
  have hconfs := (conformsWith_iff_subset_active G F f).mp hconf
  have hgE : ∀ e ∈ F.edgeSet, (G.elasticityMatrixᵀ *ᵥ φ) e = 0 := fun e he ↦ by
    rw [hg_eq]; exact perturbation_eq_zero_on_activeEdgeSet G hplus hminus (hconfs.1 he)
  have hgV : ∀ w ∈ F.vertexSet, -(G.incidenceMatrix *ᵥ (G.elasticityMatrixᵀ *ᵥ φ)) w = 0 :=
    fun w hw ↦ by
      rw [hg_eq]
      simp [perturbation_nodal_eq_zero_on_activeVertexSet G hplus hminus (hconfs.2 hw)]
  have hflow_vw : (G.elasticityMatrixᵀ *ᵥ φ) (eVW xs.length) = φ (vW xs.length) := by
    simp [G.elasticityMatrix_transpose_mulVec_apply, hsrc, hdst, hb, hφ0]
  have hflow_wt : (G.elasticityMatrixᵀ *ᵥ φ) (eWT xs.length) =
      φ (vT xs.length) - φ (vW xs.length) := by
    simp [G.elasticityMatrix_transpose_mulVec_apply, hsrc, hdst, hb]
  have hflow_sv : (G.elasticityMatrixᵀ *ᵥ φ) (eSV xs.length) = -(β : ℝ) * φ (vS xs.length) := by
    simp [G.elasticityMatrix_transpose_mulVec_apply, hsrc, hdst, hb, hφ0]
  have hflow_sw : (G.elasticityMatrixᵀ *ᵥ φ) (eSW xs.length) =
      φ (vW xs.length) - φ (vS xs.length) := by
    simp [G.elasticityMatrix_transpose_mulVec_apply, hsrc, hdst, hb]
  have hflow_vvi : ∀ i : Fin xs.length,
      (G.elasticityMatrixᵀ *ᵥ φ) (eVVi i) = (2 * (xs[i] : ℝ)) * φ (vI i) := fun i ↦ by
    simp [G.elasticityMatrix_transpose_mulVec_apply, hsrc, hdst, hb, hφ0]
  have hflow_vit : ∀ i : Fin xs.length,
      (G.elasticityMatrixᵀ *ᵥ φ) (eViT i) = (2 * (xs[i] : ℝ)) * (φ (vT xs.length) - φ (vI i)) :=
    fun i ↦ by simp [G.elasticityMatrix_transpose_mulVec_apply, hsrc, hdst, hb]
  have hα_pos : ∀ i : Fin xs.length, (0 : ℝ) < xs[i] := fun i ↦
    Nat.cast_pos.mpr (hxs _ (List.getElem_mem i.isLt))
  have hbal_vi : ∀ i : Fin xs.length, vI i ∈ F.vertexSet →
      φ (vI i) = φ (vT xs.length) / 2 := fun i hi ↦ by
    have h0 := hgV (vI i) hi
    rw [neg_incidence_vI hsrc hdst, hflow_vit i, hflow_vvi i] at h0
    have hmul : (2 * (xs[i] : ℝ)) * (φ (vT xs.length) - 2 * φ (vI i)) = 0 := by linarith only [h0]
    exact (mul_eq_zero.mp hmul).elim (fun h2 ↦ absurd h2 (by linarith only [hα_pos i]))
      (fun hd ↦ by linarith only [hd])
  have hbal_w := hgV (vW xs.length) hV_mem.2
  rw [neg_incidence_vW hsrc hdst, hflow_wt, hflow_vw, hflow_sw] at hbal_w
  have hbal_v := hgV (vV xs.length) hV_mem.1
  rw [neg_incidence_vV hsrc hdst, hflow_vw, hflow_sv] at hbal_v
  simp_rw [hflow_vvi] at hbal_v
  rcases (isAlphaTree_iff_size_eq G F).mp hF with ⟨⟨α, hinj, hinc, hacyc⟩, hsize⟩
  set S_edge := F.edgeSet ∪ Finset.univ.image α
  have hconn : (edgeInducedGraph G S_edge).Connected := by
    have hc := card_add_card_connectedComponent_of_isAcyclic G hacyc
    rw [card_union_image_eq_size hinj (fun w ↦ (hinc w).1), hsize, Fintype.card_fin] at hc
    have hcard1 : Fintype.card (edgeInducedGraph G S_edge).ConnectedComponent = 1 := by omega
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨vV xs.length, fun w ↦ SimpleGraph.ConnectedComponent.exact
      (Fintype.card_le_one_iff.mp hcard1.le _ _)⟩
  have hvI_edge : ∀ i : Fin xs.length,
      eVVi i ∈ F.edgeSet ∨ vI i ∈ F.vertexSet ∨ α ⟨vV xs.length, hV_mem.1⟩ = eVVi i :=
    fun i ↦ by
    obtain ⟨x, hx, _, _, e, heS, hend⟩ := exists_cut_edge_of_connected hconn
      (Finset.mem_singleton_self (vI i))
      (by simp [Fin.ext_iff] : vV xs.length ∉ ({vI i} : Finset (Fin (xs.length + 4))))
    rw [Finset.mem_singleton] at hx; subst hx
    have hinc_e : G.src e = vI i ∨ G.dst e = vI i :=
      hend.elim (fun p ↦ Or.inl p.1) (fun p ↦ Or.inr p.2)
    have he_cases : e = eVVi i ∨ e = eViT i := by
      rw [hsrc, hdst] at hinc_e
      rcases edge_cases e with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        rcases hinc_e with h | h <;> simp [Fin.ext_iff] at h <;>
        first | (left; apply Fin.ext; simp; omega) | (right; apply Fin.ext; simp; omega)
    rcases Finset.mem_union.mp heS with heF | heImg
    · rcases he_cases with rfl | rfl
      · exact Or.inl heF
      · exfalso; rcases hE_sub (eViT i) heF with h | ⟨j, h⟩ <;>
          (have hv := congrArg Fin.val h; dsimp at hv; omega)
    · rcases Finset.mem_image.mp heImg with ⟨w, _, hw⟩
      rcases he_cases with he_eq | he_eq
      · have hw_inc := (hinc w).2
        rw [hw, he_eq, hsrc, hdst, gadgetSrc_eVVi, gadgetDst_eVVi] at hw_inc
        rcases hw_inc with h0 | hi
        · exact Or.inr (Or.inr (by rw [← he_eq, ← hw]; exact congrArg α (Subtype.ext h0)))
        · exact Or.inr (Or.inl (hi ▸ w.2))
      · have hw_inc := (hinc w).2
        rw [hw, he_eq, hsrc, hdst, gadgetSrc_eViT, gadgetDst_eViT] at hw_inc
        exact hw_inc.elim (fun hi ↦ Or.inr (Or.inl (hi ▸ w.2)))
          (fun ht ↦ absurd ht.symm (hV_sub w.1 w.2).2)
  by_cases hboth : ∃ i₀ : Fin xs.length, eVVi i₀ ∈ F.edgeSet ∧ vI i₀ ∈ F.vertexSet
  · exact absurd (gadget_perturbation_both_false xs β hβ hsrc hdst hE_sub hV_sub hV_mem.1 hV_mem.2
      hinc hconn hvI_edge φ hφ0 hg_ne hgE hflow_vw hflow_vvi hα_pos hbal_vi hbal_w hbal_v hboth)
      False.elim
  · push Not at hboth
    obtain ⟨S, hsum, hevw_in, hS_iff, hS_not_iff⟩ := gadget_perturbation_xor_sum xs β hsize hE_sub
      hV_sub hboth φ hφ0 hg_ne hgE hflow_vw hflow_vvi hα_pos hbal_vi hbal_w hbal_v
    exact ⟨hn_pos, S, hsum, hevw_in, hV_mem.1, hV_mem.2, hS_iff, hS_not_iff⟩

end Papers.arxiv_2308_07396.SubsetSumGadget

end
