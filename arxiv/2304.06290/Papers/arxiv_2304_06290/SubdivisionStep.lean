module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwon Choi, Jooyeon Park, "The minimal
   spectral radius with given independence number", arXiv:2304.06290,
   https://arxiv.org/abs/2304.06290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06290.Preliminaries

/-!
# Hoffman–Smith Single-Vertex Contraction Inequalities

This module proves the two single-vertex contraction spectral radius inequalities underlying
Lemma 2.5 (`\label{ies}`, citing Hoffman–Smith 1975, Proposition 2.4) of Jinwon Choi and Jooyeon
Park, *The minimal spectral radius with given independence number* (`arXiv:2304.06290`):

- `adjSpectralRadius_lt_of_min_contracted_step`: if `w₁` is a degree-`2` vertex with neighbors
  `w₀, w₂` (`¬ G'.Adj w₀ w₂`) where the Perron vector satisfies `z(w₁) ≤ z(w₀)` and
  `z(w₁) ≤ z(w₂)`, then contracting `w₁` strictly increases `adjSpectralRadius`.
- `adjSpectralRadius_lt_of_monotone_end_contracted_step`: if `w₁` is a degree-`2` vertex with
  neighbors `w₀, w₂` (`¬ G'.Adj w₀ w₂`), `3 ≤ G'.degree w₂`, and `z(w₂) < z(w₁) < z(w₀)`,
  then contracting `w₁` strictly increases `adjSpectralRadius`.

## Source correspondence

Corresponds to `arXiv:2304.06290` (`main.tex`, Section 2, lines
113–123).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2304_06290

open SimpleGraph

section HoffmanSmithStep
variable {V : Type*} [Fintype V]

/-- Helper splitting `∑ v : V', f v` into `f w₁ + ∑ u : {v : V' // v ≠ w₁}, f u.1`. -/
private lemma sum_eq_add_sum_subtype_ne {V' : Type*} [Fintype V'] [DecidableEq V']
    (w₁ : V') (f : V' → ℝ) :
    ∑ v : V', f v = f w₁ + ∑ u : {v : V' // v ≠ w₁}, f u.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ w₁)]
  congr 1
  refine (Finset.sum_bij (fun (u : {v : V' // v ≠ w₁}) _ ↦ u.1)
    (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- Shared quadratic-form identity for deleting a degree-`2` vertex `w₁` with neighbors `w₀, w₂`
(`¬ G'.Adj w₀ w₂`) and joining `w₀` and `w₂` in `G` on `{v : V' // v ≠ w₁}`:
`(z|_{V' \ {w₁}})^T A(G) (z|_{V' \ {w₁}}) - ρ' ‖z|_{V' \ {w₁}}‖^2 = 2 z(w₀) z(w₂) - ρ' z(w₁)^2`. -/
private lemma deleted_vertex_quad_eq {V' : Type*} [Fintype V'] [DecidableEq V']
    {G' : SimpleGraph V'} [DecidableRel G'.Adj] (hG' : G'.Connected)
    {w₀ w₁ w₂ : V'} (h01 : w₀ ≠ w₁) (h12 : w₁ ≠ w₂) (h02 : w₀ ≠ w₂)
    (hnot02 : ¬ G'.Adj w₀ w₂)
    {G : SimpleGraph {v : V' // v ≠ w₁}} [DecidableRel G.Adj]
    (hG_adj : ∀ u v : {v : V' // v ≠ w₁},
      G.Adj u v ↔ G'.Adj u.1 v.1 ∨ (u.1 = w₀ ∧ v.1 = w₂) ∨ (u.1 = w₂ ∧ v.1 = w₀)) :
    (fun u : {v : V' // v ≠ w₁} ↦ perronVec hG' u.1) ⬝ᵥ
        (G.adjMatrix ℝ *ᵥ (fun u : {v : V' // v ≠ w₁} ↦ perronVec hG' u.1)) -
      G'.adjSpectralRadius *
        ((fun u : {v : V' // v ≠ w₁} ↦ perronVec hG' u.1) ⬝ᵥ
          (fun u : {v : V' // v ≠ w₁} ↦ perronVec hG' u.1)) =
    2 * perronVec hG' w₀ * perronVec hG' w₂ - G'.adjSpectralRadius * perronVec hG' w₁ ^ 2 := by
  classical
  let ρ' := G'.adjSpectralRadius
  let z := perronVec hG'
  have hz1 : z ⬝ᵥ z = 1 := perronVec_dotProduct_self hG'
  let a : ℝ := z w₀
  let b : ℝ := z w₁
  let c : ℝ := z w₂
  let x : {v : V' // v ≠ w₁} → ℝ := fun u ↦ z u.1
  have hx_dot : x ⬝ᵥ x = 1 - b ^ 2 := by
    have h1 := sum_eq_add_sum_subtype_ne w₁ (fun v : V' ↦ z v * z v)
    simp only [dotProduct] at hz1 ⊢
    dsimp only [x, b]
    linarith [show z w₁ * z w₁ = z w₁ ^ 2 by ring]
  let y : V' → ℝ := fun v ↦ if v = w₁ then 0 else z v
  have hy_sub : ∀ u : {v : V' // v ≠ w₁}, y u.1 = x u := fun u ↦ by simp [y, x, u.2]
  have hy_quad : y ⬝ᵥ (G'.adjMatrix ℝ *ᵥ y) = ρ' - 2 * ρ' * b ^ 2 := by
    have hz_quad : z ⬝ᵥ (G'.adjMatrix ℝ *ᵥ z) = ρ' := by
      rw [adjMatrix_mulVec_perronVec hG', dotProduct_smul, hz1, smul_eq_mul, mul_one]
    have hdiff_zy :
        z ⬝ᵥ (G'.adjMatrix ℝ *ᵥ z) - y ⬝ᵥ (G'.adjMatrix ℝ *ᵥ y) =
          2 * b * (∑ v : V', G'.adjMatrix ℝ w₁ v * z v) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [sum_eq_add_sum_subtype_ne w₁ (fun u : V' ↦ z u * ∑ v : V', G'.adjMatrix ℝ u v * z v),
        sum_eq_add_sum_subtype_ne w₁ (fun u : V' ↦ y u * ∑ v : V', G'.adjMatrix ℝ u v * y v)]
      have hyw1 : y w₁ = 0 := by simp [y]
      rw [hyw1, zero_mul, zero_add]
      have hsub_u :
          (∑ u : {v : V' // v ≠ w₁}, z u.1 * ∑ v : V', G'.adjMatrix ℝ u.1 v * z v) -
            (∑ u : {v : V' // v ≠ w₁}, y u.1 * ∑ v : V', G'.adjMatrix ℝ u.1 v * y v) =
          ∑ u : {v : V' // v ≠ w₁}, z u.1 * (G'.adjMatrix ℝ u.1 w₁ * b) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hyu : y u.1 = z u.1 := by simp [y, u.2]
        rw [hyu, ← mul_sub]
        congr 1
        rw [sum_eq_add_sum_subtype_ne w₁ (fun v : V' ↦ G'.adjMatrix ℝ u.1 v * z v),
          sum_eq_add_sum_subtype_ne w₁ (fun v : V' ↦ G'.adjMatrix ℝ u.1 v * y v),
          hyw1, mul_zero, zero_add]
        have heq_sub :
            (∑ v : {v : V' // v ≠ w₁}, G'.adjMatrix ℝ u.1 v.1 * z v.1) =
              ∑ v : {v : V' // v ≠ w₁}, G'.adjMatrix ℝ u.1 v.1 * y v.1 :=
          Finset.sum_congr rfl fun v _ ↦ by simp [y, v.2]
        rw [heq_sub, add_sub_cancel_right]
      have hsym_sum :
          (∑ u : {v : V' // v ≠ w₁}, z u.1 * (G'.adjMatrix ℝ u.1 w₁ * b)) =
            b * ∑ v : V', G'.adjMatrix ℝ w₁ v * z v := by
        rw [sum_eq_add_sum_subtype_ne w₁ (fun v : V' ↦ G'.adjMatrix ℝ w₁ v * z v),
          adjMatrix_apply, ite_eq_right (G'.loopless.irrefl w₁), zero_mul, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hadj : G'.Adj u.1 w₁
        · simp only [adjMatrix_apply, hadj, hadj.symm, ↓reduceIte]; ring
        · simp [adjMatrix_apply, hadj, (mt Adj.symm hadj : ¬ G'.Adj w₁ u.1)]
      linarith [show z w₁ = b from rfl]
    have hrow_w1 : (∑ v : V', G'.adjMatrix ℝ w₁ v * z v) = ρ' * b := by
      rw [← Finset.sum_subset (Finset.subset_univ (G'.neighborFinset w₁))]
      · have hnbr_sum : (∑ v ∈ G'.neighborFinset w₁, G'.adjMatrix ℝ w₁ v * z v) =
            ∑ v ∈ G'.neighborFinset w₁, z v := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hadj : G'.Adj w₁ v := (mem_neighborFinset G' w₁ v).mp hv
          simp [adjMatrix_apply, hadj]
        rw [hnbr_sum]
        exact adjMatrix_mulVec_perronVec_apply hG' w₁
      · intro v _ hnot
        have hnot_adj : ¬ G'.Adj w₁ v := fun h ↦ hnot ((mem_neighborFinset G' w₁ v).mpr h)
        simp [adjMatrix_apply, hnot_adj]
    rw [hrow_w1] at hdiff_zy
    linarith [show 2 * b * (ρ' * b) = 2 * ρ' * b ^ 2 by ring]
  have hquad_G :
      x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = y ⬝ᵥ (G'.adjMatrix ℝ *ᵥ y) + 2 * a * c := by
    have hsum_V' :
        y ⬝ᵥ (G'.adjMatrix ℝ *ᵥ y) =
          ∑ u : {v : V' // v ≠ w₁}, ∑ v : {v : V' // v ≠ w₁},
            y u.1 * (G'.adjMatrix ℝ u.1 v.1 * y v.1) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [sum_eq_add_sum_subtype_ne w₁ (fun u : V' ↦ y u * ∑ v : V', G'.adjMatrix ℝ u v * y v)]
      have hyw1 : y w₁ = 0 := by simp [y]
      rw [hyw1, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [sum_eq_add_sum_subtype_ne w₁ (fun v : V' ↦ G'.adjMatrix ℝ u.1 v * y v),
        hyw1, mul_zero, zero_add, Finset.mul_sum]
    rw [hsum_V']
    simp only [dotProduct, Matrix.mulVec, ← hy_sub]
    let w₀' : {v : V' // v ≠ w₁} := ⟨w₀, h01⟩
    let w₂' : {v : V' // v ≠ w₁} := ⟨w₂, h12.symm⟩
    have hw02_ne : w₀' ≠ w₂' := fun h ↦ h02 (congrArg Subtype.val h)
    have hdiff :
        (∑ u : {v : V' // v ≠ w₁}, y u.1 * ∑ v : {v : V' // v ≠ w₁},
            G.adjMatrix ℝ u v * y v.1) -
          (∑ u : {v : V' // v ≠ w₁}, ∑ v : {v : V' // v ≠ w₁},
            y u.1 * (G'.adjMatrix ℝ u.1 v.1 * y v.1)) =
        ∑ u : {v : V' // v ≠ w₁}, ∑ v : {v : V' // v ≠ w₁},
          if (u = w₀' ∧ v = w₂') ∨ (u = w₂' ∧ v = w₀') then a * c else 0 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hpair : (u = w₀' ∧ v = w₂') ∨ (u = w₂' ∧ v = w₀')
      · simp only [hpair, ↓reduceIte]
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hadjG : G.Adj w₀' w₂' := (hG_adj w₀' w₂').mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          simp only [adjMatrix_apply, hadjG, hnot02, ↓reduceIte, w₀', w₂', y, h01, h12.symm, a, c]
          ring
        · have hadjG : G.Adj w₂' w₀' := (hG_adj w₂' w₀').mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          have hnot20 : ¬ G'.Adj w₂ w₀ := fun h ↦ hnot02 h.symm
          simp only [adjMatrix_apply, hadjG, hnot20, ↓reduceIte, w₀', w₂', y, h01, h12.symm, a, c]
          ring
      · simp only [hpair, ↓reduceIte]
        have hnot1 : ¬ (u.1 = w₀ ∧ v.1 = w₂) := fun ⟨hu, hv⟩ ↦
          hpair (Or.inl ⟨Subtype.ext hu, Subtype.ext hv⟩)
        have hnot2 : ¬ (u.1 = w₂ ∧ v.1 = w₀) := fun ⟨hu, hv⟩ ↦
          hpair (Or.inr ⟨Subtype.ext hu, Subtype.ext hv⟩)
        have hiff : G.Adj u v ↔ G'.Adj u.1 v.1 := by
          constructor
          · intro h
            rcases (hG_adj u v).mp h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h1
            · exact False.elim (hnot1 ⟨h1, h2⟩)
            · exact False.elim (hnot2 ⟨h1, h2⟩)
          · exact fun h ↦ (hG_adj u v).mpr (Or.inl h)
        simp [adjMatrix_apply, hiff]
    have hsum_pair :
        (∑ u : {v : V' // v ≠ w₁}, ∑ v : {v : V' // v ≠ w₁},
          if (u = w₀' ∧ v = w₂') ∨ (u = w₂' ∧ v = w₀') then a * c else 0) = 2 * a * c := by
      have hinner : ∀ u : {v : V' // v ≠ w₁},
          (∑ v : {v : V' // v ≠ w₁},
            if (u = w₀' ∧ v = w₂') ∨ (u = w₂' ∧ v = w₀') then a * c else 0) =
          (if u = w₀' then a * c else 0) + (if u = w₂' then a * c else 0) := by
        intro u
        by_cases hu0 : u = w₀'
        · subst hu0; simp [hw02_ne]
        · by_cases hu2 : u = w₂'
          · subst hu2; simp [hw02_ne.symm]
          · simp [hu0, hu2]
      simp only [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsum_pair] at hdiff
    linarith
  rw [hquad_G, hy_quad, hx_dot]
  dsimp only [ρ', a, b, c]
  ring

/-- **Case 1 of Hoffman–Smith contraction**: if `w₁` is a degree-`2` vertex of `G'`
(`N_{G'}(w₁) = {w₀, w₂}`, `w₀, w₁, w₂` pairwise distinct, `¬ G'.Adj w₀ w₂`) with `2 < ρ(G')`, and
`z(w₁) ≤ z(w₀)` and `z(w₁) ≤ z(w₂)` in the Perron eigenvector `z` of `G'`, then contracting `w₁`
(joining `w₀` and `w₂`) strictly increases `adjSpectralRadius`. -/
theorem adjSpectralRadius_lt_of_min_contracted_step {V' : Type*} [Fintype V'] [DecidableEq V']
    {G' : SimpleGraph V'} [DecidableRel G'.Adj] (hG' : G'.Connected)
    (hρ2 : 2 < G'.adjSpectralRadius)
    {w₀ w₁ w₂ : V'} (h01 : w₀ ≠ w₁) (h12 : w₁ ≠ w₂) (h02 : w₀ ≠ w₂)
    (hadj01 : G'.Adj w₀ w₁) (hadj12 : G'.Adj w₁ w₂) (hnot02 : ¬ G'.Adj w₀ w₂)
    (hdeg1 : G'.degree w₁ = 2)
    (hle0 : perronVec hG' w₁ ≤ perronVec hG' w₀)
    (hle2 : perronVec hG' w₁ ≤ perronVec hG' w₂)
    {G : SimpleGraph {v : V' // v ≠ w₁}} [DecidableRel G.Adj]
    (hG_adj : ∀ u v : {v : V' // v ≠ w₁},
      G.Adj u v ↔ G'.Adj u.1 v.1 ∨ (u.1 = w₀ ∧ v.1 = w₂) ∨ (u.1 = w₂ ∧ v.1 = w₀)) :
    G'.adjSpectralRadius < G.adjSpectralRadius := by
  classical
  let ρ' := G'.adjSpectralRadius
  let z := perronVec hG'
  have hz_pos : ∀ v : V', 0 < z v := perronVec_pos hG'
  let a : ℝ := z w₀
  let b : ℝ := z w₁
  let c : ℝ := z w₂
  have hb_pos : 0 < b := hz_pos w₁
  have hnbr1 : G'.neighborFinset w₁ = {w₀, w₂} := by
    refine (Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [mem_neighborFinset]
      rcases hu with rfl | rfl
      · exact hadj01.symm
      · exact hadj12
    · rw [card_neighborFinset_eq_degree, hdeg1, Finset.card_pair h02]
  have heig1 : a + c = ρ' * b := by
    have hrow := adjMatrix_mulVec_perronVec_apply hG' w₁
    rw [hnbr1, Finset.sum_pair h02] at hrow
    exact hrow
  let x : {v : V' // v ≠ w₁} → ℝ := fun u ↦ z u.1
  have hx_ne : x ≠ 0 := fun h0 ↦
    hb_pos.ne' (by
      have := congrFun h0 ⟨w₀, h01⟩
      simp only [x, Pi.zero_apply] at this
      linarith)
  have hquad_pos : 0 < x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) - ρ' * (x ⬝ᵥ x) := by
    rw [deleted_vertex_quad_eq hG' h01 h12 h02 hnot02 hG_adj]
    have h1 : 2 * a * c - ρ' * b ^ 2 = a * (c - b) + c * (a - b) := by
      calc 2 * a * c - ρ' * b ^ 2 = 2 * a * c - (ρ' * b) * b := by ring
        _ = 2 * a * c - (a + c) * b := by rw [heig1]
        _ = a * (c - b) + c * (a - b) := by ring
    change 0 < 2 * a * c - ρ' * b ^ 2
    rw [h1]
    have hstrict : b < a ∨ b < c := by
      by_contra hboth
      push Not at hboth
      nlinarith
    rcases hstrict with hlt0 | hlt2
    · nlinarith [show 0 ≤ c - b by linarith]
    · nlinarith [show 0 ≤ a - b by linarith]
  have hgt : ρ' * (x ⬝ᵥ x) < x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := sub_pos.mp hquad_pos
  have hle := G.le_adjSpectralRadius_of_dotProduct_mulVec hx_ne (r := ρ') hgt.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hray := G.adjSpectralRadius_dotProduct_mulVec_le x
  rw [← heq] at hray
  linarith

/-- Pure real-algebra lemma: if `2 < ρ'`, `0 < c < b`, `a + c = ρ' * b`, and
`2 * c ≤ ρ' * (ρ' * c - b)`, then
`0 < ρ' * (a - b) ^ 2 + (ρ' ^ 2 - 2) * (2 * a * c - ρ' * b ^ 2)`. -/
private lemma monotone_end_spike_quad_pos {ρ' a b c : ℝ}
    (hρ2 : 2 < ρ') (hb_pos : 0 < b) (h21 : c < b)
    (heig1 : a + c = ρ' * b) (hN2_ge_two : 2 * c ≤ ρ' * (ρ' * c - b)) :
    0 < ρ' * (a - b) ^ 2 + (ρ' ^ 2 - 2) * (2 * a * c - ρ' * b ^ 2) := by
  have hden_pos : 0 < ρ' ^ 2 - 2 := by nlinarith
  let cmin : ℝ := ρ' * b / (ρ' ^ 2 - 2)
  have hcmin_le_c : cmin ≤ c := by
    dsimp only [cmin]
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have hcmin_lt_b : cmin < b := by
    dsimp only [cmin]
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have ha_eq : a = ρ' * b - c := by linarith
  have hid_poly :
      ρ' * (a - b) ^ 2 + (ρ' ^ 2 - 2) * (2 * a * c - ρ' * b ^ 2) =
        -(2 * ρ' ^ 2 - 3 * ρ') * b ^ 2 + 2 * (ρ' ^ 3 - ρ' ^ 2 - ρ') * b * c -
          (2 * ρ' ^ 2 - ρ' - 4) * c ^ 2 := by
    rw [ha_eq]; ring
  rw [hid_poly]
  have hdiff :
      (-(2 * ρ' ^ 2 - 3 * ρ') * b ^ 2 + 2 * (ρ' ^ 3 - ρ' ^ 2 - ρ') * b * c -
          (2 * ρ' ^ 2 - ρ' - 4) * c ^ 2) -
        (-(2 * ρ' ^ 2 - 3 * ρ') * b ^ 2 + 2 * (ρ' ^ 3 - ρ' ^ 2 - ρ') * b * cmin -
          (2 * ρ' ^ 2 - ρ' - 4) * cmin ^ 2) =
      (c - cmin) * (2 * (ρ' ^ 3 - ρ' ^ 2 - ρ') * b - (2 * ρ' ^ 2 - ρ' - 4) * (c + cmin)) := by
    ring
  have hslope_pos :
      0 < 2 * (ρ' ^ 3 - ρ' ^ 2 - ρ') * b - (2 * ρ' ^ 2 - ρ' - 4) * (c + cmin) := by
    have h1 : c + cmin < 2 * b := by linarith
    have h2 : 0 < 2 * ρ' ^ 2 - ρ' - 4 := by nlinarith
    have h3 : (2 * ρ' ^ 2 - ρ' - 4) * (c + cmin) < (2 * ρ' ^ 2 - ρ' - 4) * (2 * b) := by
      nlinarith
    have h4 : 2 * (ρ' ^ 3 - ρ' ^ 2 - ρ') * b - (2 * ρ' ^ 2 - ρ' - 4) * (2 * b) =
        2 * b * (ρ' - 2) ^ 2 * (ρ' + 1) := by ring
    have hρ2_pos : 0 < ρ' - 2 := by linarith
    have hpos_rhs : 0 < 2 * b * (ρ' - 2) ^ 2 * (ρ' + 1) := by positivity
    linarith
  have hge_min :
      -(2 * ρ' ^ 2 - 3 * ρ') * b ^ 2 + 2 * (ρ' ^ 3 - ρ' ^ 2 - ρ') * b * cmin -
          (2 * ρ' ^ 2 - ρ' - 4) * cmin ^ 2 ≤
        -(2 * ρ' ^ 2 - 3 * ρ') * b ^ 2 + 2 * (ρ' ^ 3 - ρ' ^ 2 - ρ') * b * c -
          (2 * ρ' ^ 2 - ρ' - 4) * c ^ 2 := by
    nlinarith
  have hat_cmin :
      0 < -(2 * ρ' ^ 2 - 3 * ρ') * b ^ 2 + 2 * (ρ' ^ 3 - ρ' ^ 2 - ρ') * b * cmin -
        (2 * ρ' ^ 2 - ρ' - 4) * cmin ^ 2 := by
    have hmul :
        (ρ' ^ 2 - 2) ^ 2 *
          (-(2 * ρ' ^ 2 - 3 * ρ') * b ^ 2 + 2 * (ρ' ^ 3 - ρ' ^ 2 - ρ') * b * cmin -
            (2 * ρ' ^ 2 - ρ' - 4) * cmin ^ 2) =
        b ^ 2 * ρ' * (ρ' ^ 2 - 3) * (ρ' ^ 2 - 4) := by
      dsimp only [cmin]
      field_simp [hden_pos.ne']
      ring
    have hpos3 : 0 < ρ' ^ 2 - 3 := by nlinarith
    have hpos4 : 0 < ρ' ^ 2 - 4 := by nlinarith
    have hprod : 0 < b ^ 2 * ρ' * (ρ' ^ 2 - 3) * (ρ' ^ 2 - 4) := by positivity
    rw [← hmul] at hprod
    have hden2 : 0 < (ρ' ^ 2 - 2) ^ 2 := sq_pos_of_pos hden_pos
    nlinarith
  linarith

/-- **Case 2 of Hoffman–Smith contraction**: if `w₁` is a degree-`2` vertex of `G'`
(`N_{G'}(w₁) = {w₀, w₂}`, `w₀, w₁, w₂` pairwise distinct, `¬ G'.Adj w₀ w₂`) with `2 < ρ(G')`,
`3 ≤ G'.degree w₂`, and `z(w₂) < z(w₁) < z(w₀)`, then contracting `w₁` (joining `w₀` and `w₂`)
strictly increases `adjSpectralRadius`. -/
theorem adjSpectralRadius_lt_of_monotone_end_contracted_step {V' : Type*} [Fintype V']
    [DecidableEq V'] {G' : SimpleGraph V'} [DecidableRel G'.Adj] (hG' : G'.Connected)
    (hρ2 : 2 < G'.adjSpectralRadius)
    {w₀ w₁ w₂ : V'} (h01 : w₀ ≠ w₁) (h12 : w₁ ≠ w₂) (h02 : w₀ ≠ w₂)
    (hadj01 : G'.Adj w₀ w₁) (hadj12 : G'.Adj w₁ w₂) (hnot02 : ¬ G'.Adj w₀ w₂)
    (hdeg1 : G'.degree w₁ = 2) (hdeg2 : 3 ≤ G'.degree w₂)
    (h10 : perronVec hG' w₁ < perronVec hG' w₀)
    (h21 : perronVec hG' w₂ < perronVec hG' w₁)
    {G : SimpleGraph {v : V' // v ≠ w₁}} [DecidableRel G.Adj]
    (hG_adj : ∀ u v : {v : V' // v ≠ w₁},
      G.Adj u v ↔ G'.Adj u.1 v.1 ∨ (u.1 = w₀ ∧ v.1 = w₂) ∨ (u.1 = w₂ ∧ v.1 = w₀)) :
    G'.adjSpectralRadius < G.adjSpectralRadius := by
  classical
  let ρ' := G'.adjSpectralRadius
  let z := perronVec hG'
  have hz_pos : ∀ v : V', 0 < z v := perronVec_pos hG'
  have hz1 : z ⬝ᵥ z = 1 := perronVec_dotProduct_self hG'
  let a : ℝ := z w₀
  let b : ℝ := z w₁
  let c : ℝ := z w₂
  have ha_pos : 0 < a := hz_pos w₀
  have hb_pos : 0 < b := hz_pos w₁
  have hc_pos : 0 < c := hz_pos w₂
  have hnbr1 : G'.neighborFinset w₁ = {w₀, w₂} := by
    refine (Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [mem_neighborFinset]
      rcases hu with rfl | rfl
      · exact hadj01.symm
      · exact hadj12
    · rw [card_neighborFinset_eq_degree, hdeg1, Finset.card_pair h02]
  have heig1 : a + c = ρ' * b := by
    have hrow := adjMatrix_mulVec_perronVec_apply hG' w₁
    rw [hnbr1, Finset.sum_pair h02] at hrow
    exact hrow
  -- From `3 ≤ G'.degree w₂`, `w₂` has at least two distinct neighbors `u₁, u₂` in `V' \ {w₁}`.
  let N2 : Finset {v : V' // v ≠ w₁} :=
    Finset.univ.filter fun u : {v : V' // v ≠ w₁} ↦ G'.Adj w₂ u.1
  have hN2_card : 2 ≤ N2.card := by
    have hmap : N2.image Subtype.val = (G'.neighborFinset w₂).erase w₁ := by
      ext v
      simp only [N2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, mem_neighborFinset]
      constructor
      · rintro ⟨u, hadj, rfl⟩; exact ⟨u.2, hadj⟩
      · rintro ⟨hne, hadj⟩; exact ⟨⟨v, hne⟩, hadj, rfl⟩
    have hcard_eq : N2.card = ((G'.neighborFinset w₂).erase w₁).card := by
      rw [← hmap, Finset.card_image_of_injective _ Subtype.val_injective]
    rw [hcard_eq, Finset.card_erase_of_mem ((mem_neighborFinset G' w₂ w₁).mpr hadj12.symm),
      card_neighborFinset_eq_degree]
    omega
  have hN2_sum : ∑ u ∈ N2, z u.1 = ρ' * c - b := by
    have hrow2 := adjMatrix_mulVec_perronVec_apply hG' w₂
    rw [← Finset.add_sum_erase _ z ((mem_neighborFinset G' w₂ w₁).mpr hadj12.symm)] at hrow2
    have hsub_eq : (∑ u ∈ N2, z u.1) = ∑ v ∈ (G'.neighborFinset w₂).erase w₁, z v := by
      refine Finset.sum_bij (s := N2) (t := (G'.neighborFinset w₂).erase w₁)
        (fun u _ ↦ u.1)
        (fun u hu ↦ by
          simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact Finset.mem_erase.mpr ⟨u.2, (mem_neighborFinset G' w₂ u.1).mpr hu⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ by
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hv
          exact ⟨⟨v, hne⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (mem_neighborFinset G' w₂ v).mp hmem⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsub_eq]
    change (∑ v ∈ (G'.neighborFinset w₂).erase w₁, z v) = ρ' * z w₂ - z w₁
    linarith
  have hN2_ge_two : 2 * c ≤ ρ' * (ρ' * c - b) := by
    have heach : ∀ u ∈ N2, c ≤ ρ' * z u.1 := by
      intro u hu
      simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hrow_u := adjMatrix_mulVec_perronVec_apply hG' u.1
      have hw2_mem : w₂ ∈ G'.neighborFinset u.1 := (mem_neighborFinset G' u.1 w₂).mpr hu.symm
      have hle_sum : z w₂ ≤ ∑ v ∈ G'.neighborFinset u.1, z v :=
        Finset.single_le_sum (fun v _ ↦ (hz_pos v).le) hw2_mem
      linarith
    have hsum_le : ∑ _u ∈ N2, c ≤ ∑ u ∈ N2, ρ' * z u.1 := Finset.sum_le_sum heach
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hN2_sum] at hsum_le
    have hcast : (2 : ℝ) ≤ (N2.card : ℝ) := Nat.cast_le.mpr hN2_card
    nlinarith
  let w₀' : {v : V' // v ≠ w₁} := ⟨w₀, h01⟩
  let w₂' : {v : V' // v ≠ w₁} := ⟨w₂, h12.symm⟩
  have hw02_ne : w₀' ≠ w₂' := fun h ↦ h02 (congrArg Subtype.val h)
  obtain ⟨u₁, hu₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < N2.card)
  have hu₁_adj : G'.Adj w₂ u₁.1 := (Finset.mem_filter.mp hu₁_mem).2
  obtain ⟨u₂, hu₂_erase⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hu₁_mem]; omega : 0 < (N2.erase u₁).card)
  have hu₂_ne_u₁ : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂_erase).1
  have hu₂_adj : G'.Adj w₂ u₂.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hu₂_erase).2).2
  have hu₁_ne_w₂ : u₁ ≠ w₂' := fun h ↦
    G'.loopless.irrefl w₂ (by have hv : u₁.1 = w₂ := congrArg Subtype.val h; rwa [hv] at hu₁_adj)
  have hu₂_ne_w₂ : u₂ ≠ w₂' := fun h ↦
    G'.loopless.irrefl w₂ (by have hv : u₂.1 = w₂ := congrArg Subtype.val h; rwa [hv] at hu₂_adj)
  have hu₁_ne_w₀ : u₁ ≠ w₀' := fun h ↦
    hnot02 (by have hv : u₁.1 = w₀ := congrArg Subtype.val h; rw [← hv]; exact hu₁_adj.symm)
  have hu₂_ne_w₀ : u₂ ≠ w₀' := fun h ↦
    hnot02 (by have hv : u₂.1 = w₀ := congrArg Subtype.val h; rw [← hv]; exact hu₂_adj.symm)
  -- Additive spike perturbation `x = y₀ + δ • ψ` where `y₀ u = z u.1` and
  -- `ψ = e_{w₂'} + (1 / ρ') e_{u₁} + (1 / ρ') e_{u₂}`.
  let y₀ : {v : V' // v ≠ w₁} → ℝ := fun u ↦ z u.1
  let ψ : {v : V' // v ≠ w₁} → ℝ := fun u ↦
    if u = w₂' then 1 else if u = u₁ ∨ u = u₂ then 1 / ρ' else 0
  let δ : ℝ := ρ' * (a - b) / (ρ' ^ 2 - 2)
  have hden_pos : 0 < ρ' ^ 2 - 2 := by nlinarith
  have hδ_pos : 0 < δ := div_pos (mul_pos (by linarith) (by linarith)) hden_pos
  let x : {v : V' // v ≠ w₁} → ℝ := fun u ↦ y₀ u + δ * ψ u
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have h0w := congrFun h0 w₀'
    have hψ0 : ψ w₀' = 0 := by simp [ψ, hw02_ne, hu₁_ne_w₀.symm, hu₂_ne_w₀.symm]
    simp only [x, y₀, w₀', hψ0, mul_zero, add_zero, Pi.zero_apply] at h0w
    linarith
  have hy₀_quad :
      y₀ ⬝ᵥ (G.adjMatrix ℝ *ᵥ y₀) - ρ' * (y₀ ⬝ᵥ y₀) = 2 * a * c - ρ' * b ^ 2 :=
    deleted_vertex_quad_eq hG' h01 h12 h02 hnot02 hG_adj
  -- Evaluate `(G.adjMatrix ℝ *ᵥ y₀) u - ρ' * y₀ u` at `w₂'`, `u₁`, `u₂`.
  have hres_interior : ∀ u : {v : V' // v ≠ w₁}, u ≠ w₀' → u ≠ w₂' →
      (G.adjMatrix ℝ *ᵥ y₀) u = ρ' * y₀ u := by
    intro u hu0 hu2
    have hnot_w1 : ¬ G'.Adj u.1 w₁ := by
      intro hadj
      rw [adj_comm, ← mem_neighborFinset, hnbr1, Finset.mem_insert, Finset.mem_singleton] at hadj
      rcases hadj with h0 | h2
      · exact hu0 (Subtype.ext h0)
      · exact hu2 (Subtype.ext h2)
    have hrow := adjMatrix_mulVec_perronVec_apply hG' u.1
    rw [adjMatrix_mulVec_apply]
    have hsum_eq : (∑ v ∈ G.neighborFinset u, y₀ v) = ∑ v ∈ G'.neighborFinset u.1, z v := by
      refine Finset.sum_bij (s := G.neighborFinset u) (t := G'.neighborFinset u.1)
        (fun v _ ↦ v.1)
        (fun v hv ↦ by
          rw [mem_neighborFinset, hG_adj] at hv
          rw [mem_neighborFinset]
          have hne0 : u.1 ≠ w₀ := fun h ↦ hu0 (Subtype.ext h)
          have hne2 : u.1 ≠ w₂ := fun h ↦ hu2 (Subtype.ext h)
          rcases hv with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · exact False.elim (hne0 h1)
          · exact False.elim (hne2 h1))
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ by
          have hadj : G'.Adj u.1 v := (mem_neighborFinset G' u.1 v).mp hv
          have hne : v ≠ w₁ := fun h ↦ hnot_w1 (h ▸ hadj)
          exact ⟨⟨v, hne⟩, (mem_neighborFinset G u ⟨v, hne⟩).mpr
            ((hG_adj u ⟨v, hne⟩).mpr (Or.inl hadj)), rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_eq]
    exact hrow
  have hres_w2 : (G.adjMatrix ℝ *ᵥ y₀) w₂' = ρ' * c + (a - b) := by
    have hrow2 := adjMatrix_mulVec_perronVec_apply hG' w₂
    rw [adjMatrix_mulVec_apply]
    have hsum_eq : (∑ v ∈ G.neighborFinset w₂', y₀ v) =
        z w₀ + ∑ v ∈ (G'.neighborFinset w₂).erase w₁, z v := by
      have hw0_mem : w₀' ∈ G.neighborFinset w₂' :=
        (mem_neighborFinset G w₂' w₀').mpr ((hG_adj w₂' w₀').mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      rw [← Finset.add_sum_erase (G.neighborFinset w₂') y₀ hw0_mem]
      congr 1
      refine Finset.sum_bij (s := (G.neighborFinset w₂').erase w₀')
        (t := (G'.neighborFinset w₂).erase w₁)
        (fun v _ ↦ v.1)
        (fun v hv ↦ by
          obtain ⟨hne0, hadj⟩ := Finset.mem_erase.mp hv
          rw [mem_neighborFinset, hG_adj] at hadj
          refine Finset.mem_erase.mpr ⟨v.2, (mem_neighborFinset G' w₂ v.1).mpr ?_⟩
          rcases hadj with h1 | ⟨h20, _⟩ | ⟨_, hv0⟩
          · exact h1
          · exact False.elim (h02 h20.symm)
          · exact False.elim (hne0 (Subtype.ext hv0)))
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ by
          obtain ⟨hnew1, hmem⟩ := Finset.mem_erase.mp hv
          have hadj : G'.Adj w₂ v := (mem_neighborFinset G' w₂ v).mp hmem
          have hnew0 : (⟨v, hnew1⟩ : {x : V' // x ≠ w₁}) ≠ w₀' := fun h ↦
            hnot02 (by have hv0 : v = w₀ := congrArg Subtype.val h; rw [← hv0]; exact hadj.symm)
          exact ⟨⟨v, hnew1⟩, Finset.mem_erase.mpr ⟨hnew0,
            (mem_neighborFinset G w₂' ⟨v, hnew1⟩).mpr
              ((hG_adj w₂' ⟨v, hnew1⟩).mpr (Or.inl hadj))⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_eq]
    have herase := Finset.add_sum_erase (G'.neighborFinset w₂) z
      ((mem_neighborFinset G' w₂ w₁).mpr hadj12.symm)
    change z w₀ + ∑ v ∈ (G'.neighborFinset w₂).erase w₁, z v = ρ' * z w₂ + (z w₀ - z w₁)
    linarith
  have hcross : ψ ⬝ᵥ (G.adjMatrix ℝ *ᵥ y₀) - ρ' * (ψ ⬝ᵥ y₀) = a - b := by
    have hsum_3 : ∀ f : {v : V' // v ≠ w₁} → ℝ,
        (∑ u : {v : V' // v ≠ w₁}, ψ u * f u) =
          f w₂' + (1 / ρ') * f u₁ + (1 / ρ') * f u₂ := by
      intro f
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₂'),
        ← Finset.add_sum_erase (Finset.univ.erase w₂') _
          (Finset.mem_erase.mpr ⟨hu₁_ne_w₂, Finset.mem_univ u₁⟩),
        ← Finset.add_sum_erase ((Finset.univ.erase w₂').erase u₁) _
          (Finset.mem_erase.mpr ⟨hu₂_ne_u₁, Finset.mem_erase.mpr ⟨hu₂_ne_w₂, Finset.mem_univ u₂⟩⟩)]
      have hrest :
          ∑ u ∈ ((Finset.univ.erase w₂').erase u₁).erase u₂, ψ u * f u = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          have hne2 := (Finset.mem_erase.mp hu).1
          have hne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
          have hnew2 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2).1
          simp [ψ, hnew2, hne1, hne2]
      have hψ_w2 : ψ w₂' = 1 := by simp [ψ]
      have hψ_u1 : ψ u₁ = 1 / ρ' := by simp [ψ, hu₁_ne_w₂]
      have hψ_u2 : ψ u₂ = 1 / ρ' := by simp [ψ, hu₂_ne_w₂]
      rw [hrest, add_zero, hψ_w2, hψ_u1, hψ_u2]
      ring
    simp only [dotProduct]
    rw [hsum_3 (G.adjMatrix ℝ *ᵥ y₀), hsum_3 y₀, hres_w2,
      hres_interior u₁ hu₁_ne_w₀ hu₁_ne_w₂, hres_interior u₂ hu₂_ne_w₀ hu₂_ne_w₂]
    change (ρ' * c + (a - b)) + 1 / ρ' * (ρ' * y₀ u₁) + 1 / ρ' * (ρ' * y₀ u₂) -
      ρ' * (c + 1 / ρ' * y₀ u₁ + 1 / ρ' * y₀ u₂) = a - b
    ring
  -- Lower bound `ψ ⬝ᵥ (G.adjMatrix ℝ *ᵥ ψ) - ρ' * (ψ ⬝ᵥ ψ) ≥ -(ρ' ^ 2 - 2) / ρ'`.
  have hψ_quad : -((ρ' ^ 2 - 2) / ρ') ≤ ψ ⬝ᵥ (G.adjMatrix ℝ *ᵥ ψ) - ρ' * (ψ ⬝ᵥ ψ) := by
    have hψ_dot : ψ ⬝ᵥ ψ = 1 + 2 / ρ' ^ 2 := by
      simp only [dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₂'),
        ← Finset.add_sum_erase (Finset.univ.erase w₂') _
          (Finset.mem_erase.mpr ⟨hu₁_ne_w₂, Finset.mem_univ u₁⟩),
        ← Finset.add_sum_erase ((Finset.univ.erase w₂').erase u₁) _
          (Finset.mem_erase.mpr ⟨hu₂_ne_u₁, Finset.mem_erase.mpr ⟨hu₂_ne_w₂, Finset.mem_univ u₂⟩⟩)]
      have hrest :
          ∑ u ∈ ((Finset.univ.erase w₂').erase u₁).erase u₂, ψ u * ψ u = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          have hne2 := (Finset.mem_erase.mp hu).1
          have hne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
          have hnew2 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2).1
          simp [ψ, hnew2, hne1, hne2]
      rw [hrest, add_zero]
      have hψ_w2 : ψ w₂' = 1 := by simp [ψ]
      have hψ_u1 : ψ u₁ = 1 / ρ' := by simp [ψ, hu₁_ne_w₂]
      have hψ_u2 : ψ u₂ = 1 / ρ' := by simp [ψ, hu₂_ne_w₂]
      rw [hψ_w2, hψ_u1, hψ_u2]
      ring
    have hψ_adj : 4 / ρ' ≤ ψ ⬝ᵥ (G.adjMatrix ℝ *ᵥ ψ) := by
      simp only [dotProduct, Matrix.mulVec]
      have hnonneg : ∀ u v : {v : V' // v ≠ w₁}, 0 ≤ ψ u * (G.adjMatrix ℝ u v * ψ v) := by
        intro u v
        have hψ_nn : ∀ w : {v : V' // v ≠ w₁}, 0 ≤ ψ w := by
          intro w; dsimp only [ψ]; split_ifs <;> positivity
        refine mul_nonneg (hψ_nn u) (mul_nonneg ?_ (hψ_nn v))
        simp only [adjMatrix_apply]; split_ifs <;> norm_num
      have hsub_u :
          (∑ u ∈ ({w₂', u₁, u₂} : Finset {v : V' // v ≠ w₁}),
            ∑ v ∈ ({w₂', u₁, u₂} : Finset {v : V' // v ≠ w₁}),
              ψ u * (G.adjMatrix ℝ u v * ψ v)) ≤
          ∑ u : {v : V' // v ≠ w₁}, ∑ v : {v : V' // v ≠ w₁},
            ψ u * (G.adjMatrix ℝ u v * ψ v) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          (s := ({w₂', u₁, u₂} : Finset {v : V' // v ≠ w₁})) (t := Finset.univ)
          (Finset.subset_univ _) (fun u _ _ ↦ Finset.sum_nonneg fun v _ ↦ hnonneg u v)).trans' ?_
        refine Finset.sum_le_sum fun u _ ↦ ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (s := ({w₂', u₁, u₂} : Finset {v : V' // v ≠ w₁})) (t := Finset.univ)
          (Finset.subset_univ _) (fun v _ _ ↦ hnonneg u v)
      have h1_not : w₂' ∉ ({u₁, u₂} : Finset {v : V' // v ≠ w₁}) := by
        simp [hu₁_ne_w₂.symm, hu₂_ne_w₂.symm]
      have h2_not : u₁ ∉ ({u₂} : Finset {v : V' // v ≠ w₁}) := by
        simp [hu₂_ne_u₁.symm]
      have hadj_w2_u1 : G.Adj w₂' u₁ := (hG_adj w₂' u₁).mpr (Or.inl hu₁_adj)
      have hadj_w2_u2 : G.Adj w₂' u₂ := (hG_adj w₂' u₂).mpr (Or.inl hu₂_adj)
      have hψ_w2 : ψ w₂' = 1 := by simp [ψ]
      have hψ_u1 : ψ u₁ = 1 / ρ' := by simp [ψ, hu₁_ne_w₂]
      have hψ_u2 : ψ u₂ = 1 / ρ' := by simp [ψ, hu₂_ne_w₂]
      have hsmall :
          4 / ρ' ≤
            ∑ u ∈ ({w₂', u₁, u₂} : Finset {v : V' // v ≠ w₁}),
              ∑ v ∈ ({w₂', u₁, u₂} : Finset {v : V' // v ≠ w₁}),
                ψ u * (G.adjMatrix ℝ u v * ψ v) := by
        rw [Finset.sum_insert h1_not, Finset.sum_insert h2_not, Finset.sum_singleton]
        simp only [Finset.sum_insert h1_not, Finset.sum_insert h2_not, Finset.sum_singleton,
          hψ_w2, hψ_u1, hψ_u2, adjMatrix_apply, hadj_w2_u1, hadj_w2_u1.symm,
          hadj_w2_u2, hadj_w2_u2.symm, G.loopless.irrefl, ↓reduceIte]
        have hdiag_nn : 0 ≤ (1 / ρ') * ((if G.Adj u₁ u₂ then (1 : ℝ) else 0) * (1 / ρ')) +
            (1 / ρ') * ((if G.Adj u₂ u₁ then (1 : ℝ) else 0) * (1 / ρ')) := by
          split_ifs <;> positivity
        linarith [show 1 * (1 * (1 / ρ')) + 1 * (1 * (1 / ρ')) +
            (1 / ρ') * (1 * 1) + (1 / ρ') * (1 * 1) = 4 / ρ' by ring]
      simp_rw [Finset.mul_sum]
      exact hsmall.trans hsub_u
    rw [hψ_dot]
    have hρ_ne : ρ' ≠ 0 := by linarith
    have hid_bound : 4 / ρ' - ρ' * (1 + 2 / ρ' ^ 2) = -((ρ' ^ 2 - 2) / ρ') := by
      field_simp [hρ_ne]
      ring
    linarith
  -- Expand `x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) - ρ' * (x ⬝ᵥ x)` for `x = y₀ + δ • ψ`.
  have hexpand :
      x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) - ρ' * (x ⬝ᵥ x) =
        (y₀ ⬝ᵥ (G.adjMatrix ℝ *ᵥ y₀) - ρ' * (y₀ ⬝ᵥ y₀)) +
          2 * δ * (ψ ⬝ᵥ (G.adjMatrix ℝ *ᵥ y₀) - ρ' * (ψ ⬝ᵥ y₀)) +
          δ ^ 2 * (ψ ⬝ᵥ (G.adjMatrix ℝ *ᵥ ψ) - ρ' * (ψ ⬝ᵥ ψ)) := by
    have hsym_cross : y₀ ⬝ᵥ (G.adjMatrix ℝ *ᵥ ψ) = ψ ⬝ᵥ (G.adjMatrix ℝ *ᵥ y₀) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hadj : G.Adj v u
      · simp only [adjMatrix_apply, hadj, hadj.symm, ↓reduceIte]; ring
      · simp [adjMatrix_apply, hadj, (mt Adj.symm hadj : ¬ G.Adj u v)]
    dsimp only [dotProduct, Matrix.mulVec] at hsym_cross
    simp_rw [Finset.mul_sum] at hsym_cross
    simp only [x, dotProduct, Matrix.mulVec]
    simp_rw [Finset.mul_sum]
    have hsum1 :
        (∑ u : {v : V' // v ≠ w₁}, ∑ v : {v : V' // v ≠ w₁},
            (y₀ u + δ * ψ u) * (G.adjMatrix ℝ u v * (y₀ v + δ * ψ v))) =
          (∑ u : {v : V' // v ≠ w₁}, ∑ v : {v : V' // v ≠ w₁},
              y₀ u * (G.adjMatrix ℝ u v * y₀ v)) +
            δ * (∑ u : {v : V' // v ≠ w₁}, ∑ v : {v : V' // v ≠ w₁},
              y₀ u * (G.adjMatrix ℝ u v * ψ v)) +
            δ * (∑ u : {v : V' // v ≠ w₁}, ∑ v : {v : V' // v ≠ w₁},
              ψ u * (G.adjMatrix ℝ u v * y₀ v)) +
            δ ^ 2 * (∑ u : {v : V' // v ≠ w₁}, ∑ v : {v : V' // v ≠ w₁},
              ψ u * (G.adjMatrix ℝ u v * ψ v)) := by
      have hterm1 : ∀ u v : {v : V' // v ≠ w₁},
          (y₀ u + δ * ψ u) * (G.adjMatrix ℝ u v * (y₀ v + δ * ψ v)) =
            y₀ u * (G.adjMatrix ℝ u v * y₀ v) +
              δ * (y₀ u * (G.adjMatrix ℝ u v * ψ v)) +
              δ * (ψ u * (G.adjMatrix ℝ u v * y₀ v)) +
              δ ^ 2 * (ψ u * (G.adjMatrix ℝ u v * ψ v)) := fun u v ↦ by ring
      simp_rw [hterm1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum2 :
        (∑ i : {v : V' // v ≠ w₁}, ρ' * ((y₀ i + δ * ψ i) * (y₀ i + δ * ψ i))) =
          (∑ i : {v : V' // v ≠ w₁}, ρ' * (y₀ i * y₀ i)) +
            2 * δ * (∑ i : {v : V' // v ≠ w₁}, ρ' * (ψ i * y₀ i)) +
            δ ^ 2 * (∑ i : {v : V' // v ≠ w₁}, ρ' * (ψ i * ψ i)) := by
      have hterm : ∀ i : {v : V' // v ≠ w₁},
          ρ' * ((y₀ i + δ * ψ i) * (y₀ i + δ * ψ i)) =
            ρ' * (y₀ i * y₀ i) + δ * (ρ' * (ψ i * y₀ i)) +
              δ * (ρ' * (ψ i * y₀ i)) + δ ^ 2 * (ρ' * (ψ i * ψ i)) := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hsum1, hsum2, hsym_cross]
    ring
  have hquad_pos : 0 < x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) - ρ' * (x ⬝ᵥ x) := by
    rw [hexpand, hy₀_quad, hcross]
    have hδ2_nn : 0 ≤ δ ^ 2 := sq_nonneg δ
    have hlow :
        (2 * a * c - ρ' * b ^ 2) + 2 * (a - b) * δ - ((ρ' ^ 2 - 2) / ρ') * δ ^ 2 ≤
          (2 * a * c - ρ' * b ^ 2) + 2 * δ * (a - b) +
            δ ^ 2 * (ψ ⬝ᵥ (G.adjMatrix ℝ *ᵥ ψ) - ρ' * (ψ ⬝ᵥ ψ)) := by
      nlinarith [hψ_quad]
    have hδ_val :
        (2 * a * c - ρ' * b ^ 2) + 2 * (a - b) * δ - ((ρ' ^ 2 - 2) / ρ') * δ ^ 2 =
          (ρ' * (a - b) ^ 2 + (ρ' ^ 2 - 2) * (2 * a * c - ρ' * b ^ 2)) / (ρ' ^ 2 - 2) := by
      dsimp only [δ]
      have hρ_ne : ρ' ≠ 0 := by linarith
      field_simp [hρ_ne, hden_pos.ne']
      ring
    have hnum_pos : 0 < ρ' * (a - b) ^ 2 + (ρ' ^ 2 - 2) * (2 * a * c - ρ' * b ^ 2) :=
      monotone_end_spike_quad_pos hρ2 hb_pos h21 heig1 hN2_ge_two
    have hdiv_pos :
        0 < (ρ' * (a - b) ^ 2 + (ρ' ^ 2 - 2) * (2 * a * c - ρ' * b ^ 2)) / (ρ' ^ 2 - 2) :=
      div_pos hnum_pos hden_pos
    linarith
  have hgt : ρ' * (x ⬝ᵥ x) < x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := sub_pos.mp hquad_pos
  have hle := G.le_adjSpectralRadius_of_dotProduct_mulVec hx_ne (r := ρ') hgt.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hray := G.adjSpectralRadius_dotProduct_mulVec_le x
  rw [← heq] at hray
  linarith

end HoffmanSmithStep

end Papers.arxiv_2304_06290
