module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Numair Sani, Atalanti A. Mastakouri,
   "Tightening Bounds on Probabilities of Causation By Merging Datasets", arXiv:2310.08406 (v1),
   https://arxiv.org/abs/2310.08406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08406.RrefSystem

/-!
# RREF Row-Equivalence and Inductive Reduction Step

This module proves Proposition $P(N)$ of `arXiv:2310.08406v1`: `augMatrix` is
`Matrix.RowEquivalent` to `rrefMatrix` (and under marginal compatibility to `rrefCompatMatrix`),
`rrefCompatMatrix` satisfies `Matrix.IsReducedRowEchelon`, and the inductive row-reduction step
$P(N - 1) \to P(N)$ lifts and updates the left multiplier matrix.

## Main declarations

- `rrefLeftMult_mul_augMatrix`, `augMatrix_rowEquivalent_rrefMatrix`,
  `rrefMatrix_eq_rrefCompatMatrix_of_compat`, `augMatrix_rowEquivalent_rrefCompatMatrix`,
  `isReducedRowEchelon_rrefCompatMatrix`
- `liftLeftMult`, `rrefStepLeft`, `rrefStepLeft_mul_lift`

## Source correspondence

- `Appendix/appendix_main.tex`: Proposition $P(N)$ and displays `\label{matrix:rref}` and
  `\label{matrix:rref-delta-x}` (L2287--2575, L2912--3042).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2310_08406

public section

section RowEquivalence

private lemma sum_fin_eq_of_support' {M : ℕ} (f : Fin M → ℝ) (S : Finset (Fin M))
    (h0 : ∀ k, k ∉ S → f k = 0) : (∑ k : Fin M, f k) = ∑ k ∈ S, f k :=
  (Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ h0 k hk).symm

private lemma fin_add_four_split_last' (n : ℕ) (f : Fin (n + 4) → ℝ) :
    (∑ k : Fin (n + 4), f k) =
      f 0 + f 1 + (∑ j : Fin (n + 1), f ⟨j.val + 2, by omega⟩) +
        f ⟨n + 3, by omega⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : f (Fin.castSucc (0 : Fin (n + 3))) = f 0 := congrArg f (Fin.ext rfl)
  have h1 : f (Fin.castSucc (Fin.succ (0 : Fin (n + 2)))) = f 1 := congrArg f (Fin.ext rfl)
  have hlast : f (Fin.last (n + 3)) = f ⟨n + 3, by omega⟩ := congrArg f (Fin.ext rfl)
  have hsum : (∑ j : Fin (n + 1), f (Fin.castSucc (Fin.succ (Fin.succ j)))) =
      ∑ j : Fin (n + 1), f ⟨j.val + 2, by omega⟩ :=
    Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp))
  rw [h0, h1, hlast, hsum]
  ring

private lemma fin_add_four_split_all' (n : ℕ) (f : Fin (n + 4) → ℝ) :
    (∑ k : Fin (n + 4), f k) =
      f 0 + f 1 + ∑ j : Fin (n + 2), f ⟨j.val + 2, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 : f (Fin.succ (0 : Fin (n + 3))) = f 1 := congrArg f (Fin.ext rfl)
  have hsum : (∑ j : Fin (n + 2), f (Fin.succ (Fin.succ j))) =
      ∑ j : Fin (n + 2), f ⟨j.val + 2, by omega⟩ :=
    Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp))
  rw [h1, hsum]
  ring

private lemma sum_mul_augMatrix_n2 {n : ℕ} (qx : ℝ) (py : Fin (n + 2) → ℝ)
    (pT10 pT11 : ℝ) (pE : Fin (n + 2) → ℝ) (w : Fin (n + 2) → ℝ)
    {c : Fin (2 * n + 5)} (hcr : c.val ≠ 2 * n + 4) :
    (∑ j : Fin (n + 2), w j * augMatrix n qx py pT10 pT11 pE ⟨j.val + 2, by omega⟩ c) =
      w ⟨c.val / 2, by omega⟩ * (if c.val % 2 = 0 then 1 - qx else qx) := by
  let jc : Fin (n + 2) := ⟨c.val / 2, by omega⟩
  rw [Finset.sum_eq_single jc]
  · have hkv : (⟨jc.val + 2, by omega⟩ : Fin (n + 4)).val = jc.val + 2 := rfl
    rw [augMatrix_rge2 (by rw [hkv]; omega), hkv, ite_eq_right hcr]
    by_cases hmod : c.val % 2 = 0
    · have hce : c.val = 2 * jc.val := by dsimp [jc]; omega
      simp only [(by omega : jc.val + 2 - 2 = jc.val), ← hce, ↓reduceIte, hmod]
      rfl
    · have hne : c.val ≠ 2 * jc.val := by dsimp [jc]; omega
      have hce : c.val = 2 * jc.val + 1 := by dsimp [jc]; omega
      simp only [(by omega : jc.val + 2 - 2 = jc.val), hne, ← hce, ↓reduceIte, hmod]
      rfl
  · intro j _ hj
    have hj' : j.val ≠ c.val / 2 := fun h ↦ hj (Fin.ext h)
    have hkv : (⟨j.val + 2, by omega⟩ : Fin (n + 4)).val = j.val + 2 := rfl
    rw [augMatrix_rge2 (by rw [hkv]; omega), hkv, ite_eq_right hcr,
      ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
  · simp

private lemma sum_mul_augMatrix_n1 {n : ℕ} (qx : ℝ) (py : Fin (n + 2) → ℝ)
    (pT10 pT11 : ℝ) (pE : Fin (n + 2) → ℝ) (w : Fin (n + 1) → ℝ)
    {c : Fin (2 * n + 5)} (hcr : c.val ≠ 2 * n + 4) :
    (∑ j : Fin (n + 1),
        w j * augMatrix n qx py pT10 pT11 pE ⟨j.val + 2, by omega⟩ c) =
      if h : c.val / 2 < n + 1 then
        w ⟨c.val / 2, h⟩ * (if c.val % 2 = 0 then 1 - qx else qx)
      else 0 := by
  by_cases hc : c.val / 2 < n + 1
  · let jc : Fin (n + 1) := ⟨c.val / 2, hc⟩
    rw [dite_eq_left hc, Finset.sum_eq_single jc]
    · have hkv : (⟨jc.val + 2, by omega⟩ : Fin (n + 4)).val = jc.val + 2 := rfl
      rw [augMatrix_rge2 (by rw [hkv]; omega), hkv, ite_eq_right hcr]
      by_cases hmod : c.val % 2 = 0
      · have hce : c.val = 2 * jc.val := by dsimp [jc]; omega
        simp only [(by omega : jc.val + 2 - 2 = jc.val), ← hce, ↓reduceIte, hmod]
        rfl
      · have hne : c.val ≠ 2 * jc.val := by dsimp [jc]; omega
        have hce : c.val = 2 * jc.val + 1 := by dsimp [jc]; omega
        simp only [(by omega : jc.val + 2 - 2 = jc.val), hne, ← hce, ↓reduceIte, hmod]
        rfl
    · intro j _ hj
      have hj' : j.val ≠ c.val / 2 := fun h ↦ hj (Fin.ext h)
      have hkv : (⟨j.val + 2, by omega⟩ : Fin (n + 4)).val = j.val + 2 := rfl
      rw [augMatrix_rge2 (by rw [hkv]; omega), hkv, ite_eq_right hcr,
        ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
    · simp
  · rw [dite_eq_right hc]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hkv : (⟨j.val + 2, by omega⟩ : Fin (n + 4)).val = j.val + 2 := rfl
    rw [augMatrix_rge2 (by rw [hkv]; omega), hkv, ite_eq_right hcr,
      ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]

/-- Explicit left multiplication identity `rrefLeftMult * augMatrix = rrefMatrix`. -/
theorem rrefLeftMult_mul_augMatrix (n : ℕ) {qx : ℝ} {py : Fin (n + 2) → ℝ}
    (pT10 pT11 : ℝ) (pE : Fin (n + 2) → ℝ) (hq1 : 1 - qx ≠ 0) (hpy : ∀ i, py i ≠ 0) :
    rrefLeftMult n qx py * augMatrix n qx py pT10 pT11 pE = rrefMatrix n qx py pT10 pT11 pE := by
  have hpy0 : py 0 ≠ 0 := hpy 0
  have hpyN : py ⟨n + 1, by omega⟩ ≠ 0 := hpy _
  ext r c
  rw [Matrix.mul_apply]
  by_cases hr2 : r.val < 2
  · interval_cases hr : r.val
    · let k1 : Fin (n + 4) := ⟨1, by omega⟩
      let k2 : Fin (n + 4) := ⟨2, by omega⟩
      have h12 : k1 ≠ k2 := by simp [k1, k2, Fin.ext_iff]
      have hk1v : k1.val = 1 := rfl
      have hk2v : k2.val = 2 := rfl
      have hsup : ∀ k : Fin (n + 4), k ∉ ({k1, k2} : Finset (Fin (n + 4))) →
          rrefLeftMult n qx py r k * augMatrix n qx py pT10 pT11 pE k c = 0 := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, k1, k2, Fin.ext_iff] at hk
        rw [rrefLeftMult_r0 hr]
        split_ifs <;> simp_all
      rw [sum_fin_eq_of_support' _ {k1, k2} hsup, Finset.sum_pair h12,
        rrefLeftMult_r0 hr, rrefLeftMult_r0 hr, augMatrix_r1 hk1v,
        augMatrix_rge2 (by rw [hk2v])]
      rw [rrefMatrix_apply, ite_eq_left hr, hk1v, hk2v,
        ite_eq_left (rfl : (1 : ℕ) = 1), ite_eq_right (by omega : (2 : ℕ) ≠ 1),
        ite_eq_left (rfl : (2 : ℕ) = 2), dite_eq_left (by omega : 2 - 2 < n + 2)]
      have hsub0 : (⟨2 - 2, by omega⟩ : Fin (n + 2)) = 0 := Fin.ext rfl
      rw [hsub0]
      by_cases hc0 : c.val = 0
      · split_ifs <;> try omega
        field_simp [hq1]; ring
      · by_cases hcr : c.val = 2 * n + 4
        · split_ifs ; try omega
          field_simp [hq1, hpy0]; ring
        · by_cases hc1 : c.val = 1
          · split_ifs <;> try omega
            rw [show (⟨c.val / 2, by assumption⟩ : Fin (n + 2)) = 0 from Fin.ext (by dsimp; omega)]
            field_simp [hq1, hpy0]; ring
          · by_cases hmod : c.val % 2 = 1
            · split_ifs <;> try omega
              ring
            · split_ifs ; try omega
              ring
    · let k1 : Fin (n + 4) := ⟨1, by omega⟩
      have hk1v : k1.val = 1 := rfl
      have hsup : ∀ k : Fin (n + 4), k ≠ k1 →
          rrefLeftMult n qx py r k * augMatrix n qx py pT10 pT11 pE k c = 0 := by
        intro k hk
        have hk' : k.val ≠ 1 := fun h ↦ hk (Fin.ext h)
        rw [rrefLeftMult_r1 hr]
        split_ifs <;> simp_all
      rw [Finset.sum_eq_single k1]
      · rw [rrefLeftMult_r1 hr, augMatrix_r1 hk1v, rrefMatrix_apply,
          ite_eq_right (by omega : r.val ≠ 0), ite_eq_left hr, hk1v,
          ite_eq_left (rfl : (1 : ℕ) = 1)]
        by_cases hc1 : c.val = 1
        · split_ifs <;> try omega
          rw [show (⟨c.val / 2, by assumption⟩ : Fin (n + 2)) = 0 from Fin.ext (by dsimp; omega)]
          exact one_div_mul_cancel hpy0
        · by_cases hcr : c.val = 2 * n + 4
          · split_ifs ; try omega
            ring
          · by_cases hmod : c.val % 2 = 1
            · split_ifs <;> try omega
              ring
            · split_ifs ; try omega
              ring
      · exact fun k _ hk ↦ hsup k hk
      · simp
  · by_cases hrn2 : r.val < n + 2
    · let kr : Fin (n + 4) := ⟨r.val + 1, by omega⟩
      have hkrv : kr.val = r.val + 1 := rfl
      have hsup : ∀ k : Fin (n + 4), k ≠ kr →
          rrefLeftMult n qx py r k * augMatrix n qx py pT10 pT11 pE k c = 0 := by
        intro k hk
        have hk' : k.val ≠ r.val + 1 := fun h ↦ hk (Fin.ext h)
        rw [rrefLeftMult_rmid (by omega) hrn2]
        split_ifs <;> simp_all
      rw [Finset.sum_eq_single kr]
      · rw [rrefLeftMult_rmid (by omega) hrn2, augMatrix_rge2 (by rw [hkrv]; omega),
          rrefMatrix_apply, hkrv, ite_eq_left (rfl : r.val + 1 = r.val + 1),
          ite_eq_right (by omega : r.val ≠ 0), ite_eq_right (by omega : r.val ≠ 1),
          ite_eq_left hrn2]
        dsimp only
        by_cases hcr : c.val = 2 * n + 4
        · split_ifs <;> try omega
          rw [show (⟨r.val + 1 - 2, by assumption⟩ : Fin (n + 2)) = ⟨r.val - 1, by assumption⟩
            from Fin.ext (by dsimp; omega)]
          ring
        · by_cases hc1 : c.val = 2 * (r.val - 1)
          · split_ifs <;> try omega
            exact one_div_mul_cancel hq1
          · by_cases hc2 : c.val = 2 * (r.val - 1) + 1
            · split_ifs <;> try omega
              ring
            · split_ifs <;> try omega
              ring
      · exact fun k _ hk ↦ hsup k hk
      · simp
    · by_cases hrn3 : r.val = n + 2
      · rw [fin_add_four_split_last', rrefLeftMult_rn2 hrn3, rrefLeftMult_rn2 hrn3,
          rrefLeftMult_rn2 hrn3]
        simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
        have hlast0 : (if (⟨n + 3, by omega⟩ : Fin (n + 4)).val = 0 then 1 / py ⟨n + 1, by omega⟩
            else if (⟨n + 3, by omega⟩ : Fin (n + 4)).val = 1 then
              qx / (py ⟨n + 1, by omega⟩ * (1 - qx))
            else if hs : 2 ≤ (⟨n + 3, by omega⟩ : Fin (n + 4)).val ∧
                (⟨n + 3, by omega⟩ : Fin (n + 4)).val < n + 3 then
              -(py ⟨(⟨n + 3, by omega⟩ : Fin (n + 4)).val - 2, by omega⟩ /
                (py ⟨n + 1, by omega⟩ * (1 - qx)))
            else 0) = 0 := by
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega)]
        rw [hlast0, zero_mul, add_zero]
        have hjval : ∀ j : Fin (n + 1),
            rrefLeftMult n qx py r ⟨j.val + 2, by omega⟩ =
              -(py j.castSucc / (py ⟨n + 1, by omega⟩ * (1 - qx))) := by
          intro j
          rw [rrefLeftMult_rn2 hrn3]
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left (by omega)]
          rfl
        simp_rw [hjval]
        rw [augMatrix_r0 rfl, augMatrix_r1 rfl, rrefMatrix_apply,
          ite_eq_right (by omega : r.val ≠ 0), ite_eq_right (by omega : r.val ≠ 1),
          ite_eq_right (by omega : ¬ r.val < n + 2), ite_eq_left hrn3]
        dsimp only
        by_cases hcr : c.val = 2 * n + 4
        · have hjaug : ∀ j : Fin (n + 1),
              augMatrix n qx py pT10 pT11 pE ⟨j.val + 2, by omega⟩ c = pE j.castSucc := by
            intro j
            have hjv : (⟨j.val + 2, by omega⟩ : Fin (n + 4)).val = j.val + 2 := rfl
            rw [augMatrix_rge2 (by rw [hjv]; omega), hjv, ite_eq_left hcr,
              dite_eq_left (by omega)]
            rfl
          simp_rw [hjaug]
          have hsum_simp : ∑ j : Fin (n + 1),
              -(py j.castSucc / (py ⟨n + 1, by omega⟩ * (1 - qx))) * pE j.castSucc =
              -(∑ j : Fin (n + 1), pE j.castSucc * py j.castSucc) /
                (py ⟨n + 1, by omega⟩ * (1 - qx)) := by
            have hcongr : ∑ j : Fin (n + 1),
                -(py j.castSucc / (py ⟨n + 1, by omega⟩ * (1 - qx))) * pE j.castSucc =
                ∑ j : Fin (n + 1), -(pE j.castSucc * py j.castSucc) /
                  (py ⟨n + 1, by omega⟩ * (1 - qx)) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hcongr, ← Finset.sum_div, Finset.sum_neg_distrib, neg_div]
          rw [hsum_simp, ite_eq_left hcr, ite_eq_left hcr,
            ite_eq_right (by omega : c.val ≠ 2 * (n + 1)),
            ite_eq_right (by omega : c.val ≠ 2 * (n + 1) + 1), ite_eq_left hcr]
          field_simp [hq1, hpyN]
          ring
        · rw [sum_mul_augMatrix_n1 qx py pT10 pT11 pE _ hcr]
          by_cases hc_even_top : c.val = 2 * (n + 1)
          · have hlt : ¬ c.val / 2 < n + 1 := by omega
            have hidx : c.val / 2 < n + 2 := by omega
            rw [dite_eq_right hlt, ite_eq_right hcr, ite_eq_left (by omega : c.val % 2 = 0),
              ite_eq_right hcr, ite_eq_right (by omega : c.val % 2 ≠ 1), dite_eq_left hidx,
              ite_eq_left hc_even_top,
              show (⟨c.val / 2, hidx⟩ : Fin (n + 2)) = ⟨n + 1, by omega⟩
                from Fin.ext (by dsimp; omega)]
            field_simp [hq1, hpyN]; ring
          · by_cases hc_odd_top : c.val = 2 * (n + 1) + 1
            · have hlt : ¬ c.val / 2 < n + 1 := by omega
              have hidx : c.val / 2 < n + 2 := by omega
              rw [dite_eq_right hlt, ite_eq_right hcr, ite_eq_right (by omega : c.val % 2 ≠ 0),
                ite_eq_right hcr, ite_eq_left (by omega : c.val % 2 = 1), dite_eq_left hidx,
                ite_eq_right (by omega : c.val ≠ 2 * (n + 1)), ite_eq_left hc_odd_top,
                show (⟨c.val / 2, hidx⟩ : Fin (n + 2)) = ⟨n + 1, by omega⟩
                  from Fin.ext (by dsimp; omega)]
              field_simp [hq1, hpyN]; ring
            · have hlt : c.val / 2 < n + 1 := by omega
              have hidx : c.val / 2 < n + 2 := by omega
              rw [dite_eq_left hlt]
              have hcast : (⟨c.val / 2, hlt⟩ : Fin (n + 1)).castSucc =
                  ⟨c.val / 2, hidx⟩ := rfl
              rw [hcast, ite_eq_right hcr, ite_eq_right hcr,
                ite_eq_right (by omega : c.val ≠ 2 * (n + 1)),
                ite_eq_right (by omega : c.val ≠ 2 * (n + 1) + 1), ite_eq_right hcr]
              by_cases hmod : c.val % 2 = 0
              · rw [ite_eq_left hmod, ite_eq_right (by omega : c.val % 2 ≠ 1),
                  dite_eq_left hidx, ite_eq_left hmod]
                field_simp [hq1, hpyN]; ring
              · rw [ite_eq_right hmod, ite_eq_left (by omega : c.val % 2 = 1),
                  dite_eq_left hidx, ite_eq_right hmod]
                field_simp [hq1, hpyN]; ring
      · have hrn3' : r.val = n + 3 := by omega
        rw [fin_add_four_split_all', rrefLeftMult_rn3 hrn3', rrefLeftMult_rn3 hrn3']
        simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
        have hjval : ∀ j : Fin (n + 2),
            rrefLeftMult n qx py r ⟨j.val + 2, by omega⟩ =
              py j / py ⟨n + 1, by omega⟩ := by
          intro j
          rw [rrefLeftMult_rn3 hrn3']
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left (by omega)]
          rfl
        simp_rw [hjval]
        rw [augMatrix_r0 rfl, augMatrix_r1 rfl, rrefMatrix_apply,
          ite_eq_right (by omega : r.val ≠ 0), ite_eq_right (by omega : r.val ≠ 1),
          ite_eq_right (by omega : ¬ r.val < n + 2), ite_eq_right (by omega : r.val ≠ n + 2)]
        by_cases hcr : c.val = 2 * n + 4
        · have hjaug : ∀ j : Fin (n + 2),
              augMatrix n qx py pT10 pT11 pE ⟨j.val + 2, by omega⟩ c = pE j := by
            intro j
            have hjv : (⟨j.val + 2, by omega⟩ : Fin (n + 4)).val = j.val + 2 := rfl
            rw [augMatrix_rge2 (by rw [hjv]; omega), hjv, ite_eq_left hcr,
              dite_eq_left (by omega)]
            rfl
          simp_rw [hjaug]
          have hsum_simp : ∑ j : Fin (n + 2), (py j / py ⟨n + 1, by omega⟩) * pE j =
              (∑ j : Fin (n + 2), pE j * py j) / py ⟨n + 1, by omega⟩ := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum_simp, ite_eq_left hcr, ite_eq_left hcr, ite_eq_left hcr]
          field_simp [hpyN]
          ring
        · rw [sum_mul_augMatrix_n2 qx py pT10 pT11 pE _ hcr]
          have hidx : c.val / 2 < n + 2 := by omega
          rw [ite_eq_right hcr, ite_eq_right hcr, ite_eq_right hcr]
          by_cases hmod : c.val % 2 = 0
          · rw [ite_eq_left hmod, ite_eq_right (by omega : c.val % 2 ≠ 1),
              dite_eq_left hidx, ite_eq_left hmod]
            field_simp [hpyN]; ring
          · rw [ite_eq_right hmod, ite_eq_left (by omega : c.val % 2 = 1),
              dite_eq_left hidx, ite_eq_right hmod]
            field_simp [hpyN]; ring

/-- Proposition $P(N)$ (`matrix:rref` and `matrix:rref-delta-x`): the augmented system
`augMatrix` is `Matrix.RowEquivalent` to `rrefMatrix`. -/
theorem augMatrix_rowEquivalent_rrefMatrix (n : ℕ) {qx : ℝ} {py : Fin (n + 2) → ℝ}
    (pT10 pT11 : ℝ) (pE : Fin (n + 2) → ℝ) (hq1 : 1 - qx ≠ 0) (hpy : ∀ i, py i ≠ 0) :
    Matrix.RowEquivalent (augMatrix n qx py pT10 pT11 pE) (rrefMatrix n qx py pT10 pT11 pE) := by
  let U : GL (Fin (n + 4)) ℝ :=
    ⟨rrefLeftMult n qx py, rrefLeftInv n qx py,
      rrefLeftMult_mul_inv n hq1 hpy, rrefLeftInv_mul_mult n hq1 hpy⟩
  exact ⟨U, rrefLeftMult_mul_augMatrix n pT10 pT11 pE hq1 hpy⟩

/-- Under marginal compatibility $p^T_{11} q_x + p^T_{10}(1 - q_x) = \sum_{i = 0}^{n + 1}
p_{y_i} p^E_{1i}$, `rrefMatrix` simplifies to `rrefCompatMatrix`. -/
theorem rrefMatrix_eq_rrefCompatMatrix_of_compat (n : ℕ) {qx : ℝ} {py : Fin (n + 2) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (n + 2) → ℝ} (hpyN : py ⟨n + 1, by omega⟩ ≠ 0)
    (hcompat : pT11 * qx + pT10 * (1 - qx) = ∑ i : Fin (n + 2), py i * pE i) :
    rrefMatrix n qx py pT10 pT11 pE = rrefCompatMatrix n qx py pT11 pE := by
  ext r c
  rw [rrefMatrix_apply, rrefCompatMatrix_apply]
  by_cases hr0 : r.val = 0
  · rw [ite_eq_left hr0, ite_eq_left hr0]
  · rw [ite_eq_right hr0, ite_eq_right hr0]
    by_cases hr1 : r.val = 1
    · rw [ite_eq_left hr1, ite_eq_left hr1]
    · rw [ite_eq_right hr1, ite_eq_right hr1]
      by_cases hrn2 : r.val < n + 2
      · rw [ite_eq_left hrn2, ite_eq_left (by omega : r.val < n + 3)]
      · rw [ite_eq_right hrn2]
        by_cases hrn3 : r.val = n + 2
        · rw [ite_eq_left hrn3, ite_eq_left (by omega : r.val < n + 3)]
          dsimp only
          have hk : r.val - 1 = n + 1 := by omega
          rw [hk]
          by_cases hc1 : c.val = 2 * (n + 1)
          · rw [ite_eq_left hc1, ite_eq_left hc1]
          · rw [ite_eq_right hc1, ite_eq_right hc1]
            by_cases hc2 : c.val = 2 * (n + 1) + 1
            · rw [ite_eq_left hc2, ite_eq_left hc2]
            · rw [ite_eq_right hc2, ite_eq_right hc2]
              by_cases hcr : c.val = 2 * n + 4
              · rw [ite_eq_left hcr, ite_eq_left hcr, dite_eq_left (by omega : n + 1 < n + 2)]
                have hsplit : ∑ i : Fin (n + 2), py i * pE i =
                    (∑ i : Fin (n + 1), pE i.castSucc * py i.castSucc) +
                      py ⟨n + 1, by omega⟩ * pE ⟨n + 1, by omega⟩ := by
                  rw [Fin.sum_univ_castSucc]
                  congr 1
                  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
                have hnum : pT10 * (1 - qx) + pT11 * qx -
                    ∑ i : Fin (n + 1), pE i.castSucc * py i.castSucc =
                    py ⟨n + 1, by omega⟩ * pE ⟨n + 1, by omega⟩ := by
                  linarith [hcompat, hsplit]
                rw [hnum, mul_div_mul_left _ _ hpyN]
              · rw [ite_eq_right hcr, ite_eq_right hcr]
        · rw [ite_eq_right hrn3, ite_eq_right (by omega : ¬ r.val < n + 3)]
          by_cases hcr : c.val = 2 * n + 4
          · rw [ite_eq_left hcr]
            have hnum : ∑ i : Fin (n + 2), pE i * py i - pT10 * (1 - qx) - pT11 * qx = 0 := by
              have hcomm : ∑ i : Fin (n + 2), pE i * py i = ∑ i : Fin (n + 2), py i * pE i :=
                Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
              linarith [hcompat, hcomm]
            rw [hnum, zero_div]
          · rw [ite_eq_right hcr]

/-- Under marginal compatibility, `augMatrix` is `Matrix.RowEquivalent` to
`rrefCompatMatrix`. -/
theorem augMatrix_rowEquivalent_rrefCompatMatrix (n : ℕ) {qx : ℝ} {py : Fin (n + 2) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (n + 2) → ℝ} (hq1 : 1 - qx ≠ 0) (hpy : ∀ i, py i ≠ 0)
    (hcompat : pT11 * qx + pT10 * (1 - qx) = ∑ i : Fin (n + 2), py i * pE i) :
    Matrix.RowEquivalent (augMatrix n qx py pT10 pT11 pE)
      (rrefCompatMatrix n qx py pT11 pE) := by
  rw [← rrefMatrix_eq_rrefCompatMatrix_of_compat n (hpy ⟨n + 1, by omega⟩) hcompat]
  exact augMatrix_rowEquivalent_rrefMatrix n pT10 pT11 pE hq1 hpy

end RowEquivalence

section ReducedRowEchelon

private def rrefPivotCol (r : ℕ) : ℕ :=
  if r = 0 then 0 else if r = 1 then 1 else 2 * (r - 1)

private lemma rrefPivotCol_strictMono {n : ℕ} {i₁ i₂ : Fin (n + 4)}
    (h12 : i₁ < i₂) :
    rrefPivotCol i₁.val < rrefPivotCol i₂.val := by
  dsimp [rrefPivotCol]
  have hlt : i₁.val < i₂.val := h12
  split_ifs <;> omega

private lemma rrefPivotCol_lt_cols {n : ℕ} {i : Fin (n + 4)} (hi : i.val < n + 3) :
    rrefPivotCol i.val < 2 * n + 5 := by
  dsimp [rrefPivotCol]; split_ifs <;> omega

private lemma rrefCompatMatrix_pivot_one {n : ℕ} (qx : ℝ) (py : Fin (n + 2) → ℝ)
    (pT11 : ℝ) (pE : Fin (n + 2) → ℝ) {i : Fin (n + 4)} (hi : i.val < n + 3) :
    rrefCompatMatrix n qx py pT11 pE i ⟨rrefPivotCol i.val, rrefPivotCol_lt_cols hi⟩ = 1 := by
  rw [rrefCompatMatrix_apply]
  have hcv : (⟨rrefPivotCol i.val, rrefPivotCol_lt_cols hi⟩ : Fin (2 * n + 5)).val =
      rrefPivotCol i.val := rfl
  rw [hcv]
  dsimp [rrefPivotCol]
  split_ifs <;> first | rfl | omega

private lemma rrefCompatMatrix_lt_pivot_zero {n : ℕ} (qx : ℝ) (py : Fin (n + 2) → ℝ)
    (pT11 : ℝ) (pE : Fin (n + 2) → ℝ) {i : Fin (n + 4)} (hi : i.val < n + 3)
    {c : Fin (2 * n + 5)} (hc : c.val < rrefPivotCol i.val) :
    rrefCompatMatrix n qx py pT11 pE i c = 0 := by
  dsimp [rrefPivotCol] at hc
  rw [rrefCompatMatrix_apply]
  split_ifs at hc <;> (dsimp only; split_ifs) <;> first | rfl | omega

private lemma rrefCompatMatrix_row_last_zero {n : ℕ} (qx : ℝ) (py : Fin (n + 2) → ℝ)
    (pT11 : ℝ) (pE : Fin (n + 2) → ℝ) {i : Fin (n + 4)} (hi : ¬ i.val < n + 3)
    (c : Fin (2 * n + 5)) : rrefCompatMatrix n qx py pT11 pE i c = 0 := by
  rw [rrefCompatMatrix_apply]
  split_ifs <;> first | rfl | omega

private lemma rrefCompatMatrix_pivot_col_zero_of_ne {n : ℕ} (qx : ℝ) (py : Fin (n + 2) → ℝ)
    (pT11 : ℝ) (pE : Fin (n + 2) → ℝ) {i₁ i₂ : Fin (n + 4)} (hne : i₁ ≠ i₂)
    (hi₂ : i₂.val < n + 3) :
    rrefCompatMatrix n qx py pT11 pE i₁ ⟨rrefPivotCol i₂.val, rrefPivotCol_lt_cols hi₂⟩ = 0 := by
  have hne' : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h)
  rw [rrefCompatMatrix_apply]
  have hcv : (⟨rrefPivotCol i₂.val, rrefPivotCol_lt_cols hi₂⟩ : Fin (2 * n + 5)).val =
      rrefPivotCol i₂.val := rfl
  rw [hcv]
  dsimp [rrefPivotCol]
  split_ifs <;> first | rfl | contradiction | omega

private lemma rrefCompatMatrix_isLeadingEntry_pivot {n : ℕ} (qx : ℝ) (py : Fin (n + 2) → ℝ)
    (pT11 : ℝ) (pE : Fin (n + 2) → ℝ) {i : Fin (n + 4)} (hi : i.val < n + 3) :
    (rrefCompatMatrix n qx py pT11 pE).IsLeadingEntry i
      ⟨rrefPivotCol i.val, rrefPivotCol_lt_cols hi⟩ :=
  ⟨fun _ hj ↦ rrefCompatMatrix_lt_pivot_zero qx py pT11 pE hi hj,
    by rw [rrefCompatMatrix_pivot_one (hi := hi)]; exact one_ne_zero⟩

/-- `rrefCompatMatrix` is genuinely in reduced row echelon form (`Matrix.IsReducedRowEchelon`).
-/
theorem isReducedRowEchelon_rrefCompatMatrix (n : ℕ) (qx : ℝ) (py : Fin (n + 2) → ℝ)
    (pT11 : ℝ) (pE : Fin (n + 2) → ℝ) :
    (rrefCompatMatrix n qx py pT11 pE).IsReducedRowEchelon := by
  constructor
  · intro i₁ i₂ h12 j₂ hj
    by_cases hi₂ : i₂.val < n + 3
    · have hi₁ : i₁.val < n + 3 := by
        have : i₁.val < i₂.val := h12
        omega
      let p₁ : Fin (2 * n + 5) := ⟨rrefPivotCol i₁.val, rrefPivotCol_lt_cols hi₁⟩
      have hle : j₂.val ≤ p₁.val := by
        by_contra hgt
        have hlt : p₁ < j₂ := by dsimp [p₁]; exact Nat.lt_of_not_le hgt
        have h0 := hj p₁ hlt
        rw [rrefCompatMatrix_pivot_one qx py pT11 pE hi₁] at h0
        exact one_ne_zero h0
      have hp : j₂.val < rrefPivotCol i₂.val :=
        lt_of_le_of_lt hle (rrefPivotCol_strictMono h12)
      exact rrefCompatMatrix_lt_pivot_zero qx py pT11 pE hi₂ hp
    · exact rrefCompatMatrix_row_last_zero qx py pT11 pE hi₂ j₂
  · intro i c hc
    by_cases hi : i.val < n + 3
    · have hlead := rrefCompatMatrix_isLeadingEntry_pivot qx py pT11 pE hi
      rw [hc.unique hlead]
      exact rrefCompatMatrix_pivot_one qx py pT11 pE hi
    · exact False.elim (hc.2 (rrefCompatMatrix_row_last_zero qx py pT11 pE hi c))
  · intro i₁ i₂ c h12 hc
    by_cases hi₂ : i₂.val < n + 3
    · have hlead := rrefCompatMatrix_isLeadingEntry_pivot qx py pT11 pE hi₂
      rw [hc.unique hlead]
      exact rrefCompatMatrix_pivot_col_zero_of_ne qx py pT11 pE (ne_of_lt h12) hi₂
    · exact False.elim (hc.2 (rrefCompatMatrix_row_last_zero qx py pT11 pE hi₂ c))

end ReducedRowEchelon

section InductiveStep

/-- Block-lift of an `(n + 4) × (n + 4)` left row-operation matrix to `(n + 5) × (n + 5)` for the
inductive step $P(N - 1) \to P(N)$ (`Appendix/appendix_main.tex`, L2518--2554). -/
noncomputable def liftLeftMult (n : ℕ) (L : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ) :
    Matrix (Fin (n + 5)) (Fin (n + 5)) ℝ :=
  Matrix.of fun r s ↦
    if hr : r.val < n + 4 then
      if hs : s.val < n + 4 then L ⟨r.val, hr⟩ ⟨s.val, hs⟩ else 0
    else if s.val = n + 4 then 1 else 0

/-- Elementary 3-row transition matrix corresponding to the final pivot operations in the
inductive step $P(N - 1) \to P(N)$. -/
noncomputable def rrefStepLeft (n : ℕ) (qx : ℝ) (py : Fin (n + 3) → ℝ) :
    Matrix (Fin (n + 5)) (Fin (n + 5)) ℝ :=
  Matrix.of fun r s ↦
    if r.val = n + 2 then
      if s.val = n + 2 then 1
      else if s.val = n + 3 then 1 / (1 - qx)
      else 0
    else if r.val = n + 3 then
      if s.val = n + 3 then -(py ⟨n + 1, by omega⟩ / ((1 - qx) * py ⟨n + 2, by omega⟩))
      else 0
    else if r.val = n + 4 then
      if s.val = n + 3 then py ⟨n + 1, by omega⟩ / py ⟨n + 2, by omega⟩
      else if s.val = n + 4 then 1
      else 0
    else
      if r.val = s.val then 1 else 0

/-- Inductive step $P(N - 1) \to P(N)$: composing `rrefStepLeft` with the lifted previous-step
multiplier `rrefLeftMult n qx (Fin.init py)` yields `rrefLeftMult (n + 1) qx py`. -/
theorem rrefStepLeft_mul_lift (n : ℕ) {qx : ℝ} {py : Fin (n + 3) → ℝ}
    (hq1 : 1 - qx ≠ 0) (hpy : ∀ i, py i ≠ 0) :
    rrefStepLeft n qx py * liftLeftMult n (rrefLeftMult n qx (Fin.init py)) =
      rrefLeftMult (n + 1) qx py := by
  have hpyN1 : py ⟨n + 1, by omega⟩ ≠ 0 := hpy _
  have hpyN2 : py ⟨n + 2, by omega⟩ ≠ 0 := hpy _
  have hinit : ∀ i : Fin (n + 2), Fin.init py i = py ⟨i.val, by omega⟩ := fun _ ↦ rfl
  ext r s
  rw [Matrix.mul_apply]
  by_cases hrn2 : r.val < n + 2
  · have hsup : ∀ k : Fin (n + 5), k ≠ ⟨r.val, by omega⟩ →
        rrefStepLeft n qx py r k * liftLeftMult n (rrefLeftMult n qx (Fin.init py)) k s = 0 := by
      intro k hk
      have hk' : r.val ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
      have h0 : rrefStepLeft n qx py r k = 0 := by
        dsimp [rrefStepLeft]
        split_ifs <;> first | rfl | omega
      rw [h0, zero_mul]
    rw [Finset.sum_eq_single ⟨r.val, by omega⟩]
    · have h1 : rrefStepLeft n qx py r ⟨r.val, by omega⟩ = 1 := by
        dsimp [rrefStepLeft]; split_ifs <;> first | rfl | omega
      rw [h1, one_mul]
      by_cases hs : s.val < n + 4
      · have hL : liftLeftMult n (rrefLeftMult n qx (Fin.init py)) ⟨r.val, by omega⟩ s =
            rrefLeftMult n qx (Fin.init py) ⟨r.val, by omega⟩ ⟨s.val, hs⟩ := by
          dsimp [liftLeftMult]; split_ifs <;> first | rfl | omega
        rw [hL, rrefLeftMult_apply, rrefLeftMult_apply]
        simp_rw [hinit]
        split_ifs <;> first | rfl | omega
      · have hs' : s.val = n + 4 := by omega
        have hL : liftLeftMult n (rrefLeftMult n qx (Fin.init py)) ⟨r.val, by omega⟩ s = 0 := by
          dsimp [liftLeftMult]; split_ifs <;> first | rfl | omega
        rw [hL, rrefLeftMult_apply]
        split_ifs <;> first | rfl | omega
    · exact fun k _ hk ↦ hsup k hk
    · simp
  · have hstep : ∀ (a b : Fin (n + 5)), (∀ k : Fin (n + 5), k ≠ a → k ≠ b →
        rrefStepLeft n qx py r k * liftLeftMult n (rrefLeftMult n qx (Fin.init py)) k s = 0) →
        a ≠ b →
        (∑ k : Fin (n + 5), rrefStepLeft n qx py r k *
          liftLeftMult n (rrefLeftMult n qx (Fin.init py)) k s) =
          rrefStepLeft n qx py r a * liftLeftMult n (rrefLeftMult n qx (Fin.init py)) a s +
            rrefStepLeft n qx py r b * liftLeftMult n (rrefLeftMult n qx (Fin.init py)) b s := by
      intro a b h0 hab
      rw [sum_fin_eq_of_support' _ {a, b} (fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact h0 k hk.1 hk.2), Finset.sum_pair hab]
    let kn2 : Fin (n + 5) := ⟨n + 2, by omega⟩
    let kn3 : Fin (n + 5) := ⟨n + 3, by omega⟩
    let kn4 : Fin (n + 5) := ⟨n + 4, by omega⟩
    by_cases hr2 : r.val = n + 2
    · have h23 : kn2 ≠ kn3 := by simp [kn2, kn3, Fin.ext_iff]
      rw [hstep kn2 kn3 (fun k hk2 hk3 ↦ by
        have hk2' : k.val ≠ n + 2 := fun h ↦ hk2 (Fin.ext h)
        have hk3' : k.val ≠ n + 3 := fun h ↦ hk3 (Fin.ext h)
        have h0 : rrefStepLeft n qx py r k = 0 := by
          dsimp [rrefStepLeft]; split_ifs; rfl
        rw [h0, zero_mul]) h23]
      have ha : rrefStepLeft n qx py r kn2 = 1 := by
        dsimp [rrefStepLeft, kn2]; split_ifs <;> first | rfl | omega
      have hb : rrefStepLeft n qx py r kn3 = 1 / (1 - qx) := by
        dsimp [rrefStepLeft, kn3]; split_ifs <;> first | rfl | omega
      rw [ha, hb, one_mul]
      by_cases hs : s.val < n + 4
      · have hLa : liftLeftMult n (rrefLeftMult n qx (Fin.init py)) kn2 s =
            rrefLeftMult n qx (Fin.init py) ⟨n + 2, by omega⟩ ⟨s.val, hs⟩ := by
          dsimp [liftLeftMult, kn2]; split_ifs <;> first | rfl | omega
        have hLb : liftLeftMult n (rrefLeftMult n qx (Fin.init py)) kn3 s =
            rrefLeftMult n qx (Fin.init py) ⟨n + 3, by omega⟩ ⟨s.val, hs⟩ := by
          dsimp [liftLeftMult, kn3]; split_ifs <;> first | rfl | omega
        rw [hLa, hLb, rrefLeftMult_rn2 (n := n) rfl, rrefLeftMult_rn3 (n := n) rfl,
          rrefLeftMult_rmid (n := n + 1) (by omega) (by omega)]
        simp_rw [hinit]
        split_ifs
        all_goals try omega
        · field_simp [hq1, hpyN1]; ring
        · field_simp [hq1, hpyN1]; ring
        · field_simp [hq1, hpyN1]; ring
        · have hpyeq : py ⟨↑(⟨s.val - 2, by omega⟩ : Fin (n + 2)), by omega⟩ =
              py ⟨n + 1, by omega⟩ := congrArg py (Fin.ext (by dsimp; omega))
          rw [hpyeq, div_self hpyN1, mul_one]
          ring
      · have hs' : s.val = n + 4 := by omega
        have hLa : liftLeftMult n (rrefLeftMult n qx (Fin.init py)) kn2 s = 0 := by
          dsimp [liftLeftMult, kn2]; split_ifs <;> first | rfl | omega
        have hLb : liftLeftMult n (rrefLeftMult n qx (Fin.init py)) kn3 s = 0 := by
          dsimp [liftLeftMult, kn3]; split_ifs <;> first | rfl | omega
        rw [hLa, hLb, mul_zero, add_zero, rrefLeftMult_rmid (n := n + 1) (by omega) (by omega)]
        split_ifs <;> first | rfl | omega
    · by_cases hr3 : r.val = n + 3
      · have hsup : ∀ k : Fin (n + 5), k ≠ kn3 →
            rrefStepLeft n qx py r k *
              liftLeftMult n (rrefLeftMult n qx (Fin.init py)) k s = 0 := by
          intro k hk
          have hk' : k.val ≠ n + 3 := fun h ↦ hk (Fin.ext h)
          have h0 : rrefStepLeft n qx py r k = 0 := by
            dsimp [rrefStepLeft]; split_ifs; rfl
          rw [h0, zero_mul]
        rw [Finset.sum_eq_single kn3]
        · have ha : rrefStepLeft n qx py r kn3 =
              -(py ⟨n + 1, by omega⟩ / ((1 - qx) * py ⟨n + 2, by omega⟩)) := by
            dsimp [rrefStepLeft, kn3]; split_ifs <;> first | rfl | omega
          rw [ha]
          by_cases hs : s.val < n + 4
          · have hLb : liftLeftMult n (rrefLeftMult n qx (Fin.init py)) kn3 s =
                rrefLeftMult n qx (Fin.init py) ⟨n + 3, by omega⟩ ⟨s.val, hs⟩ := by
              dsimp [liftLeftMult, kn3]; split_ifs <;> first | rfl | omega
            rw [hLb, rrefLeftMult_rn3 (n := n) rfl, rrefLeftMult_rn2 (n := n + 1) hr3]
            simp_rw [hinit]
            by_cases hs0 : s.val = 0
            · rw [ite_eq_left hs0, ite_eq_left hs0]
              calc -(py ⟨n + 1, by omega⟩ / ((1 - qx) * py ⟨n + 2, by omega⟩)) *
                    -((1 - qx) / py ⟨n + 1, by omega⟩)
                  = (py ⟨n + 1, by omega⟩ / py ⟨n + 1, by omega⟩) * ((1 - qx) / (1 - qx)) *
                      (1 / py ⟨(n + 1) + 1, by omega⟩) := by
                    simp only [div_eq_mul_inv, mul_inv]; ring
                _ = 1 / py ⟨(n + 1) + 1, by omega⟩ := by
                    rw [div_self hpyN1, div_self hq1, one_mul, one_mul]
            · by_cases hs1 : s.val = 1
              · rw [ite_eq_right hs0, ite_eq_left hs1, ite_eq_right hs0, ite_eq_left hs1]
                calc -(py ⟨n + 1, by omega⟩ / ((1 - qx) * py ⟨n + 2, by omega⟩)) *
                      -(qx / py ⟨n + 1, by omega⟩)
                    = (py ⟨n + 1, by omega⟩ / py ⟨n + 1, by omega⟩) *
                        (qx / (py ⟨(n + 1) + 1, by omega⟩ * (1 - qx))) := by
                      simp only [div_eq_mul_inv, mul_inv]; ring
                  _ = qx / (py ⟨(n + 1) + 1, by omega⟩ * (1 - qx)) := by
                      rw [div_self hpyN1, one_mul]
              · have hs2 : 2 ≤ s.val ∧ s.val < n + 4 := by omega
                have hs2' : 2 ≤ s.val ∧ s.val < n + 1 + 3 := by omega
                rw [ite_eq_right hs0, ite_eq_right hs1, dite_eq_left hs2,
                  ite_eq_right hs0, ite_eq_right hs1, dite_eq_left hs2']
                calc -(py ⟨n + 1, by omega⟩ / ((1 - qx) * py ⟨n + 2, by omega⟩)) *
                      (py ⟨s.val - 2, by omega⟩ / py ⟨n + 1, by omega⟩)
                    = -((py ⟨n + 1, by omega⟩ / py ⟨n + 1, by omega⟩) *
                        (py ⟨s.val - 2, by omega⟩ /
                          (py ⟨(n + 1) + 1, by omega⟩ * (1 - qx)))) := by
                      simp only [div_eq_mul_inv, mul_inv]; ring
                  _ = -(py ⟨s.val - 2, by omega⟩ /
                        (py ⟨(n + 1) + 1, by omega⟩ * (1 - qx))) := by
                      rw [div_self hpyN1, one_mul]
          · have hs' : s.val = n + 4 := by omega
            have hLb : liftLeftMult n (rrefLeftMult n qx (Fin.init py)) kn3 s = 0 := by
              dsimp [liftLeftMult, kn3]; split_ifs <;> first | rfl | omega
            rw [hLb, mul_zero, rrefLeftMult_rn2 (n := n + 1) hr3]
            split_ifs <;> first | rfl | omega
        · exact fun k _ hk ↦ hsup k hk
        · simp
      · have hr4 : r.val = n + 4 := by omega
        have h34 : kn3 ≠ kn4 := by simp [kn3, kn4, Fin.ext_iff]
        rw [hstep kn3 kn4 (fun k hk3 hk4 ↦ by
          have hk3' : k.val ≠ n + 3 := fun h ↦ hk3 (Fin.ext h)
          have hk4' : k.val ≠ n + 4 := fun h ↦ hk4 (Fin.ext h)
          have h0 : rrefStepLeft n qx py r k = 0 := by
            dsimp [rrefStepLeft]; split_ifs; rfl
          rw [h0, zero_mul]) h34]
        have ha : rrefStepLeft n qx py r kn3 =
            py ⟨n + 1, by omega⟩ / py ⟨n + 2, by omega⟩ := by
          dsimp [rrefStepLeft, kn3]; split_ifs <;> first | rfl | omega
        have hb : rrefStepLeft n qx py r kn4 = 1 := by
          dsimp [rrefStepLeft, kn4]; split_ifs <;> first | rfl | omega
        rw [ha, hb, one_mul]
        by_cases hs : s.val < n + 4
        · have hLa : liftLeftMult n (rrefLeftMult n qx (Fin.init py)) kn3 s =
              rrefLeftMult n qx (Fin.init py) ⟨n + 3, by omega⟩ ⟨s.val, hs⟩ := by
            dsimp [liftLeftMult, kn3]; split_ifs <;> first | rfl | omega
          have hLb : liftLeftMult n (rrefLeftMult n qx (Fin.init py)) kn4 s = 0 := by
            dsimp [liftLeftMult, kn4]; split_ifs <;> first | rfl | omega
          rw [hLa, hLb, add_zero, rrefLeftMult_rn3 (n := n) rfl,
            rrefLeftMult_rn3 (n := n + 1) hr4]
          simp_rw [hinit]
          by_cases hs0 : s.val = 0
          · rw [ite_eq_left hs0, ite_eq_left hs0]
            calc (py ⟨n + 1, by omega⟩ / py ⟨n + 2, by omega⟩) *
                  -((1 - qx) / py ⟨n + 1, by omega⟩)
                = -((py ⟨n + 1, by omega⟩ / py ⟨n + 1, by omega⟩) *
                    ((1 - qx) / py ⟨(n + 1) + 1, by omega⟩)) := by ring
              _ = -((1 - qx) / py ⟨(n + 1) + 1, by omega⟩) := by
                  rw [div_self hpyN1, one_mul]
          · by_cases hs1 : s.val = 1
            · rw [ite_eq_right hs0, ite_eq_left hs1, ite_eq_right hs0, ite_eq_left hs1]
              calc (py ⟨n + 1, by omega⟩ / py ⟨n + 2, by omega⟩) *
                    -(qx / py ⟨n + 1, by omega⟩)
                  = -((py ⟨n + 1, by omega⟩ / py ⟨n + 1, by omega⟩) *
                      (qx / py ⟨(n + 1) + 1, by omega⟩)) := by ring
                _ = -(qx / py ⟨(n + 1) + 1, by omega⟩) := by
                    rw [div_self hpyN1, one_mul]
            · have hs2 : 2 ≤ s.val ∧ s.val < n + 4 := by omega
              have hs2' : 2 ≤ s.val ∧ s.val < n + 1 + 4 := by omega
              rw [ite_eq_right hs0, ite_eq_right hs1, dite_eq_left hs2,
                ite_eq_right hs0, ite_eq_right hs1, dite_eq_left hs2']
              calc (py ⟨n + 1, by omega⟩ / py ⟨n + 2, by omega⟩) *
                    (py ⟨s.val - 2, by omega⟩ / py ⟨n + 1, by omega⟩)
                  = (py ⟨n + 1, by omega⟩ / py ⟨n + 1, by omega⟩) *
                      (py ⟨s.val - 2, by omega⟩ / py ⟨(n + 1) + 1, by omega⟩) := by ring
                _ = py ⟨s.val - 2, by omega⟩ / py ⟨(n + 1) + 1, by omega⟩ := by
                    rw [div_self hpyN1, one_mul]
        · have hs' : s.val = n + 4 := by omega
          have hLa : liftLeftMult n (rrefLeftMult n qx (Fin.init py)) kn3 s = 0 := by
            dsimp [liftLeftMult, kn3]; split_ifs <;> first | rfl | omega
          have hLb : liftLeftMult n (rrefLeftMult n qx (Fin.init py)) kn4 s = 1 := by
            dsimp [liftLeftMult, kn4]; split_ifs <;> first | rfl | omega
          rw [hLa, hLb, mul_zero, zero_add, rrefLeftMult_rn3 (n := n + 1) hr4]
          split_ifs <;> try omega
          have hpyeq : py ⟨s.val - 2, by omega⟩ = py ⟨n + 2, by omega⟩ :=
            congrArg py (Fin.ext (by dsimp; omega))
          rw [hpyeq, div_self hpyN2]

end InductiveStep

end

end Papers.arxiv_2310_08406
