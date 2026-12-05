module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Srikanth Srinivasan,
   Madhu Sudan, "Low-Degree Testing Over Grids", arXiv:2305.04983,
   https://arxiv.org/abs/2305.04983. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04983.BalancedPolynomials

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Row Functional Degree on Balanced Blocks and Existence of a Good `μ` (`arXiv:2305.04983`)

This module formalizes Section 4.2 (*Existence of a good $\mu$*) of Prashanth Amireddy, Srikanth
Srinivasan, and Madhu Sudan, *"Low-Degree Testing Over Grids"* (`arXiv:2305.04983`), strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Claim 4.4 (`clm:goodmu`)**: formal unreduced counterexample
  (`claim_4_4_counterexample_unreduced`, `Q(y) = y_{(0,0)}^2 - y_{(0,0)}` over `ZMod 2`) together
  with the sharp individual-degree-reduced repair (`claim_4_4_goodmu`).
- **Existence of a good `μ` (`exists_good_mu`)**: for any junta-degree-`d` function `g` that is not
  degree-`d`, constructs `μ : Fin n → Fin (s^3) × Fin (d + 1)` preserving degree `> d` on
  `balancedBlockToSet S (s^3) (d + 1)`.
-/

public section

noncomputable section

open Finset Function PaperLib PaperLib.Coding PaperLib.QueryComplexity
open scoped BigOperators

namespace Papers.arxiv_2305_04983

/-- Embed `balancedBlockFinset S t w` into `(Fin t × Fin w → F)`. -/
@[expose]
def balancedBlockToSet {F : Type*} [DecidableEq F] (S : Finset F) (t w : ℕ) :
    Set (Fin t × Fin w → F) :=
  (fun y : Fin t × Fin w → S ↦ fun ij ↦ (y ij).1) ''
    (balancedBlockFinset S t w : Set (Fin t × Fin w → S))

/-- Coercing the image of `balancedBlockFinset S t w` under subtype projection equals
`balancedBlockToSet S t w`. -/
theorem coe_image_balancedBlockFinset {F : Type*} [DecidableEq F] (S : Finset F) (t w : ℕ) :
    (((balancedBlockFinset S t w).image (fun y ij ↦ (y ij).1) :
        Finset (Fin t × Fin w → F)) : Set (Fin t × Fin w → F)) =
      balancedBlockToSet S t w := by
  ext y; simp [balancedBlockToSet]

/-- **Boundary counterexample to unreduced formal degree in Claim 4.4 (`clm:goodmu`,
`main.tex` L1065)**: over `F = ZMod 2`, `S = {0, 1}` (`|S| = 2`), `t = 8`, `w = 2`, the polynomial
`Q(y) = y_{(0, 0)}^2 - y_{(0, 0)}` contains only variables from row `0` and has formal total degree
`2`, yet vanishes identically on `balancedBlockToSet S 8 2` (so its functional degree is `0 < 2`).
This motivates making the preceding paragraph's reduced individual-degree hypothesis
`∀ ij, Q.degreeOf ij ≤ S.card - 1` (`main.tex` L1063) explicit in `claim_4_4_goodmu`. -/
theorem claim_4_4_counterexample_unreduced :
    let S : Finset (ZMod 2) := Finset.univ
    let Q : MvPolynomial (Fin 8 × Fin 2) (ZMod 2) :=
      MvPolynomial.X (0, 0) ^ 2 - MvPolynomial.X (0, 0)
    Q.totalDegree = 2 ∧
    (∀ m ∈ Q.support, ∀ ij : Fin 8 × Fin 2, m ij ≠ 0 → ij.1 = 0) ∧
    IsPolyDegreeLEOn (balancedBlockToSet S 8 2) 0
      (fun y : balancedBlockToSet S 8 2 ↦ MvPolynomial.eval y.1 Q) := by
  intro S Q
  have hQ_eq : Q = MvPolynomial.monomial (Finsupp.single (0, 0) 2) 1 +
      MvPolynomial.monomial (Finsupp.single (0, 0) 1) 1 := by
    dsimp [Q]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X]
    have hneg : -(1 : ZMod 2) = 1 := by decide
    rw [sub_eq_add_neg, ← map_neg (MvPolynomial.monomial _), hneg]
  refine ⟨?_, ?_, ⟨0, by simp, fun y ↦ ?_⟩⟩
  · apply le_antisymm
    · rw [hQ_eq]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_single_index rfl]
      · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_single_index rfl]
        omega
    · have hmem : Finsupp.single ((0 : Fin 8), (0 : Fin 2)) 2 ∈ Q.support := by
        rw [MvPolynomial.mem_support_iff, hQ_eq]
        change (MvPolynomial.monomial (Finsupp.single (0, 0) 2) (1 : ZMod 2)).coeff
            (Finsupp.single (0, 0) 2) +
          (MvPolynomial.monomial (Finsupp.single (0, 0) 1) (1 : ZMod 2)).coeff
            (Finsupp.single (0, 0) 2) ≠ 0
        rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single ((0 : Fin 8), (0 : Fin 2)) 1 ≠ Finsupp.single (0, 0) 2 := by
          intro h
          have := congrArg (fun f : Fin 8 × Fin 2 →₀ ℕ ↦ f (0, 0)) h
          simp at this
        simp [hne]
      have hle := Finset.le_sup (f := fun v : Fin 8 × Fin 2 →₀ ℕ ↦ v.sum fun _ e ↦ e) hmem
      rwa [Finsupp.sum_single_index rfl] at hle
  · intro m hm ij hij
    rw [hQ_eq] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm1 | hm2
    · rw [MvPolynomial.support_monomial] at hm1
      simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hm1
      subst hm1
      by_cases h : ij = (0, 0)
      · rw [h]
      · rw [Finsupp.single_eq_of_ne h] at hij
        exact False.elim (hij rfl)
    · rw [MvPolynomial.support_monomial] at hm2
      simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hm2
      subst hm2
      by_cases h : ij = (0, 0)
      · rw [h]
      · rw [Finsupp.single_eq_of_ne h] at hij
        exact False.elim (hij rfl)
  · dsimp [Q]
    simp only [map_sub, map_pow, MvPolynomial.eval_X, map_zero]
    have hZ2 : ∀ b : ZMod 2, (0 : ZMod 2) = b ^ 2 - b := by decide
    exact hZ2 (y.1 (0, 0))

/-- **Claim 4.4 (`clm:goodmu`, Repaired exact functional degree of first-row reduced polynomials on
`balancedBlockToSet S (s^3) w`, Section 4.2 L1065–1107)**: for any field `F`, `S : Finset F` of
cardinality `s ≥ 2`, `t = s ^ 3`, `w : ℕ`, and any nonzero `Q : MvPolynomial (Fin t × Fin w) F`
whose support uses only first-row variables `(0, col)` and satisfies `∀ ij, Q.degreeOf ij ≤ s - 1`,
`Q` has exact functional degree `d' = Q.totalDegree` on `balancedBlockToSet S t w`. -/
theorem claim_4_4_goodmu {F : Type*} [Field F] [DecidableEq F]
    {S : Finset F} (hs : 2 ≤ S.card) :
    let s := S.card
    let t := s ^ 3
    ∀ (w : ℕ) (Q : MvPolynomial (Fin t × Fin w) F),
      Q ≠ 0 →
      (∀ ij : Fin t × Fin w, Q.degreeOf ij ≤ s - 1) →
      (∀ m ∈ Q.support, ∀ ij : Fin t × Fin w, m ij ≠ 0 →
        ij.1 = ⟨0, Nat.pow_pos (by omega)⟩) →
      let Bw := balancedBlockToSet S t w
      let f_Q : Bw → F := fun y ↦ MvPolynomial.eval y.1 Q
      IsPolyDegreeLEOn Bw Q.totalDegree f_Q ∧
      (1 ≤ Q.totalDegree → ¬ IsPolyDegreeLEOn Bw (Q.totalDegree - 1) f_Q) := by
  classical
  dsimp only
  let s := S.card
  let t := s ^ 3
  have ht_pos : 0 < t := Nat.pow_pos (by omega)
  let row0 : Fin t := ⟨0, ht_pos⟩
  intro w
  induction w with
  | zero =>
      intro Q _ _ _
      refine ⟨⟨Q, le_rfl, fun _ ↦ rfl⟩, fun hd1 _ ↦ ?_⟩
      have hd0 : Q.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m _ ↦ le_of_eq ?_)
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        exact Finset.sum_eq_zero fun ij _ ↦ Fin.elim0 ij.2
      omega
  | succ w ih =>
      intro Q hQ_ne hQ_ind hQ_row0
      let Bw1 := balancedBlockToSet S t (w + 1)
      let f_Q : Bw1 → F := fun y ↦ MvPolynomial.eval y.1 Q
      refine ⟨⟨Q, le_rfl, fun _ ↦ rfl⟩, fun _ hlow ↦ ?_⟩
      let d' := Q.totalDegree
      have hsupp_ne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ_ne
      obtain ⟨m₀, hm₀_supp, hm₀_deg⟩ := Finset.exists_mem_eq_sup Q.support hsupp_ne
        (fun m : Fin t × Fin (w + 1) →₀ ℕ ↦ m.sum fun _ e ↦ e)
      change d' = m₀.sum (fun _ e ↦ e) at hm₀_deg
      have hex_col : ∃ col₀ : Fin (w + 1), 1 ≤ m₀ (row0, col₀) := by
        by_contra hall0
        push Not at hall0
        have hsum0 : (m₀.sum fun _ e ↦ e) = 0 := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          refine Finset.sum_eq_zero fun ij _ ↦ ?_
          by_cases hij : m₀ ij = 0
          · exact hij
          · have hr0 := hQ_row0 m₀ hm₀_supp ij hij
            have : ij = (row0, ij.2) := Prod.ext hr0 rfl
            rw [this] at hij ⊢
            have := hall0 ij.2
            omega
        omega
      obtain ⟨col₀, hcol₀⟩ := hex_col
      let a := m₀ (row0, col₀)
      have ha_ge1 : 1 ≤ a := hcol₀
      have ha_le_s1 : a ≤ s - 1 :=
        (MvPolynomial.monomial_le_degreeOf (row0, col₀) hm₀_supp).trans (hQ_ind (row0, col₀))
      let B1 := balancedToSet S t
      have hex_C : ∃ C : B1 → F,
          (∑ z : B1, C z * (z.1 row0) ^ a = 1) ∧
          (∀ p : MvPolynomial (Fin t) F, p.totalDegree ≤ a - 1 →
            ∑ z : B1, C z * MvPolynomial.eval z.1 p = 0) ∧
          (∀ α : ℕ, a < α → α ≤ s - 1 →
            ∑ z : B1, C z * (z.1 row0) ^ α = 0) := by
        let M1 := Fintype.card B1
        let e1 : Fin M1 ≃ B1 := (Fintype.equivFin B1).symm
        let B1_finset : Finset (Fin t → F) :=
          (balancedSet S t).image (fun z i ↦ (z i).1)
        have hB1_coe : (B1_finset : Set (Fin t → F)) = B1 := coe_image_balancedSet S t
        obtain ⟨m_b, coord_b, hexp_b, _, hmem_b⟩ :=
          lemma_4_2_degree_adapted_basis B1_finset (a - 1)
        let LowIdx := {r : Fin B1_finset.card //
          IsPolyDegreeLEOn (B1_finset : Set (Fin t → F)) (a - 1) (m_b r)}
        let HiIdx := Finset.Icc (a + 1) (s - 1)
        let α_type := LowIdx ⊕ HiIdx
        let v_forb : α_type → Fin M1 → F :=
          Sum.elim
            (fun r idx ↦ m_b r.1 ⟨(e1 idx).1, hB1_coe.symm ▸ (e1 idx).2⟩)
            (fun α idx ↦ ((e1 idx).1 row0) ^ α.1)
        let η_vec : Fin M1 → F := fun idx ↦ ((e1 idx).1 row0) ^ a
        have hnot_in_span : ∀ c : α_type → F, η_vec ≠ ∑ k : α_type, c k • v_forb k := by
          intro c hc
          have hlow_sum : IsPolyDegreeLEOn B1 (a - 1)
              (fun z : B1 ↦ ∑ r : LowIdx, c (Sum.inl r) *
                m_b r.1 ⟨z.1, hB1_coe.symm ▸ z.2⟩) := by
            have hex_Pr : ∀ r : LowIdx, ∃ P_r : MvPolynomial (Fin t) F,
                P_r.totalDegree ≤ a - 1 ∧ ∀ x : (B1_finset : Set (Fin t → F)),
                  MvPolynomial.eval x.1 P_r = m_b r.1 x := fun r ↦ r.2
            choose P_r hP_r using hex_Pr
            refine ⟨∑ r : LowIdx, MvPolynomial.C (c (Sum.inl r)) * P_r r, ?_, fun z ↦ ?_⟩
            · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun r _ ↦ ?_)
              calc (MvPolynomial.C (c (Sum.inl r)) * P_r r).totalDegree
                _ ≤ (MvPolynomial.C (c (Sum.inl r))).totalDegree + (P_r r).totalDegree :=
                    MvPolynomial.totalDegree_mul _ _
                _ ≤ 0 + (a - 1) := Nat.add_le_add (by simp) (hP_r r).1
                _ = a - 1 := Nat.zero_add _
            · rw [map_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [map_mul, MvPolynomial.eval_C, (hP_r r).2 ⟨z.1, hB1_coe.symm ▸ z.2⟩]
          rcases hlow_sum with ⟨P₀, hP₀_deg, hP₀_ev⟩
          let NZ_hi := Finset.univ.filter fun α : HiIdx ↦ c (Sum.inr α) ≠ 0
          by_cases hhi_ne : NZ_hi.Nonempty
          · let α_max_val := (NZ_hi.image (fun α : HiIdx ↦ α.1)).max'
              (Finset.image_nonempty.mpr hhi_ne)
            have hmem_max := Finset.max'_mem (NZ_hi.image (fun α : HiIdx ↦ α.1))
              (Finset.image_nonempty.mpr hhi_ne)
            rcases Finset.mem_image.mp hmem_max with ⟨α_max, hα_max_nz, hα_eq⟩
            have hc_max_ne : c (Sum.inr α_max) ≠ 0 := (Finset.mem_filter.mp hα_max_nz).2
            rcases Finset.mem_Icc.mp α_max.2 with ⟨_, hα_hi⟩
            let P_rem : MvPolynomial (Fin t) F :=
              (MvPolynomial.C (c (Sum.inr α_max))⁻¹) *
                (MvPolynomial.X row0 ^ a - P₀ -
                  ∑ α ∈ Finset.univ.erase α_max,
                    MvPolynomial.C (c (Sum.inr α)) * MvPolynomial.X row0 ^ α.1)
            have hPrem_deg : P_rem.totalDegree ≤ α_max.1 - 1 := by
              dsimp [P_rem]
              refine (MvPolynomial.totalDegree_mul _ _).trans ?_
              rw [MvPolynomial.totalDegree_C, zero_add]
              refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
              · refine (MvPolynomial.totalDegree_sub _ _).trans
                  (max_le ?_ (hP₀_deg.trans (by have := (Finset.mem_Icc.mp α_max.2).1; omega)))
                rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero,
                  Finsupp.sum_single_index rfl]
                have := (Finset.mem_Icc.mp α_max.2).1; omega
              · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα ↦ ?_)
                by_cases hc0 : c (Sum.inr α) = 0
                · simp [hc0]
                · have hα_nz : α ∈ NZ_hi := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hc0⟩
                  have hle_max : α.1 ≤ α_max.1 :=
                    hα_eq ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem _ hα_nz)
                  have hne_α : α.1 ≠ α_max.1 := fun hEq ↦
                    (Finset.mem_erase.mp hα).1 (Subtype.ext hEq)
                  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                  rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.X_pow_eq_monomial,
                    MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_single_index rfl]
                  omega
            have hPrem_ev : ∀ z : B1, MvPolynomial.eval z.1 P_rem = (z.1 row0) ^ α_max.1 := by
              intro z
              have hz_eq := congrFun hc (e1.symm z)
              dsimp only [η_vec, α_type, v_forb] at hz_eq
              rw [e1.apply_symm_apply, Finset.sum_apply, Fintype.sum_sum_type] at hz_eq
              simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr,
                e1.apply_symm_apply] at hz_eq
              dsimp only at hP₀_ev
              rw [← hP₀_ev z] at hz_eq
              rw [← Finset.add_sum_erase Finset.univ
                (fun α : HiIdx ↦ c (Sum.inr α) * (z.1 row0) ^ α.1)
                (Finset.mem_univ α_max)] at hz_eq
              dsimp only [P_rem]
              simp only [map_mul, map_sub, map_pow, map_sum, MvPolynomial.eval_C,
                MvPolynomial.eval_X]
              have hinv := inv_mul_cancel₀ hc_max_ne
              linear_combination (c (Sum.inr α_max))⁻¹ * hz_eq + (z.1 row0) ^ α_max.1 * hinv
            exact (claim_4_5_goodmufinal hs hα_hi).2
              (by have := (Finset.mem_Icc.mp α_max.2).1; omega) ⟨P_rem, hPrem_deg, hPrem_ev⟩
          · have hhi0 : ∀ α : HiIdx, c (Sum.inr α) = 0 := by
              intro α
              by_contra hne
              exact Finset.notMem_empty α
                ((Finset.not_nonempty_iff_eq_empty.mp hhi_ne) ▸
                  Finset.mem_filter.mpr ⟨Finset.mem_univ α, hne⟩)
            have hP₀_eq : ∀ z : B1, MvPolynomial.eval z.1 P₀ = (z.1 row0) ^ a := by
              intro z
              have hz_eq := congrFun hc (e1.symm z)
              dsimp only [η_vec, α_type, v_forb] at hz_eq
              rw [e1.apply_symm_apply, Finset.sum_apply, Fintype.sum_sum_type] at hz_eq
              simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr,
                e1.apply_symm_apply] at hz_eq
              have hsum_hi0 : ∑ α : HiIdx, c (Sum.inr α) * (z.1 row0) ^ α.1 = 0 :=
                Finset.sum_eq_zero fun α _ ↦ by rw [hhi0 α, zero_mul]
              rw [hsum_hi0, add_zero] at hz_eq
              have hP₀_z : MvPolynomial.eval z.1 P₀ =
                  ∑ r : LowIdx, c (Sum.inl r) * m_b r.1 ⟨z.1, hB1_coe.symm ▸ z.2⟩ :=
                hP₀_ev z
              rw [hP₀_z, hz_eq]
            exact (claim_4_5_goodmufinal hs ha_le_s1).2 ha_ge1 ⟨P₀, hP₀_deg, hP₀_eq⟩
        obtain ⟨η', hη'_forb, hη'_1⟩ :=
          exists_dual_separating_of_not_in_span M1 v_forb η_vec hnot_in_span
        refine ⟨fun z ↦ η' (e1.symm z), ?_, ?_, ?_⟩
        · rw [← Equiv.sum_comp e1]
          simpa [η_vec] using hη'_1
        · intro p hp_deg
          let f_p : ↥(B1_finset : Set (Fin t → F)) → F := fun x ↦ MvPolynomial.eval x.val p
          have hfp_low : IsPolyDegreeLEOn (B1_finset : Set (Fin t → F)) (a - 1) f_p :=
            ⟨p, hp_deg, fun _ ↦ rfl⟩
          have hfp_exp := hexp_b f_p
          have hvan_r : ∀ r : Fin B1_finset.card,
              coord_b r f_p * (∑ z : B1, η' (e1.symm z) * m_b r ⟨z.1, hB1_coe.symm ▸ z.2⟩) = 0 := by
            intro r
            rcases (hmem_b f_p).mp hfp_low r with hcr0 | hmr_low
            · rw [hcr0, zero_mul]
            · have hv := hη'_forb (Sum.inl ⟨r, hmr_low⟩)
              rw [← Equiv.sum_comp e1]
              have hv' : ∑ idx : Fin M1, η' (e1.symm (e1 idx)) *
                  m_b r ⟨(e1 idx).1, hB1_coe.symm ▸ (e1 idx).2⟩ = 0 := by
                simpa [v_forb] using hv
              rw [hv', mul_zero]
          have hrew : ∀ z : B1, MvPolynomial.eval z.1 p =
              ∑ r : Fin B1_finset.card, coord_b r f_p * m_b r ⟨z.1, hB1_coe.symm ▸ z.2⟩ := by
            intro z
            have hx := congrFun hfp_exp ⟨z.1, hB1_coe.symm ▸ z.2⟩
            simpa [f_p, Finset.sum_apply] using hx
          simp_rw [hrew, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [← hvan_r r, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ ↦ by ring
        · intro α hα_gt hα_le
          have hmem_Icc : α ∈ HiIdx := Finset.mem_Icc.mpr ⟨hα_gt, hα_le⟩
          have hv := hη'_forb (Sum.inr ⟨α, hmem_Icc⟩)
          rw [← Equiv.sum_comp e1]
          simpa [v_forb] using hv
      obtain ⟨C, hC_a, hC_low, hC_hi⟩ := hex_C
      change IsPolyDegreeLEOn Bw1 (d' - 1) f_Q at hlow
      rcases hlow with ⟨R, hR_deg, hR_eval⟩
      let embedLeft (ij : Fin t × Fin w) : Fin t × Fin (w + 1) := (ij.1, col₀.succAbove ij.2)
      have hembedLeft_inj : Function.Injective embedLeft := fun x y h ↦
        Prod.ext (Prod.mk.inj h).1 (Fin.succAbove_right_injective (Prod.mk.inj h).2)
      let stripCol (m : Fin t × Fin (w + 1) →₀ ℕ) : Fin t × Fin w →₀ ℕ :=
        m.comapDomain embedLeft hembedLeft_inj.injOn
      let Q'_a : MvPolynomial (Fin t × Fin w) F :=
        ∑ m ∈ Q.support.filter (fun m ↦ m (row0, col₀) = a),
          MvPolynomial.monomial (stripCol m) (Q.coeff m)
      have hm₀_filt : m₀ ∈ Q.support.filter (fun m ↦ m (row0, col₀) = a) :=
        Finset.mem_filter.mpr ⟨hm₀_supp, rfl⟩
      have hstrip_inj_on_row0 : ∀ m₁ ∈ Q.support, ∀ m₂ ∈ Q.support,
          m₁ (row0, col₀) = m₂ (row0, col₀) → stripCol m₁ = stripCol m₂ → m₁ = m₂ := by
        intro m₁ hm₁ m₂ hm₂ hcol_eq hst_eq
        ext ⟨i, col⟩
        refine Fin.succAboveCases col₀ ?_ (fun c ↦ ?_) col
        · by_cases hi : i = row0
          · subst hi; exact hcol_eq
          · have h1 : m₁ (i, col₀) = 0 := by
              by_contra hne; exact hi (hQ_row0 m₁ hm₁ (i, col₀) hne)
            have h2 : m₂ (i, col₀) = 0 := by
              by_contra hne; exact hi (hQ_row0 m₂ hm₂ (i, col₀) hne)
            rw [h1, h2]
        · have := congrArg (fun f : Fin t × Fin w →₀ ℕ ↦ f (i, c)) hst_eq
          simpa [stripCol, embedLeft, Finsupp.comapDomain_apply] using this
      have hQ'a_coeff_m₀ : Q'_a.coeff (stripCol m₀) = Q.coeff m₀ := by
        dsimp [Q'_a]
        rw [MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single m₀]
        · simp
        · intro m hm hne
          have hst_ne : stripCol m ≠ stripCol m₀ := fun hst ↦
            hne (hstrip_inj_on_row0 m (Finset.mem_filter.mp hm).1 m₀ hm₀_supp
              (Finset.mem_filter.mp hm).2 hst)
          simp only [hst_ne, ↓reduceIte]
        · intro hnot; exact False.elim (hnot hm₀_filt)
      have hQ'a_ne : Q'_a ≠ 0 := by
        intro h0
        have hc0 : Q'_a.coeff (stripCol m₀) = 0 := by rw [h0]; rfl
        rw [hQ'a_coeff_m₀] at hc0
        exact MvPolynomial.mem_support_iff.mp hm₀_supp hc0
      have hstrip_sum : ∀ m ∈ Q.support,
          ((stripCol m).sum fun _ e ↦ e) + m (row0, col₀) = (m.sum fun _ e ↦ e) := by
        intro m hm
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hrow : ∀ i : Fin t, i ≠ row0 → ∀ col : Fin (w + 1), m (i, col) = 0 := by
          intro i hi col; by_contra hne; exact hi (hQ_row0 m hm (i, col) hne)
        rw [Finset.sum_eq_single row0
          (fun i _ hi ↦ Finset.sum_eq_zero fun c _ ↦ by
            simp [stripCol, embedLeft, Finsupp.comapDomain_apply, hrow i hi _])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        conv_rhs =>
          rw [Finset.sum_eq_single row0
            (fun i _ hi ↦ Finset.sum_eq_zero fun c _ ↦ hrow i hi c)
            (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        rw [Fin.sum_univ_succAbove _ col₀, add_comm (m (row0, col₀))]
        congr 1
      have hQ'a_deg : Q'_a.totalDegree = d' - a := by
        apply le_antisymm
        · dsimp [Q'_a]
          refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
          rcases Finset.mem_filter.mp hm with ⟨hmQ, hma⟩
          rw [MvPolynomial.totalDegree_monomial _ (MvPolynomial.mem_support_iff.mp hmQ)]
          have h1 := hstrip_sum m hmQ
          have h2 : (m.sum fun _ e ↦ e) ≤ d' :=
            Finset.le_sup (f := fun v : Fin t × Fin (w + 1) →₀ ℕ ↦ v.sum fun _ e ↦ e) hmQ
          omega
        · have hm₀_in : stripCol m₀ ∈ Q'_a.support :=
            MvPolynomial.mem_support_iff.mpr
              (hQ'a_coeff_m₀ ▸ MvPolynomial.mem_support_iff.mp hm₀_supp)
          have hle := Finset.le_sup (f := fun v : Fin t × Fin w →₀ ℕ ↦ v.sum fun _ e ↦ e) hm₀_in
          rw [← MvPolynomial.totalDegree] at hle
          have h1 := hstrip_sum m₀ hm₀_supp
          change _ + a = _ at h1
          rw [← hm₀_deg] at h1
          change d' - a ≤ Q'_a.totalDegree
          omega
      have hQ'a_ind : ∀ ij : Fin t × Fin w, Q'_a.degreeOf ij ≤ s - 1 := by
        intro ij
        rw [MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_le fun μ hμ ↦ ?_
        dsimp [Q'_a] at hμ
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ) with ⟨m, hm, hm_mon⟩
        have hmQ := (Finset.mem_filter.mp hm).1
        rw [MvPolynomial.support_monomial] at hm_mon
        simp only [MvPolynomial.mem_support_iff.mp hmQ, ↓reduceIte, Finset.mem_singleton] at hm_mon
        subst hm_mon
        simpa [stripCol, Finsupp.comapDomain_apply] using
          (MvPolynomial.monomial_le_degreeOf (embedLeft ij) hmQ).trans (hQ_ind (embedLeft ij))
      have hQ'a_row0 : ∀ μ ∈ Q'_a.support, ∀ ij : Fin t × Fin w, μ ij ≠ 0 → ij.1 = row0 := by
        intro μ hμ ij hij
        dsimp [Q'_a] at hμ
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ) with ⟨m, hm, hm_mon⟩
        have hmQ := (Finset.mem_filter.mp hm).1
        rw [MvPolynomial.support_monomial] at hm_mon
        simp only [MvPolynomial.mem_support_iff.mp hmQ, ↓reduceIte, Finset.mem_singleton] at hm_mon
        subst hm_mon
        exact hQ_row0 m hmQ (embedLeft ij)
          (by simpa [stripCol, Finsupp.comapDomain_apply] using hij)
      let glueFun (y_left : Fin t × Fin w → F) (z : Fin t → F) : Fin t × Fin (w + 1) → F :=
        fun ⟨i, col⟩ ↦ Fin.succAboveCases col₀ (z i) (fun c ↦ y_left (i, c)) col
      have hglue_mem : ∀ (y : balancedBlockToSet S t w) (z : B1),
          glueFun y.1 z.1 ∈ Bw1 := by
        rintro ⟨_, y_s, hy_B, rfl⟩ ⟨z_val, hz_mem⟩
        have hz_img : z_val ∈ ((balancedSet S t).image (fun z i ↦ (z i).1) :
            Finset (Fin t → F)) :=
          Finset.mem_coe.mp ((coe_image_balancedSet S t).symm ▸ hz_mem)
        rcases Finset.mem_image.mp hz_img with ⟨z_s, hz_B, rfl⟩
        let yz_s : Fin t × Fin (w + 1) → S := fun ⟨i, col⟩ ↦
          Fin.succAboveCases col₀ (z_s i) (fun c ↦ y_s (i, c)) col
        refine ⟨yz_s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun col ↦ ?_⟩, ?_⟩
        · refine Fin.succAboveCases col₀ ?_ (fun c ↦ ?_) col
          · simpa [yz_s] using hz_B
          · simpa [yz_s] using (Finset.mem_filter.mp hy_B).2 c
        · ext ⟨i, col⟩
          refine Fin.succAboveCases col₀ (by simp [yz_s, glueFun])
            (fun c ↦ by simp [yz_s, glueFun]) col
      have hQ_inner : ∀ y : balancedBlockToSet S t w,
          ∑ z : B1, C z * MvPolynomial.eval (glueFun y.1 z.1) Q =
            MvPolynomial.eval y.1 Q'_a := by
        intro y
        conv_lhs =>
          arg 2; ext z
          rw [Q.as_sum, map_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hmon_Q : ∀ m ∈ Q.support,
            (∑ z : B1, C z * MvPolynomial.eval (glueFun y.1 z.1)
              (MvPolynomial.monomial m (Q.coeff m))) =
            if m (row0, col₀) = a then
              MvPolynomial.eval y.1 (MvPolynomial.monomial (stripCol m) (Q.coeff m))
            else 0 := by
          intro m hm
          have hfactor : ∀ z : B1,
              MvPolynomial.eval (glueFun y.1 z.1) (MvPolynomial.monomial m (Q.coeff m)) =
                MvPolynomial.eval y.1 (MvPolynomial.monomial (stripCol m) (Q.coeff m)) *
                  (z.1 row0) ^ (m (row0, col₀)) := by
            intro z
            rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, mul_assoc]
            congr 1
            rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fintype.prod_prod_type, Fintype.prod_prod_type]
            have hrow : ∀ i : Fin t, i ≠ row0 → ∀ col : Fin (w + 1), m (i, col) = 0 := by
              intro i hi col; by_contra hne; exact hi (hQ_row0 m hm (i, col) hne)
            rw [Finset.prod_eq_single row0
              (fun i _ hi ↦ Finset.prod_eq_one fun c _ ↦ by simp [hrow i hi c])
              (fun h ↦ False.elim (h (Finset.mem_univ _)))]
            conv_rhs =>
              arg 1
              rw [Finset.prod_eq_single row0
                (fun i _ hi ↦ Finset.prod_eq_one fun c _ ↦ by
                  simp [stripCol, embedLeft, Finsupp.comapDomain_apply, hrow i hi _])
                (fun h ↦ False.elim (h (Finset.mem_univ _)))]
            rw [Fin.prod_univ_succAbove _ col₀]
            simp [glueFun, stripCol, embedLeft, Finsupp.comapDomain_apply]
            ring
          simp_rw [hfactor]
          have hpull : (∑ z : B1, C z *
              (MvPolynomial.eval y.1 (MvPolynomial.monomial (stripCol m) (Q.coeff m)) *
                (z.1 row0) ^ (m (row0, col₀)))) =
              MvPolynomial.eval y.1 (MvPolynomial.monomial (stripCol m) (Q.coeff m)) *
                (∑ z : B1, C z * (z.1 row0) ^ (m (row0, col₀))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ by ring
          rw [hpull]
          have hm_le_s1 : m (row0, col₀) ≤ s - 1 :=
            (MvPolynomial.monomial_le_degreeOf (row0, col₀) hm).trans (hQ_ind (row0, col₀))
          rcases lt_trichotomy (m (row0, col₀)) a with hlt | heq | hgt
          · simp only [hlt.ne, ↓reduceIte]
            have h0 := hC_low (MvPolynomial.X row0 ^ (m (row0, col₀))) (by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero,
                Finsupp.sum_single_index rfl]
              omega)
            simp only [map_pow, MvPolynomial.eval_X] at h0
            rw [h0, mul_zero]
          · simp only [heq, ↓reduceIte, hC_a, mul_one]
          · simp only [hgt.ne', ↓reduceIte, hC_hi _ hgt hm_le_s1, mul_zero]
        rw [Finset.sum_congr rfl hmon_Q, ← Finset.sum_filter, ← map_sum]
      let rightPart (m : Fin t × Fin (w + 1) →₀ ℕ) : MvPolynomial (Fin t) F :=
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ m (i, col₀)) 1
      let R_proj : MvPolynomial (Fin t × Fin w) F :=
        ∑ m ∈ R.support,
          MvPolynomial.monomial (stripCol m)
            (R.coeff m * ∑ z : B1, C z * MvPolynomial.eval z.1 (rightPart m))
      have hR_inner : ∀ y : balancedBlockToSet S t w,
          ∑ z : B1, C z * MvPolynomial.eval (glueFun y.1 z.1) R =
            MvPolynomial.eval y.1 R_proj := by
        intro y
        conv_lhs =>
          arg 2; ext z
          rw [R.as_sum, map_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        dsimp [R_proj]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hfactor : ∀ z : B1,
            MvPolynomial.eval (glueFun y.1 z.1) (MvPolynomial.monomial m (R.coeff m)) =
              MvPolynomial.eval y.1 (MvPolynomial.monomial (stripCol m) (R.coeff m)) *
                MvPolynomial.eval z.1 (rightPart m) := by
          intro z
          dsimp [rightPart]
          rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
            one_mul, mul_assoc]
          congr 1
          rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fintype.prod_prod_type, Fintype.prod_prod_type]
          simp_rw [Fin.prod_univ_succAbove _ col₀]
          rw [Finset.prod_mul_distrib, mul_comm (∏ x : Fin t, _)]
          congr 1
          · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun c _ ↦ ?_
            simp [glueFun, stripCol, embedLeft, Finsupp.comapDomain_apply]
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp [glueFun]
        simp_rw [hfactor]
        have hpull : (∑ z : B1, C z *
            (MvPolynomial.eval y.1 (MvPolynomial.monomial (stripCol m) (R.coeff m)) *
              MvPolynomial.eval z.1 (rightPart m))) =
            (R.coeff m * ∑ z : B1, C z * MvPolynomial.eval z.1 (rightPart m)) *
              (stripCol m).prod (fun ij e ↦ y.1 ij ^ e) := by
          rw [MvPolynomial.eval_monomial, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ ↦ by ring
        rw [hpull, MvPolynomial.eval_monomial]
      have hQR_eq : ∀ y : balancedBlockToSet S t w,
          MvPolynomial.eval y.1 R_proj = MvPolynomial.eval y.1 Q'_a := by
        intro y
        rw [← hQ_inner y, ← hR_inner y]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hev := hR_eval ⟨glueFun y.1 z.1, hglue_mem y z⟩
        dsimp [f_Q] at hev
        rw [hev]
      have hm_split_all : ∀ m : Fin t × Fin (w + 1) →₀ ℕ,
          ((stripCol m).sum fun _ e ↦ e) + (∑ i : Fin t, m (i, col₀)) =
            (m.sum fun _ e ↦ e) := by
        intro m
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
          Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Fin.sum_univ_succAbove _ col₀]
        rw [Finset.sum_add_distrib, add_comm (∑ x : Fin t, m (x, col₀))]
        congr 1
      by_cases hda : d' = a
      · have hR_proj0 : R_proj = 0 := by
          dsimp [R_proj]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hm_le : (m.sum fun _ e ↦ e) ≤ d' - 1 :=
            (Finset.le_sup (f := fun v : Fin t × Fin (w + 1) →₀ ℕ ↦ v.sum fun _ e ↦ e) hm).trans
              hR_deg
          have hright_deg : (rightPart m).totalDegree ≤ a - 1 := by
            dsimp [rightPart]
            rw [MvPolynomial.totalDegree_monomial _ one_ne_zero,
              Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
            simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
            calc ∑ i : Fin t, m (i, col₀)
              _ ≤ ((stripCol m).sum fun _ e ↦ e) + ∑ i : Fin t, m (i, col₀) :=
                  Nat.le_add_left _ _
              _ = (m.sum fun _ e ↦ e) := hm_split_all m
              _ ≤ d' - 1 := hm_le
              _ = a - 1 := by rw [hda]
          rw [hC_low (rightPart m) hright_deg, mul_zero, MvPolynomial.monomial_zero]
        have hB1_ne : (balancedSet S t).Nonempty :=
          Finset.card_pos.mp ((Nat.zero_le _).trans_lt (card_balancedSet_cube_gt hs))
        obtain ⟨z₀, hz₀⟩ := hB1_ne
        let y₀_s : Fin t × Fin w → S := fun ⟨i, _⟩ ↦ z₀ i
        have hy₀_mem : (fun ij ↦ (y₀_s ij).1) ∈ balancedBlockToSet S t w :=
          ⟨y₀_s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ hz₀⟩, rfl⟩
        have hev0 := hQR_eq ⟨_, hy₀_mem⟩
        rw [hR_proj0, map_zero] at hev0
        have hQ'a_deg0 : Q'_a.totalDegree = 0 := by rw [hQ'a_deg, hda, Nat.sub_self]
        have hQ'a_const : Q'_a = MvPolynomial.C (Q'_a.coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQ'a_deg0
        rw [hQ'a_const, MvPolynomial.eval_C] at hev0
        apply hQ'a_ne
        rw [hQ'a_const, ← hev0, map_zero]
      · have ha_lt_d' : a < d' := lt_of_le_of_ne
          (by have h1 := hstrip_sum m₀ hm₀_supp; change _ + a = _ at h1; omega)
          (Ne.symm hda)
        have hR_proj_deg : R_proj.totalDegree ≤ Q'_a.totalDegree - 1 := by
          rw [hQ'a_deg]
          dsimp [R_proj]
          refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
          by_cases hlt_a : (∑ i : Fin t, m (i, col₀)) < a
          · have hright_deg : (rightPart m).totalDegree ≤ a - 1 := by
              dsimp [rightPart]
              rw [MvPolynomial.totalDegree_monomial _ one_ne_zero,
                Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
              simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
              omega
            rw [hC_low (rightPart m) hright_deg, mul_zero, MvPolynomial.monomial_zero,
              MvPolynomial.totalDegree_zero]
            exact Nat.zero_le _
          · push Not at hlt_a
            by_cases hc0 :
                R.coeff m * ∑ z : B1, C z * MvPolynomial.eval z.1 (rightPart m) = 0
            · rw [hc0, MvPolynomial.monomial_zero, MvPolynomial.totalDegree_zero]
              exact Nat.zero_le _
            · rw [MvPolynomial.totalDegree_monomial _ hc0]
              have hm_le : (m.sum fun _ e ↦ e) ≤ d' - 1 :=
                (Finset.le_sup (f := fun v : Fin t × Fin (w + 1) →₀ ℕ ↦ v.sum fun _ e ↦ e)
                  hm).trans hR_deg
              have hstrip_plus_a : ((stripCol m).sum fun _ e ↦ e) + a ≤ d' - 1 :=
                (Nat.add_le_add_left hlt_a _).trans ((hm_split_all m).le.trans hm_le)
              omega
        exact (ih Q'_a hQ'a_ne hQ'a_ind hQ'a_row0).2 (by rw [hQ'a_deg]; omega)
          ⟨R_proj, hR_proj_deg, hQR_eq⟩

/-- **Existence of a good variable-identification map `μ` (Section 4.2, L1051–1064)**:
for any field `F`, `S : Finset F` of cardinality `s ≥ 2`, `d n : ℕ`, `t = s ^ 3`, and ANY function
`g : (Fin n → S) → F` that has junta-degree `≤ d` (`IsJuntaDegreeLE d g`) but is NOT algebraic
degree `≤ d` (`¬ IsGridDegreeLE d g`), there exists `μ : Fin n → Fin t × Fin (d + 1)` such that
`y ↦ g (fun i ↦ y (μ i))` is NOT algebraic degree `≤ d` on `balancedBlockToSet S t (d + 1)`. -/
theorem exists_good_mu {F : Type*} [Field F] [DecidableEq F]
    {S : Finset F} (hs : 2 ≤ S.card) {d n : ℕ}
    {g : (Fin n → S) → F} (hg_junta : IsJuntaDegreeLE d g) (hg_not_deg : ¬ IsGridDegreeLE d g) :
    let t := S.card ^ 3
    let B_block := balancedBlockToSet S t (d + 1)
    ∃ μ : Fin n → Fin t × Fin (d + 1),
      ¬ IsPolyDegreeLEOn B_block d
        (fun y : B_block ↦ g (fun i ↦ ⟨y.1 (μ i), by
          rcases y.2 with ⟨y_s, _, hEq⟩
          rw [← hEq]; exact (y_s (μ i)).2⟩)) := by
  classical
  dsimp only
  let s := S.card
  let t := s ^ 3
  have ht_pos : 0 < t := Nat.pow_pos (by omega)
  let row0 : Fin t := ⟨0, ht_pos⟩
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨P, ⟨hP_ind, hP_eval⟩, _⟩ := exists_unique_mvPolynomial_of_grid_fun hS_ne g
  have hd_lt_P : d < P.totalDegree := by
    by_contra hle
    push Not at hle
    exact hg_not_deg ⟨P, hle, hP_eval⟩
  have hP_ne : P ≠ 0 := by
    intro h0; subst h0; simp at hd_lt_P
  have hP_supp_le_d : ∀ m ∈ P.support, m.support.card ≤ d := by
    have hex_junta_poly : ∃ P_sum : MvPolynomial (Fin n) F,
        (∀ i, P_sum.degreeOf i ≤ s - 1) ∧
        (∀ m ∈ P_sum.support, m.support.card ≤ d) ∧
        (∀ x : Fin n → S, MvPolynomial.eval (gridPointToFun x) P_sum = g x) := by
      refine AddSubgroup.closure_induction
        (k := {h | PaperLib.Coding.IsJunta d h})
        (p := fun h _ ↦ ∃ P_h : MvPolynomial (Fin n) F,
          (∀ i, P_h.degreeOf i ≤ s - 1) ∧
          (∀ m ∈ P_h.support, m.support.card ≤ d) ∧
          (∀ x : Fin n → S, MvPolynomial.eval (gridPointToFun x) P_h = h x))
        (fun h hh ↦ ?_)
        ⟨0, fun _ ↦ by simp, fun _ hm ↦ False.elim (Finset.notMem_empty _ hm), fun _ ↦ by simp⟩
        (fun h₁ h₂ _ _ ⟨P₁, hd₁, hs₁, he₁⟩ ⟨P₂, hd₂, hs₂, he₂⟩ ↦
          ⟨P₁ + P₂,
            fun i ↦ (MvPolynomial.degreeOf_add_le i P₁ P₂).trans (max_le (hd₁ i) (hd₂ i)),
            fun m hm ↦ by
              rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
              · exact hs₁ m h1
              · exact hs₂ m h2,
            fun x ↦ by simp [he₁ x, he₂ x]⟩)
        (fun h _ ⟨P₁, hd₁, hs₁, he₁⟩ ↦
          ⟨-P₁,
            fun i ↦ by rw [MvPolynomial.degreeOf_neg]; exact hd₁ i,
            fun m hm ↦ hs₁ m (by rwa [MvPolynomial.support_neg] at hm),
            fun x ↦ by simp [he₁ x]⟩)
        hg_junta
      obtain ⟨J, hJ_card, hdep⟩ := hh
      let a₀ : S := ⟨hS_ne.choose, hS_ne.choose_spec⟩
      let h_J : (J → S) → F := fun u ↦ h (fun i ↦ if hi : i ∈ J then u ⟨i, hi⟩ else a₀)
      obtain ⟨P_J, ⟨hPJ_ind, hPJ_ev⟩, _⟩ :=
        exists_unique_mvPolynomial_of_grid_fun hS_ne h_J
      let P_ext : MvPolynomial (Fin n) F := MvPolynomial.rename Subtype.val P_J
      refine ⟨P_ext, fun i ↦ ?_, fun m hm ↦ ?_, fun x ↦ ?_⟩
      · rw [MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_le fun m hm ↦ ?_
        dsimp only [P_ext] at hm
        rw [MvPolynomial.support_rename_of_injective Subtype.val_injective] at hm
        rcases Finset.mem_image.mp hm with ⟨m₀, hm₀, rfl⟩
        by_cases hiJ : i ∈ J
        · change (m₀.mapDomain Subtype.val) (Subtype.val ⟨i, hiJ⟩) ≤ s - 1
          rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
          exact (MvPolynomial.monomial_le_degreeOf ⟨i, hiJ⟩ hm₀).trans (hPJ_ind ⟨i, hiJ⟩)
        · have hnot : i ∉ Set.range (Subtype.val : J → Fin n) := by simp [hiJ]
          rw [Finsupp.mapDomain_of_notMem_range _ _ hnot]
          exact Nat.zero_le _
      · dsimp only [P_ext] at hm
        rw [MvPolynomial.support_rename_of_injective Subtype.val_injective] at hm
        rcases Finset.mem_image.mp hm with ⟨m₀, _, rfl⟩
        have hsub : (m₀.mapDomain (Subtype.val : J → Fin n)).support ⊆ J := by
          intro i hi
          have hne := Finsupp.mem_support_iff.mp hi
          by_contra hi_not
          have hnot : i ∉ Set.range (Subtype.val : J → Fin n) := by simp [hi_not]
          exact hne (Finsupp.mapDomain_of_notMem_range _ _ hnot)
        exact (Finset.card_le_card hsub).trans hJ_card
      · dsimp [P_ext]
        rw [MvPolynomial.eval_rename]
        have hcomp : (gridPointToFun x ∘ (Subtype.val : J → Fin n)) =
            gridPointToFun (fun j : J ↦ x j.1) := rfl
        rw [hcomp, hPJ_ev (fun j : J ↦ x j.1)]
        dsimp [h_J]
        exact hdep fun i hi ↦ by simp [Finset.mem_coe.mp hi]
    rcases hex_junta_poly with ⟨P_sum, hPs_ind, hPs_supp, hPs_ev⟩
    have hP_eq : P_sum = P :=
      (exists_unique_mvPolynomial_of_grid_fun hS_ne g).unique
        ⟨hPs_ind, hPs_ev⟩ ⟨hP_ind, hP_eval⟩
    subst hP_eq
    exact hPs_supp
  let d' := P.totalDegree
  obtain ⟨m₀, hm₀_supp, hm₀_deg⟩ := Finset.exists_mem_eq_sup P.support
    (MvPolynomial.support_nonempty.mpr hP_ne) (fun m : Fin n →₀ ℕ ↦ m.sum fun _ e ↦ e)
  change d' = m₀.sum (fun _ e ↦ e) at hm₀_deg
  let J₀ := m₀.support
  have hJ₀_le_d : J₀.card ≤ d := hP_supp_le_d m₀ hm₀_supp
  let eJ₀ : J₀ ≃ Fin J₀.card := Fintype.equivOfCardEq (by simp)
  let colOf (i : Fin n) : Fin (d + 1) :=
    if hi : i ∈ J₀ then Fin.castSucc (Fin.castLE hJ₀_le_d (eJ₀ ⟨i, hi⟩))
    else Fin.last d
  have hcolOf_pos : ∀ (i : Fin n) (hi : i ∈ J₀),
      colOf i = Fin.castSucc (Fin.castLE hJ₀_le_d (eJ₀ ⟨i, hi⟩)) :=
    fun i hi ↦ by dsimp only [colOf]; exact dite_eq_left_of_eq_true (eq_true hi)
  have hcolOf_neg : ∀ (i : Fin n) (hi : i ∉ J₀), colOf i = Fin.last d :=
    fun i hi ↦ by dsimp only [colOf]; exact dite_eq_right_of_eq_false (eq_false hi)
  let μ (i : Fin n) : Fin t × Fin (d + 1) := (row0, colOf i)
  let P_1d : MvPolynomial (Fin (d + 1)) F := MvPolynomial.rename colOf P
  obtain ⟨Q_1d, hQ1d_tot_le, hQ1d_ind, hQ1d_ev⟩ :=
    exists_mvPolynomial_reduced_eval_eq (fun _ : Fin (d + 1) ↦ hS_ne) P_1d
  have hQ1d_coeff_m₀ : Q_1d.coeff (m₀.mapDomain colOf) = P.coeff m₀ := by
    have hex_rk : ∀ k : ℕ, ∃ rk : MvPolynomial (Fin (d + 1)) F,
        rk.totalDegree ≤ min k (s - 1) ∧
        (∀ col, rk.degreeOf col ≤ s - 1) ∧
        (∀ μ_e ∈ rk.support, ∀ col ≠ Fin.last d, μ_e col = 0) ∧
        (∀ z : Fin (d + 1) → S,
          MvPolynomial.eval (gridPointToFun z) rk = (z (Fin.last d)).1 ^ k) := by
      intro k
      by_cases hk : k ≤ s - 1
      · refine ⟨MvPolynomial.X (Fin.last d) ^ k, ?_, fun col ↦ ?_, fun μ_e hμ col hne ↦ ?_,
          fun z ↦ by simp [gridPointToFun_val]⟩
        · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero,
            Finsupp.sum_single_index rfl, Nat.min_eq_left hk]
        · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.degreeOf_eq_sup]
          refine Finset.sup_le fun μ_e hμ ↦ ?_
          rw [MvPolynomial.support_monomial] at hμ
          simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hμ
          subst hμ
          by_cases hc : col = Fin.last d
          · subst hc; simp [hk]
          · rw [Finsupp.single_eq_of_ne hc]; exact Nat.zero_le _
        · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial] at hμ
          simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hμ
          subst hμ
          exact Finsupp.single_eq_of_ne hne
      · obtain ⟨r1, _, hr1_ind, hr1_ev⟩ :=
          exists_mvPolynomial_reduced_eval_eq (fun _ : Unit ↦ hS_ne)
            (MvPolynomial.X () ^ k : MvPolynomial Unit F)
        let rk := MvPolynomial.rename (fun _ : Unit ↦ Fin.last d) r1
        have hr1_le : r1.totalDegree ≤ s - 1 := by
          rw [MvPolynomial.totalDegree]
          refine Finset.sup_le fun u hu ↦ ?_
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_unique]
          exact (MvPolynomial.monomial_le_degreeOf () hu).trans (hr1_ind ())
        refine ⟨rk, (MvPolynomial.totalDegree_rename_le _ _).trans
            (by rw [Nat.min_eq_right (by omega)]; exact hr1_le),
          fun col ↦ MvPolynomial.degreeOf_le_iff.mpr fun μ_e hμ ↦
            (Finset.single_le_sum (f := fun c ↦ μ_e c) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ col)).trans
              (by
                have h := (Finset.le_sup (f :=
                  fun v : Fin (d + 1) →₀ ℕ ↦ v.sum fun _ e ↦ e) hμ).trans
                  ((MvPolynomial.totalDegree_rename_le _ _).trans hr1_le)
                rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h),
          fun μ_e hμ col hne ↦ ?_,
          fun z ↦ ?_⟩
        · dsimp only [rk] at hμ
          rw [MvPolynomial.support_rename_of_injective
            (fun _ _ _ ↦ Subsingleton.elim _ _)] at hμ
          rcases Finset.mem_image.mp hμ with ⟨u, _, rfl⟩
          have hnot : col ∉ Set.range (fun _ : Unit ↦ Fin.last d) := by simp [hne]
          exact Finsupp.mapDomain_of_notMem_range _ _ hnot
        · dsimp [rk]
          rw [MvPolynomial.eval_rename]
          have hcomp : (gridPointToFun z ∘ fun _ : Unit ↦ Fin.last d) =
              gridPointToFun (fun _ : Unit ↦ z (Fin.last d)) := rfl
          rw [hcomp, hr1_ev (fun _ ↦ z (Fin.last d))]
          simp [gridPointToFun_val]
    choose rk hrk using hex_rk
    let jPart (m : Fin n →₀ ℕ) : Fin (d + 1) →₀ ℕ :=
      (m.mapDomain colOf).erase (Fin.last d)
    let Q_exp : MvPolynomial (Fin (d + 1)) F :=
      ∑ m ∈ P.support,
        MvPolynomial.monomial (jPart m) (P.coeff m) * rk ((m.mapDomain colOf) (Fin.last d))
    have hmon_mul_supp : ∀ (a μ_e : Fin (d + 1) →₀ ℕ) (c : F)
        (q : MvPolynomial (Fin (d + 1)) F),
        μ_e ∈ (MvPolynomial.monomial a c * q).support →
        ∃ μ₂ ∈ q.support, a + μ₂ = μ_e := by
      intro a μ_e c q hmem
      have hrew : MvPolynomial.monomial a c * q =
          ∑ μ₂ ∈ q.support, MvPolynomial.monomial (a + μ₂) (c * q.coeff μ₂) := by
        conv_lhs => rw [q.as_sum]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ MvPolynomial.monomial_mul_monomial
      rw [hrew] at hmem
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hmem) with ⟨μ₂, hμ₂, hmon⟩
      rw [MvPolynomial.support_monomial] at hmon
      by_cases hcz : c * q.coeff μ₂ = 0
      · simp [hcz] at hmon
      · simp only [hcz, ↓reduceIte, Finset.mem_singleton] at hmon
        exact ⟨μ₂, hμ₂, hmon.symm⟩
    have hQ_exp_eq : Q_1d = Q_exp := by
      apply sub_eq_zero.mp
      refine mvPolynomial_eq_zero_of_eval_grid_eq_zero (S := fun _ : Fin (d + 1) ↦ S)
        (fun col ↦ ?_) (fun z ↦ ?_)
      · refine (MvPolynomial.degreeOf_sub_le col _ _).trans_lt (max_lt ?_ ?_)
        · exact Nat.lt_of_le_of_lt (hQ1d_ind col) (Nat.sub_lt (by omega) Nat.one_pos)
        · dsimp [Q_exp]
          rw [MvPolynomial.degreeOf_eq_sup]
          refine (Finset.sup_le fun μ_e hμ ↦ ?_).trans_lt (Nat.sub_lt (by omega) Nat.one_pos)
          rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ) with ⟨m, hmP, hμm⟩
          rcases hmon_mul_supp _ _ _ _ hμm with ⟨μ₂, hμ₂, rfl⟩
          by_cases hcol : col = Fin.last d
          · subst hcol
            simp only [jPart, Finsupp.add_apply, Finsupp.erase_same, zero_add]
            exact (MvPolynomial.monomial_le_degreeOf _ hμ₂).trans ((hrk _).2.1 _)
          · rw [Finsupp.add_apply, (hrk _).2.2.1 μ₂ hμ₂ col hcol, add_zero]
            simp only [jPart, Finsupp.erase_ne hcol]
            by_cases hex_i : ∃ i ∈ J₀, colOf i = col
            · obtain ⟨i₀, hi₀J, hcol_i₀⟩ := hex_i
              have hpre : ∀ i : Fin n, colOf i = col → i = i₀ := by
                intro i hi_eq
                by_cases hiJ : i ∈ J₀
                · rw [hcolOf_pos i hiJ] at hi_eq
                  rw [hcolOf_pos i₀ hi₀J] at hcol_i₀
                  have h1 := Fin.castLE_injective hJ₀_le_d
                    (Fin.castSucc_injective d (hi_eq.trans hcol_i₀.symm))
                  exact Subtype.ext_iff.mp (eJ₀.injective h1)
                · rw [hcolOf_neg i hiJ] at hi_eq
                  exact False.elim (hcol hi_eq.symm)
              have hval : (m.mapDomain colOf) col = m i₀ := by
                rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
                by_cases hmi₀ : i₀ ∈ m.support
                · rw [Finset.sum_eq_single i₀
                    (fun i _ hne ↦ by
                      have hc_ne : col ≠ colOf i := fun h ↦ hne (hpre i h.symm)
                      exact Finsupp.single_eq_of_ne hc_ne)
                    (fun h ↦ False.elim (h hmi₀))]
                  rw [hcol_i₀, Finsupp.single_eq_same]
                · rw [Finset.sum_eq_zero fun i hi ↦ by
                    have hc_ne : col ≠ colOf i := fun h ↦ hmi₀ (hpre i h.symm ▸ hi)
                    exact Finsupp.single_eq_of_ne hc_ne]
                  exact (Finsupp.notMem_support_iff.mp hmi₀).symm
              rw [hval]
              exact (MvPolynomial.monomial_le_degreeOf i₀ hmP).trans (hP_ind i₀)
            · push Not at hex_i
              have hnot : col ∉ Set.range colOf := by
                rintro ⟨i, rfl⟩
                by_cases hiJ : i ∈ J₀
                · exact hex_i i hiJ rfl
                · rw [hcolOf_neg i hiJ] at hcol
                  exact hcol rfl
              rw [Finsupp.mapDomain_of_notMem_range _ _ hnot]
              exact Nat.zero_le _
      · rw [map_sub, hQ1d_ev z]
        dsimp [P_1d, Q_exp]
        have hP_ev_sum : MvPolynomial.eval (gridPointToFun z ∘ colOf) P =
            ∑ m ∈ P.support, MvPolynomial.eval (gridPointToFun z ∘ colOf)
              (MvPolynomial.monomial m (P.coeff m)) := by
          conv_lhs => rw [P.as_sum]
          rw [map_sum]
        rw [MvPolynomial.eval_rename, hP_ev_sum, map_sum]
        refine sub_eq_zero.mpr (Finset.sum_congr rfl fun m _ ↦ ?_)
        rw [map_mul, (hrk _).2.2.2 z, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
          mul_assoc]
        congr 1
        have hsplit : m.mapDomain colOf =
            jPart m + Finsupp.single (Fin.last d) ((m.mapDomain colOf) (Fin.last d)) := by
          ext c; by_cases hc : c = Fin.last d <;> simp [jPart, hc]
        have h1 : MvPolynomial.eval (gridPointToFun z ∘ colOf) (MvPolynomial.monomial m (1 : F)) =
            MvPolynomial.eval (gridPointToFun z) (MvPolynomial.monomial (m.mapDomain colOf) 1) := by
          rw [← MvPolynomial.eval_rename, MvPolynomial.rename_monomial]
        rw [← one_mul (m.prod _), ← MvPolynomial.eval_monomial, h1, hsplit,
          ← one_mul (1 : F), ← MvPolynomial.monomial_mul_monomial, map_mul,
          MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul, one_mul,
          Finsupp.prod_single_index (h := fun n e ↦ gridPointToFun z n ^ e) (pow_zero _)]
        simp [jPart, gridPointToFun_val]
    rw [hQ_exp_eq]
    dsimp [Q_exp]
    rw [MvPolynomial.coeff_sum]
    have hm₀_last0 : (m₀.mapDomain colOf) (Fin.last d) = 0 := by
      have hnot : Fin.last d ∉ Set.range (fun j : J₀ ↦ colOf j.1) := by
        rintro ⟨⟨i, hi⟩, hEq⟩
        dsimp only at hEq
        rw [hcolOf_pos i hi] at hEq
        exact Fin.castSucc_ne_last _ hEq
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : colOf i ≠ Fin.last d := fun h ↦ hnot ⟨⟨i, hi⟩, h⟩
      exact Finsupp.single_eq_of_ne hne.symm
    rw [Finset.sum_eq_single m₀]
    · rw [hm₀_last0]
      have hrk0 : rk 0 = 1 := by
        apply sub_eq_zero.mp
        refine mvPolynomial_eq_zero_of_eval_grid_eq_zero (S := fun _ : Fin (d + 1) ↦ S)
          (fun col ↦ ?_) (fun z ↦ by simp [(hrk 0).2.2.2 z])
        refine (MvPolynomial.degreeOf_sub_le col _ _).trans_lt (max_lt ?_ (by simp; omega))
        have htot0 : (rk 0).totalDegree = 0 :=
          Nat.eq_zero_of_le_zero ((hrk 0).1.trans (by simp))
        have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htot0
        rw [hC, MvPolynomial.degreeOf_C]
        omega
      have hj0 : jPart m₀ = m₀.mapDomain colOf := by
        ext c; by_cases hc : c = Fin.last d <;> simp [jPart, hc, hm₀_last0]
      rw [hrk0, mul_one, hj0, MvPolynomial.coeff_monomial]
      simp only [↓reduceIte]
    · intro m hmP hne
      by_contra hcoeff_ne
      have hsupp_prod := MvPolynomial.mem_support_iff.mpr hcoeff_ne
      rcases hmon_mul_supp _ _ _ _ hsupp_prod with ⟨μ₂, hμ₂, hEq_sum⟩
      have hμ₂_last : μ₂ (Fin.last d) = 0 := by
        have hlast := congrArg (fun f : Fin (d + 1) →₀ ℕ ↦ f (Fin.last d)) hEq_sum
        simp only [jPart, Finsupp.add_apply, Finsupp.erase_same, zero_add] at hlast
        exact hlast.trans hm₀_last0
      have hμ₂_zero : μ₂ = 0 := by
        ext col
        by_cases hc : col = Fin.last d
        · subst hc; exact hμ₂_last
        · exact (hrk _).2.2.1 μ₂ hμ₂ col hc
      rw [hμ₂_zero, add_zero] at hEq_sum
      have hm_eq_on_J₀ : ∀ i ∈ J₀, m i = m₀ i := by
        intro i hiJ
        have hcol_ne : colOf i ≠ Fin.last d := by
          rw [hcolOf_pos i hiJ]; exact Fin.castSucc_ne_last _
        have hpre : ∀ j : Fin n, colOf j = colOf i → j = i := by
          intro j hj_eq
          by_cases hjJ : j ∈ J₀
          · rw [hcolOf_pos j hjJ, hcolOf_pos i hiJ] at hj_eq
            have h1 := Fin.castLE_injective hJ₀_le_d (Fin.castSucc_injective d hj_eq)
            exact Subtype.ext_iff.mp (eJ₀.injective h1)
          · rw [hcolOf_neg j hjJ] at hj_eq
            exact False.elim (hcol_ne hj_eq.symm)
        have hmap_val : ∀ v : Fin n →₀ ℕ, (v.mapDomain colOf) (colOf i) = v i := by
          intro v
          rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
          by_cases hvi : i ∈ v.support
          · rw [Finset.sum_eq_single i
              (fun j _ hji ↦ by
                have hc_ne : colOf i ≠ colOf j := fun h ↦ hji (hpre j h.symm)
                exact Finsupp.single_eq_of_ne hc_ne)
              (fun h ↦ False.elim (h hvi))]
            exact Finsupp.single_eq_same
          · rw [Finset.sum_eq_zero fun j hj ↦ by
              have hc_ne : colOf i ≠ colOf j := fun h ↦ hvi (hpre j h.symm ▸ hj)
              exact Finsupp.single_eq_of_ne hc_ne]
            exact (Finsupp.notMem_support_iff.mp hvi).symm
        have hcol_eq := congrArg (fun f : Fin (d + 1) →₀ ℕ ↦ f (colOf i)) hEq_sum
        simp only [jPart, Finsupp.erase_ne hcol_ne] at hcol_eq
        rw [hmap_val m, hmap_val m₀] at hcol_eq
        exact hcol_eq
      have hm_le_d' : (m.sum fun _ e ↦ e) ≤ d' :=
        Finset.le_sup (f := fun v : Fin n →₀ ℕ ↦ v.sum fun _ e ↦ e) hmP
      have hm₀_sum_J₀ : ∑ i ∈ J₀, m₀ i = d' := by rw [hm₀_deg]; rfl
      have hm_sum_split : (m.sum fun _ e ↦ e) =
          (∑ i ∈ J₀, m i) + ∑ i ∈ Finset.univ \ J₀, m i := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
          ← Finset.sum_sdiff (Finset.subset_univ J₀), add_comm]
      have hJ₀_sum_eq : ∑ i ∈ J₀, m i = d' := by
        rw [← hm₀_sum_J₀]
        exact Finset.sum_congr rfl hm_eq_on_J₀
      rw [hJ₀_sum_eq] at hm_sum_split
      have hout_zero : ∑ i ∈ Finset.univ \ J₀, m i = 0 := by omega
      have hm_eq_m₀ : m = m₀ := by
        ext i
        by_cases hiJ : i ∈ J₀
        · exact hm_eq_on_J₀ i hiJ
        · have hm0_i : m₀ i = 0 := Finsupp.notMem_support_iff.mp hiJ
          have hm_i : m i = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hout_zero i
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiJ⟩)
          rw [hm_i, hm0_i]
      exact hne hm_eq_m₀
    · intro hnot; exact False.elim (hnot hm₀_supp)
  let toRow0 (col : Fin (d + 1)) : Fin t × Fin (d + 1) := (row0, col)
  have htoRow0_inj : Function.Injective toRow0 := fun _ _ h ↦ (Prod.mk.inj h).2
  let Q_row0 : MvPolynomial (Fin t × Fin (d + 1)) F := MvPolynomial.rename toRow0 Q_1d
  have hm₀_in_Q1d : m₀.mapDomain colOf ∈ Q_1d.support :=
    MvPolynomial.mem_support_iff.mpr (hQ1d_coeff_m₀ ▸ MvPolynomial.mem_support_iff.mp hm₀_supp)
  have hQ1d_deg : Q_1d.totalDegree = d' := by
    apply le_antisymm
    · exact hQ1d_tot_le.trans (MvPolynomial.totalDegree_rename_le colOf P)
    · have hle := Finset.le_sup (f := fun v : Fin (d + 1) →₀ ℕ ↦ v.sum fun _ e ↦ e) hm₀_in_Q1d
      have hmap_sum : ((m₀.mapDomain colOf).sum fun _ e ↦ e) = (m₀.sum fun _ e ↦ e) :=
        Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [hmap_sum, ← hm₀_deg] at hle
      exact hle
  have hQrow0_ne : Q_row0 ≠ 0 := by
    intro h0
    have hc := congrArg (fun p ↦ p.coeff ((m₀.mapDomain colOf).mapDomain toRow0)) h0
    dsimp [Q_row0] at hc
    rw [MvPolynomial.coeff_rename_mapDomain toRow0 htoRow0_inj, hQ1d_coeff_m₀] at hc
    exact MvPolynomial.mem_support_iff.mp hm₀_supp hc
  have hQrow0_deg : Q_row0.totalDegree = d' := by
    apply le_antisymm
    · exact (MvPolynomial.totalDegree_rename_le toRow0 Q_1d).trans hQ1d_deg.le
    · have hmem : (m₀.mapDomain colOf).mapDomain toRow0 ∈ Q_row0.support := by
        rw [MvPolynomial.mem_support_iff]
        dsimp [Q_row0]
        rw [MvPolynomial.coeff_rename_mapDomain toRow0 htoRow0_inj, hQ1d_coeff_m₀]
        exact MvPolynomial.mem_support_iff.mp hm₀_supp
      have hle := Finset.le_sup (f := fun v : Fin t × Fin (d + 1) →₀ ℕ ↦ v.sum fun _ e ↦ e) hmem
      have hs1 : (((m₀.mapDomain colOf).mapDomain toRow0).sum fun _ e ↦ e) =
          ((m₀.mapDomain colOf).sum fun _ e ↦ e) :=
        Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      have hs2 : ((m₀.mapDomain colOf).sum fun _ e ↦ e) = (m₀.sum fun _ e ↦ e) :=
        Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [hs1, hs2, ← hm₀_deg] at hle
      exact hle
  have hQrow0_ind : ∀ ij : Fin t × Fin (d + 1), Q_row0.degreeOf ij ≤ s - 1 := by
    intro ij
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun ν hν ↦ ?_
    dsimp only [Q_row0] at hν
    rw [MvPolynomial.support_rename_of_injective htoRow0_inj] at hν
    rcases Finset.mem_image.mp hν with ⟨ν₀, hν₀, rfl⟩
    by_cases hr : ij.1 = row0
    · have : ij = toRow0 ij.2 := Prod.ext hr rfl
      rw [this, Finsupp.mapDomain_apply_of_injective htoRow0_inj]
      exact (MvPolynomial.monomial_le_degreeOf ij.2 hν₀).trans (hQ1d_ind ij.2)
    · have hnot : ij ∉ Set.range toRow0 := by rintro ⟨_, hEq⟩; exact hr (Prod.mk.inj hEq).1.symm
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnot]
      exact Nat.zero_le _
  have hQrow0_row : ∀ ν ∈ Q_row0.support, ∀ ij : Fin t × Fin (d + 1), ν ij ≠ 0 → ij.1 = row0 := by
    intro ν hν ij hij
    dsimp only [Q_row0] at hν
    rw [MvPolynomial.support_rename_of_injective htoRow0_inj] at hν
    rcases Finset.mem_image.mp hν with ⟨_, _, rfl⟩
    by_contra hr
    have hnot : ij ∉ Set.range toRow0 := by rintro ⟨_, hEq⟩; exact hr (Prod.mk.inj hEq).1.symm
    exact hij (Finsupp.mapDomain_of_notMem_range _ _ hnot)
  refine ⟨μ, fun hdeg_low ↦ ?_⟩
  have hgood := (claim_4_4_goodmu hs (d + 1) Q_row0 hQrow0_ne hQrow0_ind hQrow0_row).2
    (by rw [hQrow0_deg]; omega)
  apply hgood
  rcases hdeg_low with ⟨R_low, hR_low_deg, hR_low_ev⟩
  refine ⟨R_low, hR_low_deg.trans (by rw [hQrow0_deg]; omega), fun y ↦ ?_⟩
  rw [hR_low_ev y]
  rcases y.2 with ⟨y_s, _, hEq_y⟩
  have h1 : g (fun i ↦ ⟨y.1 (μ i), by rw [← hEq_y]; exact (y_s (μ i)).2⟩) =
      MvPolynomial.eval (fun i ↦ y.1 (μ i)) P :=
    (hP_eval (fun i ↦ ⟨y.1 (μ i), by rw [← hEq_y]; exact (y_s (μ i)).2⟩)).symm
  dsimp only
  rw [h1]
  dsimp [Q_row0, P_1d]
  rw [MvPolynomial.eval_rename]
  have hcomp1 : (y.1 ∘ toRow0) = gridPointToFun (fun col : Fin (d + 1) ↦ y_s (row0, col)) := by
    ext col; rw [Function.comp_apply, gridPointToFun_val]; dsimp [toRow0]; rw [← hEq_y]
  rw [hcomp1, hQ1d_ev (fun col ↦ y_s (row0, col)), MvPolynomial.eval_rename]
  refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun i ↦ ?_)
  rw [Function.comp_apply, gridPointToFun_val]
  dsimp [μ, toRow0]
  rw [← hEq_y]

end Papers.arxiv_2305_04983
