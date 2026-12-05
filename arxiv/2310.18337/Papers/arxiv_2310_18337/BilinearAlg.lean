module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krassimira Vlachkova, "Testing tensor
   product B\'{e}zier surfaces for coincidence: A comprehensive solution", arXiv:2310.18337
   (v1), https://arxiv.org/abs/2310.18337. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18337.BilinearClaim1

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Repaired Lemma 4, Theorem 3, and Algorithm 2 for Bilinear Reparameterization

Formalizes repaired Lemma 4 (rank-3 uniqueness and rank-2 `≤ 256` finiteness under
`QuadNonCollinear`), Theorem 3 (`←` and exact `HasBilinearReparam` characterization), and
Algorithm 2 soundness from Section 2.2 of `arXiv:2310.18337v1`, under standard Lean axioms.
Remark 3 (`rmk3_nonunique_bilinear_decomp`) is formalized in `BilinearRemark3.lean`.

## Formalization Notes

- Lemma 4 (lines 501–504): fails for collinear quadrilaterals and rank-2 `(k6)` can have `≥ 4`
  solutions (`ErrataBilinearLem4.lean`); repaired under `QuadNonCollinear` and
  `∀ k, bdryDelta p₂ k ≠ 0`.
- Theorem 3 (`→`, lines 606–613): `HaveCoincidence` does not imply `(k6)` consistency.
- Algorithm 2 (lines 679, 698): Step 2 divides by `tpbRho p₁`; line 698 prints `D = ∅` for `G = ∅`.
-/

public section

namespace Papers.arxiv_2310_18337

open Finset

section QuadAndRankThree

/-- Non-collinearity of the vertices `A, B, C, D` of a bilinear reparameterization. -/
def QuadNonCollinear (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) : Prop :=
  ¬ Collinear ℝ
    ({pt2 a₁ a₂, pt2 b₁ b₂, pt2 c₁ c₂, pt2 d₁ d₂} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Characterization of `QuadNonCollinear`. -/
lemma quadNonCollinear_iff (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    QuadNonCollinear a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ ↔ ¬ Collinear ℝ
      ({pt2 a₁ a₂, pt2 b₁ b₂, pt2 c₁ c₂, pt2 d₁ d₂} : Set (EuclideanSpace ℝ (Fin 2))) := by rfl

private lemma pt2_smul_add (r x y a b : ℝ) :
    r • pt2 x y +ᵥ pt2 a b = pt2 (r * x + a) (r * y + b) := by
  ext i; fin_cases i <;> simp

private lemma pt2_eq_smul_vadd {x y a b r : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (h : pt2 x y = r • v +ᵥ pt2 a b) : x - a = r * v 0 ∧ y - b = r * v 1 := by
  have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_zero, pt2_one] at hx hy
  exact ⟨by linarith, by linarith⟩

/-- `QuadNonCollinear` holds iff some pair of edge vectors of `ABCD` has nonzero determinant. -/
theorem quadNonCollinear_iff_exists_det_ne_zero (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    QuadNonCollinear a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ ↔
      let xy := quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂
      ∃ i j : Fin 4, (xy i).1 * (xy j).2 ≠ (xy j).1 * (xy i).2 := by
  dsimp only; let xy := quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {pt2 a₁ a₂, pt2 b₁ b₂, pt2 c₁ c₂, pt2 d₁ d₂}
  have hcol : Collinear ℝ S ↔ ∀ i j : Fin 4, (xy i).1 * (xy j).2 = (xy j).1 * (xy i).2 := by
    constructor
    · intro h i j
      rw [collinear_iff_of_mem (Set.mem_insert (pt2 a₁ a₂) _)] at h; rcases h with ⟨v, hv⟩
      rcases hv (pt2 b₁ b₂) (by simp) with ⟨rb, hrb⟩; have hb := pt2_eq_smul_vadd hrb
      rcases hv (pt2 c₁ c₂) (by simp) with ⟨rc, hrc⟩; have hc := pt2_eq_smul_vadd hrc
      rcases hv (pt2 d₁ d₂) (by simp) with ⟨rd, hrd⟩; have hd := pt2_eq_smul_vadd hrd
      have he : ∀ k : Fin 4, ∃ s : ℝ, (xy k).1 = s * v 0 ∧ (xy k).2 = s * v 1
        | ⟨0, _⟩ => ⟨rb, by dsimp [xy]; rw [quadEdgeVec_zero]; exact hb⟩
        | ⟨1, _⟩ => ⟨rd, by dsimp [xy]; rw [quadEdgeVec_one]; exact hd⟩
        | ⟨2, _⟩ =>
          ⟨rc - rd, by dsimp [xy]; rw [quadEdgeVec_two]; exact ⟨by linarith, by linarith⟩⟩
        | ⟨3, _⟩ =>
          ⟨rc - rb, by dsimp [xy]; rw [quadEdgeVec_three]; exact ⟨by linarith, by linarith⟩⟩
      rcases he i with ⟨si, hi1, hi2⟩; rcases he j with ⟨sj, hj1, hj2⟩
      rw [hi1, hi2, hj1, hj2]; ring
    · intro hdet
      by_cases hex : ∃ k : Fin 4, (xy k).1 ≠ 0 ∨ (xy k).2 ≠ 0
      · rcases hex with ⟨k, hk⟩
        rw [collinear_iff_of_mem (Set.mem_insert (pt2 a₁ a₂) _)]
        refine ⟨pt2 (xy k).1 (xy k).2, fun p hp ↦ ?_⟩
        have hmul (i : Fin 4) : ∃ r : ℝ, (xy i).1 = r * (xy k).1 ∧ (xy i).2 = r * (xy k).2 :=
          hk.elim
            (fun hk1 ↦ ⟨(xy i).1 / (xy k).1, (div_mul_cancel₀ _ hk1).symm,
              by rw [div_mul_eq_mul_div, hdet i k, mul_div_cancel_left₀ _ hk1]⟩)
            (fun hk2 ↦ ⟨(xy i).2 / (xy k).2, by
              rw [div_mul_eq_mul_div, mul_comm (xy i).2, ← hdet i k,
                mul_div_cancel_right₀ _ hk2], (div_mul_cancel₀ _ hk2).symm⟩)
        rcases hmul 0 with ⟨r0, h0x, h0y⟩; rcases hmul 1 with ⟨r1, h1x, h1y⟩
        rcases hmul 3 with ⟨r3, h3x, h3y⟩
        simp only [xy, quadEdgeVec_zero, quadEdgeVec_one, quadEdgeVec_three]
          at h0x h0y h1x h1y h3x h3y
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl <;>
          [refine ⟨0, ?_⟩; refine ⟨r0, ?_⟩; refine ⟨r0 + r3, ?_⟩; refine ⟨r1, ?_⟩] <;>
          rw [pt2_smul_add, pt2_eq_iff] <;> exact ⟨by linarith, by linarith⟩
      · push Not at hex
        have h0 := hex 0; have h1 := hex 1; have h2 := hex 2
        simp only [xy, quadEdgeVec_zero, quadEdgeVec_one, quadEdgeVec_two] at h0 h1 h2
        have hb : pt2 b₁ b₂ = pt2 a₁ a₂ := (pt2_eq_iff _ _ _ _).mpr ⟨by linarith, by linarith⟩
        have hd : pt2 d₁ d₂ = pt2 a₁ a₂ := (pt2_eq_iff _ _ _ _).mpr ⟨by linarith, by linarith⟩
        have hc : pt2 c₁ c₂ = pt2 a₁ a₂ := (pt2_eq_iff _ _ _ _).mpr ⟨by linarith, by linarith⟩
        rw [show S = {pt2 a₁ a₂} by
          ext p; simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, hb, hc, hd]; tauto]
        exact collinear_singleton ℝ (pt2 a₁ a₂)
  rw [quadNonCollinear_iff, hcol]; push Not; rfl

private lemma edge_nonzero_of_bdryDelta {E : Type*} [AddCommGroup E] [Module ℝ E] {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {ρ δ : E} {κ x y : ℝ}
    (hδ : δ ≠ 0) (hδeq : δ = κ • ρ) (hκ : κ = x ^ n * y ^ m) : κ ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 := by
  have hκ0 : κ ≠ 0 := fun h ↦ hδ (by rw [hδeq, h, zero_smul])
  exact ⟨hκ0, fun h ↦ hκ0 (by rw [hκ, h, zero_pow (by omega), zero_mul]),
    fun h ↦ hκ0 (by rw [hκ, h, zero_pow (by omega), mul_zero])⟩

private lemma cramer_eq_zero {A B C D x y : ℝ}
    (h1 : A * x + B * y = 0) (h2 : C * x + D * y = 0) (hdet : A * D - C * B ≠ 0) :
    x = 0 ∧ y = 0 :=
  ⟨(mul_eq_zero.mp (show (A * D - C * B) * x = 0 by
      linear_combination D * h1 - B * h2)).resolve_left hdet,
   (mul_eq_zero.mp (show (A * D - C * B) * y = 0 by
      linear_combination A * h2 - C * h1)).resolve_left hdet⟩

private lemma bilinearSysK6_kappa_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {n m : ℕ}
    {p₁ : Fin (n + 1) → Fin (m + 1) → E} {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E}
    (hρ : tpbRho p₁ ≠ 0)
    {κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ κ₁' κ₂' κ₃' κ₄' a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂' : ℝ}
    (hs₁ : BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂)
    (hs₂ : BilinearSysK6 p₁ p₂ κ₁' κ₂' κ₃' κ₄' a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂') (k : Fin 4) :
    ![κ₁, κ₂, κ₃, κ₄] k = ![κ₁', κ₂', κ₃', κ₄'] k := by
  rw [bilinearSysK6_iff] at hs₁ hs₂
  have hdiff : (![κ₁, κ₂, κ₃, κ₄] k - ![κ₁', κ₂', κ₃', κ₄'] k) • tpbRho p₁ = 0 := by
    rw [sub_smul, ← hs₁.1 k, ← hs₂.1 k, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hρ)

/-- Repaired Lemma 4 (Rank 3, edges): rank-3 `{ρ, ρ10, ρ01}` forces unique `κ_k` and edges. -/
theorem bilinearSysK6_edges_unique_of_rank_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p₁ : Fin (n + 1) → Fin (m + 1) → E} {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E}
    (hli : LinearIndependent ℝ ![tpbRho p₁, tpbRho10 p₁, tpbRho01 p₁])
    (hδ : ∀ k : Fin 4, bdryDelta p₂ k ≠ 0)
    {κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ κ₁' κ₂' κ₃' κ₄' a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂' : ℝ}
    (hs₁ : BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂)
    (hs₂ : BilinearSysK6 p₁ p₂ κ₁' κ₂' κ₃' κ₄' a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂') :
    κ₁ = κ₁' ∧ κ₂ = κ₂' ∧ κ₃ = κ₃' ∧ κ₄ = κ₄' ∧
      ∀ k : Fin 4,
        quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ k = quadEdgeVec a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂' k := by
  have hκeq := bilinearSysK6_kappa_eq (hli.ne_zero 0) hs₁ hs₂; rw [bilinearSysK6_iff] at hs₁ hs₂
  refine ⟨hκeq 0, hκeq 1, hκeq 2, hκeq 3, fun k ↦ ?_⟩
  let κ := ![κ₁, κ₂, κ₃, κ₄] k
  let xy := quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ k
  let xy' := quadEdgeVec a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂' k
  rcases edge_nonzero_of_bdryDelta hn hm (hδ k) (hs₁.1 k) (hs₁.2.2 k) with ⟨hκ0, hx0, hy0⟩
  rcases edge_nonzero_of_bdryDelta hn hm (hδ k) (hs₁.1 k) ((hκeq k).trans (hs₂.2.2 k))
    with ⟨_, hx0', hy0'⟩
  have he1 := (bdryEq_iff_mul_e23 hn hm (hs₁.2.2 k) hκ0 (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)
    (bdryDelta1 p₂ k)).mp (hs₁.2.1 k)
  have he2 := (bdryEq_iff_mul_e23 hn hm ((hκeq k).trans (hs₂.2.2 k)) hκ0
    (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁) (bdryDelta1 p₂ k)).mp (hs₂.2.1 k)
  have hcomb : ((xy'.1 * xy'.2) * κ * ((n : ℝ) * (quadBasePoint a₁ a₂ b₁ b₂ d₁ d₂ k).1 * xy.2 +
        (m : ℝ) * (quadBasePoint a₁ a₂ b₁ b₂ d₁ d₂ k).2 * xy.1) -
      (xy.1 * xy.2) * κ * ((n : ℝ) * (quadBasePoint a₁' a₂' b₁' b₂' d₁' d₂' k).1 * xy'.2 +
        (m : ℝ) * (quadBasePoint a₁' a₂' b₁' b₂' d₁' d₂' k).2 * xy'.1)) • tpbRho p₁ +
      (κ * (n : ℝ) * xy.2 * xy'.2 * (xy'.1 - xy.1)) • tpbRho10 p₁ +
      (κ * (m : ℝ) * xy.1 * xy'.1 * (xy'.2 - xy.2)) • tpbRho01 p₁ = 0 := by
    have hdiff : (xy'.1 * xy'.2) • ((xy.1 * xy.2) • bdryDelta1 p₂ k) -
        (xy.1 * xy.2) • ((xy'.1 * xy'.2) • bdryDelta1 p₂ k) = 0 := by
      rw [smul_smul, smul_smul, mul_comm (xy'.1 * xy'.2), sub_self]
    rw [← he1, ← he2] at hdiff; rw [← hdiff]; simp only [smul_add, smul_smul]; module
  have hzero := Fintype.linearIndependent_iff.mp hli ![_, _, _]
    (by simpa [Fin.sum_univ_three, add_assoc] using hcomb)
  have hnm : (n : ℝ) ≠ 0 ∧ (m : ℝ) ≠ 0 := ⟨by positivity, by positivity⟩
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp (hzero 1)).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hκ0 hnm.1) hy0) hy0'))).symm (sub_eq_zero.mp
      ((mul_eq_zero.mp (hzero 2)).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hκ0 hnm.2) hx0) hx0'))).symm

/-- Unique edges with `ρ ≠ 0`, `∀ k, δ_k ≠ 0`, and `QuadNonCollinear` force equal vertices. -/
theorem bilinearSysK6_vertices_eq_of_edges_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p₁ : Fin (n + 1) → Fin (m + 1) → E} {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E}
    (hρ : tpbRho p₁ ≠ 0) (hδ : ∀ k : Fin 4, bdryDelta p₂ k ≠ 0)
    {κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ κ₁' κ₂' κ₃' κ₄' a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂' : ℝ}
    (hs₁ : BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂)
    (hs₂ : BilinearSysK6 p₁ p₂ κ₁' κ₂' κ₃' κ₄' a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂')
    (hedge : ∀ k : Fin 4,
      quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ k = quadEdgeVec a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂' k)
    (hnc : QuadNonCollinear a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂) :
    κ₁ = κ₁' ∧ κ₂ = κ₂' ∧ κ₃ = κ₃' ∧ κ₄ = κ₄' ∧ a₁ = a₁' ∧ a₂ = a₂' ∧
      b₁ = b₁' ∧ b₂ = b₂' ∧ c₁ = c₁' ∧ c₂ = c₂' ∧ d₁ = d₁' ∧ d₂ = d₂' := by
  have hκeq := bilinearSysK6_kappa_eq hρ hs₁ hs₂; rw [bilinearSysK6_iff] at hs₁ hs₂
  let xy := quadEdgeVec a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂
  have he0 := hedge 0; have he1 := hedge 1; have he2 := hedge 2
  simp only [quadEdgeVec_zero, quadEdgeVec_one, quadEdgeVec_two, Prod.ext_iff] at he0 he1 he2
  have hlin (k : Fin 4) :
      (n : ℝ) * (xy k).2 * (a₁ - a₁') + (m : ℝ) * (xy k).1 * (a₂ - a₂') = 0 := by
    rcases edge_nonzero_of_bdryDelta hn hm (hδ k) (hs₁.1 k) (hs₁.2.2 k) with ⟨_, hx0, hy0⟩
    have hpow0 : (xy k).1 ^ (n - 1) * (xy k).2 ^ (m - 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ hy0)
    let bp := quadBasePoint a₁ a₂ b₁ b₂ d₁ d₂ k
    let bp' := quadBasePoint a₁' a₂' b₁' b₂' d₁' d₂' k
    have hbp : bp.1 - bp'.1 = a₁ - a₁' ∧ bp.2 - bp'.2 = a₂ - a₂' := by
      fin_cases k <;> simp [bp, bp'] <;> constructor <;> linarith
    have hdiff : ((xy k).1 ^ (n - 1) * (xy k).2 ^ (m - 1)) •
        (((n : ℝ) * (bp.1 - bp'.1) * (xy k).2 +
          (m : ℝ) * (bp.2 - bp'.2) * (xy k).1) • tpbRho p₁) = 0 := by
      have hs1k := hs₁.2.1 k; have hs2k := hs₂.2.1 k
      dsimp only at hs1k hs2k; rw [← hedge k] at hs2k
      rw [← sub_eq_zero.mpr (hs1k.trans hs2k.symm)]; simp only [smul_add, smul_smul]; module
    have hcoeff :=
      (smul_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hpow0)).resolve_right hρ
    rw [hbp.1, hbp.2] at hcoeff; linarith
  rcases (quadNonCollinear_iff_exists_det_ne_zero a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂).mp hnc
    with ⟨i, j, hdet⟩
  have hnm : (n : ℝ) ≠ 0 ∧ (m : ℝ) ≠ 0 := ⟨by positivity, by positivity⟩
  have hdet' : ((n : ℝ) * (xy i).2) * ((m : ℝ) * (xy j).1) -
      ((n : ℝ) * (xy j).2) * ((m : ℝ) * (xy i).1) ≠ 0 := fun h ↦
    mul_ne_zero (mul_ne_zero hnm.1 hnm.2) (sub_ne_zero.mpr hdet) (by linear_combination -h)
  rcases cramer_eq_zero (hlin i) (hlin j) hdet' with ⟨ha1', ha2'⟩
  refine ⟨hκeq 0, hκeq 1, hκeq 2, hκeq 3, sub_eq_zero.mp ha1', sub_eq_zero.mp ha2',
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Repaired Lemma 4 (Rank 3): uniqueness of non-collinear `(k6)` solutions (`∀ k, δ_k ≠ 0`). -/
theorem bilinearSysK6_unique_of_rank_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p₁ : Fin (n + 1) → Fin (m + 1) → E} {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E}
    (hli : LinearIndependent ℝ ![tpbRho p₁, tpbRho10 p₁, tpbRho01 p₁])
    (hδ : ∀ k : Fin 4, bdryDelta p₂ k ≠ 0)
    {κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ κ₁' κ₂' κ₃' κ₄' a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂' : ℝ}
    (hs₁ : BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂)
    (hs₂ : BilinearSysK6 p₁ p₂ κ₁' κ₂' κ₃' κ₄' a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂')
    (hnc : QuadNonCollinear a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂) :
    κ₁ = κ₁' ∧ κ₂ = κ₂' ∧ κ₃ = κ₃' ∧ κ₄ = κ₄' ∧ a₁ = a₁' ∧ a₂ = a₂' ∧
      b₁ = b₁' ∧ b₂ = b₂' ∧ c₁ = c₁' ∧ c₂ = c₂' ∧ d₁ = d₁' ∧ d₂ = d₂' :=
  bilinearSysK6_vertices_eq_of_edges_eq hn hm (hli.ne_zero 0) hδ hs₁ hs₂
    (bilinearSysK6_edges_unique_of_rank_three hn hm hli hδ hs₁ hs₂).2.2.2.2 hnc

/-- Repaired Lemma 4 (Rank 3) in `ℝ³` via `bilinearVecMatrix` rank = 3. -/
theorem bilinearSysK6_unique_of_vecMatrix_rank_three {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p₁ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hrank : (bilinearVecMatrix (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)).rank = 3)
    (hδ : ∀ k : Fin 4, bdryDelta p₂ k ≠ 0)
    {κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ κ₁' κ₂' κ₃' κ₄' a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂' : ℝ}
    (hs₁ : BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂)
    (hs₂ : BilinearSysK6 p₁ p₂ κ₁' κ₂' κ₃' κ₄' a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂')
    (hnc : QuadNonCollinear a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂) :
    κ₁ = κ₁' ∧ κ₂ = κ₂' ∧ κ₃ = κ₃' ∧ κ₄ = κ₄' ∧ a₁ = a₁' ∧ a₂ = a₂' ∧
      b₁ = b₁' ∧ b₂ = b₂' ∧ c₁ = c₁' ∧ c₂ = c₂' ∧ d₁ = d₁' ∧ d₂ = d₂' :=
  bilinearSysK6_unique_of_rank_three hn hm
    ((rank_bilinearVecMatrix_eq_three_iff _ _ _).mp hrank) hδ hs₁ hs₂ hnc

/-- Repaired Lemma 4 (Rank 3) in `ℝ³` via `bilinearMatrixM` rank = 3. -/
theorem bilinearSysK6_unique_of_matrix_rank_three {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p₁ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → EuclideanSpace ℝ (Fin 3)}
    (hrank : (bilinearMatrixM n m (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)).rank = 3)
    (hδ : ∀ k : Fin 4, bdryDelta p₂ k ≠ 0)
    {κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ κ₁' κ₂' κ₃' κ₄' a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂' : ℝ}
    (hs₁ : BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂)
    (hs₂ : BilinearSysK6 p₁ p₂ κ₁' κ₂' κ₃' κ₄' a₁' a₂' b₁' b₂' c₁' c₂' d₁' d₂')
    (hnc : QuadNonCollinear a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂) :
    κ₁ = κ₁' ∧ κ₂ = κ₂' ∧ κ₃ = κ₃' ∧ κ₄ = κ₄' ∧ a₁ = a₁' ∧ a₂ = a₂' ∧
      b₁ = b₁' ∧ b₂ = b₂' ∧ c₁ = c₁' ∧ c₂ = c₂' ∧ d₁ = d₁' ∧ d₂ = d₂' := by
  rw [rank_bilinearMatrixM_eq hn hm] at hrank
  exact bilinearSysK6_unique_of_vecMatrix_rank_three hn hm hrank hδ hs₁ hs₂ hnc

end QuadAndRankThree

section RankTwoFiniteness

/-- Set of non-collinear solutions `(κ, (A, B, C, D))` to system `(k6)` for `(p₁, p₂)`. -/
def bilinearK6NonCollinearSols {E : Type*} [AddCommGroup E] [Module ℝ E] {n m : ℕ}
    (p₁ : Fin (n + 1) → Fin (m + 1) → E) (p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E) :
    Set ((ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :=
  { q | BilinearSysK6 p₁ p₂ q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1.1 q.2.1.2
      q.2.2.1.1 q.2.2.1.2 q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2.1 q.2.2.2.2.2 ∧
    QuadNonCollinear q.2.1.1 q.2.1.2 q.2.2.1.1 q.2.2.1.2
      q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2.1 q.2.2.2.2.2 }

/-- Definitional unfolding of `bilinearK6NonCollinearSols`. -/
lemma bilinearK6NonCollinearSols_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n m : ℕ}
    (p₁ : Fin (n + 1) → Fin (m + 1) → E) (p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E) :
    bilinearK6NonCollinearSols p₁ p₂ =
      { q | BilinearSysK6 p₁ p₂ q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1.1 q.2.1.2
          q.2.2.1.1 q.2.2.1.2 q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2.1 q.2.2.2.2.2 ∧
        QuadNonCollinear q.2.1.1 q.2.1.2 q.2.2.1.1 q.2.2.1.2
          q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2.1 q.2.2.2.2.2 } := by rfl

/-- Membership characterization for `bilinearK6NonCollinearSols`. -/
@[simp]
lemma mem_bilinearK6NonCollinearSols_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {n m : ℕ}
    (p₁ : Fin (n + 1) → Fin (m + 1) → E) (p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E)
    (q : (ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :
    q ∈ bilinearK6NonCollinearSols p₁ p₂ ↔
      BilinearSysK6 p₁ p₂ q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1.1 q.2.1.2
        q.2.2.1.1 q.2.2.1.2 q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2.1 q.2.2.2.2.2 ∧
      QuadNonCollinear q.2.1.1 q.2.1.2 q.2.2.1.1 q.2.2.1.2
        q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2.1 q.2.2.2.2.2 := by rfl

/-- Repaired Lemma 4 (Rank 2, functional): `f ρ = 0` and `f ρ10 ≠ 0 ∨ f ρ01 ≠ 0` give `≤ 256`. -/
theorem bilinearSysK6_quadNonCollinear_finite_of_functional {E : Type*} [AddCommGroup E]
    [Module ℝ E] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (p₁ : Fin (n + 1) → Fin (m + 1) → E) (p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E)
    (hρ : tpbRho p₁ ≠ 0) (hδ : ∀ k : Fin 4, bdryDelta p₂ k ≠ 0)
    (f : E →ₗ[ℝ] ℝ) (hfρ : f (tpbRho p₁) = 0)
    (hf10_01 : f (tpbRho10 p₁) ≠ 0 ∨ f (tpbRho01 p₁) ≠ 0) :
    (bilinearK6NonCollinearSols p₁ p₂).Finite ∧ (bilinearK6NonCollinearSols p₁ p₂).ncard ≤ 256 := by
  let Sol := bilinearK6NonCollinearSols p₁ p₂
  by_cases hne : Sol.Nonempty
  · rcases hne with ⟨q₀, hq₀⟩
    let κ₀ : Fin 4 → ℝ := ![q₀.1.1, q₀.1.2.1, q₀.1.2.2.1, q₀.1.2.2.2]
    have hκ_eq (q) (hq : q ∈ Sol) (k : Fin 4) : ![q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2] k = κ₀ k :=
      bilinearSysK6_kappa_eq hρ ((mem_bilinearK6NonCollinearSols_iff _ _ _).mp hq).1
        ((mem_bilinearK6NonCollinearSols_iff _ _ _).mp hq₀).1 k
    have hκ₀_nz (k : Fin 4) : κ₀ k ≠ 0 := fun h0 ↦ hδ k (by
      have h0s := ((mem_bilinearK6NonCollinearSols_iff p₁ p₂ q₀).mp hq₀).1
      rw [(bilinearSysK6_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h0s |>.1 k]
      change κ₀ k • tpbRho p₁ = 0; rw [h0, zero_smul])
    let Eset : Fin 4 → Set (ℝ × ℝ) := fun k ↦
      { xy : ℝ × ℝ | BilinearSysE325 n m (κ₀ k) (κ₀ k * (m : ℝ) * f (tpbRho01 p₁))
        (κ₀ k * (n : ℝ) * f (tpbRho10 p₁)) (f (bdryDelta1 p₂ k)) xy.1 xy.2 }
    have hE_fin (k : Fin 4) : (Eset k).Finite ∧ (Eset k).ncard ≤ 4 :=
      bilinearSysE325_finite_and_ncard_le_four hn hm (hκ₀_nz k) (hf10_01.elim
        (fun h10 ↦ Or.inr (Or.inl (mul_ne_zero (mul_ne_zero (hκ₀_nz k) (by positivity)) h10)))
        (fun h01 ↦ Or.inl (mul_ne_zero (mul_ne_zero (hκ₀_nz k) (by positivity)) h01)))
    let P := Eset 0 ×ˢ (Eset 1 ×ˢ (Eset 2 ×ˢ Eset 3))
    let edgeMap (q : (ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :=
      let xy := quadEdgeVec q.2.1.1 q.2.1.2 q.2.2.1.1 q.2.2.1.2
        q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2.1 q.2.2.2.2.2
      (xy 0, xy 1, xy 2, xy 3)
    have hMaps : ∀ q ∈ Sol, edgeMap q ∈ P := fun q hq ↦ by
      have hsys := (bilinearSysK6_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
        ((mem_bilinearK6NonCollinearSols_iff p₁ p₂ q).mp hq).1
      have hk (k : Fin 4) := bilinearSysE325_of_bdryEq hn hm
        ((hκ_eq q hq k).symm.trans (hsys.2.2 k)) (hsys.2.1 k) f hfρ
      exact ⟨hk 0, hk 1, hk 2, hk 3⟩
    have hInj : Set.InjOn edgeMap Sol := fun q₁ h₁ q₂ h₂ heq ↦ by
      have h1 := (mem_bilinearK6NonCollinearSols_iff p₁ p₂ q₁).mp h₁
      have h2 := (mem_bilinearK6NonCollinearSols_iff p₁ p₂ q₂).mp h₂
      have hedge : ∀ k : Fin 4, quadEdgeVec q₁.2.1.1 q₁.2.1.2 q₁.2.2.1.1 q₁.2.2.1.2
            q₁.2.2.2.1.1 q₁.2.2.2.1.2 q₁.2.2.2.2.1 q₁.2.2.2.2.2 k =
          quadEdgeVec q₂.2.1.1 q₂.2.1.2 q₂.2.2.1.1 q₂.2.2.1.2
            q₂.2.2.2.1.1 q₂.2.2.2.1.2 q₂.2.2.2.2.1 q₂.2.2.2.2.2 k
        | ⟨0, _⟩ => congrArg Prod.fst heq
        | ⟨1, _⟩ => congrArg (fun t ↦ t.2.1) heq
        | ⟨2, _⟩ => congrArg (fun t ↦ t.2.2.1) heq
        | ⟨3, _⟩ => congrArg (fun t ↦ t.2.2.2) heq
      have hve := bilinearSysK6_vertices_eq_of_edges_eq hn hm hρ hδ h1.1 h2.1 hedge h1.2
      simp only [Prod.ext_iff, and_assoc]; exact hve
    have hP_fin := (hE_fin 0).1.prod ((hE_fin 1).1.prod ((hE_fin 2).1.prod (hE_fin 3).1))
    have hP_card : P.ncard ≤ 4 * (4 * (4 * 4)) := by
      dsimp only [P]; rw [Set.ncard_prod, Set.ncard_prod, Set.ncard_prod]
      gcongr <;> exact (hE_fin _).2
    exact ⟨(Set.finite_image_iff hInj).mp (hP_fin.subset (Set.image_subset_iff.mpr hMaps)),
      (Set.ncard_le_ncard_of_injOn edgeMap hMaps hInj hP_fin).trans (hP_card.trans (by norm_num))⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    change Sol.Finite ∧ Sol.ncard ≤ 256; rw [hne]; exact ⟨Set.finite_empty, by simp⟩

/-- Repaired Lemma 4 (Rank 2 in `ℝ³`): `rank = 2`, `ρ ≠ 0`, `∀ k, δ_k ≠ 0` give `≤ 256`. -/
theorem bilinearSysK6_quadNonCollinear_finite_of_rank_two {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (p₁ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
    (p₂ : Fin (n + m + 1) → Fin (n + m + 1) → EuclideanSpace ℝ (Fin 3))
    (hrank : (bilinearVecMatrix (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)).rank = 2)
    (hρ : tpbRho p₁ ≠ 0) (hδ : ∀ k : Fin 4, bdryDelta p₂ k ≠ 0) :
    (bilinearK6NonCollinearSols p₁ p₂).Finite ∧ (bilinearK6NonCollinearSols p₁ p₂).ncard ≤ 256 :=
  have ⟨f, hfρ, hf10_01⟩ := exists_functional_vanishing_rho_of_rank_two hrank hρ
  bilinearSysK6_quadNonCollinear_finite_of_functional hn hm p₁ p₂ hρ hδ f hfρ hf10_01

/-- Repaired Lemma 4 (Rank 2 in `ℝ³`) via `bilinearMatrixM` rank = 2. -/
theorem bilinearSysK6_quadNonCollinear_finite_of_matrix_rank_two {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) (p₁ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
    (p₂ : Fin (n + m + 1) → Fin (n + m + 1) → EuclideanSpace ℝ (Fin 3))
    (hrank : (bilinearMatrixM n m (tpbRho p₁) (tpbRho10 p₁) (tpbRho01 p₁)).rank = 2)
    (hρ : tpbRho p₁ ≠ 0) (hδ : ∀ k : Fin 4, bdryDelta p₂ k ≠ 0) :
    (bilinearK6NonCollinearSols p₁ p₂).Finite ∧ (bilinearK6NonCollinearSols p₁ p₂).ncard ≤ 256 := by
  rw [rank_bilinearMatrixM_eq hn hm] at hrank
  exact bilinearSysK6_quadNonCollinear_finite_of_rank_two hn hm p₁ p₂ hrank hρ hδ

end RankTwoFiniteness

section Theorem3AndAlgorithm2

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Control polygon agreement up to `GridEqUpToSymm` implies `HaveCoincidence`. -/
theorem haveCoincidence_of_gridEq_reparamTPBBilinear {n m : ℕ}
    {p₁ : Fin (n + 1) → Fin (m + 1) → E} {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E}
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ}
    (hgrid : GridEqUpToSymm p₂ (reparamTPBBilinear p₁ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂)) :
    HaveCoincidence p₁ p₂ := by
  obtain ⟨N, M, p, h1, h2⟩ := (haveCoincidence_iff _ _).mp
    (haveCoincidence_of_hasBilinearReparam ((hasBilinearReparam_iff p₁ _).mpr
      ⟨a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂, evalTPB_reparamTPBBilinear _ _ _ _ _ _ _ _ _⟩))
  exact (haveCoincidence_iff _ _).mpr ⟨N, M, p, h1, by rwa [tpbLocus_eq_of_gridEqUpToSymm hgrid]⟩

/-- Theorem 3 (`←`): consistent `(k6)` matching `p₂` up to `GridEqUpToSymm` gives coincidence. -/
theorem haveCoincidence_of_bilinearSysK6_and_gridEq {n m : ℕ}
    {p₁ : Fin (n + 1) → Fin (m + 1) → E} {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E}
    (hcons : ∃ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ,
      BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂)
    (hgrid : ∀ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ,
      BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ →
        GridEqUpToSymm p₂ (reparamTPBBilinear p₁ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂)) :
    HaveCoincidence p₁ p₂ :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, hs⟩ := hcons
  haveCoincidence_of_gridEq_reparamTPBBilinear (hgrid _ _ _ _ _ _ _ _ _ _ _ _ hs)

/-- Control-polygon characterization of `HasBilinearReparam` for `(n, m)` and `(n + m, n + m)`. -/
theorem hasBilinearReparam_iff_exists_reparamTPBBilinear {n m : ℕ}
    (p₁ : Fin (n + 1) → Fin (m + 1) → E) (p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E) :
    HasBilinearReparam p₁ p₂ ↔
      ∃ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ, p₂ = reparamTPBBilinear p₁ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ := by
  rw [hasBilinearReparam_iff]
  exact ⟨fun ⟨a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂, he⟩ ↦ ⟨a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂,
      (evalTPB_eqOn_univ_iff _ _).mp fun s t ↦ by rw [evalTPB_reparamTPBBilinear]; exact he s t⟩,
    fun ⟨a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂, hp⟩ ↦
      ⟨a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂, fun s t ↦ by rw [hp, evalTPB_reparamTPBBilinear]⟩⟩

/-- Theorem 3 characterization of `HasBilinearReparam` via `(k6)` and `reparamTPBBilinear`. -/
theorem hasBilinearReparam_iff_exists_bilinearSysK6 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (p₁ : Fin (n + 1) → Fin (m + 1) → E) (p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E) :
    HasBilinearReparam p₁ p₂ ↔
      ∃ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ,
        BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ ∧
        p₂ = reparamTPBBilinear p₁ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ :=
  ⟨fun h ↦ let ⟨a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂, he⟩ := (hasBilinearReparam_iff _ _).mp h
    ⟨_, _, _, _, a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂, bilinearSysK6_of_bilinearReparam hn hm he,
      (evalTPB_eqOn_univ_iff _ _).mp fun s t ↦ by rw [evalTPB_reparamTPBBilinear]; exact he s t⟩,
   fun ⟨_, _, _, _, a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂, _, hp₂⟩ ↦
     (hasBilinearReparam_iff_exists_reparamTPBBilinear p₁ p₂).mpr
       ⟨a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂, hp₂⟩⟩

/-- Shared parameter domain `G := [0, 1]² ∩ ψ([0, 1]²)` computed in Step 6 of Algorithm 2. -/
def bilinearSharedDomain (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) : Set (ℝ × ℝ) :=
  (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩
    { uv | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t = uv }

/-- Definitional unfolding of `bilinearSharedDomain`. -/
lemma bilinearSharedDomain_def (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    bilinearSharedDomain a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ =
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩
        { uv | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
          bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t = uv } := by rfl

/-- Membership characterization for `bilinearSharedDomain`. -/
@[simp]
lemma mem_bilinearSharedDomain_iff (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) (uv : ℝ × ℝ) :
    uv ∈ bilinearSharedDomain a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ ↔
      uv.1 ∈ Set.Icc (0 : ℝ) 1 ∧ uv.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
          bilinearReparam a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ s t = uv := by
  rw [bilinearSharedDomain_def, Set.mem_inter_iff, Set.mem_prod, and_assoc]; rfl

/-- Output of Algorithm 2 for degree-`(n, m)` and `(n + m, n + m)` TPB surfaces. -/
inductive BilinearAlgOutcome (E : Type*) : Type _ where
  /-- Outcome (i): the surfaces are reported as different. -/
  | different
  /-- Outcome (ii): the surfaces have bilinear coincidence with empty shared parameter domain. -/
  | disjoint
  /-- Outcome (iii): coincident part over `sharedDomain` with image `coincidentSet`. -/
  | coincidentPart (sharedDomain : Set (ℝ × ℝ)) (coincidentSet : Set E)

/-- Procedure of Algorithm 2 (Steps 1–6) testing `(p₁, p₂)` for coincidence. -/
noncomputable def bilinearAlgOutcome {n m : ℕ} (p₁ : Fin (n + 1) → Fin (m + 1) → E)
    (p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E) : BilinearAlgOutcome E := by
  classical
  exact if _ : Collinear ℝ ({0, tpbRho p₁, bdryDelta p₂ 0, bdryDelta p₂ 1,
      bdryDelta p₂ 2, bdryDelta p₂ 3} : Set E) then
    if hsol : ∃ q : (ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        BilinearSysK6 p₁ p₂ q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1.1 q.2.1.2
          q.2.2.1.1 q.2.2.1.2 q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2.1 q.2.2.2.2.2 ∧
        GridEqUpToSymm p₂ (reparamTPBBilinear p₁ q.2.1.1 q.2.1.2 q.2.2.1.1 q.2.2.1.2
          q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2.1 q.2.2.2.2.2) then
      let q := hsol.choose
      let G := bilinearSharedDomain q.2.1.1 q.2.1.2 q.2.2.1.1 q.2.2.1.2
        q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2.1 q.2.2.2.2.2
      if G.Nonempty then .coincidentPart G { x | ∃ uv ∈ G, evalTPB p₁ uv.1 uv.2 = x }
      else .disjoint
    else .different
  else .different

/-- Algorithm 2 soundness: `.coincidentPart G S` implies `HaveCoincidence`, `HaveCoincidentPart`,
nonempty `G` and `S`, and `S ⊆ tpbLocus p₁ ∩ tpbLocus p₂`. -/
theorem bilinearAlg_coincidentPart_sound {n m : ℕ}
    {p₁ : Fin (n + 1) → Fin (m + 1) → E} {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E}
    {G : Set (ℝ × ℝ)} {S : Set E} (hout : bilinearAlgOutcome p₁ p₂ = .coincidentPart G S) :
    HaveCoincidence p₁ p₂ ∧ HaveCoincidentPart p₁ p₂ ∧
      G.Nonempty ∧ S.Nonempty ∧ S ⊆ tpbLocus p₁ ∩ tpbLocus p₂ := by
  classical
  unfold bilinearAlgOutcome at hout; dsimp only at hout
  split_ifs at hout with hcol hsol hG; cases hout
  let q := hsol.choose
  let G' := bilinearSharedDomain q.2.1.1 q.2.1.2 q.2.2.1.1 q.2.2.1.2
    q.2.2.2.1.1 q.2.2.2.1.2 q.2.2.2.2.1 q.2.2.2.2.2
  let S' : Set E := { x | ∃ uv ∈ G', evalTPB p₁ uv.1 uv.2 = x }
  have hsub : S' ⊆ tpbLocus p₁ ∩ tpbLocus p₂ := by
    rintro x ⟨uv, huv, rfl⟩
    rcases (mem_bilinearSharedDomain_iff _ _ _ _ _ _ _ _ uv).mp huv
      with ⟨hu, hv, s, hs, t, ht, huv_eq⟩
    refine ⟨evalTPB_mem_tpbLocus p₁ hu hv, ?_⟩
    rw [tpbLocus_eq_of_gridEqUpToSymm hsol.choose_spec.2, tpbLocus_reparamTPBBilinear]
    exact ⟨s, hs, t, ht, by dsimp only; rw [huv_eq]⟩
  rcases hG with ⟨uv₀, huv₀⟩; have hSne : S'.Nonempty := ⟨_, uv₀, huv₀, rfl⟩
  exact ⟨haveCoincidence_of_gridEq_reparamTPBBilinear hsol.choose_spec.2,
    (haveCoincidentPart_iff p₁ p₂).mpr
      ⟨haveCoincidence_of_gridEq_reparamTPBBilinear hsol.choose_spec.2, hSne.mono hsub⟩,
    ⟨uv₀, huv₀⟩, hSne, hsub⟩

/-- If Algorithm 2 returns `.different` (`1 ≤ n`, `1 ≤ m`), `HasBilinearReparam` fails. -/
theorem not_hasBilinearReparam_of_bilinearAlgOutcome_different {n m : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m) {p₁ : Fin (n + 1) → Fin (m + 1) → E} {p₂ : Fin (n + m + 1) → Fin (n + m + 1) → E}
    (hout : bilinearAlgOutcome p₁ p₂ = .different) : ¬ HasBilinearReparam p₁ p₂ := by
  classical
  intro hbil
  rcases (hasBilinearReparam_iff_exists_bilinearSysK6 hn hm p₁ p₂).mp hbil
    with ⟨κ₁, κ₂, κ₃, κ₄, a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂, hsys, hpoly⟩
  unfold bilinearAlgOutcome at hout; dsimp only at hout; split_ifs at hout with hc hs hg
  · exact absurd ⟨((κ₁, κ₂, κ₃, κ₄), ((a₁, a₂), (b₁, b₂), (c₁, c₂), (d₁, d₂))), hsys,
      hpoly ▸ gridEqUpToSymm_refl p₂⟩ hs
  · exact absurd (collinear_tpbRho_bdryDelta_of_hasBilinearReparam hbil) hc

end Theorem3AndAlgorithm2

end Papers.arxiv_2310_18337
