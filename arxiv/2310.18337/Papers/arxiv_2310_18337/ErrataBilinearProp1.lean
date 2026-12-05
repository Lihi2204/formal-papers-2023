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

public import Papers.arxiv_2310_18337.BilinearAlg

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2.2 Refutations: Lemma 2, Proposition 1(ii), Claim 1, Theorem 3, and Remark 2

Formalizes explicit, irreducible counterexamples and universal refutation theorems under standard
Lean axioms for Subsection 2.2 of Krassimira Vlachkova, *Testing tensor product Bézier surfaces for
coincidence: A comprehensive solution* (`arXiv:2310.18337v1`), reusing `BilinearSysK6` and
`BilinearSysE325`:

1. **Lemma 2 (`lem2`), Proposition 1(ii) (`→`), Theorem 3 (`→`) (lines 182–195, 418–458, 606–613)**:
   deg-`(1, 1)` `(u + u*v, v + u, 0)` and deg-`(2, 2)` `(s + t, (s^2 + 1)*(t^2 + 1), 0)` have
   coincidence yet non-collinear `bdryDelta`, no `HasBilinearReparam`, and inconsistent `(k6)`.
2. **Claim 1 (`c1` / `(e325)`) & `(e126)` (lines 566–586)**: `3` rational roots for odd
   `n + m = 3` (`(3, 4), (12, 2), (4/3, -6)`) and `4` rational roots for `n = m = 2`.
3. **Remark 2 (`rmk2`, lines 712–717)**: deg-`(2, 1)`/`(3, 1)` surfaces with coincidence whose
   `t`-boundary differences are not collinear with `tpbRho p₁`.

## Main declarations

- `Papers.arxiv_2310_18337.SolvesE126`, `Papers.arxiv_2310_18337.solvesE126_iff`.
- `Papers.arxiv_2310_18337.lem2_prop1_ii_thm3_counterexample`,
  `Papers.arxiv_2310_18337.not_lem2_collinear_bdryDelta`,
  `Papers.arxiv_2310_18337.not_prop1_ii_fwd`, `Papers.arxiv_2310_18337.not_thm3_fwd`.
- `Papers.arxiv_2310_18337.claim1_three_rational_roots`,
  `Papers.arxiv_2310_18337.not_claim1_odd_unique_e126`,
  `Papers.arxiv_2310_18337.claim1_four_rational_roots`,
  `Papers.arxiv_2310_18337.not_claim1_at_most_two`.
- `Papers.arxiv_2310_18337.rmk2_deg_nm_counterexample`,
  `Papers.arxiv_2310_18337.not_rmk2_bdryDelta_collinear`.

## Source correspondence

- Proposition 1(ii) (`proposition1`, lines 182–195), Lemma 2 (`lem2`, lines 418–458), `(k6)`
  (lines 480–498), Claim 1 (`c1` / `(e325)`, lines 566–576), `(e126)` (lines 583–585),
  Theorem 3 (`thm3`, lines 606–613), and Remark 2 (`rmk2`, lines 712–717).

## Formalization Notes

- Refutes Lemma 2, Proposition 1(ii) (`→`), Claim 1, `(e126)` odd-degree uniqueness, Theorem 3
  (`→`), and Remark 2 under full standing axioms.
-/

public section

namespace Papers.arxiv_2310_18337

open Finset

section SystemE126

/-- Polynomial equation `(e126)` (line 583). -/
def SolvesE126 (n m : ℕ) (α β C κ₁ x : ℝ) : Prop :=
  x ^ n * (α * x) ^ m = κ₁ * (C * x - β) ^ m

/-- Definitional unfolding of `SolvesE126`. -/
lemma solvesE126_def :
    SolvesE126 = fun n m α β C κ₁ x ↦ x ^ n * (α * x) ^ m = κ₁ * (C * x - β) ^ m := by rfl

/-- Characterization of `SolvesE126`. -/
@[simp]
lemma solvesE126_iff (n m : ℕ) (α β C κ₁ x : ℝ) :
    SolvesE126 n m α β C κ₁ x ↔ x ^ n * (α * x) ^ m = κ₁ * (C * x - β) ^ m := by rfl

end SystemE126

section PrivateHelpers

private def coordProj (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ where
  toFun v := v k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma coordProj_apply (k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    coordProj k v = v k := rfl

private lemma ne_zero_of_coord_ne_zero {v : EuclideanSpace ℝ (Fin 3)} {i : Fin 3}
    (h : coordProj i v ≠ 0) : v ≠ 0 := by
  intro hv; rw [hv, map_zero] at h; exact h rfl

private lemma sum_fin2 (f : Fin (1 + 1) → ℝ) :
    (∑ i : Fin (1 + 1), f i) = f 0 + f 1 := Fin.sum_univ_two f
private lemma sum_fin3 (f : Fin (2 + 1) → ℝ) :
    (∑ i : Fin (2 + 1), f i) = f 0 + f 1 + f 2 := Fin.sum_univ_three f
private lemma sum_fin4 (f : Fin (3 + 1) → ℝ) :
    (∑ i : Fin (3 + 1), f i) = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

private lemma evalCurve_monomialToTPB_col {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (j : Fin (m + 1)) (u : ℝ) :
    Bezier.evalCurve n (fun i ↦ monomialToTPB w i j) u =
      ∑ k : Fin (n + 1), (u ^ k.1) •
        ∑ l : Fin (m + 1), ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) • w k l := by
  rw [Bezier.evalCurve_def]; simp_rw [monomialToTPB_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  rw [pow_eq_sum_bernstein n k.1 (Nat.lt_succ_iff.mp k.isLt) u, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma curveMonomialCoeff_monomialToTPB_col {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (j : Fin (m + 1)) (k : Fin (n + 1)) :
    curveMonomialCoeff (fun i ↦ monomialToTPB w i j) k =
      ∑ l : Fin (m + 1), ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) • w k l := by
  let d : Fin (n + 1) → E := fun k ↦
    curveMonomialCoeff (fun i ↦ monomialToTPB w i j) k -
      ∑ l : Fin (m + 1), ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) • w k l
  exact sub_eq_zero.mp (eq_zero_of_sum_pow_eq_zero_forall d (fun u ↦ by
    simp only [d, smul_sub, Finset.sum_sub_distrib, ← evalCurve_eq_sum_monomial,
      evalCurve_monomialToTPB_col, sub_self]) k)

private lemma curveDelta_monomialToTPB_col {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (j : Fin (m + 1)) :
    curveDelta (fun i ↦ monomialToTPB w i j) =
      ∑ l : Fin (m + 1), ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) •
        w ⟨n, Nat.lt_succ_self n⟩ l := by
  rw [← curveMonomialCoeff_last, curveMonomialCoeff_monomialToTPB_col]

private lemma evalCurve_monomialToTPB_row {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (i : Fin (n + 1)) (v : ℝ) :
    Bezier.evalCurve m (fun j ↦ monomialToTPB w i j) v =
      ∑ l : Fin (m + 1), (v ^ l.1) •
        ∑ k : Fin (n + 1), ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) • w k l := by
  rw [Bezier.evalCurve_def]; simp_rw [monomialToTPB_def, Finset.smul_sum, smul_smul]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  rw [pow_eq_sum_bernstein m l.1 (Nat.lt_succ_iff.mp l.isLt) v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma curveMonomialCoeff_monomialToTPB_row {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (i : Fin (n + 1)) (l : Fin (m + 1)) :
    curveMonomialCoeff (fun j ↦ monomialToTPB w i j) l =
      ∑ k : Fin (n + 1), ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) • w k l := by
  let d : Fin (m + 1) → E := fun l ↦
    curveMonomialCoeff (fun j ↦ monomialToTPB w i j) l -
      ∑ k : Fin (n + 1), ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) • w k l
  exact sub_eq_zero.mp (eq_zero_of_sum_pow_eq_zero_forall d (fun v ↦ by
    simp only [d, smul_sub, Finset.sum_sub_distrib, ← evalCurve_eq_sum_monomial,
      evalCurve_monomialToTPB_row, sub_self]) l)

private lemma curveDelta_monomialToTPB_row {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (i : Fin (n + 1)) :
    curveDelta (fun j ↦ monomialToTPB w i j) =
      ∑ k : Fin (n + 1), ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) •
        w k ⟨m, Nat.lt_succ_self m⟩ := by
  rw [← curveMonomialCoeff_last, curveMonomialCoeff_monomialToTPB_row]

private lemma tpbMonomialCoeff_monomialToTPB {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) (k : Fin (n + 1)) (l : Fin (m + 1)) :
    tpbMonomialCoeff (monomialToTPB w) k l = w k l :=
  monomial_coeffs_unique (tpbMonomialCoeff (monomialToTPB w)) w (fun s t ↦ by
    rw [← evalTPB_eq_sum_monomial, evalTPB_monomialToTPB]) k l

private lemma tpbRho_monomialToTPB {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n m : ℕ} (w : Fin (n + 1) → Fin (m + 1) → E) :
    tpbRho (monomialToTPB w) = w ⟨n, Nat.lt_succ_self n⟩ ⟨m, Nat.lt_succ_self m⟩ := by
  rw [← tpbMonomialCoeff_last_last, tpbMonomialCoeff_monomialToTPB]

private lemma coord_curveMonomialCoeff_col {n m : ℕ}
    (w : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
    (j : Fin (m + 1)) (k : Fin (n + 1)) (idx : Fin 3) :
    curveMonomialCoeff (fun i ↦ monomialToTPB w i j) k idx =
      ∑ l : Fin (m + 1), ((j.1.choose l.1 : ℝ) / (m.choose l.1 : ℝ)) * w k l idx := by
  change coordProj idx (curveMonomialCoeff (fun i ↦ monomialToTPB w i j) k) = _
  rw [curveMonomialCoeff_monomialToTPB_col]
  simp only [map_sum, map_smul, smul_eq_mul, coordProj_apply]

private lemma coord_curveMonomialCoeff_row {n m : ℕ}
    (w : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
    (i : Fin (n + 1)) (l : Fin (m + 1)) (idx : Fin 3) :
    curveMonomialCoeff (fun j ↦ monomialToTPB w i j) l idx =
      ∑ k : Fin (n + 1), ((i.1.choose k.1 : ℝ) / (n.choose k.1 : ℝ)) * w k l idx := by
  change coordProj idx (curveMonomialCoeff (fun j ↦ monomialToTPB w i j) l) = _
  rw [curveMonomialCoeff_monomialToTPB_row]
  simp only [map_sum, map_smul, smul_eq_mul, coordProj_apply]

private lemma sum_zero_choose {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : ℕ) (f : Fin (N + 1) → E) :
    (∑ l : Fin (N + 1), (((0 : ℕ).choose l.1 : ℝ) / (N.choose l.1 : ℝ)) • f l) = f 0 := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)]
  · simp
  · intro l _ hl; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero (fun h ↦ hl (Fin.ext h)))]

private lemma sum_self_choose {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : ℕ) (f : Fin (N + 1) → E) :
    (∑ l : Fin (N + 1), ((N.choose l.1 : ℝ) / (N.choose l.1 : ℝ)) • f l) =
      ∑ l : Fin (N + 1), f l :=
  Finset.sum_congr rfl fun l _ ↦ by simp [(Nat.choose_pos (Nat.lt_succ_iff.mp l.isLt)).ne']

private lemma bdryDelta_monomialToTPB_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (w : Fin (N + 1) → Fin (N + 1) → E) :
    bdryDelta (monomialToTPB w) 0 = w ⟨N, Nat.lt_succ_self N⟩ 0 := by
  rw [bdryDelta_zero, curveDelta_monomialToTPB_col]; exact sum_zero_choose N _

private lemma bdryDelta_monomialToTPB_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (w : Fin (N + 1) → Fin (N + 1) → E) :
    bdryDelta (monomialToTPB w) 1 = w 0 ⟨N, Nat.lt_succ_self N⟩ := by
  rw [bdryDelta_one, curveDelta_monomialToTPB_row]; exact sum_zero_choose N _

private lemma bdryDelta_monomialToTPB_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (w : Fin (N + 1) → Fin (N + 1) → E) :
    bdryDelta (monomialToTPB w) 2 = ∑ l : Fin (N + 1), w ⟨N, Nat.lt_succ_self N⟩ l := by
  rw [bdryDelta_two, curveDelta_monomialToTPB_col]; exact sum_self_choose N _

private lemma bdryDelta_monomialToTPB_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (w : Fin (N + 1) → Fin (N + 1) → E) :
    bdryDelta (monomialToTPB w) 3 = ∑ k : Fin (N + 1), w k ⟨N, Nat.lt_succ_self N⟩ := by
  rw [bdryDelta_three, curveDelta_monomialToTPB_row]; exact sum_self_choose N _

private lemma haveCoincidence_of_maps {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n₁ m₁ n₂ m₂ n m : ℕ}
    (p₁ : Fin (n₁ + 1) → Fin (m₁ + 1) → E) (p₂ : Fin (n₂ + 1) → Fin (m₂ + 1) → E)
    (p : Fin (n + 1) → Fin (m + 1) → E)
    (f₁ g₁ : ℝ → ℝ → ℝ) (hf₁ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      f₁ u v ∈ Set.Icc (0 : ℝ) 1 ∧ g₁ u v ∈ Set.Icc (0 : ℝ) 1 ∧
        evalTPB p (f₁ u v) (g₁ u v) = evalTPB p₁ u v)
    (f₂ g₂ : ℝ → ℝ → ℝ) (hf₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f₂ s t ∈ Set.Icc (0 : ℝ) 1 ∧ g₂ s t ∈ Set.Icc (0 : ℝ) 1 ∧
        evalTPB p (f₂ s t) (g₂ s t) = evalTPB p₂ s t) :
    HaveCoincidence p₁ p₂ := by
  rw [haveCoincidence_iff]; refine ⟨n, m, p, ?_, ?_⟩
  · intro x hx; rw [mem_tpbLocus_iff] at hx ⊢; rcases hx with ⟨u, hu, v, hv, rfl⟩
    obtain ⟨hf, hg, heq⟩ := hf₁ u hu v hv; exact ⟨f₁ u v, hf, g₁ u v, hg, heq⟩
  · intro x hx; rw [mem_tpbLocus_iff] at hx ⊢; rcases hx with ⟨s, hs, t, ht, rfl⟩
    obtain ⟨hf, hg, heq⟩ := hf₂ s hs t ht; exact ⟨f₂ s t, hf, g₂ s t, hg, heq⟩

private lemma isIrreducibleCurve_deg1_of_coord {c : Fin 2 → EuclideanSpace ℝ (Fin 3)}
    (idx : Fin 3) (hidx : coordProj idx (curveMonomialCoeff c 1) ≠ 0) :
    IsIrreducibleCurve c := by
  have hdelta : curveDelta c ≠ 0 := by
    intro h0; rw [← curveMonomialCoeff_last] at h0
    have h0' : curveMonomialCoeff c 1 = 0 := h0; rw [h0', map_zero] at hidx; exact hidx rfl
  exact isIrreducibleCurve_of_coord_deg_one (le_refl 1) c hdelta
    ⟨coordProj idx, hidx, fun ⟨k, _⟩ hk ↦ by dsimp only at hk; omega⟩

private lemma isIrreducibleCurve_deg2_of_coord_deg1 {c : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (idxΔ idx1 : Fin 3) (hdelta : coordProj idxΔ (curveDelta c) ≠ 0)
    (hf1 : coordProj idx1 (curveMonomialCoeff c 1) ≠ 0)
    (hf2 : coordProj idx1 (curveMonomialCoeff c 2) = 0) :
    IsIrreducibleCurve c :=
  isIrreducibleCurve_of_coord_deg_one (by decide) c (ne_zero_of_coord_ne_zero hdelta)
    ⟨coordProj idx1, hf1, fun k hk ↦ by fin_cases k <;> [simp at hk; simp at hk; exact hf2]⟩

private lemma natDegree_coordSum_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n d : ℕ} (c : Fin (n + 1) → E) (f : E →ₗ[ℝ] ℝ)
    (hd : d < n + 1) (hnz : f (curveMonomialCoeff c ⟨d, hd⟩) ≠ 0)
    (hgt : ∀ k : Fin (n + 1), d < k.1 → f (curveMonomialCoeff c k) = 0) :
    (∑ i : Fin (n + 1),
      Polynomial.C (f (curveMonomialCoeff c i)) * Polynomial.X ^ i.1).natDegree = d := by
  have hcoeff : ∀ k : ℕ,
      (∑ i : Fin (n + 1),
        Polynomial.C (f (curveMonomialCoeff c i)) * Polynomial.X ^ i.1).coeff k =
        if h : k < n + 1 then f (curveMonomialCoeff c ⟨k, h⟩) else 0 := fun k ↦ by
    change (Polynomial.lcoeff ℝ k) (∑ i : Fin (n + 1), _) = _; rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨k, h⟩]
      · simp
      · intro i _ hik; simp [show k ≠ i.1 from fun hv ↦ hik (Fin.ext hv.symm)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · exact Finset.sum_eq_zero fun i _ ↦ by simp [show k ≠ i.1 from by have := i.isLt; omega]
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · rw [hcoeff]; split_ifs with hlt <;> [exact hgt ⟨k, hlt⟩ hk; rfl]
  · apply Polynomial.le_natDegree_of_ne_zero; rw [hcoeff]; simpa [hd] using hnz

private lemma isIrreducibleCurve_of_deg_pred_top {n : ℕ} (h2 : 2 ≤ n)
    (c : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (f₁ f₂ : Fin 3) (hcop : Nat.Coprime (n - 1) n)
    (h1nz : coordProj f₁ (curveMonomialCoeff c ⟨n - 1, by omega⟩) ≠ 0)
    (h1top : coordProj f₁ (curveDelta c) = 0)
    (h2nz : coordProj f₂ (curveDelta c) ≠ 0) :
    IsIrreducibleCurve c := by
  refine isIrreducibleCurve_of_coprime_coord_deg (by omega) c (ne_zero_of_coord_ne_zero h2nz)
    ⟨coordProj f₁, coordProj f₂, ?_⟩
  have hdeg1 : (∑ i : Fin (n + 1), Polynomial.C (coordProj f₁ (curveMonomialCoeff c i)) *
      Polynomial.X ^ i.1).natDegree = n - 1 := by
    refine natDegree_coordSum_eq c (coordProj f₁) (by omega) h1nz fun k hk ↦ ?_
    have hkn : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; have := k.isLt; omega)
    rw [hkn, curveMonomialCoeff_last]; exact h1top
  have hdeg2 : (∑ i : Fin (n + 1), Polynomial.C (coordProj f₂ (curveMonomialCoeff c i)) *
      Polynomial.X ^ i.1).natDegree = n := by
    refine natDegree_coordSum_eq c (coordProj f₂) (Nat.lt_succ_self n) ?_ fun k hk ↦ ?_
    · rw [curveMonomialCoeff_last]; exact h2nz
    · exact absurd hk (by have := k.isLt; omega)
  rw [hdeg1, hdeg2]; exact ⟨by omega, by omega, hcop⟩

private lemma isIrreducibleTPB_deg1_deg1_coord1
    (w : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3)) (c1 r1 : Fin 3)
    (hc : ∀ j : Fin 2, coordProj c1 (curveMonomialCoeff (fun i ↦ monomialToTPB w i j) 1) ≠ 0)
    (hr : ∀ i : Fin 2, coordProj r1 (curveMonomialCoeff (fun j ↦ monomialToTPB w i j) 1) ≠ 0) :
    IsIrreducibleTPB (monomialToTPB w) :=
  (isIrreducibleTPB_iff _).mpr
    ⟨fun j ↦ isIrreducibleCurve_deg1_of_coord c1 (hc j),
     fun i ↦ isIrreducibleCurve_deg1_of_coord r1 (hr i)⟩

private lemma isIrreducibleTPB_deg2_deg2_coord1
    (w : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)) (cΔc c1c cΔr c1r : Fin 3)
    (hcΔ : ∀ j : Fin 3, coordProj cΔc (curveDelta (fun i ↦ monomialToTPB w i j)) ≠ 0)
    (hc1 : ∀ j : Fin 3, coordProj c1c (curveMonomialCoeff (fun i ↦ monomialToTPB w i j) 1) ≠ 0)
    (hc2 : ∀ j : Fin 3, coordProj c1c (curveMonomialCoeff (fun i ↦ monomialToTPB w i j) 2) = 0)
    (hrΔ : ∀ i : Fin 3, coordProj cΔr (curveDelta (fun j ↦ monomialToTPB w i j)) ≠ 0)
    (hr1 : ∀ i : Fin 3, coordProj c1r (curveMonomialCoeff (fun j ↦ monomialToTPB w i j) 1) ≠ 0)
    (hr2 : ∀ i : Fin 3, coordProj c1r (curveMonomialCoeff (fun j ↦ monomialToTPB w i j) 2) = 0) :
    IsIrreducibleTPB (monomialToTPB w) :=
  (isIrreducibleTPB_iff _).mpr
    ⟨fun j ↦ isIrreducibleCurve_deg2_of_coord_deg1 cΔc c1c (hcΔ j) (hc1 j) (hc2 j),
     fun i ↦ isIrreducibleCurve_deg2_of_coord_deg1 cΔr c1r (hrΔ i) (hr1 i) (hr2 i)⟩

private lemma not_collinear_zero_pair {u v : EuclideanSpace ℝ (Fin 3)} {a b : Fin 3}
    (h : u a * v b ≠ u b * v a) :
    ¬ Collinear ℝ ({0, u, v} : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hcol
  rcases (collinear_iff_of_mem (by simp : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ({0, u, v} :
      Set (EuclideanSpace ℝ (Fin 3))))).mp hcol with ⟨w, hw⟩
  rcases hw u (by simp) with ⟨r₁, rfl⟩; rcases hw v (by simp) with ⟨r₂, rfl⟩
  apply h; simp only [vadd_eq_add, add_zero, PiLp.smul_apply, smul_eq_mul]; ring

end PrivateHelpers

section Prop1iiLemma2Theorem3

private def wProp1iiA : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 1, 0 => pt3 1 1 0 | 0, 1 => pt3 0 1 0 | 1, 1 => pt3 1 0 0 | _, _ => 0

private def wProp1iiB : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0, 0 => pt3 0 1 0 | 0, 1 => pt3 1 0 0 | 0, 2 => pt3 0 1 0
  | 1, 0 => pt3 1 0 0 | 2, 0 => pt3 0 1 0 | 2, 2 => pt3 0 1 0 | _, _ => 0

private def wProp1iiShared : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 1, 0 => pt3 4 0 0 | 0, 1 => pt3 0 4 0 | _, _ => 0

private lemma evalTPB_prop1iiA (u v : ℝ) :
    evalTPB (monomialToTPB wProp1iiA) u v = pt3 (u + u * v) (v + u) 0 := by
  rw [evalTPB_monomialToTPB]; ext k; fin_cases k <;> simp [Fin.sum_univ_two, wProp1iiA]

private lemma evalTPB_prop1iiB (s t : ℝ) :
    evalTPB (monomialToTPB wProp1iiB) s t = pt3 (s + t) ((s ^ 2 + 1) * (t ^ 2 + 1)) 0 := by
  rw [evalTPB_monomialToTPB]
  ext k; fin_cases k <;> simp [Fin.sum_univ_three, wProp1iiB] <;> ring

private lemma evalTPB_prop1iiShared (a b : ℝ) :
    evalTPB (monomialToTPB wProp1iiShared) a b = pt3 (4 * a) (4 * b) 0 := by
  rw [evalTPB_monomialToTPB]
  ext k; fin_cases k <;> simp [Fin.sum_univ_two, wProp1iiShared] <;> ring

private lemma isIrreducibleTPB_prop1iiA : IsIrreducibleTPB (monomialToTPB wProp1iiA) := by
  refine isIrreducibleTPB_deg1_deg1_coord1 wProp1iiA 0 1 ?_ ?_ <;> intro k <;> fin_cases k <;>
    simp only [coord_curveMonomialCoeff_col, coord_curveMonomialCoeff_row, coordProj_apply,
      sum_fin2] <;> norm_num [wProp1iiA]

private lemma isIrreducibleTPB_prop1iiB : IsIrreducibleTPB (monomialToTPB wProp1iiB) := by
  refine isIrreducibleTPB_deg2_deg2_coord1 wProp1iiB 1 0 1 0 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intro k <;> fin_cases k <;>
    simp only [coordProj_apply, ← curveMonomialCoeff_last, coord_curveMonomialCoeff_col,
      coord_curveMonomialCoeff_row, sum_fin3] <;> norm_num [wProp1iiB]

private lemma haveCoincidence_prop1ii :
    HaveCoincidence (monomialToTPB wProp1iiA) (monomialToTPB wProp1iiB) := by
  refine haveCoincidence_of_maps _ _ (monomialToTPB wProp1iiShared)
    (fun u v ↦ (u + u * v) / 4) (fun u v ↦ (v + u) / 4) (fun u hu v hv ↦ ?_)
    (fun s t ↦ (s + t) / 4) (fun s t ↦ (s ^ 2 + 1) * (t ^ 2 + 1) / 4) (fun s hs t ht ↦ ?_)
  · refine ⟨⟨by nlinarith [hu.1, hu.2, hv.1, hv.2], by nlinarith [hu.1, hu.2, hv.1, hv.2]⟩,
      ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩, ?_⟩
    rw [evalTPB_prop1iiShared, evalTPB_prop1iiA]; ring_nf
  · have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    refine ⟨⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩,
      ⟨by nlinarith [sq_nonneg s, sq_nonneg t], by nlinarith⟩, ?_⟩
    rw [evalTPB_prop1iiShared, evalTPB_prop1iiB]; ring_nf

/-- Counterexample refuting Lemma 2 (`lem2`), Proposition 1(ii) (`→`), and Theorem 3 (`→`)
simultaneously: irreducible degree-`(1, 1)` `S₁(u, v) = (u + u*v, v + u, 0)` and irreducible
degree-`(2, 2)` `S₂(s, t) = (s + t, (s^2 + 1)*(t^2 + 1), 0)` have coincidence via
`S(a, b) = (4a, 4b, 0)` and nonzero `tpbRho p₁` and `bdryDelta p₂ k`, yet all four
`bdryDelta p₂ k` are non-collinear with `tpbRho p₁`, no bilinear reparameterization exists, and
system `(k6)` (`BilinearSysK6`) is inconsistent. -/
theorem lem2_prop1_ii_thm3_counterexample :
    ∃ (p₁ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3))
      (p₂ : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3)),
      IsIrreducibleTPB p₁ ∧ IsIrreducibleTPB p₂ ∧
        tpbRho p₁ ≠ 0 ∧ (∀ k : Fin 4, bdryDelta p₂ k ≠ 0) ∧ HaveCoincidence p₁ p₂ ∧
        (∀ k : Fin 4,
          ¬ Collinear ℝ ({0, tpbRho p₁, bdryDelta p₂ k} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
        ¬ HasBilinearReparam p₁ p₂ ∧
        ¬ ∃ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ,
          BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ := by
  let p₁ := monomialToTPB wProp1iiA
  let p₂ := monomialToTPB wProp1iiB
  have hρ : tpbRho p₁ = pt3 1 0 0 := by dsimp only [p₁]; rw [tpbRho_monomialToTPB]; rfl
  have hnotcol : ∀ k : Fin 4,
      ¬ Collinear ℝ ({0, tpbRho p₁, bdryDelta p₂ k} : Set (EuclideanSpace ℝ (Fin 3))) := fun k ↦ by
    refine not_collinear_zero_pair (a := 0) (b := 1) ?_
    rw [hρ, pt3_zero, pt3_one]; dsimp only [p₂]; fin_cases k <;> dsimp
    · rw [bdryDelta_monomialToTPB_zero]; norm_num [wProp1iiB]
    · rw [bdryDelta_monomialToTPB_one]; norm_num [wProp1iiB]
    · rw [bdryDelta_monomialToTPB_two, Fin.sum_univ_three]; norm_num [wProp1iiB]
    · rw [bdryDelta_monomialToTPB_three, Fin.sum_univ_three]; norm_num [wProp1iiB]
  have hnotbilin : ¬ HasBilinearReparam p₁ p₂ := by
    rw [hasBilinearReparam_iff]; rintro ⟨a₁, a₂, b₁, b₂, c₁, c₂, d₁, d₂, heq⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (heq 0 0)
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (heq 1 0)
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (heq 2 0)
    simp only [p₁, p₂, evalTPB_prop1iiB, evalTPB_prop1iiA, bilinearReparam_apply] at h0 h1 h2
    norm_num at h0 h1 h2; linarith
  have hnotk6 : ¬ ∃ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ,
      BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ := by
    rintro ⟨κ₁, κ₂, κ₃, κ₄, _, _, _, _, _, _, _, _, h⟩
    rw [bilinearSysK6_iff] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (h.1 0)
    dsimp only [p₂] at h0; rw [hρ, bdryDelta_monomialToTPB_zero] at h0; norm_num [wProp1iiB] at h0
  refine ⟨p₁, p₂, isIrreducibleTPB_prop1iiA, isIrreducibleTPB_prop1iiB,
    ne_zero_of_coord_ne_zero (i := 0) (by rw [hρ]; norm_num),
    fun k ↦ isIrreducibleTPB_prop1iiB.bdryDelta_ne_zero k,
    haveCoincidence_prop1ii, hnotcol, hnotbilin, hnotk6⟩

/-- Universal refutation of Lemma 2 (`lem2`, lines 418–420) under all standing hypotheses. -/
theorem not_lem2_collinear_bdryDelta :
    ¬ (∀ (n m : ℕ) (p₁ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
      (p₂ : Fin (n + m + 1) → Fin (n + m + 1) → EuclideanSpace ℝ (Fin 3)),
      1 ≤ n → 1 ≤ m → IsIrreducibleTPB p₁ → IsIrreducibleTPB p₂ →
      tpbRho p₁ ≠ 0 → (∀ k : Fin 4, bdryDelta p₂ k ≠ 0) → HaveCoincidence p₁ p₂ →
      ∀ k : Fin 4,
        Collinear ℝ ({0, tpbRho p₁, bdryDelta p₂ k} : Set (EuclideanSpace ℝ (Fin 3)))) := by
  intro h; rcases lem2_prop1_ii_thm3_counterexample with ⟨p₁, p₂, hi1, hi2, hρ, hδ, hco, hnc, _⟩
  exact hnc 0 (h 1 1 p₁ p₂ (le_refl 1) (le_refl 1) hi1 hi2 hρ hδ hco 0)

/-- Universal refutation of Proposition 1(ii) (`→`, lines 182–195) under all standing hypotheses. -/
theorem not_prop1_ii_fwd :
    ¬ (∀ (n m : ℕ) (p₁ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
      (p₂ : Fin (n + m + 1) → Fin (n + m + 1) → EuclideanSpace ℝ (Fin 3)),
      1 ≤ n → 1 ≤ m → IsIrreducibleTPB p₁ → IsIrreducibleTPB p₂ →
      tpbRho p₁ ≠ 0 → (∀ k : Fin 4, bdryDelta p₂ k ≠ 0) → HaveCoincidence p₁ p₂ →
      HasBilinearReparam p₁ p₂) := by
  intro h; rcases lem2_prop1_ii_thm3_counterexample with ⟨p₁, p₂, hi1, hi2, hρ, hδ, hco, _, hnb, _⟩
  exact hnb (h 1 1 p₁ p₂ (le_refl 1) (le_refl 1) hi1 hi2 hρ hδ hco)

/-- Universal refutation of Theorem 3 (`→`, lines 606–613): `HaveCoincidence` does not imply that
system `(k6)` (`BilinearSysK6`) is consistent. -/
theorem not_thm3_fwd :
    ¬ (∀ (n m : ℕ) (p₁ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
      (p₂ : Fin (n + m + 1) → Fin (n + m + 1) → EuclideanSpace ℝ (Fin 3)),
      1 ≤ n → 1 ≤ m → IsIrreducibleTPB p₁ → IsIrreducibleTPB p₂ →
      tpbRho p₁ ≠ 0 → (∀ k : Fin 4, bdryDelta p₂ k ≠ 0) → HaveCoincidence p₁ p₂ →
      ∃ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ,
        BilinearSysK6 p₁ p₂ κ₁ κ₂ κ₃ κ₄ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂) := by
  intro h; rcases lem2_prop1_ii_thm3_counterexample with ⟨p₁, p₂, hi1, hi2, hρ, hδ, hco, _, _, hnk⟩
  exact hnk (h 1 1 p₁ p₂ (le_refl 1) (le_refl 1) hi1 hi2 hρ hδ hco)

end Prop1iiLemma2Theorem3

section Claim1AndE126

/-- Counterexample with odd `n + m = 3` (`n = 1, m = 2, α = 1, β = 1, C = 7/12, κ₁ = 48`):
system `(e325)` (`BilinearSysE325`) and equation `(e126)` each have three distinct rational
solutions. -/
theorem claim1_three_rational_roots :
    Odd (1 + 2 : ℕ) ∧ (1 : ℝ) ≠ 0 ∧ (7 / 12 : ℝ) ≠ 0 ∧ (48 : ℝ) ≠ 0 ∧
      BilinearSysE325 1 2 48 1 1 (7 / 12) 3 4 ∧
      BilinearSysE325 1 2 48 1 1 (7 / 12) 12 2 ∧
      BilinearSysE325 1 2 48 1 1 (7 / 12) (4 / 3) (-6) ∧
      SolvesE126 1 2 1 1 (7 / 12) 48 3 ∧ SolvesE126 1 2 1 1 (7 / 12) 48 12 ∧
      SolvesE126 1 2 1 1 (7 / 12) 48 (4 / 3) := by
  refine ⟨⟨1, rfl⟩, one_ne_zero, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [bilinearSysE325_iff, solvesE126_iff]; try constructor
  all_goals norm_num

/-- Universal refutation of line 585 (uniqueness of `(e126)` when `n + m` is odd). -/
theorem not_claim1_odd_unique_e126 :
    ¬ (∀ (n m : ℕ) (α β C κ₁ : ℝ),
      1 ≤ n → 1 ≤ m → Odd (n + m) → α ≠ 0 → β ≠ 0 → C ≠ 0 → κ₁ ≠ 0 →
      ∀ x₁ x₂ : ℝ, SolvesE126 n m α β C κ₁ x₁ → SolvesE126 n m α β C κ₁ x₂ → x₁ = x₂) := by
  intro h; rcases claim1_three_rational_roots with ⟨hodd, h1, hC, hκ, _, _, _, he1, he2, _⟩
  have hEq := h 1 2 1 1 (7 / 12) 48 (le_refl 1) (by decide) hodd h1 h1 hC hκ 3 12 he1 he2
  norm_num at hEq

/-- Counterexample with `n = 2, m = 2, α = 1, β = 1, C = 1, κ₁ = 625/36`: system `(e325)`
(`BilinearSysE325`) and equation `(e126)` each have four distinct rational solutions. -/
theorem claim1_four_rational_roots :
    (1 : ℝ) ≠ 0 ∧ (625 / 36 : ℝ) ≠ 0 ∧
      BilinearSysE325 2 2 (625 / 36) 1 1 1 (5 / 2) (5 / 3) ∧
      BilinearSysE325 2 2 (625 / 36) 1 1 1 (5 / 3) (5 / 2) ∧
      BilinearSysE325 2 2 (625 / 36) 1 1 1 (5 / 6) (-5) ∧
      BilinearSysE325 2 2 (625 / 36) 1 1 1 (-5) (5 / 6) ∧
      SolvesE126 2 2 1 1 1 (625 / 36) (5 / 2) ∧ SolvesE126 2 2 1 1 1 (625 / 36) (5 / 3) ∧
      SolvesE126 2 2 1 1 1 (625 / 36) (5 / 6) ∧ SolvesE126 2 2 1 1 1 (625 / 36) (-5) := by
  refine ⟨one_ne_zero, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [bilinearSysE325_iff, solvesE126_iff]; try constructor
  all_goals norm_num

/-- Universal refutation of Claim 1 (`c1`, lines 574–576: at most two real solutions to `(e325)`),
holding both in general (`4` solutions) and even when `n + m` is odd (`3` solutions). -/
theorem not_claim1_at_most_two :
    ¬ (∀ (n m : ℕ) (κ α β C : ℝ),
      1 ≤ n → 1 ≤ m → α ≠ 0 → β ≠ 0 → C ≠ 0 → κ ≠ 0 →
      ∃ s₁ s₂ : ℝ × ℝ, ∀ x y : ℝ, BilinearSysE325 n m κ α β C x y →
        (x, y) = s₁ ∨ (x, y) = s₂) := by
  intro h
  rcases h 2 2 (625 / 36) 1 1 1 (by decide) (by decide)
    one_ne_zero one_ne_zero one_ne_zero (by norm_num) with ⟨s₁, s₂, hs⟩
  rcases claim1_four_rational_roots with ⟨_, _, h1, h2, h3, _, _⟩
  rcases hs (5 / 2) (5 / 3) h1 with h1 | h1 <;> rcases hs (5 / 3) (5 / 2) h2 with h2 | h2 <;>
    rcases hs (5 / 6) (-5) h3 with h3 | h3
  all_goals first
    | exact absurd (h1.trans h2.symm) (by norm_num)
    | exact absurd (h1.trans h3.symm) (by norm_num)
    | exact absurd (h2.trans h3.symm) (by norm_num)

end Claim1AndE126

section Remark2

private def wRmk2A : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 1, 0 => pt3 1 0 0 | 0, 1 => pt3 1 0 1 | 2, 0 => pt3 0 1 0 | 2, 1 => pt3 0 0 1 | _, _ => 0

private noncomputable def wRmk2B : Fin 4 → Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 0, 1 => pt3 1 0 1 | 1, 0 => pt3 (3 / 2) 0 (1 / 2) | 1, 1 => pt3 1 0 1
  | 2, 0 => pt3 0 1 0 | 2, 1 => pt3 0 0 1 | 3, 0 => pt3 0 0 (1 / 2)
  | 3, 1 => pt3 0 0 1 | _, _ => 0

private lemma evalTPB_rmk2A (u v : ℝ) :
    evalTPB (monomialToTPB wRmk2A) u v = pt3 (u + v) (u ^ 2) (u ^ 2 * v + v) := by
  rw [evalTPB_monomialToTPB]
  ext k; fin_cases k <;> simp [Fin.sum_univ_three, Fin.sum_univ_two, wRmk2A] <;> ring

private lemma evalTPB_rmk2B (s t : ℝ) :
    evalTPB (monomialToTPB wRmk2B) s t =
      evalTPB (monomialToTPB wRmk2A) s (t + s * t + s / 2) := by
  rw [evalTPB_monomialToTPB, evalTPB_rmk2A]
  ext k; fin_cases k <;> simp [Fin.sum_univ_four, Fin.sum_univ_two, wRmk2B] <;> ring

private lemma isIrreducibleTPB_rmk2A : IsIrreducibleTPB (monomialToTPB wRmk2A) := by
  rw [isIrreducibleTPB_iff]; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> refine isIrreducibleCurve_deg2_of_coord_deg1 1 0 ?_ ?_ ?_ <;>
      simp only [coordProj_apply, ← curveMonomialCoeff_last, coord_curveMonomialCoeff_col,
        sum_fin2] <;> norm_num [wRmk2A]
  · fin_cases i <;> refine isIrreducibleCurve_deg1_of_coord 0 ?_ <;>
      simp only [coord_curveMonomialCoeff_row, coordProj_apply, sum_fin3] <;> norm_num [wRmk2A]

private lemma isIrreducibleTPB_rmk2B : IsIrreducibleTPB (monomialToTPB wRmk2B) := by
  rw [isIrreducibleTPB_iff]; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;>
      refine isIrreducibleCurve_of_deg_pred_top (n := 3) (by decide) _ 1 2 (by decide) ?_ ?_ ?_ <;>
      simp only [coordProj_apply, ← curveMonomialCoeff_last, coord_curveMonomialCoeff_col,
        sum_fin2] <;> norm_num [wRmk2B]
  · fin_cases i <;> refine isIrreducibleCurve_deg1_of_coord 0 ?_ <;>
      simp only [coord_curveMonomialCoeff_row, coordProj_apply, sum_fin4] <;> norm_num [wRmk2B]

private lemma haveCoincidence_rmk2 :
    HaveCoincidence (monomialToTPB wRmk2A) (monomialToTPB wRmk2B) :=
  haveCoincidence_of_mixedNMReparam ⟨0, 1, 0, 1 / 2, 5 / 2, 1, fun s t ↦ by
    rw [evalTPB_rmk2B]; congr 1 <;> ring⟩

/-- Counterexample to Remark 2 (`rmk2`, lines 712–717): degree-`(2, 1)` `S₁(u, v) = (u + v, u^2,
u^2*v + v)` and degree-`(3, 1)` `S₂(s, t) = S₁(s, t + s*t + s/2)` are irreducible and have
coincidence with `tpbRho p₁ ≠ 0`, yet the `t`-boundary top differences `curveDelta (fun j ↦ p₂ 0 j)`
and `curveDelta (fun j ↦ p₂ 3 j)` are not collinear with `tpbRho p₁`. -/
theorem rmk2_deg_nm_counterexample :
    ∃ (p₁ : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 3))
      (p₂ : Fin 4 → Fin 2 → EuclideanSpace ℝ (Fin 3)),
      IsIrreducibleTPB p₁ ∧ IsIrreducibleTPB p₂ ∧ tpbRho p₁ ≠ 0 ∧ HaveCoincidence p₁ p₂ ∧
        curveDelta (fun j ↦ p₂ 0 j) ≠ 0 ∧ curveDelta (fun j ↦ p₂ 3 j) ≠ 0 ∧
        ¬ Collinear ℝ ({0, tpbRho p₁, curveDelta (fun j ↦ p₂ 0 j)} :
          Set (EuclideanSpace ℝ (Fin 3))) ∧
        ¬ Collinear ℝ ({0, tpbRho p₁, curveDelta (fun j ↦ p₂ 3 j)} :
          Set (EuclideanSpace ℝ (Fin 3))) := by
  let p₁ := monomialToTPB wRmk2A
  let p₂ := monomialToTPB wRmk2B
  have hρ : tpbRho p₁ = pt3 0 0 1 := by dsimp only [p₁]; rw [tpbRho_monomialToTPB]; rfl
  have hd0 : curveDelta (fun j ↦ p₂ 0 j) = pt3 1 0 1 := by
    dsimp only [p₂]; rw [curveDelta_monomialToTPB_row, Fin.sum_univ_four]
    ext k; fin_cases k <;> simp [wRmk2B]
  have hd3 : curveDelta (fun j ↦ p₂ 3 j) = pt3 2 0 4 := by
    dsimp only [p₂]; rw [curveDelta_monomialToTPB_row, Fin.sum_univ_four]
    ext k; fin_cases k <;> simp [wRmk2B] <;> norm_num
  refine ⟨p₁, p₂, isIrreducibleTPB_rmk2A, isIrreducibleTPB_rmk2B,
    ne_zero_of_coord_ne_zero (i := 2) (by rw [hρ]; norm_num), haveCoincidence_rmk2,
    ne_zero_of_coord_ne_zero (i := 0) (by rw [hd0]; norm_num),
    ne_zero_of_coord_ne_zero (i := 0) (by rw [hd3]; norm_num),
    not_collinear_zero_pair (a := 2) (b := 0) (by rw [hρ, hd0]; norm_num),
    not_collinear_zero_pair (a := 2) (b := 0) (by rw [hρ, hd3]; norm_num)⟩

/-- Universal refutation of Remark 2 (`rmk2`, lines 712–717): for degrees `(n, m)` and
`(n + m, m)` with `HaveCoincidence`, the `t`-boundary top differences of `p₂` need not be
collinear with `tpbRho p₁`. -/
theorem not_rmk2_bdryDelta_collinear :
    ¬ (∀ (n m : ℕ) (p₁ : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
      (p₂ : Fin (n + m + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 3)),
      1 ≤ n → 1 ≤ m → IsIrreducibleTPB p₁ → IsIrreducibleTPB p₂ →
      tpbRho p₁ ≠ 0 → HaveCoincidence p₁ p₂ →
      Collinear ℝ ({0, tpbRho p₁, curveDelta (fun j ↦ p₂ 0 j)} :
        Set (EuclideanSpace ℝ (Fin 3))) ∧
      Collinear ℝ ({0, tpbRho p₁, curveDelta (fun j ↦ p₂ ⟨n + m, Nat.lt_succ_self _⟩ j)} :
        Set (EuclideanSpace ℝ (Fin 3)))) := by
  intro h; rcases rmk2_deg_nm_counterexample with ⟨p₁, p₂, hi1, hi2, hρ, hco, _, _, hnc0, _⟩
  exact hnc0 (h 2 1 p₁ p₂ (by decide) (le_refl 1) hi1 hi2 hρ hco).1

end Remark2

end Papers.arxiv_2310_18337
