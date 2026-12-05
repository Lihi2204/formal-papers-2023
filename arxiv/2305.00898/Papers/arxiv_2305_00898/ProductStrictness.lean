module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. P. Duggal, "On strict isometric and
   strict symmetric commuting $d$-tuples of Banach space operators", arXiv:2305.00898,
   https://arxiv.org/abs/2305.00898. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00898.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Strictness of Products for $m$-Isometric and $m$-Symmetric Operator Tuples

This module formalizes the first part of Section 3 (Lemma 3.1, Remark 3.2, Theorem 3.3, and
Theorem 3.4) of B. P. Duggal, *"On strict isometric and strict symmetric commuting $d$-tuples
of Banach space operators"* (`arXiv:2305.00898`).

## Main declarations

- `Papers.arxiv_2305_00898.eq_zero_of_sum_tmul_eq_zero_of_linearIndependent` and
  `Papers.arxiv_2305_00898.eq_zero_of_sum_tmul_eq_zero_of_linearIndependent_right`: tensor
  product linear independence cancellation lemmas.
- `Papers.arxiv_2305_00898.linearIndependent_elemOp_add_isoDelta`,
  `Papers.arxiv_2305_00898.linearIndependent_elemOp_sub_isoDelta`,
  `Papers.arxiv_2305_00898.linearIndependent_tupleLeftMul_symDelta`,
  `Papers.arxiv_2305_00898.linearIndependent_tupleRightMul_symDelta`,
  `Papers.arxiv_2305_00898.linearIndependent_tupleRightMul_sub_symDelta`: algebraic linear
  independence results for Lemma 3.1 and Theorem 3.4.
- `Papers.arxiv_2305_00898.isoDelta_tupleProd_eq_sum`,
  `Papers.arxiv_2305_00898.isoDelta_tupleTensor_eq_sum`,
  `Papers.arxiv_2305_00898.isoDelta_tupleTensor_eq_sum_right`,
  `Papers.arxiv_2305_00898.symDelta_tupleTensor_eq_sum_left`,
  `Papers.arxiv_2305_00898.symDelta_tupleTensor_eq_sum_right`: binomial decompositions for
  product and tensor-product operator tuples.
- `Papers.arxiv_2305_00898.lemma_3_1_i_add`, `Papers.arxiv_2305_00898.lemma_3_1_i_sub`,
  `Papers.arxiv_2305_00898.lemma_3_1_ii_left`, `Papers.arxiv_2305_00898.lemma_3_1_ii_right`,
  `Papers.arxiv_2305_00898.remark_3_2`: Banach space specializations of Lemma 3.1 and
  Remark 3.2.
- `Papers.arxiv_2305_00898.theorem_3_3_i_of_ii_iii`,
  `Papers.arxiv_2305_00898.theorem_3_3_iii_of_i_strict_ii`,
  `Papers.arxiv_2305_00898.theorem_3_3_ii_of_i_strict_iii`,
  `Papers.arxiv_2305_00898.theorem_3_3_counterexample_non_strict`: forward direction, sharp
  strictness repair, and infinite-dimensional counterexample to the literal non-strict statement
  of Theorem 3.3.
- `Papers.arxiv_2305_00898.theorem_3_4_i_of_ii_iii`,
  `Papers.arxiv_2305_00898.theorem_3_4_iii_of_i_strict_ii`,
  `Papers.arxiv_2305_00898.theorem_3_4_ii_of_i_strict_iii`,
  `Papers.arxiv_2305_00898.theorem_3_4_counterexample_non_strict`: forward direction, sharp
  strictness repair, and infinite-dimensional counterexample to the literal non-strict statement
  of Theorem 3.4.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2305_00898

open scoped TensorProduct ENNReal
open Finset

/-! ### Tensor-Product Linear-Independence Cancellation Lemmas -/

section TensorLinearIndependence

/-- If `{x_i}` is linearly independent over `ℂ` and `∑ i, x_i ⊗ₜ y_i = 0`, then `y_i = 0` for
every index `i`. -/
lemma eq_zero_of_sum_tmul_eq_zero_of_linearIndependent
    {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {ι : Type*} [Fintype ι] {x : ι → M} {y : ι → N}
    (hx : LinearIndependent ℂ x) (hsum : ∑ i : ι, x i ⊗ₜ[ℂ] y i = 0) :
    ∀ i : ι, y i = 0 := by
  classical
  intro k
  let coord : (ι →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.lapply k
  let f₀ : Submodule.span ℂ (Set.range x) →ₗ[ℂ] ℂ := coord.comp hx.repr
  obtain ⟨φ, hφ⟩ := f₀.exists_extend
  have hφx : ∀ i : ι, φ (x i) = if i = k then 1 else 0 := by
    intro i
    have hmem : x i ∈ Submodule.span ℂ (Set.range x) := Submodule.subset_span ⟨i, rfl⟩
    have h1 : φ (x i) = f₀ ⟨x i, hmem⟩ := by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hφ ⟨x i, hmem⟩
    rw [h1]
    change (hx.repr ⟨x i, hmem⟩) k = _
    rw [hx.repr_eq_single i ⟨x i, hmem⟩ rfl, Finsupp.single_apply]
  let ψ : (M ⊗[ℂ] N) →ₗ[ℂ] N :=
    (TensorProduct.lid ℂ N).toLinearMap.comp (TensorProduct.map φ LinearMap.id)
  have hψ0 : ψ (∑ i : ι, x i ⊗ₜ[ℂ] y i) = 0 := by
    rw [hsum, map_zero]
  rw [map_sum] at hψ0
  have hterm : ∀ i : ι, ψ (x i ⊗ₜ[ℂ] y i) = if i = k then y k else 0 := by
    intro i
    simp only [ψ, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, hφx]
    split_ifs with hik
    · subst hik; simp
    · simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hψ0
  exact hψ0

/-- Symmetric version: if `{y_i}` is linearly independent over `ℂ` and `∑ i, x_i ⊗ₜ y_i = 0`,
then `x_i = 0` for every index `i`. -/
lemma eq_zero_of_sum_tmul_eq_zero_of_linearIndependent_right
    {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {ι : Type*} [Fintype ι] {x : ι → M} {y : ι → N}
    (hy : LinearIndependent ℂ y) (hsum : ∑ i : ι, x i ⊗ₜ[ℂ] y i = 0) :
    ∀ i : ι, x i = 0 := by
  have hsum' : ∑ i : ι, y i ⊗ₜ[ℂ] x i = 0 := by
    have h := congrArg (TensorProduct.comm ℂ M N) hsum
    simpa [map_sum] using h
  exact eq_zero_of_sum_tmul_eq_zero_of_linearIndependent hy hsum'

end TensorLinearIndependence

/-! ### Algebraic Core of Lemma 3.1 and Remark 3.2 -/

section AlgebraicLemma31

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

private lemma linearIndependent_elemOp_pow_isoDelta {d m : ℕ} {A B : Fin d → 𝒜}
    (hstrict : IsStrictMIsometric m A B) (e : ℕ → ℕ) :
    LinearIndependent ℂ (fun r : Fin m => ((elemOp A B) ^ (e r.1)) (isoDelta A B r.1 1)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨hm_pos, hm_zero, hm_prev⟩ := (isStrictMIsometric_iff m A B).mp hstrict
  have hm_succ : (m - 1) + 1 = m := by omega
  have hfix : ∀ n : ℕ, ((elemOp A B) ^ n) (isoDelta A B (m - 1) 1) = isoDelta A B (m - 1) 1 := by
    intro n
    exact elemOp_pow_isoDelta_eq (hm_succ.symm ▸ hm_zero) n
  have hall : ∀ k : ℕ, ∀ hk : k < m, g ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have happ : isoDelta A B (m - 1 - k)
          (∑ r : Fin m, g r • ((elemOp A B) ^ (e r.1)) (isoDelta A B r.1 1)) = 0 := by
        rw [hg, map_zero]
      rw [map_sum] at happ
      have hsingle :
          ∑ r : Fin m, isoDelta A B (m - 1 - k)
            (g r • ((elemOp A B) ^ (e r.1)) (isoDelta A B r.1 1)) =
            g ⟨k, hk⟩ • isoDelta A B (m - 1) 1 := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · rw [map_smul]
          have hcomm : Commute (isoDelta A B (m - 1 - k)) ((elemOp A B) ^ (e k)) :=
            (commute_elemOp_isoDelta A B (m - 1 - k)).symm.pow_right (e k)
          have hstep : isoDelta A B (m - 1 - k) (((elemOp A B) ^ (e k)) (isoDelta A B k 1)) =
              ((elemOp A B) ^ (e k)) (isoDelta A B (m - 1) 1) := by
            change (isoDelta A B (m - 1 - k) * (elemOp A B) ^ (e k)) (isoDelta A B k 1) = _
            rw [hcomm.eq, mul_apply_eq_comp]
            congr 1
            rw [← mul_apply_eq_comp, ← isoDelta_add]
            have hadd : m - 1 - k + k = m - 1 := by omega
            rw [hadd]
          rw [hstep, hfix]
        · intro r _ hrne
          have hne : r.1 ≠ k := fun h => hrne (Fin.ext h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hgr : g r = 0 := ih r.1 hlt r.2
            rw [hgr, zero_smul, map_zero]
          · rw [map_smul]
            have hcomm : Commute (isoDelta A B (m - 1 - k)) ((elemOp A B) ^ (e r.1)) :=
              (commute_elemOp_isoDelta A B (m - 1 - k)).symm.pow_right (e r.1)
            have hstep :
                isoDelta A B (m - 1 - k) (((elemOp A B) ^ (e r.1)) (isoDelta A B r.1 1)) =
                  ((elemOp A B) ^ (e r.1)) (isoDelta A B (m - 1 - k + r.1) 1) := by
              change (isoDelta A B (m - 1 - k) * (elemOp A B) ^ (e r.1)) (isoDelta A B r.1 1) = _
              rw [hcomm.eq, mul_apply_eq_comp]
              congr 1
              rw [← mul_apply_eq_comp, ← isoDelta_add]
            have hzero : isoDelta A B (m - 1 - k + r.1) 1 = 0 :=
              isoDelta_eq_zero_of_le hm_zero (by omega)
            rw [hstep, hzero, map_zero, smul_zero]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      rw [hsingle] at happ
      exact (smul_eq_zero.mp happ).resolve_right hm_prev
  intro r
  exact hall r.1 r.2

/-- Algebraic core of Lemma 3.1(i) (plus sign): if `(A, B)` is strict `m`-isometric, then
`{E_{A,B}^{t+r} Δ_{A,B}^r(1)}_{r=0}^{m-1}` is linearly independent over `ℂ`. -/
lemma linearIndependent_elemOp_add_isoDelta {d m t : ℕ} {A B : Fin d → 𝒜}
    (hstrict : IsStrictMIsometric m A B) (_ht : m - 1 ≤ t) :
    LinearIndependent ℂ (fun r : Fin m => ((elemOp A B) ^ (t + r.1)) (isoDelta A B r.1 1)) :=
  linearIndependent_elemOp_pow_isoDelta hstrict (fun r => t + r)

/-- Algebraic core of Lemma 3.1(i) (minus sign): if `(A, B)` is strict `m`-isometric and
`m - 1 ≤ t`, then `{E_{A,B}^{t-r} Δ_{A,B}^r(1)}_{r=0}^{m-1}` is linearly independent over `ℂ`. -/
lemma linearIndependent_elemOp_sub_isoDelta {d m t : ℕ} {A B : Fin d → 𝒜}
    (hstrict : IsStrictMIsometric m A B) (_ht : m - 1 ≤ t) :
    LinearIndependent ℂ (fun r : Fin m => ((elemOp A B) ^ (t - r.1)) (isoDelta A B r.1 1)) :=
  linearIndependent_elemOp_pow_isoDelta hstrict (fun r => t - r)

private lemma linearIndependent_tupleLeftMul_pow_symDelta {d m : ℕ} {A B : Fin d → 𝒜}
    (hstrict : IsStrictMSymmetric m A B) (e : ℕ → ℕ)
    (hne : ∀ k < m, ((tupleLeftMul A) ^ (e k)) (symDelta A B (m - 1) 1) ≠ 0) :
    LinearIndependent ℂ (fun r : Fin m => ((tupleLeftMul A) ^ (e r.1)) (symDelta A B r.1 1)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨_, hm_zero, _⟩ := (isStrictMSymmetric_iff m A B).mp hstrict
  have hall : ∀ k : ℕ, ∀ hk : k < m, g ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have happ : symDelta A B (m - 1 - k)
          (∑ r : Fin m, g r • ((tupleLeftMul A) ^ (e r.1)) (symDelta A B r.1 1)) = 0 := by
        rw [hg, map_zero]
      rw [map_sum] at happ
      have hsingle :
          ∑ r : Fin m, symDelta A B (m - 1 - k)
            (g r • ((tupleLeftMul A) ^ (e r.1)) (symDelta A B r.1 1)) =
            g ⟨k, hk⟩ • ((tupleLeftMul A) ^ (e k)) (symDelta A B (m - 1) 1) := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · rw [map_smul]
          have hcomm : Commute (symDelta A B (m - 1 - k)) ((tupleLeftMul A) ^ (e k)) :=
            (commute_tupleLeftMul_symDelta A B (m - 1 - k)).symm.pow_right (e k)
          have hstep :
              symDelta A B (m - 1 - k) (((tupleLeftMul A) ^ (e k)) (symDelta A B k 1)) =
                ((tupleLeftMul A) ^ (e k)) (symDelta A B (m - 1) 1) := by
            change (symDelta A B (m - 1 - k) * (tupleLeftMul A) ^ (e k)) (symDelta A B k 1) = _
            rw [hcomm.eq, mul_apply_eq_comp]
            congr 1
            rw [← mul_apply_eq_comp, ← symDelta_add]
            have hadd : m - 1 - k + k = m - 1 := by omega
            rw [hadd]
          rw [hstep]
        · intro r _ hrne
          have hne_rk : r.1 ≠ k := fun h => hrne (Fin.ext h)
          rcases lt_or_gt_of_ne hne_rk with hlt | hgt
          · have hgr : g r = 0 := ih r.1 hlt r.2
            rw [hgr, zero_smul, map_zero]
          · rw [map_smul]
            have hcomm : Commute (symDelta A B (m - 1 - k)) ((tupleLeftMul A) ^ (e r.1)) :=
              (commute_tupleLeftMul_symDelta A B (m - 1 - k)).symm.pow_right (e r.1)
            have hstep :
                symDelta A B (m - 1 - k) (((tupleLeftMul A) ^ (e r.1)) (symDelta A B r.1 1)) =
                  ((tupleLeftMul A) ^ (e r.1)) (symDelta A B (m - 1 - k + r.1) 1) := by
              change
                (symDelta A B (m - 1 - k) * (tupleLeftMul A) ^ (e r.1)) (symDelta A B r.1 1) = _
              rw [hcomm.eq, mul_apply_eq_comp]
              congr 1
              rw [← mul_apply_eq_comp, ← symDelta_add]
            have hzero : symDelta A B (m - 1 - k + r.1) 1 = 0 :=
              symDelta_eq_zero_of_le hm_zero (by omega)
            rw [hstep, hzero, map_zero, smul_zero]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      rw [hsingle] at happ
      exact (smul_eq_zero.mp happ).resolve_right (hne k hk)
  intro r
  exact hall r.1 r.2

private lemma linearIndependent_tupleRightMul_pow_symDelta {d m : ℕ} {A B : Fin d → 𝒜}
    (hstrict : IsStrictMSymmetric m A B) (e : ℕ → ℕ)
    (hne : ∀ k < m, ((tupleLeftMul A) ^ (e k)) (symDelta A B (m - 1) 1) ≠ 0) :
    LinearIndependent ℂ (fun r : Fin m => ((tupleRightMul B) ^ (e r.1)) (symDelta A B r.1 1)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨hm_pos, hm_zero, _⟩ := (isStrictMSymmetric_iff m A B).mp hstrict
  have hm_succ : (m - 1) + 1 = m := by omega
  have hshift : ∀ n : ℕ,
      ((tupleRightMul B) ^ n) (symDelta A B (m - 1) 1) =
        ((tupleLeftMul A) ^ n) (symDelta A B (m - 1) 1) := by
    intro n
    exact (tupleLeftMul_pow_symDelta_eq_tupleRightMul_pow (hm_succ.symm ▸ hm_zero) n).symm
  have hall : ∀ k : ℕ, ∀ hk : k < m, g ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have happ : symDelta A B (m - 1 - k)
          (∑ r : Fin m, g r • ((tupleRightMul B) ^ (e r.1)) (symDelta A B r.1 1)) = 0 := by
        rw [hg, map_zero]
      rw [map_sum] at happ
      have hsingle :
          ∑ r : Fin m, symDelta A B (m - 1 - k)
            (g r • ((tupleRightMul B) ^ (e r.1)) (symDelta A B r.1 1)) =
            g ⟨k, hk⟩ • ((tupleLeftMul A) ^ (e k)) (symDelta A B (m - 1) 1) := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · rw [map_smul]
          have hcomm : Commute (symDelta A B (m - 1 - k)) ((tupleRightMul B) ^ (e k)) :=
            (commute_tupleRightMul_symDelta A B (m - 1 - k)).symm.pow_right (e k)
          have hstep :
              symDelta A B (m - 1 - k) (((tupleRightMul B) ^ (e k)) (symDelta A B k 1)) =
                ((tupleRightMul B) ^ (e k)) (symDelta A B (m - 1) 1) := by
            change (symDelta A B (m - 1 - k) * (tupleRightMul B) ^ (e k)) (symDelta A B k 1) = _
            rw [hcomm.eq, mul_apply_eq_comp]
            congr 1
            rw [← mul_apply_eq_comp, ← symDelta_add]
            have hadd : m - 1 - k + k = m - 1 := by omega
            rw [hadd]
          rw [hstep, hshift]
        · intro r _ hrne
          have hne_rk : r.1 ≠ k := fun h => hrne (Fin.ext h)
          rcases lt_or_gt_of_ne hne_rk with hlt | hgt
          · have hgr : g r = 0 := ih r.1 hlt r.2
            rw [hgr, zero_smul, map_zero]
          · rw [map_smul]
            have hcomm : Commute (symDelta A B (m - 1 - k)) ((tupleRightMul B) ^ (e r.1)) :=
              (commute_tupleRightMul_symDelta A B (m - 1 - k)).symm.pow_right (e r.1)
            have hstep :
                symDelta A B (m - 1 - k) (((tupleRightMul B) ^ (e r.1)) (symDelta A B r.1 1)) =
                  ((tupleRightMul B) ^ (e r.1)) (symDelta A B (m - 1 - k + r.1) 1) := by
              change
                (symDelta A B (m - 1 - k) * (tupleRightMul B) ^ (e r.1)) (symDelta A B r.1 1) = _
              rw [hcomm.eq, mul_apply_eq_comp]
              congr 1
              rw [← mul_apply_eq_comp, ← symDelta_add]
            have hzero : symDelta A B (m - 1 - k + r.1) 1 = 0 :=
              symDelta_eq_zero_of_le hm_zero (by omega)
            rw [hstep, hzero, map_zero, smul_zero]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      rw [hsingle] at happ
      exact (smul_eq_zero.mp happ).resolve_right (hne k hk)
  intro r
  exact hall r.1 r.2

private lemma tupleLeftMul_pow_ne_zero_of_top {d m : ℕ} {A B : Fin d → 𝒜}
    (htop : ((tupleLeftMul A) ^ (m - 1)) (symDelta A B (m - 1) 1) ≠ 0) :
    ∀ k < m, ((tupleLeftMul A) ^ k) (symDelta A B (m - 1) 1) ≠ 0 := by
  intro k hk hzero
  apply htop
  have hadd : m - 1 - k + k = m - 1 := by omega
  calc ((tupleLeftMul A) ^ (m - 1)) (symDelta A B (m - 1) 1)
      = ((tupleLeftMul A) ^ (m - 1 - k + k)) (symDelta A B (m - 1) 1) := by rw [hadd]
    _ = ((tupleLeftMul A) ^ (m - 1 - k)) (((tupleLeftMul A) ^ k) (symDelta A B (m - 1) 1)) := by
        rw [pow_add, mul_apply_eq_comp]
    _ = 0 := by rw [hzero, map_zero]

/-- Algebraic core of Lemma 3.1(ii) (left multiplication): if `(A, B)` is strict `m`-symmetric
and `L_A^{m-1} δ_{A,B}^{m-1}(1) ≠ 0`, then `{L_A^r δ_{A,B}^r(1)}_{r=0}^{m-1}` is linearly
independent over `ℂ`. -/
lemma linearIndependent_tupleLeftMul_symDelta {d m : ℕ} {A B : Fin d → 𝒜}
    (hstrict : IsStrictMSymmetric m A B)
    (htop : ((tupleLeftMul A) ^ (m - 1)) (symDelta A B (m - 1) 1) ≠ 0) :
    LinearIndependent ℂ (fun r : Fin m => ((tupleLeftMul A) ^ r.1) (symDelta A B r.1 1)) :=
  linearIndependent_tupleLeftMul_pow_symDelta hstrict id (tupleLeftMul_pow_ne_zero_of_top htop)

/-- Algebraic core of Lemma 3.1(ii) (right multiplication): if `(A, B)` is strict `m`-symmetric
and `L_A^{m-1} δ_{A,B}^{m-1}(1) ≠ 0`, then `{R_B^r δ_{A,B}^r(1)}_{r=0}^{m-1}` is linearly
independent over `ℂ`. -/
lemma linearIndependent_tupleRightMul_symDelta {d m : ℕ} {A B : Fin d → 𝒜}
    (hstrict : IsStrictMSymmetric m A B)
    (htop : ((tupleLeftMul A) ^ (m - 1)) (symDelta A B (m - 1) 1) ≠ 0) :
    LinearIndependent ℂ (fun r : Fin m => ((tupleRightMul B) ^ r.1) (symDelta A B r.1 1)) :=
  linearIndependent_tupleRightMul_pow_symDelta hstrict id (tupleLeftMul_pow_ne_zero_of_top htop)

/-- Shifted right-multiplication linear independence used in Theorem 3.4: if `(A, B)` is strict
`t`-symmetric, `A` is left invertible, and `t - 1 ≤ m`, then
`{R_B^{m - r} δ_{A,B}^r(1)}_{r=0}^{t-1}` is linearly independent over `ℂ`. -/
lemma linearIndependent_tupleRightMul_sub_symDelta {d t m : ℕ} {A B : Fin d → 𝒜}
    (hstrict : IsStrictMSymmetric t A B) (hleft : IsTupleLeftInvertible A) (_hm : t - 1 ≤ m) :
    LinearIndependent ℂ
      (fun r : Fin t => ((tupleRightMul B) ^ (m - r.1)) (symDelta A B r.1 1)) := by
  refine linearIndependent_tupleRightMul_pow_symDelta hstrict (fun r => m - r) ?_
  intro k _ hzero
  apply ((isStrictMSymmetric_iff t A B).mp hstrict).2.2
  have hinj := hleft.tupleLeftMul_pow_injective (m - k)
  exact hinj (by rw [hzero, map_zero])

/-- Algebraic core of Remark 3.2: if `(A, B)` is strict `m`-symmetric and `A` is left invertible,
then `L_A^{m-1} δ_{A,B}^{m-1}(1) ≠ 0`. -/
lemma tupleLeftMul_pow_symDelta_ne_zero {d m : ℕ} {A B : Fin d → 𝒜}
    (hstrict : IsStrictMSymmetric m A B) (hleft : IsTupleLeftInvertible A) :
    ((tupleLeftMul A) ^ (m - 1)) (symDelta A B (m - 1) 1) ≠ 0 := by
  intro hzero
  apply ((isStrictMSymmetric_iff m A B).mp hstrict).2.2
  exact hleft.tupleLeftMul_pow_injective (m - 1) (by rw [hzero, map_zero])

end AlgebraicLemma31

/-! ### Binomial Decomposition Lemmas for Product and Tensor-Product Tuples -/

section BinomialDecompositions

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

/-- Binomial decomposition of `Δ_{A₁A₂, B₁B₂}^m(X)` when `[A₁, A₂] = 0` and `[B₁, B₂] = 0`. -/
lemma isoDelta_tupleProd_eq_sum {d : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂) (m : ℕ) (X : 𝒜) :
    isoDelta (tupleProd A₁ A₂) (tupleProd B₁ B₂) m X =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℕ) •
          (((elemOp A₁ B₁) ^ (m - j) * isoDelta A₂ B₂ (m - j) * isoDelta A₁ B₁ j) X) := by
  have hstep : isoStep (tupleProd A₁ A₂) (tupleProd B₁ B₂) =
      isoStep A₁ B₁ + elemOp A₁ B₁ * isoStep A₂ B₂ := by
    ext Y
    simp only [isoStep_apply, elemOp_tupleProd hB, LinearMap.add_apply, mul_apply_eq_comp,
      map_sub]
    abel
  have hEcomm : Commute (elemOp A₁ B₁) (elemOp A₂ B₂) := commute_elemOp hA hB
  have hE1S2 : Commute (elemOp A₁ B₁) (isoStep A₂ B₂) := by
    rw [isoStep_def]
    exact (Commute.one_right _).sub_right hEcomm
  have hS1E1 : Commute (isoStep A₁ B₁) (elemOp A₁ B₁) := by
    rw [isoStep_def]
    exact (Commute.one_left _).sub_left (Commute.refl _)
  have hS1S2 : Commute (isoStep A₁ B₁) (isoStep A₂ B₂) := by
    rw [isoStep_def, isoStep_def]
    exact ((Commute.one_left _).sub_left (Commute.one_right _)).sub_right
      ((Commute.one_left _).sub_left hEcomm)
  have hcomm : Commute (isoStep A₁ B₁) (elemOp A₁ B₁ * isoStep A₂ B₂) :=
    hS1E1.mul_right hS1S2
  have hpow : isoDelta (tupleProd A₁ A₂) (tupleProd B₁ B₂) m =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℕ) •
          ((elemOp A₁ B₁) ^ (m - j) * isoDelta A₂ B₂ (m - j) * isoDelta A₁ B₁ j) := by
    rw [isoDelta_eq_isoStep_pow, hstep, hcomm.add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmulpow : (elemOp A₁ B₁ * isoStep A₂ B₂) ^ (m - j) =
        (elemOp A₁ B₁) ^ (m - j) * isoDelta A₂ B₂ (m - j) := by
      rw [hE1S2.mul_pow (m - j), ← isoDelta_eq_isoStep_pow]
    have hcomm_j : Commute (isoDelta A₁ B₁ j)
        ((elemOp A₁ B₁) ^ (m - j) * isoDelta A₂ B₂ (m - j)) := by
      rw [isoDelta_eq_isoStep_pow, isoDelta_eq_isoStep_pow]
      have h1 : Commute ((isoStep A₁ B₁) ^ j) ((elemOp A₁ B₁) ^ (m - j)) :=
        (hS1E1.pow_left j).pow_right (m - j)
      have h2 : Commute ((isoStep A₁ B₁) ^ j) ((isoStep A₂ B₂) ^ (m - j)) :=
        (hS1S2.pow_left j).pow_right (m - j)
      exact h1.mul_right h2
    rw [← isoDelta_eq_isoStep_pow, hmulpow, hcomm_j.eq, ← nsmul_eq_mul']
  rw [hpow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private def leftEmbedTuple {d : ℕ} (A : Fin d → 𝒜) : Fin d → (𝒜 ⊗[ℂ] 𝒜) :=
  fun i => A i ⊗ₜ[ℂ] (1 : 𝒜)

private def rightEmbedTuple {d : ℕ} (A : Fin d → 𝒜) : Fin d → (𝒜 ⊗[ℂ] 𝒜) :=
  fun i => (1 : 𝒜) ⊗ₜ[ℂ] A i

private lemma tupleProd_leftEmbed_rightEmbed {d : ℕ} (A₁ A₂ : Fin d → 𝒜) :
    tupleProd (leftEmbedTuple A₁) (rightEmbedTuple A₂) = tupleTensor A₁ A₂ := by
  funext ik
  simp [tupleProd_apply, tupleTensor_apply, leftEmbedTuple, rightEmbedTuple,
    Algebra.TensorProduct.tmul_mul_tmul]

private lemma tuplesCommute_leftEmbed_rightEmbed {d₁ d₂ : ℕ} (A₁ : Fin d₁ → 𝒜) (A₂ : Fin d₂ → 𝒜) :
    TuplesCommute (leftEmbedTuple A₁) (rightEmbedTuple A₂) := by
  rw [tuplesCommute_def]
  intro i j
  rw [Commute, SemiconjBy]
  simp [leftEmbedTuple, rightEmbedTuple, Algebra.TensorProduct.tmul_mul_tmul]

private lemma elemOp_leftEmbed_tmul {d : ℕ} (A₁ B₁ : Fin d → 𝒜) (X Y : 𝒜) :
    elemOp (leftEmbedTuple A₁) (leftEmbedTuple B₁) (X ⊗ₜ[ℂ] Y) =
      elemOp A₁ B₁ X ⊗ₜ[ℂ] Y := by
  rw [elemOp_apply, elemOp_apply, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [leftEmbedTuple, Algebra.TensorProduct.tmul_mul_tmul]

private lemma elemOp_rightEmbed_tmul {d : ℕ} (A₂ B₂ : Fin d → 𝒜) (X Y : 𝒜) :
    elemOp (rightEmbedTuple A₂) (rightEmbedTuple B₂) (X ⊗ₜ[ℂ] Y) =
      X ⊗ₜ[ℂ] elemOp A₂ B₂ Y := by
  rw [elemOp_apply, elemOp_apply, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [rightEmbedTuple, Algebra.TensorProduct.tmul_mul_tmul]

private lemma elemOp_leftEmbed_pow_tmul {d : ℕ} (A₁ B₁ : Fin d → 𝒜) (k : ℕ) (X Y : 𝒜) :
    ((elemOp (leftEmbedTuple A₁) (leftEmbedTuple B₁)) ^ k) (X ⊗ₜ[ℂ] Y) =
      ((elemOp A₁ B₁) ^ k) X ⊗ₜ[ℂ] Y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, elemOp_leftEmbed_tmul]

private lemma elemOp_rightEmbed_pow_tmul {d : ℕ} (A₂ B₂ : Fin d → 𝒜) (k : ℕ) (X Y : 𝒜) :
    ((elemOp (rightEmbedTuple A₂) (rightEmbedTuple B₂)) ^ k) (X ⊗ₜ[ℂ] Y) =
      X ⊗ₜ[ℂ] ((elemOp A₂ B₂) ^ k) Y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, elemOp_rightEmbed_tmul]

private lemma isoDelta_leftEmbed_tmul {d : ℕ} (A₁ B₁ : Fin d → 𝒜) (k : ℕ) (X Y : 𝒜) :
    isoDelta (leftEmbedTuple A₁) (leftEmbedTuple B₁) k (X ⊗ₜ[ℂ] Y) =
      isoDelta A₁ B₁ k X ⊗ₜ[ℂ] Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [isoDelta_succ, isoDelta_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      isoStep_apply, isoStep_apply, elemOp_leftEmbed_tmul, TensorProduct.sub_tmul]

private lemma isoDelta_rightEmbed_tmul {d : ℕ} (A₂ B₂ : Fin d → 𝒜) (k : ℕ) (X Y : 𝒜) :
    isoDelta (rightEmbedTuple A₂) (rightEmbedTuple B₂) k (X ⊗ₜ[ℂ] Y) =
      X ⊗ₜ[ℂ] isoDelta A₂ B₂ k Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [isoDelta_succ, isoDelta_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      isoStep_apply, isoStep_apply, elemOp_rightEmbed_tmul, TensorProduct.tmul_sub]

private lemma tupleLeftMul_leftEmbed_tmul {d : ℕ} (A₁ : Fin d → 𝒜) (X Y : 𝒜) :
    tupleLeftMul (leftEmbedTuple A₁) (X ⊗ₜ[ℂ] Y) = tupleLeftMul A₁ X ⊗ₜ[ℂ] Y := by
  rw [tupleLeftMul_apply, tupleLeftMul_apply, tupleSum_def, tupleSum_def]
  simp [leftEmbedTuple, TensorProduct.sum_tmul, Algebra.TensorProduct.tmul_mul_tmul, sum_mul]

private lemma tupleLeftMul_rightEmbed_tmul {d : ℕ} (A₂ : Fin d → 𝒜) (X Y : 𝒜) :
    tupleLeftMul (rightEmbedTuple A₂) (X ⊗ₜ[ℂ] Y) = X ⊗ₜ[ℂ] tupleLeftMul A₂ Y := by
  rw [tupleLeftMul_apply, tupleLeftMul_apply, tupleSum_def, tupleSum_def]
  simp [rightEmbedTuple, TensorProduct.tmul_sum, Algebra.TensorProduct.tmul_mul_tmul, sum_mul]

private lemma tupleRightMul_leftEmbed_tmul {d : ℕ} (B₁ : Fin d → 𝒜) (X Y : 𝒜) :
    tupleRightMul (leftEmbedTuple B₁) (X ⊗ₜ[ℂ] Y) = tupleRightMul B₁ X ⊗ₜ[ℂ] Y := by
  rw [tupleRightMul_apply, tupleRightMul_apply, tupleSum_def, tupleSum_def]
  simp [leftEmbedTuple, TensorProduct.sum_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_sum]

private lemma tupleRightMul_rightEmbed_tmul {d : ℕ} (B₂ : Fin d → 𝒜) (X Y : 𝒜) :
    tupleRightMul (rightEmbedTuple B₂) (X ⊗ₜ[ℂ] Y) = X ⊗ₜ[ℂ] tupleRightMul B₂ Y := by
  rw [tupleRightMul_apply, tupleRightMul_apply, tupleSum_def, tupleSum_def]
  simp [rightEmbedTuple, TensorProduct.tmul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_sum]

private lemma tupleLeftMul_leftEmbed_pow_tmul {d : ℕ} (A₁ : Fin d → 𝒜) (k : ℕ) (X Y : 𝒜) :
    ((tupleLeftMul (leftEmbedTuple A₁)) ^ k) (X ⊗ₜ[ℂ] Y) =
      ((tupleLeftMul A₁) ^ k) X ⊗ₜ[ℂ] Y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
      tupleLeftMul_leftEmbed_tmul]

private lemma tupleLeftMul_rightEmbed_pow_tmul {d : ℕ} (A₂ : Fin d → 𝒜) (k : ℕ) (X Y : 𝒜) :
    ((tupleLeftMul (rightEmbedTuple A₂)) ^ k) (X ⊗ₜ[ℂ] Y) =
      X ⊗ₜ[ℂ] ((tupleLeftMul A₂) ^ k) Y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
      tupleLeftMul_rightEmbed_tmul]

private lemma tupleRightMul_leftEmbed_pow_tmul {d : ℕ} (B₁ : Fin d → 𝒜) (k : ℕ) (X Y : 𝒜) :
    ((tupleRightMul (leftEmbedTuple B₁)) ^ k) (X ⊗ₜ[ℂ] Y) =
      ((tupleRightMul B₁) ^ k) X ⊗ₜ[ℂ] Y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
      tupleRightMul_leftEmbed_tmul]

private lemma tupleRightMul_rightEmbed_pow_tmul {d : ℕ} (B₂ : Fin d → 𝒜) (k : ℕ) (X Y : 𝒜) :
    ((tupleRightMul (rightEmbedTuple B₂)) ^ k) (X ⊗ₜ[ℂ] Y) =
      X ⊗ₜ[ℂ] ((tupleRightMul B₂) ^ k) Y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
      tupleRightMul_rightEmbed_tmul]

private lemma symDelta_leftEmbed_tmul {d : ℕ} (A₁ B₁ : Fin d → 𝒜) (k : ℕ) (X Y : 𝒜) :
    symDelta (leftEmbedTuple A₁) (leftEmbedTuple B₁) k (X ⊗ₜ[ℂ] Y) =
      symDelta A₁ B₁ k X ⊗ₜ[ℂ] Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [symDelta_succ, symDelta_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      symStep_def, symStep_def, LinearMap.sub_apply, LinearMap.sub_apply,
      tupleLeftMul_leftEmbed_tmul, tupleRightMul_leftEmbed_tmul, TensorProduct.sub_tmul]

private lemma symDelta_rightEmbed_tmul {d : ℕ} (A₂ B₂ : Fin d → 𝒜) (k : ℕ) (X Y : 𝒜) :
    symDelta (rightEmbedTuple A₂) (rightEmbedTuple B₂) k (X ⊗ₜ[ℂ] Y) =
      X ⊗ₜ[ℂ] symDelta A₂ B₂ k Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [symDelta_succ, symDelta_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      symStep_def, symStep_def, LinearMap.sub_apply, LinearMap.sub_apply,
      tupleLeftMul_rightEmbed_tmul, tupleRightMul_rightEmbed_tmul, TensorProduct.tmul_sub]

/-- Binomial decomposition of `Δ_{A₁ ⊗ A₂, B₁ ⊗ B₂}^m(1 ⊗ 1)` expanding along the first factor. -/
lemma isoDelta_tupleTensor_eq_sum {d : ℕ} (A₁ A₂ B₁ B₂ : Fin d → 𝒜) (m : ℕ) :
    isoDelta (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) m (1 ⊗ₜ[ℂ] 1) =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℕ) •
          ((((elemOp A₁ B₁) ^ (m - j)) (isoDelta A₁ B₁ j 1)) ⊗ₜ[ℂ]
            (isoDelta A₂ B₂ (m - j) 1)) := by
  rw [← tupleProd_leftEmbed_rightEmbed A₁ A₂, ← tupleProd_leftEmbed_rightEmbed B₁ B₂,
    isoDelta_tupleProd_eq_sum (tuplesCommute_leftEmbed_rightEmbed A₁ A₂)
      (tuplesCommute_leftEmbed_rightEmbed B₁ B₂)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [mul_apply_eq_comp, mul_apply_eq_comp, isoDelta_leftEmbed_tmul,
    isoDelta_rightEmbed_tmul, elemOp_leftEmbed_pow_tmul]

/-- Symmetric binomial decomposition of `Δ_{A₁ ⊗ A₂, B₁ ⊗ B₂}^m(1 ⊗ 1)` expanding along the second
factor. -/
lemma isoDelta_tupleTensor_eq_sum_right {d : ℕ} (A₁ A₂ B₁ B₂ : Fin d → 𝒜) (m : ℕ) :
    isoDelta (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) m (1 ⊗ₜ[ℂ] 1) =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℕ) •
          ((isoDelta A₁ B₁ (m - j) 1) ⊗ₜ[ℂ]
            (((elemOp A₂ B₂) ^ (m - j)) (isoDelta A₂ B₂ j 1))) := by
  have hS1S2 : TuplesCommute (leftEmbedTuple A₁) (rightEmbedTuple A₂) :=
    tuplesCommute_leftEmbed_rightEmbed A₁ A₂
  have hT1T2 : TuplesCommute (leftEmbedTuple B₁) (rightEmbedTuple B₂) :=
    tuplesCommute_leftEmbed_rightEmbed B₁ B₂
  set S₁ := leftEmbedTuple A₁
  set S₂ := rightEmbedTuple A₂
  set T₁ := leftEmbedTuple B₁
  set T₂ := rightEmbedTuple B₂
  have hEcomm : Commute (elemOp S₁ T₁) (elemOp S₂ T₂) := commute_elemOp hS1S2 hT1T2
  have hstep : isoStep (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) =
      isoStep S₂ T₂ + elemOp S₂ T₂ * isoStep S₁ T₁ := by
    rw [← tupleProd_leftEmbed_rightEmbed A₁ A₂, ← tupleProd_leftEmbed_rightEmbed B₁ B₂]
    refine LinearMap.ext fun Y => ?_
    change isoStep (tupleProd S₁ S₂) (tupleProd T₁ T₂) Y =
      (isoStep S₂ T₂ + elemOp S₂ T₂ * isoStep S₁ T₁) Y
    rw [LinearMap.add_apply, mul_apply_eq_comp, isoStep_apply, isoStep_apply, isoStep_apply,
      elemOp_tupleProd hT1T2, map_sub]
    have hswap : elemOp S₁ T₁ (elemOp S₂ T₂ Y) = elemOp S₂ T₂ (elemOp S₁ T₁ Y) := by
      change (elemOp S₁ T₁ * elemOp S₂ T₂) Y = (elemOp S₂ T₂ * elemOp S₁ T₁) Y
      rw [hEcomm.eq]
    rw [mul_apply_eq_comp, hswap]
    abel
  have hE2S1 : Commute (elemOp S₂ T₂) (isoStep S₁ T₁) := by
    rw [isoStep_def]
    exact (Commute.one_right _).sub_right hEcomm.symm
  have hS2E2 : Commute (isoStep S₂ T₂) (elemOp S₂ T₂) := by
    rw [isoStep_def]
    exact (Commute.one_left _).sub_left (Commute.refl _)
  have hS2S1 : Commute (isoStep S₂ T₂) (isoStep S₁ T₁) := by
    rw [isoStep_def, isoStep_def]
    exact ((Commute.one_left _).sub_left (Commute.one_right _)).sub_right
      ((Commute.one_left _).sub_left hEcomm.symm)
  have hcomm : Commute (isoStep S₂ T₂) (elemOp S₂ T₂ * isoStep S₁ T₁) :=
    hS2E2.mul_right hS2S1
  have hpow : isoDelta (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) m =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℕ) •
          ((elemOp S₂ T₂) ^ (m - j) * isoDelta S₁ T₁ (m - j) * isoDelta S₂ T₂ j) := by
    rw [isoDelta_eq_isoStep_pow, hstep, hcomm.add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmulpow : (elemOp S₂ T₂ * isoStep S₁ T₁) ^ (m - j) =
        (elemOp S₂ T₂) ^ (m - j) * isoDelta S₁ T₁ (m - j) := by
      rw [hE2S1.mul_pow (m - j), ← isoDelta_eq_isoStep_pow]
    have hcomm_j : Commute (isoDelta S₂ T₂ j)
        ((elemOp S₂ T₂) ^ (m - j) * isoDelta S₁ T₁ (m - j)) := by
      rw [isoDelta_eq_isoStep_pow, isoDelta_eq_isoStep_pow]
      exact ((hS2E2.pow_left j).pow_right (m - j)).mul_right ((hS2S1.pow_left j).pow_right (m - j))
    rw [← isoDelta_eq_isoStep_pow, hmulpow, hcomm_j.eq, ← nsmul_eq_mul']
  rw [hpow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [LinearMap.smul_apply]
  congr 1
  rw [mul_apply_eq_comp, mul_apply_eq_comp, isoDelta_rightEmbed_tmul,
    isoDelta_leftEmbed_tmul, elemOp_rightEmbed_pow_tmul]

/-- Binomial decomposition of `δ_{A₁ ⊗ A₂, B₁ ⊗ B₂}^m(1 ⊗ 1)` grouping `R_{B₁}^j δ_{A₁,B₁}^{m-j}`
on the left and `L_{A₂}^{m-j} δ_{A₂,B₂}^j` on the right. -/
lemma symDelta_tupleTensor_eq_sum_left {d : ℕ} (A₁ A₂ B₁ B₂ : Fin d → 𝒜) (m : ℕ) :
    symDelta (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) m (1 ⊗ₜ[ℂ] 1) =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℕ) •
          ((((tupleRightMul B₁) ^ j) (symDelta A₁ B₁ (m - j) 1)) ⊗ₜ[ℂ]
            (((tupleLeftMul A₂) ^ (m - j)) (symDelta A₂ B₂ j 1))) := by
  set S₁ := leftEmbedTuple A₁
  set S₂ := rightEmbedTuple A₂
  set T₁ := leftEmbedTuple B₁
  set T₂ := rightEmbedTuple B₂
  have hS1S2 : TuplesCommute S₁ S₂ := tuplesCommute_leftEmbed_rightEmbed A₁ A₂
  have hT1T2 : TuplesCommute T₁ T₂ := tuplesCommute_leftEmbed_rightEmbed B₁ B₂
  have hL1L2 : Commute (tupleLeftMul S₁) (tupleLeftMul S₂) := hS1S2.commute_tupleLeftMul
  have hR1R2 : Commute (tupleRightMul T₁) (tupleRightMul T₂) := hT1T2.commute_tupleRightMul
  have hL1R1 : Commute (tupleLeftMul S₁) (tupleRightMul T₁) :=
    commute_tupleLeftMul_tupleRightMul S₁ T₁
  have hL1R2 : Commute (tupleLeftMul S₁) (tupleRightMul T₂) :=
    commute_tupleLeftMul_tupleRightMul S₁ T₂
  have hL2R1 : Commute (tupleLeftMul S₂) (tupleRightMul T₁) :=
    commute_tupleLeftMul_tupleRightMul S₂ T₁
  have hL2R2 : Commute (tupleLeftMul S₂) (tupleRightMul T₂) :=
    commute_tupleLeftMul_tupleRightMul S₂ T₂
  have hstep : symStep (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) =
      tupleRightMul T₁ * symStep S₂ T₂ + symStep S₁ T₁ * tupleLeftMul S₂ := by
    rw [← tupleProd_leftEmbed_rightEmbed A₁ A₂, ← tupleProd_leftEmbed_rightEmbed B₁ B₂,
      symStep_def, symStep_def, symStep_def, tupleLeftMul_tupleProd, tupleRightMul_tupleProd,
      hR1R2.symm.eq, mul_sub, sub_mul, hL2R1.symm.eq]
    abel
  have hR1_d2 : Commute (tupleRightMul T₁) (symStep S₂ T₂) := by
    rw [symStep_def]; exact hL2R1.symm.sub_right hR1R2
  have hd1_L2 : Commute (symStep S₁ T₁) (tupleLeftMul S₂) := by
    rw [symStep_def]; exact hL1L2.sub_left hL2R1.symm
  have hR1_d1 : Commute (tupleRightMul T₁) (symStep S₁ T₁) := by
    rw [symStep_def]; exact hL1R1.symm.sub_right (Commute.refl _)
  have hd2_d1 : Commute (symStep S₂ T₂) (symStep S₁ T₁) := by
    rw [symStep_def, symStep_def]
    exact (hL1L2.symm.sub_right hL2R1).sub_left (hL1R2.symm.sub_right hR1R2.symm)
  have hd2_L2 : Commute (symStep S₂ T₂) (tupleLeftMul S₂) := by
    rw [symStep_def]; exact (Commute.refl _).sub_left hL2R2.symm
  have hcomm : Commute (tupleRightMul T₁ * symStep S₂ T₂) (symStep S₁ T₁ * tupleLeftMul S₂) :=
    (hR1_d1.mul_left hd2_d1).mul_right (hL2R1.symm.mul_left hd2_L2)
  have hpow : symDelta (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) m =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℕ) •
          ((tupleRightMul T₁) ^ j * symDelta S₁ T₁ (m - j) *
            ((tupleLeftMul S₂) ^ (m - j) * symDelta S₂ T₂ j)) := by
    rw [symDelta_eq_symStep_pow, hstep, hcomm.add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp1 : (tupleRightMul T₁ * symStep S₂ T₂) ^ j =
        (tupleRightMul T₁) ^ j * symDelta S₂ T₂ j := by
      rw [hR1_d2.mul_pow j, ← symDelta_eq_symStep_pow]
    have hp2 : (symStep S₁ T₁ * tupleLeftMul S₂) ^ (m - j) =
        symDelta S₁ T₁ (m - j) * (tupleLeftMul S₂) ^ (m - j) := by
      rw [hd1_L2.mul_pow (m - j), ← symDelta_eq_symStep_pow]
    have hc1 : Commute (symDelta S₂ T₂ j) (symDelta S₁ T₁ (m - j)) := by
      rw [symDelta_eq_symStep_pow, symDelta_eq_symStep_pow]
      exact (hd2_d1.pow_left j).pow_right (m - j)
    have hc2 : Commute (symDelta S₂ T₂ j) ((tupleLeftMul S₂) ^ (m - j)) := by
      rw [symDelta_eq_symStep_pow]
      exact (hd2_L2.pow_left j).pow_right (m - j)
    rw [hp1, hp2, ← nsmul_eq_mul']
    congr 1
    calc (tupleRightMul T₁) ^ j * symDelta S₂ T₂ j *
            (symDelta S₁ T₁ (m - j) * (tupleLeftMul S₂) ^ (m - j))
        = (tupleRightMul T₁) ^ j * (symDelta S₂ T₂ j * symDelta S₁ T₁ (m - j)) *
            (tupleLeftMul S₂) ^ (m - j) := by noncomm_ring
      _ = (tupleRightMul T₁) ^ j * symDelta S₁ T₁ (m - j) *
            (symDelta S₂ T₂ j * (tupleLeftMul S₂) ^ (m - j)) := by
          rw [hc1.eq]; noncomm_ring
      _ = (tupleRightMul T₁) ^ j * symDelta S₁ T₁ (m - j) *
            ((tupleLeftMul S₂) ^ (m - j) * symDelta S₂ T₂ j) := by
          rw [hc2.eq]
  rw [hpow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [LinearMap.smul_apply]
  congr 1
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
    symDelta_rightEmbed_tmul, tupleLeftMul_rightEmbed_pow_tmul,
    symDelta_leftEmbed_tmul, tupleRightMul_leftEmbed_pow_tmul]

/-- Symmetric binomial decomposition of `δ_{A₁ ⊗ A₂, B₁ ⊗ B₂}^m(1 ⊗ 1)` grouping
`L_{A₁}^{m-j} δ_{A₁,B₁}^j` on the left and `R_{B₂}^j δ_{A₂,B₂}^{m-j}` on the right. -/
lemma symDelta_tupleTensor_eq_sum_right {d : ℕ} (A₁ A₂ B₁ B₂ : Fin d → 𝒜) (m : ℕ) :
    symDelta (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) m (1 ⊗ₜ[ℂ] 1) =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℕ) •
          ((((tupleLeftMul A₁) ^ (m - j)) (symDelta A₁ B₁ j 1)) ⊗ₜ[ℂ]
            (((tupleRightMul B₂) ^ j) (symDelta A₂ B₂ (m - j) 1))) := by
  set S₁ := leftEmbedTuple A₁
  set S₂ := rightEmbedTuple A₂
  set T₁ := leftEmbedTuple B₁
  set T₂ := rightEmbedTuple B₂
  have hS1S2 : TuplesCommute S₁ S₂ := tuplesCommute_leftEmbed_rightEmbed A₁ A₂
  have hT1T2 : TuplesCommute T₁ T₂ := tuplesCommute_leftEmbed_rightEmbed B₁ B₂
  have hL1L2 : Commute (tupleLeftMul S₁) (tupleLeftMul S₂) := hS1S2.commute_tupleLeftMul
  have hR1R2 : Commute (tupleRightMul T₁) (tupleRightMul T₂) := hT1T2.commute_tupleRightMul
  have hL1R1 : Commute (tupleLeftMul S₁) (tupleRightMul T₁) :=
    commute_tupleLeftMul_tupleRightMul S₁ T₁
  have hL1R2 : Commute (tupleLeftMul S₁) (tupleRightMul T₂) :=
    commute_tupleLeftMul_tupleRightMul S₁ T₂
  have hL2R1 : Commute (tupleLeftMul S₂) (tupleRightMul T₁) :=
    commute_tupleLeftMul_tupleRightMul S₂ T₁
  have hL2R2 : Commute (tupleLeftMul S₂) (tupleRightMul T₂) :=
    commute_tupleLeftMul_tupleRightMul S₂ T₂
  have hstep : symStep (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) =
      symStep S₁ T₁ * tupleRightMul T₂ + tupleLeftMul S₁ * symStep S₂ T₂ := by
    rw [← tupleProd_leftEmbed_rightEmbed A₁ A₂, ← tupleProd_leftEmbed_rightEmbed B₁ B₂,
      symStep_def, symStep_def, symStep_def, tupleLeftMul_tupleProd, tupleRightMul_tupleProd,
      hR1R2.symm.eq, sub_mul, mul_sub]
    abel
  have hd1_R2 : Commute (symStep S₁ T₁) (tupleRightMul T₂) := by
    rw [symStep_def]; exact hL1R2.sub_left hR1R2
  have hL1_d2 : Commute (tupleLeftMul S₁) (symStep S₂ T₂) := by
    rw [symStep_def]; exact hL1L2.sub_right hL1R2
  have hd1_L1 : Commute (symStep S₁ T₁) (tupleLeftMul S₁) := by
    rw [symStep_def]; exact (Commute.refl _).sub_left hL1R1.symm
  have hd1_d2 : Commute (symStep S₁ T₁) (symStep S₂ T₂) := by
    rw [symStep_def, symStep_def]
    exact (hL1L2.sub_right hL1R2).sub_left (hL2R1.symm.sub_right hR1R2)
  have hR2_d2 : Commute (tupleRightMul T₂) (symStep S₂ T₂) := by
    rw [symStep_def]; exact hL2R2.symm.sub_right (Commute.refl _)
  have hcomm : Commute (symStep S₁ T₁ * tupleRightMul T₂) (tupleLeftMul S₁ * symStep S₂ T₂) :=
    (hd1_L1.mul_left hL1R2.symm).mul_right (hd1_d2.mul_left hR2_d2)
  have hpow : symDelta (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) m =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℕ) •
          ((tupleLeftMul S₁) ^ (m - j) * symDelta S₁ T₁ j *
            ((tupleRightMul T₂) ^ j * symDelta S₂ T₂ (m - j))) := by
    rw [symDelta_eq_symStep_pow, hstep, hcomm.add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp1 : (symStep S₁ T₁ * tupleRightMul T₂) ^ j =
        symDelta S₁ T₁ j * (tupleRightMul T₂) ^ j := by
      rw [hd1_R2.mul_pow j, ← symDelta_eq_symStep_pow]
    have hp2 : (tupleLeftMul S₁ * symStep S₂ T₂) ^ (m - j) =
        (tupleLeftMul S₁) ^ (m - j) * symDelta S₂ T₂ (m - j) := by
      rw [hL1_d2.mul_pow (m - j), ← symDelta_eq_symStep_pow]
    have hc1 : Commute ((tupleRightMul T₂) ^ j) ((tupleLeftMul S₁) ^ (m - j)) :=
      (hL1R2.symm.pow_left j).pow_right (m - j)
    have hc2 : Commute (symDelta S₁ T₁ j) ((tupleLeftMul S₁) ^ (m - j)) := by
      rw [symDelta_eq_symStep_pow]
      exact (hd1_L1.pow_left j).pow_right (m - j)
    rw [hp1, hp2, ← nsmul_eq_mul']
    congr 1
    calc symDelta S₁ T₁ j * (tupleRightMul T₂) ^ j *
            ((tupleLeftMul S₁) ^ (m - j) * symDelta S₂ T₂ (m - j))
        = symDelta S₁ T₁ j * ((tupleRightMul T₂) ^ j * (tupleLeftMul S₁) ^ (m - j)) *
            symDelta S₂ T₂ (m - j) := by noncomm_ring
      _ = (symDelta S₁ T₁ j * (tupleLeftMul S₁) ^ (m - j)) *
            ((tupleRightMul T₂) ^ j * symDelta S₂ T₂ (m - j)) := by
          rw [hc1.eq]; noncomm_ring
      _ = (tupleLeftMul S₁) ^ (m - j) * symDelta S₁ T₁ j *
            ((tupleRightMul T₂) ^ j * symDelta S₂ T₂ (m - j)) := by
          rw [hc2.eq]
  rw [hpow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [LinearMap.smul_apply]
  congr 1
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
    symDelta_rightEmbed_tmul, tupleRightMul_rightEmbed_pow_tmul,
    symDelta_leftEmbed_tmul, tupleLeftMul_leftEmbed_pow_tmul]

end BinomialDecompositions

/-! ### Algebraic Core of Theorems 3.3 and 3.4 -/

section AlgebraicTheorems3334

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

/-- Algebraic core of Theorem 3.3 `(ii) ∧ (iii) → (i)`: if `(A₁, B₁)` is `m₁`-isometric and
`(A₂, B₂)` is `m₂`-isometric, then `(A₁ ⊗ A₂, B₁ ⊗ B₂)` is `(m₁ + m₂ - 1)`-isometric. -/
lemma isMIsometric_tupleTensor_of_isMIsometric {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (_hm₁ : 1 ≤ m₁) (_hm₂ : 1 ≤ m₂)
    (h₁ : IsMIsometric m₁ A₁ B₁) (h₂ : IsMIsometric m₂ A₂ B₂) :
    IsMIsometric (m₁ + m₂ - 1) (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) := by
  rw [isMIsometric_iff]
  change isoDelta (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) (m₁ + m₂ - 1) (1 ⊗ₜ[ℂ] 1) = 0
  rw [isoDelta_tupleTensor_eq_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  by_cases hjm : m₁ ≤ j
  · have hz : isoDelta A₁ B₁ j 1 = 0 :=
      isoDelta_eq_zero_of_le ((isMIsometric_iff _ _ _).mp h₁) hjm
    rw [hz, map_zero, TensorProduct.zero_tmul, smul_zero]
  · have hsub : m₂ ≤ m₁ + m₂ - 1 - j := by omega
    have hz : isoDelta A₂ B₂ (m₁ + m₂ - 1 - j) 1 = 0 :=
      isoDelta_eq_zero_of_le ((isMIsometric_iff _ _ _).mp h₂) hsub
    rw [hz, TensorProduct.tmul_zero, smul_zero]

/-- Algebraic core of Theorem 3.3 sharp repair `(i) ∧ strict (ii) → (iii)`. -/
lemma isMIsometric_right_of_tupleTensor_strict_left {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (htensor : IsMIsometric (m₁ + m₂ - 1) (tupleTensor A₁ A₂) (tupleTensor B₁ B₂))
    (hstrict₁ : IsStrictMIsometric m₁ A₁ B₁) :
    IsMIsometric m₂ A₂ B₂ := by
  set m := m₁ + m₂ - 1 with hm_def
  have hm_ge : m₁ ≤ m + 1 := by rw [hm_def]; omega
  have hsum_range :
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℕ) •
          ((((elemOp A₁ B₁) ^ (m - j)) (isoDelta A₁ B₁ j 1)) ⊗ₜ[ℂ]
            (isoDelta A₂ B₂ (m - j) 1)) = 0 := by
    rw [← isoDelta_tupleTensor_eq_sum]
    exact (isMIsometric_iff _ _ _).mp htensor
  have hsum_m1 :
      ∑ j ∈ Finset.range m₁,
        (m.choose j : ℕ) •
          ((((elemOp A₁ B₁) ^ (m - j)) (isoDelta A₁ B₁ j 1)) ⊗ₜ[ℂ]
            (isoDelta A₂ B₂ (m - j) 1)) = 0 := by
    rw [← hsum_range]
    refine Finset.sum_subset (Finset.range_mono hm_ge) fun j hj hnot => ?_
    rw [Finset.mem_range] at hj hnot
    have hz : isoDelta A₁ B₁ j 1 = 0 :=
      isoDelta_eq_zero_of_le ((isStrictMIsometric_iff _ _ _).mp hstrict₁).2.1 (by omega)
    rw [hz, map_zero, TensorProduct.zero_tmul, smul_zero]
  have hsum_fin :
      ∑ r : Fin m₁,
        (((elemOp A₁ B₁) ^ (m - r.1)) (isoDelta A₁ B₁ r.1 1)) ⊗ₜ[ℂ]
          ((m.choose r.1 : ℕ) • isoDelta A₂ B₂ (m - r.1) 1) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range] at hsum_m1
    rw [← hsum_m1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← TensorProduct.tmul_smul]
  have hli := linearIndependent_elemOp_sub_isoDelta hstrict₁ (t := m) (by omega)
  have hzero := eq_zero_of_sum_tmul_eq_zero_of_linearIndependent hli hsum_fin ⟨m₁ - 1, by omega⟩
  have hsub : m - (m₁ - 1) = m₂ := by omega
  have hpos : 0 < m.choose (m₁ - 1) := Nat.choose_pos (by omega)
  have hcast : ((m.choose (m₁ - 1) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [hsub, ← Nat.cast_smul_eq_nsmul ℂ] at hzero
  rw [isMIsometric_iff]
  exact (smul_eq_zero.mp hzero).resolve_left hcast

/-- Algebraic core of Theorem 3.3 sharp repair `(i) ∧ strict (iii) → (ii)`. -/
lemma isMIsometric_left_of_tupleTensor_strict_right {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (htensor : IsMIsometric (m₁ + m₂ - 1) (tupleTensor A₁ A₂) (tupleTensor B₁ B₂))
    (hstrict₂ : IsStrictMIsometric m₂ A₂ B₂) :
    IsMIsometric m₁ A₁ B₁ := by
  set m := m₁ + m₂ - 1 with hm_def
  have hm_ge : m₂ ≤ m + 1 := by rw [hm_def]; omega
  have hsum_range :
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℕ) •
          ((isoDelta A₁ B₁ (m - j) 1) ⊗ₜ[ℂ]
            (((elemOp A₂ B₂) ^ (m - j)) (isoDelta A₂ B₂ j 1))) = 0 := by
    rw [← isoDelta_tupleTensor_eq_sum_right]
    exact (isMIsometric_iff _ _ _).mp htensor
  have hsum_m2 :
      ∑ j ∈ Finset.range m₂,
        (m.choose j : ℕ) •
          ((isoDelta A₁ B₁ (m - j) 1) ⊗ₜ[ℂ]
            (((elemOp A₂ B₂) ^ (m - j)) (isoDelta A₂ B₂ j 1))) = 0 := by
    rw [← hsum_range]
    refine Finset.sum_subset (Finset.range_mono hm_ge) fun j hj hnot => ?_
    rw [Finset.mem_range] at hj hnot
    have hz : isoDelta A₂ B₂ j 1 = 0 :=
      isoDelta_eq_zero_of_le ((isStrictMIsometric_iff _ _ _).mp hstrict₂).2.1 (by omega)
    rw [hz, map_zero, TensorProduct.tmul_zero, smul_zero]
  have hsum_fin :
      ∑ r : Fin m₂,
        ((m.choose r.1 : ℕ) • isoDelta A₁ B₁ (m - r.1) 1) ⊗ₜ[ℂ]
          (((elemOp A₂ B₂) ^ (m - r.1)) (isoDelta A₂ B₂ r.1 1)) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range] at hsum_m2
    rw [← hsum_m2]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← TensorProduct.smul_tmul']
  have hli := linearIndependent_elemOp_sub_isoDelta hstrict₂ (t := m) (by omega)
  have hzero :=
    eq_zero_of_sum_tmul_eq_zero_of_linearIndependent_right hli hsum_fin ⟨m₂ - 1, by omega⟩
  have hsub : m - (m₂ - 1) = m₁ := by omega
  have hpos : 0 < m.choose (m₂ - 1) := Nat.choose_pos (by omega)
  have hcast : ((m.choose (m₂ - 1) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [hsub, ← Nat.cast_smul_eq_nsmul ℂ] at hzero
  rw [isMIsometric_iff]
  exact (smul_eq_zero.mp hzero).resolve_left hcast

/-- Algebraic core of Theorem 3.4 `(ii) ∧ (iii) → (i)` (no left invertibility required). -/
lemma isMSymmetric_tupleTensor_of_isMSymmetric {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hm₁ : 1 ≤ m₁) (_hm₂ : 1 ≤ m₂)
    (h₁ : IsMSymmetric m₁ A₁ B₁) (h₂ : IsMSymmetric m₂ A₂ B₂) :
    IsMSymmetric (m₁ + m₂ - 1) (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) := by
  rw [isMSymmetric_iff]
  change symDelta (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) (m₁ + m₂ - 1) (1 ⊗ₜ[ℂ] 1) = 0
  rw [symDelta_tupleTensor_eq_sum_left]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  by_cases hjm : m₂ ≤ j
  · have hz : symDelta A₂ B₂ j 1 = 0 :=
      symDelta_eq_zero_of_le ((isMSymmetric_iff _ _ _).mp h₂) hjm
    rw [hz, map_zero, TensorProduct.tmul_zero, smul_zero]
  · have hsub : m₁ ≤ m₁ + m₂ - 1 - j := by omega
    have hz : symDelta A₁ B₁ (m₁ + m₂ - 1 - j) 1 = 0 :=
      symDelta_eq_zero_of_le ((isMSymmetric_iff _ _ _).mp h₁) hsub
    rw [hz, map_zero, TensorProduct.zero_tmul, smul_zero]

/-- Algebraic core of Theorem 3.4 sharp repair `(i) ∧ strict (ii) → (iii)`. -/
lemma isMSymmetric_right_of_tupleTensor_strict_left {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hleft₁ : IsTupleLeftInvertible A₁) (hleft₂ : IsTupleLeftInvertible A₂)
    (htensor : IsMSymmetric (m₁ + m₂ - 1) (tupleTensor A₁ A₂) (tupleTensor B₁ B₂))
    (hstrict₁ : IsStrictMSymmetric m₁ A₁ B₁) :
    IsMSymmetric m₂ A₂ B₂ := by
  set m := m₁ + m₂ - 1 with hm_def
  have hm_ge : m₁ ≤ m + 1 := by rw [hm_def]; omega
  have hsum_range :
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℕ) •
          ((((tupleRightMul B₁) ^ j) (symDelta A₁ B₁ (m - j) 1)) ⊗ₜ[ℂ]
            (((tupleLeftMul A₂) ^ (m - j)) (symDelta A₂ B₂ j 1))) = 0 := by
    rw [← symDelta_tupleTensor_eq_sum_left]
    exact (isMSymmetric_iff _ _ _).mp htensor
  have hsum_refl :
      ∑ r ∈ Finset.range (m + 1),
        (m.choose (m - r) : ℕ) •
          ((((tupleRightMul B₁) ^ (m - r)) (symDelta A₁ B₁ r 1)) ⊗ₜ[ℂ]
            (((tupleLeftMul A₂) ^ r) (symDelta A₂ B₂ (m - r) 1))) = 0 := by
    rw [← hsum_range]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hsub : m + 1 - 1 - r = m - r := by omega
    have hsub2 : m - (m - r) = r := by omega
    rw [hsub, hsub2]
  have hsum_m1 :
      ∑ r ∈ Finset.range m₁,
        (m.choose (m - r) : ℕ) •
          ((((tupleRightMul B₁) ^ (m - r)) (symDelta A₁ B₁ r 1)) ⊗ₜ[ℂ]
            (((tupleLeftMul A₂) ^ r) (symDelta A₂ B₂ (m - r) 1))) = 0 := by
    rw [← hsum_refl]
    refine Finset.sum_subset (Finset.range_mono hm_ge) fun r hr hnot => ?_
    rw [Finset.mem_range] at hr hnot
    have hz : symDelta A₁ B₁ r 1 = 0 :=
      symDelta_eq_zero_of_le ((isStrictMSymmetric_iff _ _ _).mp hstrict₁).2.1 (by omega)
    rw [hz, map_zero, TensorProduct.zero_tmul, smul_zero]
  have hsum_fin :
      ∑ r : Fin m₁,
        (((tupleRightMul B₁) ^ (m - r.1)) (symDelta A₁ B₁ r.1 1)) ⊗ₜ[ℂ]
          ((m.choose (m - r.1) : ℕ) •
            ((tupleLeftMul A₂) ^ r.1) (symDelta A₂ B₂ (m - r.1) 1)) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range] at hsum_m1
    rw [← hsum_m1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← TensorProduct.tmul_smul]
  have hli := linearIndependent_tupleRightMul_sub_symDelta hstrict₁ hleft₁ (m := m) (by omega)
  have hzero := eq_zero_of_sum_tmul_eq_zero_of_linearIndependent hli hsum_fin ⟨m₁ - 1, by omega⟩
  have hsub : m - (m₁ - 1) = m₂ := by omega
  have hpos : 0 < m.choose m₂ := Nat.choose_pos (by omega)
  have hcast : ((m.choose m₂ : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [hsub, ← Nat.cast_smul_eq_nsmul ℂ] at hzero
  have hLzero : ((tupleLeftMul A₂) ^ (m₁ - 1)) (symDelta A₂ B₂ m₂ 1) = 0 :=
    (smul_eq_zero.mp hzero).resolve_left hcast
  rw [isMSymmetric_iff]
  exact hleft₂.tupleLeftMul_pow_injective (m₁ - 1) (by rw [hLzero, map_zero])

/-- Algebraic core of Theorem 3.4 sharp repair `(i) ∧ strict (iii) → (ii)`. -/
lemma isMSymmetric_left_of_tupleTensor_strict_right {d m₁ m₂ : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hleft₁ : IsTupleLeftInvertible A₁) (hleft₂ : IsTupleLeftInvertible A₂)
    (htensor : IsMSymmetric (m₁ + m₂ - 1) (tupleTensor A₁ A₂) (tupleTensor B₁ B₂))
    (hstrict₂ : IsStrictMSymmetric m₂ A₂ B₂) :
    IsMSymmetric m₁ A₁ B₁ := by
  set m := m₁ + m₂ - 1 with hm_def
  have hm_ge : m₂ ≤ m + 1 := by rw [hm_def]; omega
  have hsum_range :
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℕ) •
          ((((tupleLeftMul A₁) ^ (m - j)) (symDelta A₁ B₁ j 1)) ⊗ₜ[ℂ]
            (((tupleRightMul B₂) ^ j) (symDelta A₂ B₂ (m - j) 1))) = 0 := by
    rw [← symDelta_tupleTensor_eq_sum_right]
    exact (isMSymmetric_iff _ _ _).mp htensor
  have hsum_refl :
      ∑ r ∈ Finset.range (m + 1),
        (m.choose (m - r) : ℕ) •
          ((((tupleLeftMul A₁) ^ r) (symDelta A₁ B₁ (m - r) 1)) ⊗ₜ[ℂ]
            (((tupleRightMul B₂) ^ (m - r)) (symDelta A₂ B₂ r 1))) = 0 := by
    rw [← hsum_range]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hsub : m + 1 - 1 - r = m - r := by omega
    have hsub2 : m - (m - r) = r := by omega
    rw [hsub, hsub2]
  have hsum_m2 :
      ∑ r ∈ Finset.range m₂,
        (m.choose (m - r) : ℕ) •
          ((((tupleLeftMul A₁) ^ r) (symDelta A₁ B₁ (m - r) 1)) ⊗ₜ[ℂ]
            (((tupleRightMul B₂) ^ (m - r)) (symDelta A₂ B₂ r 1))) = 0 := by
    rw [← hsum_refl]
    refine Finset.sum_subset (Finset.range_mono hm_ge) fun r hr hnot => ?_
    rw [Finset.mem_range] at hr hnot
    have hz : symDelta A₂ B₂ r 1 = 0 :=
      symDelta_eq_zero_of_le ((isStrictMSymmetric_iff _ _ _).mp hstrict₂).2.1 (by omega)
    rw [hz, map_zero, TensorProduct.tmul_zero, smul_zero]
  have hsum_fin :
      ∑ r : Fin m₂,
        ((m.choose (m - r.1) : ℕ) •
          ((tupleLeftMul A₁) ^ r.1) (symDelta A₁ B₁ (m - r.1) 1)) ⊗ₜ[ℂ]
          (((tupleRightMul B₂) ^ (m - r.1)) (symDelta A₂ B₂ r.1 1)) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range] at hsum_m2
    rw [← hsum_m2]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← TensorProduct.smul_tmul']
  have hli := linearIndependent_tupleRightMul_sub_symDelta hstrict₂ hleft₂ (m := m) (by omega)
  have hzero :=
    eq_zero_of_sum_tmul_eq_zero_of_linearIndependent_right hli hsum_fin ⟨m₂ - 1, by omega⟩
  have hsub : m - (m₂ - 1) = m₁ := by omega
  have hpos : 0 < m.choose m₁ := Nat.choose_pos (by omega)
  have hcast : ((m.choose m₁ : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [hsub, ← Nat.cast_smul_eq_nsmul ℂ] at hzero
  have hLzero : ((tupleLeftMul A₁) ^ (m₂ - 1)) (symDelta A₁ B₁ m₁ 1) = 0 :=
    (smul_eq_zero.mp hzero).resolve_left hcast
  rw [isMSymmetric_iff]
  exact hleft₁.tupleLeftMul_pow_injective (m₂ - 1) (by rw [hLzero, map_zero])

end AlgebraicTheorems3334

/-! ### Banach Space Specializations: Lemma 3.1, Remark 3.2, Theorems 3.3 and 3.4 -/

section BanachSpaceResults

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Lemma 3.1(i) (plus sign): for a strict `m`-isometric `d`-tuple pair `(A, B)` of bounded
operators on a complex normed (in particular Banach) space `X` and `t ≥ m - 1`, the sequence
`{E_{A,B}^{t+r} Δ_{A,B}^r(I)}_{r=0}^{m-1}` is linearly independent. -/
theorem lemma_3_1_i_add {d m t : ℕ} {A B : Fin d → BanachOp X}
    (hstrict : IsStrictMIsometric m A B) (ht : m - 1 ≤ t) :
    LinearIndependent ℂ (fun r : Fin m => ((elemOp A B) ^ (t + r.1)) (isoDelta A B r.1 1)) :=
  linearIndependent_elemOp_add_isoDelta hstrict ht

/-- Lemma 3.1(i) (minus sign): for a strict `m`-isometric `d`-tuple pair `(A, B)` of bounded
operators on a complex normed (in particular Banach) space `X` and `t ≥ m - 1`, the sequence
`{E_{A,B}^{t-r} Δ_{A,B}^r(I)}_{r=0}^{m-1}` is linearly independent. -/
theorem lemma_3_1_i_sub {d m t : ℕ} {A B : Fin d → BanachOp X}
    (hstrict : IsStrictMIsometric m A B) (ht : m - 1 ≤ t) :
    LinearIndependent ℂ (fun r : Fin m => ((elemOp A B) ^ (t - r.1)) (isoDelta A B r.1 1)) :=
  linearIndependent_elemOp_sub_isoDelta hstrict ht

/-- Lemma 3.1(ii) (left multiplication): for a strict `m`-symmetric `d`-tuple pair `(A, B)` on a
complex normed (in particular Banach) space `X` with `L_A^{m-1} δ_{A,B}^{m-1}(I) ≠ 0`, the sequence
`{L_A^r δ_{A,B}^r(I)}_{r=0}^{m-1}` is linearly independent. -/
theorem lemma_3_1_ii_left {d m : ℕ} {A B : Fin d → BanachOp X}
    (hstrict : IsStrictMSymmetric m A B)
    (htop : ((tupleLeftMul A) ^ (m - 1)) (symDelta A B (m - 1) 1) ≠ 0) :
    LinearIndependent ℂ (fun r : Fin m => ((tupleLeftMul A) ^ r.1) (symDelta A B r.1 1)) :=
  linearIndependent_tupleLeftMul_symDelta hstrict htop

/-- Lemma 3.1(ii) (right multiplication): for a strict `m`-symmetric `d`-tuple pair `(A, B)` on a
complex normed (in particular Banach) space `X` with `L_A^{m-1} δ_{A,B}^{m-1}(I) ≠ 0`, the sequence
`{R_B^r δ_{A,B}^r(I)}_{r=0}^{m-1}` is linearly independent. -/
theorem lemma_3_1_ii_right {d m : ℕ} {A B : Fin d → BanachOp X}
    (hstrict : IsStrictMSymmetric m A B)
    (htop : ((tupleLeftMul A) ^ (m - 1)) (symDelta A B (m - 1) 1) ≠ 0) :
    LinearIndependent ℂ (fun r : Fin m => ((tupleRightMul B) ^ r.1) (symDelta A B r.1 1)) :=
  linearIndependent_tupleRightMul_symDelta hstrict htop

/-- Remark 3.2: for a strict `m`-symmetric `d`-tuple pair `(A, B)` on a complex normed space `X`,
left invertibility of `A` implies `L_A^{m-1} δ_{A,B}^{m-1}(I) ≠ 0`. -/
theorem remark_3_2 {d m : ℕ} {A B : Fin d → BanachOp X}
    (hstrict : IsStrictMSymmetric m A B) (hleft : IsTupleLeftInvertible A) :
    ((tupleLeftMul A) ^ (m - 1)) (symDelta A B (m - 1) 1) ≠ 0 :=
  tupleLeftMul_pow_symDelta_ne_zero hstrict hleft

/-- Theorem 3.3, `(ii) ∧ (iii) → (i)`: if `(A₁, B₁)` is `m₁`-isometric and `(A₂, B₂)` is
`m₂`-isometric, then `(A₁ ⊗ A₂, B₁ ⊗ B₂)` is `(m₁ + m₂ - 1)`-isometric. -/
theorem theorem_3_3_i_of_ii_iii {d m₁ m₂ : ℕ}
    {A₁ A₂ B₁ B₂ : Fin d → BanachOp X}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : IsMIsometric m₁ A₁ B₁) (h₂ : IsMIsometric m₂ A₂ B₂) :
    IsMIsometric (m₁ + m₂ - 1) (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) :=
  isMIsometric_tupleTensor_of_isMIsometric hm₁ hm₂ h₁ h₂

/-- Theorem 3.3 sharp repair, `(i) ∧ strict (ii) → (iii)`: if `(A₁ ⊗ A₂, B₁ ⊗ B₂)` is
`(m₁ + m₂ - 1)`-isometric and `(A₁, B₁)` is strict `m₁`-isometric, then `(A₂, B₂)` is
`m₂`-isometric. -/
theorem theorem_3_3_iii_of_i_strict_ii {d m₁ m₂ : ℕ}
    {A₁ A₂ B₁ B₂ : Fin d → BanachOp X}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (htensor : IsMIsometric (m₁ + m₂ - 1) (tupleTensor A₁ A₂) (tupleTensor B₁ B₂))
    (hstrict₁ : IsStrictMIsometric m₁ A₁ B₁) :
    IsMIsometric m₂ A₂ B₂ :=
  isMIsometric_right_of_tupleTensor_strict_left hm₁ hm₂ htensor hstrict₁

/-- Theorem 3.3 sharp repair, `(i) ∧ strict (iii) → (ii)`: if `(A₁ ⊗ A₂, B₁ ⊗ B₂)` is
`(m₁ + m₂ - 1)`-isometric and `(A₂, B₂)` is strict `m₂`-isometric, then `(A₁, B₁)` is
`m₁`-isometric. -/
theorem theorem_3_3_ii_of_i_strict_iii {d m₁ m₂ : ℕ}
    {A₁ A₂ B₁ B₂ : Fin d → BanachOp X}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (htensor : IsMIsometric (m₁ + m₂ - 1) (tupleTensor A₁ A₂) (tupleTensor B₁ B₂))
    (hstrict₂ : IsStrictMIsometric m₂ A₂ B₂) :
    IsMIsometric m₁ A₁ B₁ :=
  isMIsometric_left_of_tupleTensor_strict_right hm₁ hm₂ htensor hstrict₂

/-- Theorem 3.4, `(ii) ∧ (iii) → (i)`: if `(A₁, B₁)` is `m₁`-symmetric and `(A₂, B₂)` is
`m₂`-symmetric, then `(A₁ ⊗ A₂, B₁ ⊗ B₂)` is `(m₁ + m₂ - 1)`-symmetric (without requiring left
invertibility). -/
theorem theorem_3_4_i_of_ii_iii {d m₁ m₂ : ℕ}
    {A₁ A₂ B₁ B₂ : Fin d → BanachOp X}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : IsMSymmetric m₁ A₁ B₁) (h₂ : IsMSymmetric m₂ A₂ B₂) :
    IsMSymmetric (m₁ + m₂ - 1) (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) :=
  isMSymmetric_tupleTensor_of_isMSymmetric hm₁ hm₂ h₁ h₂

/-- Theorem 3.4 sharp repair, `(i) ∧ strict (ii) → (iii)`: if `A₁` and `A₂` are left invertible,
`(A₁ ⊗ A₂, B₁ ⊗ B₂)` is `(m₁ + m₂ - 1)`-symmetric, and `(A₁, B₁)` is strict `m₁`-symmetric,
then `(A₂, B₂)` is `m₂`-symmetric. -/
theorem theorem_3_4_iii_of_i_strict_ii {d m₁ m₂ : ℕ}
    {A₁ A₂ B₁ B₂ : Fin d → BanachOp X}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hleft₁ : IsTupleLeftInvertible A₁) (hleft₂ : IsTupleLeftInvertible A₂)
    (htensor : IsMSymmetric (m₁ + m₂ - 1) (tupleTensor A₁ A₂) (tupleTensor B₁ B₂))
    (hstrict₁ : IsStrictMSymmetric m₁ A₁ B₁) :
    IsMSymmetric m₂ A₂ B₂ :=
  isMSymmetric_right_of_tupleTensor_strict_left hm₁ hm₂ hleft₁ hleft₂ htensor hstrict₁

/-- Theorem 3.4 sharp repair, `(i) ∧ strict (iii) → (ii)`: if `A₁` and `A₂` are left invertible,
`(A₁ ⊗ A₂, B₁ ⊗ B₂)` is `(m₁ + m₂ - 1)`-symmetric, and `(A₂, B₂)` is strict `m₂`-symmetric,
then `(A₁, B₁)` is `m₁`-symmetric. -/
theorem theorem_3_4_ii_of_i_strict_iii {d m₁ m₂ : ℕ}
    {A₁ A₂ B₁ B₂ : Fin d → BanachOp X}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hleft₁ : IsTupleLeftInvertible A₁) (hleft₂ : IsTupleLeftInvertible A₂)
    (htensor : IsMSymmetric (m₁ + m₂ - 1) (tupleTensor A₁ A₂) (tupleTensor B₁ B₂))
    (hstrict₂ : IsStrictMSymmetric m₂ A₂ B₂) :
    IsMSymmetric m₁ A₁ B₁ :=
  isMSymmetric_left_of_tupleTensor_strict_right hm₁ hm₂ hleft₁ hleft₂ htensor hstrict₂

end BanachSpaceResults

/-! ### Counterexamples to Literal Non-Strict Statements of Theorems 3.3 and 3.4 -/

section NonStrictCounterexamples

private lemma fact_one_le_two_ennreal : Fact ((1 : ℝ≥0∞) ≤ 2) :=
  ⟨by norm_num⟩

/-- Rank-one nilpotent bounded operator on `ℓ²(ℕ, ℂ)` sending a sequence `x` to `x(1) e₀`. -/
noncomputable def shiftNilpotentOp : BanachOp (lp (fun _ : ℕ => ℂ) 2) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := fact_one_le_two_ennreal
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 0).comp
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 1)

@[simp]
lemma shiftNilpotentOp_apply (x : lp (fun _ : ℕ => ℂ) 2) :
    shiftNilpotentOp x = lp.single 2 0 (x 1) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := fact_one_le_two_ennreal
  rfl

/-- `shiftNilpotentOp` is nonzero. -/
lemma shiftNilpotentOp_ne_zero : shiftNilpotentOp ≠ 0 := by
  intro h
  have hval : (shiftNilpotentOp (lp.single 2 1 (1 : ℂ))) 0 = 0 := by
    rw [h]
    rfl
  rw [shiftNilpotentOp_apply, lp.single_apply_self, lp.single_apply_self] at hval
  exact one_ne_zero hval

/-- `shiftNilpotentOp` has square zero. -/
lemma shiftNilpotentOp_sq : shiftNilpotentOp ^ 2 = 0 := by
  ext x i
  rw [sq, mul_apply_eq_comp, shiftNilpotentOp_apply, shiftNilpotentOp_apply]
  have h0 : (lp.single (2 : ℝ≥0∞) 0 (x 1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) 1 = 0 :=
    lp.single_apply_ne (E := fun _ : ℕ => ℂ) (2 : ℝ≥0∞) 0 (x 1 : ℂ) (by decide : (1 : ℕ) ≠ 0)
  rw [h0, lp.single_zero]
  rfl

/-- The sequence space `ℓ²(ℕ, ℂ)` is an infinite-dimensional complex Banach space. -/
theorem infinite_dim_lp2 : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) := by
  intro hfin
  have hli : LinearIndependent ℂ (fun n : ℕ => lp.single (2 : ℝ≥0∞) n (1 : ℂ)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have heval : (∑ k ∈ s, g k • lp.single (2 : ℝ≥0∞) k (1 : ℂ)) i = 0 := by
      rw [hg]
      rfl
    have hsum : (∑ k ∈ s, g k • lp.single (2 : ℝ≥0∞) k (1 : ℂ)) i =
        ∑ k ∈ s, g k * ((lp.single (2 : ℝ≥0∞) k (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) i) := by
      clear hg hi heval
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (g a • (lp.single (2 : ℝ≥0∞) a (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2)) i +
          (∑ k ∈ s, g k • lp.single (2 : ℝ≥0∞) k (1 : ℂ)) i = _
        rw [ih]
        rfl
    rw [hsum] at heval
    have hsingle :
        ∑ k ∈ s, g k * ((lp.single (2 : ℝ≥0∞) k (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) i) = g i := by
      rw [Finset.sum_eq_single i]
      · rw [lp.single_apply_self, mul_one]
      · intro k _ hki
        rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) (2 : ℝ≥0∞) k (1 : ℂ) hki.symm, mul_zero]
      · intro hnot
        exact (hnot hi).elim
    rw [hsingle] at heval
    exact heval
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

/-- Counterexample refuting the literal non-strict implication `(i) ∧ (ii) → (iii)` of Theorem 3.3
on the infinite-dimensional complex Banach space `ℓ²(ℕ, ℂ)`. -/
theorem theorem_3_3_counterexample_non_strict :
    ∃ (A₁ B₁ A₂ B₂ : Fin 1 → BanachOp (lp (fun _ : ℕ => ℂ) 2)),
      IsCommutingTuple A₁ ∧ IsCommutingTuple B₁ ∧
      IsCommutingTuple A₂ ∧ IsCommutingTuple B₂ ∧
      IsMIsometric 2 A₁ B₁ ∧
      IsMIsometric (2 + 1 - 1) (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) ∧
      ¬ IsMIsometric 1 A₂ B₂ := by
  let A₁ : Fin 1 → BanachOp (lp (fun _ : ℕ => ℂ) 2) := fun _ => 1
  let B₁ : Fin 1 → BanachOp (lp (fun _ : ℕ => ℂ) 2) := fun _ => 1
  let A₂ : Fin 1 → BanachOp (lp (fun _ : ℕ => ℂ) 2) := fun _ => 1 + shiftNilpotentOp
  let B₂ : Fin 1 → BanachOp (lp (fun _ : ℕ => ℂ) 2) := fun _ => 1
  have hcomm : ∀ T : Fin 1 → BanachOp (lp (fun _ : ℕ => ℂ) 2), IsCommutingTuple T := by
    intro T
    rw [isCommutingTuple_def]
    intro i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    exact Commute.refl _
  have h1_iso1 : IsMIsometric 1 A₁ B₁ := by
    rw [isMIsometric_iff, isoDelta_one, LinearMap.sub_apply, one_apply_eq_self, elemOp_apply]
    simp [A₁, B₁]
  have h1_iso2 : IsMIsometric 2 A₁ B₁ := h1_iso1.mono (by omega)
  have h2_iso1_val : isoDelta A₂ B₂ 1 1 = -shiftNilpotentOp := by
    rw [isoDelta_one, LinearMap.sub_apply, one_apply_eq_self, elemOp_apply]
    simp [A₂, B₂]
  have h2_not_iso1 : ¬ IsMIsometric 1 A₂ B₂ := by
    rw [isMIsometric_iff, h2_iso1_val]
    exact neg_ne_zero.mpr shiftNilpotentOp_ne_zero
  have h2_iso2 : IsMIsometric 2 A₂ B₂ := by
    rw [isMIsometric_iff]
    change isoDelta A₂ B₂ (1 + 1) 1 = 0
    rw [isoDelta_succ, mul_apply_eq_comp, h2_iso1_val, isoStep_apply, elemOp_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, A₂, B₂, mul_one]
    have hsq : shiftNilpotentOp * shiftNilpotentOp = 0 := by
      simpa [sq] using shiftNilpotentOp_sq
    calc -shiftNilpotentOp - (1 + shiftNilpotentOp) * -shiftNilpotentOp
        = shiftNilpotentOp * shiftNilpotentOp := by noncomm_ring
      _ = 0 := hsq
  have htensor : IsMIsometric (2 + 1 - 1) (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) := by
    have h := isMIsometric_tupleTensor_of_isMIsometric (m₁ := 1) (m₂ := 2)
      (by omega) (by omega) h1_iso1 h2_iso2
    simpa using h
  exact ⟨A₁, B₁, A₂, B₂, hcomm A₁, hcomm B₁, hcomm A₂, hcomm B₂, h1_iso2, htensor, h2_not_iso1⟩

/-- Counterexample refuting the literal non-strict implication `(i) ∧ (ii) → (iii)` of Theorem 3.4
on the infinite-dimensional complex Banach space `ℓ²(ℕ, ℂ)` with invertible tuples `A₁` and `A₂`. -/
theorem theorem_3_4_counterexample_non_strict :
    ∃ (A₁ B₁ A₂ B₂ : Fin 1 → BanachOp (lp (fun _ : ℕ => ℂ) 2)),
      IsCommutingTuple A₁ ∧ IsCommutingTuple B₁ ∧
      IsCommutingTuple A₂ ∧ IsCommutingTuple B₂ ∧
      IsTupleLeftInvertible A₁ ∧ IsTupleLeftInvertible A₂ ∧
      IsMSymmetric 2 A₁ B₁ ∧
      IsMSymmetric (2 + 1 - 1) (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) ∧
      ¬ IsMSymmetric 1 A₂ B₂ := by
  let A₁ : Fin 1 → BanachOp (lp (fun _ : ℕ => ℂ) 2) := fun _ => 1
  let B₁ : Fin 1 → BanachOp (lp (fun _ : ℕ => ℂ) 2) := fun _ => 1
  let A₂ : Fin 1 → BanachOp (lp (fun _ : ℕ => ℂ) 2) := fun _ => 1
  let B₂ : Fin 1 → BanachOp (lp (fun _ : ℕ => ℂ) 2) := fun _ => 1 + shiftNilpotentOp
  have hcomm : ∀ T : Fin 1 → BanachOp (lp (fun _ : ℕ => ℂ) 2), IsCommutingTuple T := by
    intro T
    rw [isCommutingTuple_def]
    intro i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    exact Commute.refl _
  have hleft : IsTupleLeftInvertible A₁ := by
    rw [isTupleLeftInvertible_def]
    refine ⟨1, ?_⟩
    simp [tupleSum_def, A₁]
  have h1_sym1 : IsMSymmetric 1 A₁ B₁ := by
    rw [isMSymmetric_iff, symDelta_one, LinearMap.sub_apply, tupleLeftMul_apply,
      tupleRightMul_apply]
    simp [tupleSum_def, A₁, B₁]
  have h1_sym2 : IsMSymmetric 2 A₁ B₁ := h1_sym1.mono (by omega)
  have h2_sym1_val : symDelta A₂ B₂ 1 1 = -shiftNilpotentOp := by
    rw [symDelta_one, LinearMap.sub_apply, tupleLeftMul_apply, tupleRightMul_apply]
    simp [tupleSum_def, A₂, B₂]
  have h2_not_sym1 : ¬ IsMSymmetric 1 A₂ B₂ := by
    rw [isMSymmetric_iff, h2_sym1_val]
    exact neg_ne_zero.mpr shiftNilpotentOp_ne_zero
  have h2_sym2 : IsMSymmetric 2 A₂ B₂ := by
    rw [isMSymmetric_iff]
    change symDelta A₂ B₂ (1 + 1) 1 = 0
    rw [symDelta_succ, mul_apply_eq_comp, h2_sym1_val, symStep_apply]
    have hA2 : tupleSum A₂ = 1 := by simp [tupleSum_def, A₂]
    have hB2 : tupleSum B₂ = 1 + shiftNilpotentOp := by simp [tupleSum_def, B₂]
    rw [hA2, hB2]
    have hsq : shiftNilpotentOp * shiftNilpotentOp = 0 := by
      simpa [sq] using shiftNilpotentOp_sq
    calc 1 * -shiftNilpotentOp - -shiftNilpotentOp * (1 + shiftNilpotentOp)
        = shiftNilpotentOp * shiftNilpotentOp := by noncomm_ring
      _ = 0 := hsq
  have htensor : IsMSymmetric (2 + 1 - 1) (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) := by
    have h := isMSymmetric_tupleTensor_of_isMSymmetric (m₁ := 1) (m₂ := 2)
      (by omega) (by omega) h1_sym1 h2_sym2
    simpa using h
  exact ⟨A₁, B₁, A₂, B₂, hcomm A₁, hcomm B₁, hcomm A₂, hcomm B₂,
    hleft, hleft, h1_sym2, htensor, h2_not_sym1⟩

end NonStrictCounterexamples

end Papers.arxiv_2305_00898
