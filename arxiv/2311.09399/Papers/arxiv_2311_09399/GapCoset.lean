module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dmitry Krachun and Fedor Petrov,
"Tight lower bound on |A+\lambda A| for algebraic integer \lambda",
arXiv:2311.09399 (v1), https://arxiv.org/abs/2311.09399.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_09399/README.md.
-/

public import PaperLib.Combinatorics.Additive.GeneralizedProgression.Basic
public import Papers.arxiv_2311_09399.LinearReductions
public import Papers.arxiv_2311_09399.DenseBox

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case 2 Step 3: Coset Disjointness for Sums of Dilates

Formalization of Step 3 of Case 2 in the proof of Theorem 1 given Lemma 3.1 of Krachun and
Petrov (`arXiv:2311.09399v1`), proving that the sum-of-dilates images `A_i + T_ℤ A_i` of the
fibers of `A` along the Krylov coordinate subspace `α` are pairwise disjoint under an explicit
properness threshold `step3KOf`. All results are proved under standard Lean axioms.

## Main declarations

* `exists_int_poly_inv_one_add`: integer polynomial inverse of `1 + T_ℤ` when
  `det (intEndToReal (1 + T_ℤ)) ≠ 0`.
* `step3KOf`, `two_mul_le_step3KOf`, `four_le_step3KOf`, `one_le_step3KOf`: explicit
  properness threshold depending only on `T_ℤ`, `lam`, `k'`, and progression dimension `n`.
* `step3_cosets_sumDilate_disjoint`: pairwise disjointness of `A_i + T_ℤ A_i` across distinct
  cosets of the Krylov coordinate subspace `α`.

## Source correspondence

`arXiv:2311.09399v1`: Section 3.3, Case 2, Step 3 (ll. 659–673).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09399

open Finset AddCommGroup
open scoped Polynomial

/-! ### 1. Integer polynomial inverse of `1 + T_ℤ` -/

private noncomputable def invOneAddDenom {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ)) : ℕ :=
  ((1 + T_ℤ).charpoly.coeff 0).natAbs

private noncomputable def invOneAddPoly {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ)) : ℤ[X] :=
  if 0 < (1 + T_ℤ).charpoly.coeff 0 then
    (-(1 + T_ℤ).charpoly.divX).comp (1 + Polynomial.X)
  else
    ((1 + T_ℤ).charpoly.divX).comp (1 + Polynomial.X)

private lemma invOneAdd_spec {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (hdet : LinearMap.det (intEndToReal (1 + T_ℤ)) ≠ 0) :
    1 ≤ invOneAddDenom T_ℤ ∧
      ∀ v : Fin d → ℤ,
        (Polynomial.aeval T_ℤ (invOneAddPoly T_ℤ)) (v + T_ℤ v) =
          (invOneAddDenom T_ℤ : ℤ) • v := by
  have hdetZ : LinearMap.det (1 + T_ℤ) ≠ 0 := fun h0 ↦
    hdet (by rw [det_intEndToReal, h0, Int.cast_zero])
  have hsign := LinearMap.det_eq_sign_charpoly_coeff (1 + T_ℤ)
  have hc0_ne : (1 + T_ℤ).charpoly.coeff 0 ≠ 0 := fun hc0 ↦
    hdetZ (by rw [hsign, hc0, mul_zero])
  have hD_pos : 1 ≤ invOneAddDenom T_ℤ := Int.natAbs_pos.mpr hc0_ne
  refine ⟨hD_pos, fun v ↦ ?_⟩
  set p := (1 + T_ℤ).charpoly
  have hp_eq : p = Polynomial.X * p.divX + Polynomial.C (p.coeff 0) :=
    (Polynomial.X_mul_divX_add p).symm
  have haeval0 : Polynomial.aeval (1 + T_ℤ) p = 0 := LinearMap.aeval_self_charpoly (1 + T_ℤ)
  have hrel : (1 + T_ℤ) * Polynomial.aeval (1 + T_ℤ) p.divX +
      algebraMap ℤ (Module.End ℤ (Fin d → ℤ)) (p.coeff 0) = 0 := by
    have h1 := congrArg (Polynomial.aeval (1 + T_ℤ)) hp_eq
    simpa [haeval0] using h1.symm
  have hcomm : Polynomial.aeval (1 + T_ℤ) p.divX * (1 + T_ℤ) =
      (1 + T_ℤ) * Polynomial.aeval (1 + T_ℤ) p.divX := by
    have hX : Polynomial.aeval (1 + T_ℤ) (p.divX * Polynomial.X) =
        Polynomial.aeval (1 + T_ℤ) (Polynomial.X * p.divX) := by rw [mul_comm]
    simpa using hX
  have hmul_pos : Polynomial.aeval (1 + T_ℤ) (-p.divX) * (1 + T_ℤ) =
      algebraMap ℤ (Module.End ℤ (Fin d → ℤ)) (p.coeff 0) := by
    rw [map_neg, neg_mul, hcomm]
    exact neg_eq_of_add_eq_zero_right hrel
  have hmul_neg : Polynomial.aeval (1 + T_ℤ) p.divX * (1 + T_ℤ) =
      algebraMap ℤ (Module.End ℤ (Fin d → ℤ)) (-p.coeff 0) := by
    rw [hcomm, map_neg]
    exact eq_neg_of_add_eq_zero_left hrel
  have h1T : (1 + T_ℤ) v = v + T_ℤ v := rfl
  have haeval_comp : ∀ q : ℤ[X],
      Polynomial.aeval T_ℤ (q.comp (1 + Polynomial.X)) =
        Polynomial.aeval (1 + T_ℤ) q := fun q ↦ by
    rw [Polynomial.aeval_comp]
    simp
  dsimp only [invOneAddPoly, invOneAddDenom]
  split_ifs with hpos
  · rw [haeval_comp, ← h1T, ← mul_apply_eq_comp, hmul_pos]
    have hcast : ((p.coeff 0).natAbs : ℤ) = p.coeff 0 := Int.natAbs_of_nonneg hpos.le
    rw [hcast]; rfl
  · rw [haeval_comp, ← h1T, ← mul_apply_eq_comp, hmul_neg]
    have hneg : p.coeff 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc0_ne
    have hcast : ((p.coeff 0).natAbs : ℤ) = -p.coeff 0 := Int.ofNat_natAbs_of_nonpos hneg.le
    rw [hcast]; rfl

/-- If `det (intEndToReal (1 + T_ℤ)) ≠ 0`, there exist `D ≥ 1` and `f : ℤ[X]` such that
`f(T_ℤ)(v + T_ℤ v) = D • v` for all `v : Fin d → ℤ`. -/
theorem exists_int_poly_inv_one_add {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (hdet : LinearMap.det (intEndToReal (1 + T_ℤ)) ≠ 0) :
    ∃ (D : ℕ) (f : ℤ[X]), 1 ≤ D ∧
      ∀ v : Fin d → ℤ, (Polynomial.aeval T_ℤ f) (v + T_ℤ v) = (D : ℤ) • v :=
  ⟨invOneAddDenom T_ℤ, invOneAddPoly T_ℤ, invOneAdd_spec T_ℤ hdet⟩

/-! ### 2. Explicit properness threshold and Krylov reduction -/

private noncomputable def invOneAddRem {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ)) (j : Fin d) :
    ℤ[X] :=
  (invOneAddPoly T_ℤ * Polynomial.X ^ (j : ℕ)) %ₘ T_ℤ.charpoly

private noncomputable def invOneAddRemBound {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ)) : ℕ :=
  Finset.univ.sup fun j : Fin d ↦
    Finset.univ.sup fun i : Fin d ↦ ((invOneAddRem T_ℤ j).coeff i.1).natAbs

/-- Explicit properness threshold `step3KOf T_ℤ lam k' n` for Step 3 coset disjointness,
depending only on `T_ℤ`, `lam`, `k'`, and the progression dimension `n`. -/
noncomputable def step3KOf {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ)) (lam k' n : ℕ) : ℕ :=
  let K₁ := 2 * coeffDenomBound k' n * invOneAddDenom T_ℤ
  let K₂ := 4 * d ^ 2 * coeffNumBound k' n * invOneAddRemBound T_ℤ * k' ^ 2
  max (max (2 * k') 4) (max (max K₁ K₂) lam)

/-- `step3KOf T_ℤ lam k' n` is at least `2 * k'`. -/
theorem two_mul_le_step3KOf {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ)) (lam k' n : ℕ) :
    2 * k' ≤ step3KOf T_ℤ lam k' n :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- `step3KOf T_ℤ lam k' n` is at least `4`. -/
theorem four_le_step3KOf {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ)) (lam k' n : ℕ) :
    4 ≤ step3KOf T_ℤ lam k' n :=
  (le_max_right _ _).trans (le_max_left _ _)

/-- Positivity of `step3KOf T_ℤ lam k' n`. -/
theorem one_le_step3KOf {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ)) (lam k' n : ℕ) :
    1 ≤ step3KOf T_ℤ lam k' n :=
  (by omega : 1 ≤ 4).trans (four_le_step3KOf T_ℤ lam k' n)

private lemma charpoly_natDegree_fin {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ)) :
    T_ℤ.charpoly.natDegree = d := by
  rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]

private lemma aeval_invOneAddPoly_krylov {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (w₀ : Fin d → ℤ) (j : Fin d) :
    Polynomial.aeval T_ℤ (invOneAddPoly T_ℤ) ((T_ℤ ^ (j : ℕ)) w₀) =
      ∑ i : Fin d, (invOneAddRem T_ℤ j).coeff i.1 • (T_ℤ ^ (i : ℕ)) w₀ := by
  have hmonic : T_ℤ.charpoly.Monic := T_ℤ.charpoly_monic
  have hdeg : T_ℤ.charpoly.natDegree = d := charpoly_natDegree_fin T_ℤ
  have hne1 : T_ℤ.charpoly ≠ 1 := fun h1 ↦ by
    have : T_ℤ.charpoly.natDegree = 0 := by rw [h1, Polynomial.natDegree_one]
    omega
  have hrem_deg : (invOneAddRem T_ℤ j).natDegree < d :=
    lt_of_lt_of_eq (Polynomial.natDegree_modByMonic_lt _ hmonic hne1) hdeg
  have hdiv := Polynomial.modByMonic_add_div
    (invOneAddPoly T_ℤ * Polynomial.X ^ (j : ℕ)) T_ℤ.charpoly
  have haeval_eq : Polynomial.aeval T_ℤ (invOneAddPoly T_ℤ * Polynomial.X ^ (j : ℕ)) =
      Polynomial.aeval T_ℤ (invOneAddRem T_ℤ j) := by
    have h1 := congrArg (Polynomial.aeval T_ℤ) hdiv
    rw [map_add, map_mul, LinearMap.aeval_self_charpoly, zero_mul, add_zero] at h1
    exact h1.symm
  have hlhs : Polynomial.aeval T_ℤ (invOneAddPoly T_ℤ) ((T_ℤ ^ (j : ℕ)) w₀) =
      Polynomial.aeval T_ℤ (invOneAddPoly T_ℤ * Polynomial.X ^ (j : ℕ)) w₀ := by
    simp [map_mul, map_pow]
  rw [hlhs, haeval_eq]
  have hpoly_sum : invOneAddRem T_ℤ j =
      ∑ i : Fin d, Polynomial.C ((invOneAddRem T_ℤ j).coeff i.1) * Polynomial.X ^ (i : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.C ((invOneAddRem T_ℤ j).coeff k) *
      Polynomial.X ^ k)]
    exact Polynomial.as_sum_range_C_mul_X_pow' (invOneAddRem T_ℤ j) hrem_deg
  conv_lhs => rw [hpoly_sum]
  simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, LinearMap.sum_apply,
    mul_apply_eq_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

private lemma centeredProgression_eval_sum {G ι : Type*} [AddCommGroup G]
    (P : CenteredProgression G) (s : Finset ι) (f : ι → Fin P.dim → ℤ) :
    P.eval (∑ i ∈ s, f i) = ∑ i ∈ s, P.eval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, P.eval_add, ih]

/-! ### 3. Coset disjointness of `A_i + T_ℤ A_i` -/

/-- **Step 3**: If `y₁ + T_ℤ x₁ = y₂ + T_ℤ x₂` for `x₁, y₁, x₂, y₂ ∈ A` with
`P.coord 1 x₁ - P.coord 1 y₁ ∈ α` and `P.coord 1 x₂ - P.coord 1 y₂ ∈ α`, then
`P.coord 1 x₁ - P.coord 1 x₂ ∈ α`. -/
theorem step3_cosets_sumDilate_disjoint {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (hdet : LinearMap.det (intEndToReal (1 + T_ℤ)) ≠ 0)
    (P : CenteredProgression (Fin d → ℤ))
    (A : Finset (Fin d → ℤ))
    (hA_sub : A ⊆ P.toFinset) (hTA_sub : A.image T_ℤ ⊆ P.toFinset)
    (j₀ : Fin P.dim) (L : ℕ) (hLmax : ∀ s, P.length s ≤ L)
    (lam k' : ℕ) (hKprop : P.IsKProper (step3KOf T_ℤ lam k' P.dim)) :
    let w : Fin d → Fin d → ℤ := fun j ↦ (T_ℤ ^ (j : ℕ)) (P.step j₀)
    let u : Fin d → Fin P.dim → ℤ := fun j ↦ P.coord k' ((lam : ℤ) • w j)
    let α : Submodule ℚ (Fin P.dim → ℚ) :=
      Submodule.span ℚ (Set.range fun j : Fin d ↦ fun s ↦ (u j s : ℚ))
    (∀ j : Fin d, (lam : ℤ) • w j ∈ (P.dilate k').toFinset) →
    (∀ j : Fin d, ∀ s : Fin P.dim,
      u j s ≠ 0 → |u j s| ≤ (k' : ℤ) ∧ L ≤ k' * P.length s) →
    ∀ {x₁ y₁ x₂ y₂ : Fin d → ℤ}, x₁ ∈ A → y₁ ∈ A → x₂ ∈ A → y₂ ∈ A →
      (fun s ↦ ((P.coord 1 x₁ s - P.coord 1 y₁ s : ℤ) : ℚ)) ∈ α →
      (fun s ↦ ((P.coord 1 x₂ s - P.coord 1 y₂ s : ℤ) : ℚ)) ∈ α →
      y₁ + T_ℤ x₁ = y₂ + T_ℤ x₂ →
      (fun s ↦ ((P.coord 1 x₁ s - P.coord 1 x₂ s : ℤ) : ℚ)) ∈ α := by
  intro w u α hw_mem hu_bound x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ h1 h2 heq
  set K := step3KOf T_ℤ lam k' P.dim
  have hP_4 : P.IsKProper 4 := hKprop.mono (four_le_step3KOf T_ℤ lam k' P.dim)
  have hu_le : ∀ (j : Fin d) (s : Fin P.dim), |u j s| ≤ (k' : ℤ) := by
    intro j s
    by_cases h0 : u j s = 0
    · rw [h0, abs_zero]
      exact Int.natCast_nonneg k'
    · exact (hu_bound j s h0).1
  have hu_eval : ∀ j : Fin d, P.eval (u j) = (lam : ℤ) • w j := by
    intro j
    have hm := hw_mem j
    rw [← Finset.mem_coe, CenteredProgression.coe_toFinset] at hm
    exact P.eval_coord hm
  have hx₁P : x₁ ∈ (P.dilate 1).toSet := by
    simpa [CenteredProgression.dilate_one, ← CenteredProgression.coe_toFinset] using hA_sub hx₁
  have hy₁P : y₁ ∈ (P.dilate 1).toSet := by
    simpa [CenteredProgression.dilate_one, ← CenteredProgression.coe_toFinset] using hA_sub hy₁
  have hx₂P : x₂ ∈ (P.dilate 1).toSet := by
    simpa [CenteredProgression.dilate_one, ← CenteredProgression.coe_toFinset] using hA_sub hx₂
  have hy₂P : y₂ ∈ (P.dilate 1).toSet := by
    simpa [CenteredProgression.dilate_one, ← CenteredProgression.coe_toFinset] using hA_sub hy₂
  have hTx₁P : T_ℤ x₁ ∈ P.toSet := by
    rw [← CenteredProgression.coe_toFinset]
    exact hTA_sub (Finset.mem_image_of_mem T_ℤ hx₁)
  have hTx₂P : T_ℤ x₂ ∈ P.toSet := by
    rw [← CenteredProgression.coe_toFinset]
    exact hTA_sub (Finset.mem_image_of_mem T_ℤ hx₂)
  set z := (x₁ - x₂) + T_ℤ (x₁ - x₂)
  have hz_eq : z = (x₁ - y₁) - (x₂ - y₂) := by
    dsimp only [z]
    rw [map_sub]
    have hTsub : T_ℤ x₁ - T_ℤ x₂ = y₂ - y₁ := by
      have : y₁ + T_ℤ x₁ - y₁ - T_ℤ x₂ = y₂ + T_ℤ x₂ - y₁ - T_ℤ x₂ := by rw [heq]
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    rw [hTsub]; abel
  have hxy₁_mem : x₁ - y₁ ∈ (P.dilate 2).toSet := by
    rw [← P.toSet_sub_toSet]
    exact Set.sub_mem_sub (by simpa using hx₁P) (by simpa using hy₁P)
  have hxy₂_mem : x₂ - y₂ ∈ (P.dilate 2).toSet := by
    rw [← P.toSet_sub_toSet]
    exact Set.sub_mem_sub (by simpa using hx₂P) (by simpa using hy₂P)
  have hz_mem : z ∈ (P.dilate 4).toSet := by
    have hxx : x₁ - x₂ ∈ (P.dilate 2).toSet := by
      rw [← P.toSet_sub_toSet]
      exact Set.sub_mem_sub (by simpa using hx₁P) (by simpa using hx₂P)
    have hTxx : T_ℤ x₁ - T_ℤ x₂ ∈ (P.dilate 2).toSet := by
      rw [← P.toSet_sub_toSet]
      exact Set.sub_mem_sub hTx₁P hTx₂P
    have hz_add : z = (x₁ - x₂) + (T_ℤ x₁ - T_ℤ x₂) := by
      dsimp only [z]; rw [map_sub]
    rw [hz_add, show (4 : ℕ) = 2 + 2 from rfl, ← P.dilate_toSet_add_dilate_toSet 2 2]
    exact Set.add_mem_add hxx hTxx
  set zc := P.coord 4 z
  have hzc_eq : zc = (P.coord 1 x₁ - P.coord 1 y₁) - (P.coord 1 x₂ - P.coord 1 y₂) := by
    dsimp only [zc]
    rw [hz_eq, P.coord_sub hxy₁_mem hxy₂_mem (by omega) hP_4,
      P.coord_sub hx₁P hy₁P (by omega) hP_4, P.coord_sub hx₂P hy₂P (by omega) hP_4,
      P.coord_eq_coord_of_le hx₁P (by omega) hP_4, P.coord_eq_coord_of_le hy₁P (by omega) hP_4,
      P.coord_eq_coord_of_le hx₂P (by omega) hP_4, P.coord_eq_coord_of_le hy₂P (by omega) hP_4]
  have hzc_mem_α : (fun s ↦ (zc s : ℚ)) ∈ α := by
    have hsub := α.sub_mem h1 h2
    have hfun : (fun s ↦ (zc s : ℚ)) =
        (fun s ↦ ((P.coord 1 x₁ s - P.coord 1 y₁ s : ℤ) : ℚ)) -
        (fun s ↦ ((P.coord 1 x₂ s - P.coord 1 y₂ s : ℤ) : ℚ)) := by
      ext s
      simp only [hzc_eq, Pi.sub_apply, Int.cast_sub]
    rwa [hfun]
  obtain ⟨s₀, hs₀_pos, hs₀_le, c, hs₀_comb, hc_le⟩ :=
    exists_int_linear_combination_bounded u hu_le zc hzc_mem_α
  have hzc_sup : (Finset.univ.sup fun s : Fin P.dim ↦ (zc s).natAbs) ≤ 4 * L := by
    refine Finset.sup_le fun s _ ↦ ?_
    have h4 := P.abs_coord_le 4 z s
    rw [Int.abs_eq_natAbs] at h4
    have hnat : (zc s).natAbs ≤ 4 * P.length s := by exact_mod_cast h4
    exact hnat.trans (Nat.mul_le_mul_left 4 (hLmax s))
  have hc_bound : ∀ j : Fin d, |c j| ≤ (coeffNumBound k' P.dim : ℤ) * (4 * L : ℤ) := fun j ↦
    (hc_le j).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hzc_sup) (Int.natCast_nonneg _))
  have hs₀z_eq : s₀ • z = ∑ j : Fin d, c j • ((lam : ℤ) • w j) := by
    have h1 := congrArg P.eval hs₀_comb
    rw [P.eval_zsmul, P.eval_coord hz_mem, centeredProgression_eval_sum] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [P.eval_zsmul, hu_eval j]
  obtain ⟨hD_pos, hinv_spec⟩ := invOneAdd_spec T_ℤ hdet
  set D := invOneAddDenom T_ℤ
  set f := invOneAddPoly T_ℤ
  set m : Fin d → ℤ := fun i ↦ ∑ j : Fin d, c j * (invOneAddRem T_ℤ j).coeff i.1
  have hlhs_apply : Polynomial.aeval T_ℤ f (s₀ • z) = (s₀ * (D : ℤ)) • (x₁ - x₂) := by
    rw [map_zsmul, hinv_spec (x₁ - x₂), smul_smul]
  have hrhs_apply : Polynomial.aeval T_ℤ f (∑ j : Fin d, c j • ((lam : ℤ) • w j)) =
      ∑ i : Fin d, m i • ((lam : ℤ) • w i) := by
    rw [map_sum]
    have hstep : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        Polynomial.aeval T_ℤ f (c j • ((lam : ℤ) • w j)) =
        ∑ i : Fin d, (c j * (invOneAddRem T_ℤ j).coeff i.1) • ((lam : ℤ) • w i) := by
      intro j _
      rw [map_zsmul, map_zsmul, aeval_invOneAddPoly_krylov hd T_ℤ (P.step j₀) j,
        Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul, smul_smul]
      congr 1; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]
  have hgroup_eq : (s₀ * (D : ℤ)) • (x₁ - x₂) = ∑ i : Fin d, m i • ((lam : ℤ) • w i) := by
    rw [← hlhs_apply, hs₀z_eq, hrhs_apply]
  set vL : Fin P.dim → ℤ := (s₀ * (D : ℤ)) • (P.coord 1 x₁ - P.coord 1 x₂)
  set vR : Fin P.dim → ℤ := ∑ i : Fin d, m i • u i
  have hvL_eval : P.eval vL = (s₀ * (D : ℤ)) • (x₁ - x₂) := by
    dsimp only [vL]
    rw [P.eval_zsmul, P.eval_sub, P.eval_coord hx₁P, P.eval_coord hx₂P]
  have hvR_eval : P.eval vR = ∑ i : Fin d, m i • ((lam : ℤ) • w i) := by
    dsimp only [vR]
    rw [centeredProgression_eval_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [P.eval_zsmul, hu_eval i]
  have hvL_le : ∀ s : Fin P.dim, |vL s| ≤ (K : ℤ) * (P.length s : ℤ) := by
    intro s
    have hK₁ : 2 * coeffDenomBound k' P.dim * D ≤ K :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    have hdiff_le : |P.coord 1 x₁ s - P.coord 1 x₂ s| ≤ 2 * (P.length s : ℤ) := by
      have hx1 := P.abs_coord_le 1 x₁ s
      have hx2 := P.abs_coord_le 1 x₂ s
      simp only [Nat.cast_one, one_mul] at hx1 hx2
      calc
        |P.coord 1 x₁ s - P.coord 1 x₂ s| ≤ |P.coord 1 x₁ s| + |P.coord 1 x₂ s| :=
          abs_sub _ _
        _ ≤ (P.length s : ℤ) + (P.length s : ℤ) := add_le_add hx1 hx2
        _ = 2 * (P.length s : ℤ) := by ring
    have hsD_le : |s₀ * (D : ℤ)| ≤ (coeffDenomBound k' P.dim : ℤ) * (D : ℤ) := by
      rw [abs_of_nonneg (mul_nonneg (by omega) (Int.natCast_nonneg D))]
      exact mul_le_mul_of_nonneg_right hs₀_le (Int.natCast_nonneg D)
    dsimp only [vL]
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    calc
      |s₀ * (D : ℤ)| * |P.coord 1 x₁ s - P.coord 1 x₂ s|
        ≤ ((coeffDenomBound k' P.dim : ℤ) * (D : ℤ)) * (2 * (P.length s : ℤ)) :=
          mul_le_mul hsD_le hdiff_le (abs_nonneg _) (by positivity)
      _ = ((2 * coeffDenomBound k' P.dim * D : ℕ) : ℤ) * (P.length s : ℤ) := by
          push_cast; ring
      _ ≤ (K : ℤ) * (P.length s : ℤ) :=
          mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hK₁) (Int.natCast_nonneg _)
  have hvR_le : ∀ s : Fin P.dim, |vR s| ≤ (K : ℤ) * (P.length s : ℤ) := by
    intro s
    have hK₂ : 4 * d ^ 2 * coeffNumBound k' P.dim * invOneAddRemBound T_ℤ * k' ^ 2 ≤ K :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    have hm_le : ∀ i : Fin d,
        |m i| ≤ (d : ℤ) * ((coeffNumBound k' P.dim : ℤ) * (4 * L : ℤ)) *
          (invOneAddRemBound T_ℤ : ℤ) := fun i ↦ by
      dsimp only [m]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
          |c j * (invOneAddRem T_ℤ j).coeff i.1| ≤
            ((coeffNumBound k' P.dim : ℤ) * (4 * L : ℤ)) * (invOneAddRemBound T_ℤ : ℤ) := by
        intro j _
        rw [abs_mul]
        have hrem_le : |(invOneAddRem T_ℤ j).coeff i.1| ≤ (invOneAddRemBound T_ℤ : ℤ) := by
          rw [Int.abs_eq_natAbs]
          have hle1 : ((invOneAddRem T_ℤ j).coeff i.1).natAbs ≤
              Finset.univ.sup (fun i' : Fin d ↦ ((invOneAddRem T_ℤ j).coeff i'.1).natAbs) :=
            Finset.le_sup (f := fun i' : Fin d ↦ ((invOneAddRem T_ℤ j).coeff i'.1).natAbs)
              (Finset.mem_univ i)
          have hle2 : (Finset.univ.sup fun i' : Fin d ↦
                ((invOneAddRem T_ℤ j).coeff i'.1).natAbs) ≤ invOneAddRemBound T_ℤ :=
            Finset.le_sup (f := fun j' : Fin d ↦
              Finset.univ.sup fun i' : Fin d ↦ ((invOneAddRem T_ℤ j').coeff i'.1).natAbs)
              (Finset.mem_univ j)
          exact Int.ofNat_le.mpr (hle1.trans hle2)
        exact mul_le_mul (hc_bound j) hrem_le (abs_nonneg _) (by positivity)
      exact (Finset.sum_le_sum hterm).trans (by
        simp [Finset.sum_const, mul_assoc])
    dsimp only [vR]
    rw [Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        |(m i • u i) s| ≤
          ((4 * d * coeffNumBound k' P.dim * invOneAddRemBound T_ℤ * k' ^ 2 : ℕ) : ℤ) *
            (P.length s : ℤ) := by
      intro i _
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      by_cases huis : u i s = 0
      · rw [huis, abs_zero, mul_zero]; positivity
      · have hL_le : (L : ℤ) ≤ (k' : ℤ) * (P.length s : ℤ) := by
          exact_mod_cast (hu_bound i s huis).2
        calc
          |m i| * |u i s|
            ≤ ((d : ℤ) * ((coeffNumBound k' P.dim : ℤ) * (4 * L : ℤ)) *
                (invOneAddRemBound T_ℤ : ℤ)) * (k' : ℤ) :=
              mul_le_mul (hm_le i) (hu_le i s) (abs_nonneg _) (by positivity)
          _ = (4 * (d : ℤ) * (coeffNumBound k' P.dim : ℤ) * (invOneAddRemBound T_ℤ : ℤ) *
                (k' : ℤ)) * (L : ℤ) := by ring
          _ ≤ (4 * (d : ℤ) * (coeffNumBound k' P.dim : ℤ) * (invOneAddRemBound T_ℤ : ℤ) *
                (k' : ℤ)) * ((k' : ℤ) * (P.length s : ℤ)) :=
              mul_le_mul_of_nonneg_left hL_le (by positivity)
          _ = ((4 * d * coeffNumBound k' P.dim * invOneAddRemBound T_ℤ * k' ^ 2 : ℕ) : ℤ) *
                (P.length s : ℤ) := by push_cast; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hnat : d * (4 * d * coeffNumBound k' P.dim * invOneAddRemBound T_ℤ * k' ^ 2) =
        4 * d ^ 2 * coeffNumBound k' P.dim * invOneAddRemBound T_ℤ * k' ^ 2 := by ring
    calc
      (d : ℤ) * (((4 * d * coeffNumBound k' P.dim * invOneAddRemBound T_ℤ * k' ^ 2 : ℕ) : ℤ) *
          (P.length s : ℤ))
        = ((4 * d ^ 2 * coeffNumBound k' P.dim * invOneAddRemBound T_ℤ * k' ^ 2 : ℕ) : ℤ) *
            (P.length s : ℤ) := by rw [← hnat]; push_cast; ring
      _ ≤ (K : ℤ) * (P.length s : ℤ) :=
          mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hK₂) (Int.natCast_nonneg _)
  have hv_eq : vL = vR := by
    rw [← P.coord_eval hvL_le hKprop, ← P.coord_eval hvR_le hKprop, hvL_eval, hvR_eval, hgroup_eq]
  have hmem_smul : ((s₀ * (D : ℤ) : ℤ) : ℚ) •
      (fun s ↦ ((P.coord 1 x₁ s - P.coord 1 x₂ s : ℤ) : ℚ)) ∈ α := by
    have hsum_mem : (∑ i : Fin d, (m i : ℚ) • (fun s ↦ (u i s : ℚ))) ∈ α :=
      Submodule.sum_mem α fun i _ ↦
        Submodule.smul_mem α (m i : ℚ) (Submodule.subset_span ⟨i, rfl⟩)
    have hfun : ((s₀ * (D : ℤ) : ℤ) : ℚ) •
        (fun s ↦ ((P.coord 1 x₁ s - P.coord 1 x₂ s : ℤ) : ℚ)) =
        ∑ i : Fin d, (m i : ℚ) • (fun s ↦ (u i s : ℚ)) := by
      ext s
      have hs_eq := congrFun hv_eq s
      dsimp only [vL, vR] at hs_eq
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      have hcast := congrArg (algebraMap ℤ ℚ) hs_eq
      simpa [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul] using hcast
    rwa [hfun]
  have hsD_ne : ((s₀ * (D : ℤ) : ℤ) : ℚ) ≠ 0 := by
    have hpos : 0 < s₀ * (D : ℤ) := mul_pos (by omega) (by exact_mod_cast hD_pos)
    exact_mod_cast hpos.ne'
  have hres := α.smul_mem ((s₀ * (D : ℤ) : ℤ) : ℚ)⁻¹ hmem_smul
  rwa [inv_smul_smul₀ hsD_ne] at hres

end Papers.arxiv_2311_09399
