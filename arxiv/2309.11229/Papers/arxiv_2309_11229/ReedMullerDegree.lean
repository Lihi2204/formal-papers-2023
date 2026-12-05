module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinjie Gao, Haibin Kan, Yuan Li, Jiahua Xu,
   Qichun Wang, "Trace Monomial Boolean Functions with Large High-Order Nonlinearities",
   arXiv:2309.11229 (v1), https://arxiv.org/abs/2309.11229. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11229.Defs

import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reed–Muller Degree, Trace Monomials, Derivatives, and Linear Kernels

This module establishes the Reed–Muller degree and linear-kernel primitives for Boolean functions
over finite fields of characteristic $2$ (`arXiv:2309.11229v1`, Section 2 and `Proposition
\ref{equivalent}`).

## Main results

- `comp_linearMap_add_mem_rmCodeOver`, `nonlinearityOrder_comp_affineEquiv`: affine invariance of
  Reed–Muller codes and $r$-th order nonlinearity over $\mathbb{F}_{2^n}$.
- `deriv_mem_rmCodeOver`, `absTrace_mul_pow_mem_rmCodeOver`, `mem_rmCodeOver_one_iff`: derivatives
  lower algebraic degree by $1$; $\mathrm{tr}_n(c x^d)$ has degree at most $\mathrm{wt}(d)$;
  $\mathrm{RM}(1, n)$ consists of affine trace functions $\mathrm{tr}_n(\alpha x) + c$.
- `polarBilin`, `linearKernelSubmodule`, `linearKernel_comp_mul_left`,
  `finrank_linearKernelSubmodule_comp_mul_left`: polar bilinear form of a quadratic Boolean
  function, its linear kernel subspace $\mathcal{E}_q$, and the sharp scaling identity
  $\mathcal{E}_{f(ax)} = a^{-1} \mathcal{E}_f$ repairing `Proposition \ref{equivalent}`.

## Formalization notes

- `Proposition \ref{equivalent}` (`main.tex:590-596`): the claim
  $\mathcal{E}_{f(ax)} = \mathcal{E}_f$ fails when $\mathcal{E}_f$ is not $a^{-1}$-invariant;
  `linearKernel_comp_mul_left` proves the sharp relation
  $b \in \mathcal{E}_{f(ax)} \iff a b \in \mathcal{E}_f$ (preserving $\dim$).
-/

public section

open Finset

namespace Papers.arxiv_2309_11229

section ReedMullerAndDegrees

private lemma charP_two_of_algebra {F : Type*} [Field F] [Algebra (ZMod 2) F] :
    CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

/-- Every linear-plus-constant pullback preserves `rmCodeOver F r`. -/
theorem comp_linearMap_add_mem_rmCodeOver {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℤ} {f : F → ZMod 2} (hf : f ∈ rmCodeOver F r) (L : F →ₗ[ZMod 2] F) (c : F) :
    (fun x ↦ f (L x + c)) ∈ rmCodeOver F r := by
  by_cases hr : r < 0
  · rw [rmCodeOver_of_neg F hr] at hf ⊢
    rw [Submodule.mem_bot] at hf ⊢
    ext x
    simp [hf]
  · lift r to ℕ using (by omega)
    rw [mem_rmCodeOver_iff] at hf ⊢
    set n := Module.finrank (ZMod 2) F
    let B : Module.Basis (Fin n) (ZMod 2) F := Module.finBasis (ZMod 2) F
    let fvec : (Fin n → ZMod 2) → ZMod 2 := fun v ↦ f (B.equivFun.symm v)
    have hfvec : fvec ∈ TauCeti.reedMullerCode (ZMod 2) r n := hf
    let M : Matrix (Fin n) (Fin n) (ZMod 2) := fun m j ↦ B.equivFun (L (B m)) j
    let v₀ : Fin n → ZMod 2 := B.equivFun c
    have hpull : (fun v ↦ f (L (B.equivFun.symm v) + c)) =
        fun v ↦ fvec (fun j ↦ (∑ m : Fin n, v m * M m j) + v₀ j) := by
      ext v
      change f (L (B.equivFun.symm v) + c) =
        f (B.equivFun.symm fun j ↦ (∑ m : Fin n, v m * M m j) + v₀ j)
      congr 1
      apply B.equivFun.injective
      rw [B.equivFun.apply_symm_apply, map_add]
      ext j
      have hv : B.equivFun.symm v = ∑ m : Fin n, v m • B m :=
        Module.Basis.equivFun_symm_apply B v
      rw [hv, map_sum, map_sum]
      simp only [map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M, v₀]
    change (fun v ↦ f (L (B.equivFun.symm v) + c)) ∈ TauCeti.reedMullerCode (ZMod 2) (r : ℤ) n
    rw [hpull]
    have hlin : ∀ g ∈ TauCeti.reedMullerCode (ZMod 2) (r : ℤ) n,
        (fun v ↦ g (fun j ↦ (∑ m : Fin n, v m * M m j) + v₀ j)) ∈
          TauCeti.reedMullerCode (ZMod 2) (r : ℤ) n := by
      intro g hg
      rw [TauCeti.reedMullerCode_def] at hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨i, hi, rfl⟩
        rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff] at hi
        let P : MvPolynomial (Fin n) (ZMod 2) :=
          ∏ j : Fin n, MvPolynomial.X j ^ i j
        have hP_deg : P.totalDegree ≤ r := by
          have h1 : P.totalDegree ≤ ∑ j : Fin n, (MvPolynomial.X j ^ i j :
              MvPolynomial (Fin n) (ZMod 2)).totalDegree :=
            MvPolynomial.totalDegree_finsetProd _ _
          have h2 : ∑ j : Fin n, (MvPolynomial.X j ^ i j :
              MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ ∑ j : Fin n, i j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hdegX : (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 1 :=
              (MvPolynomial.totalDegree_X j).le
            exact (MvPolynomial.totalDegree_pow _ _).trans
              (by simpa only [mul_one] using Nat.mul_le_mul_left (i j) hdegX)
          have h3 : ((∑ j : Fin n, i j : ℕ) : ℤ) ≤ r := by
            have hhi := hi.2
            rwa [← Nat.cast_sum] at hhi
          omega
        let Q : MvPolynomial (Fin n) (ZMod 2) :=
          MvPolynomial.aeval (fun j ↦ (∑ k : Fin n, MvPolynomial.C (M k j) * MvPolynomial.X k) +
            MvPolynomial.C (v₀ j)) P
        have hQ_deg : Q.totalDegree ≤ r :=
          (TauCeti.totalDegree_aeval_affine_le (ZMod 2) M v₀ P).trans hP_deg
        have hQ_eval : (fun v ↦ TauCeti.monomialFun (ZMod 2) i
            (fun j ↦ (∑ m : Fin n, v m * M m j) + v₀ j)) =
            TauCeti.evalFuncLinearMap (ZMod 2) n Q := by
          ext v
          simp only [TauCeti.evalFuncLinearMap_apply, Q, P, map_prod, map_pow,
            MvPolynomial.aeval_X, TauCeti.monomialFun_apply]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          congr 1
          simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
            mul_comm]
        rw [hQ_eval]
        exact TauCeti.eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2) hQ_deg
      · exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        exact Submodule.add_mem _ hx hy
      · intro a x _ hx
        exact Submodule.smul_mem _ a hx
    exact hlin fvec hfvec

/-- Affine equivalences preserve Reed–Muller membership bidirectionally. -/
theorem comp_affineEquiv_mem_rmCodeOver_iff {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {r : ℤ} (f : F → ZMod 2) (e : F ≃ₗ[ZMod 2] F) (c : F) :
    (fun x ↦ f (e x + c)) ∈ rmCodeOver F r ↔ f ∈ rmCodeOver F r := by
  constructor
  · intro hf
    have hinv := comp_linearMap_add_mem_rmCodeOver hf e.symm.toLinearMap (-(e.symm c))
    have heq : (fun x ↦ f (e ((e.symm.toLinearMap) x + -(e.symm c)) + c)) = f := by
      ext x
      have _ := charP_two_of_algebra (F := F)
      simp only [LinearEquiv.coe_toLinearMap, map_add, LinearEquiv.apply_symm_apply,
        CharTwo.neg_eq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rwa [heq] at hinv
  · intro hf
    exact comp_linearMap_add_mem_rmCodeOver hf e.toLinearMap c

/-- Affine equivalences preserve $r$-th order nonlinearity `nonlinearityOrder`. -/
theorem nonlinearityOrder_comp_affineEquiv {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (r : ℤ) (f : F → ZMod 2) (e : F ≃ₗ[ZMod 2] F) (c : F) :
    nonlinearityOrder F r (fun x ↦ f (e x + c)) = nonlinearityOrder F r f := by
  let φ : F ≃ F :=
    { toFun := fun x ↦ e x + c
      invFun := fun y ↦ e.symm (y + -c)
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp }
  have heq : {d : ℕ | ∃ g ∈ rmCodeOver F r, hammingDist (fun x ↦ f (e x + c)) g = d} =
      {d : ℕ | ∃ g ∈ rmCodeOver F r, hammingDist f g = d} := by
    ext d
    constructor
    · rintro ⟨g, hg, rfl⟩
      let g' : F → ZMod 2 := fun y ↦ g (e.symm (y + (-c)))
      have hg' : g' ∈ rmCodeOver F r := by
        have := comp_linearMap_add_mem_rmCodeOver hg e.symm.toLinearMap (e.symm (-c))
        convert this using 1
        ext y
        simp [g', map_add]
      refine ⟨g', hg', ?_⟩
      simp only [hammingDist]
      symm
      refine Finset.card_bij (fun x _ ↦ φ x)
        (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ φ.injective h) (fun y hy ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simpa [φ, g'] using hx
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨φ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply y⟩
        simpa [φ, g'] using hy
    · rintro ⟨g, hg, rfl⟩
      refine ⟨fun x ↦ g (e x + c), comp_linearMap_add_mem_rmCodeOver hg e.toLinearMap c, ?_⟩
      simp only [hammingDist]
      refine Finset.card_bij (fun x _ ↦ φ x)
        (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ φ.injective h) (fun y hy ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨φ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply y⟩
        simpa [φ] using hy
  simp only [nonlinearityOrder_def, heq]

/-- Nonzero field scaling preserves $r$-th order nonlinearity. -/
theorem nonlinearityOrder_comp_mul_left {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (r : ℤ) (f : F → ZMod 2) {c : F} (hc : c ≠ 0) :
    nonlinearityOrder F r (fun x ↦ f (c * x)) = nonlinearityOrder F r f := by
  let e : F ≃ₗ[ZMod 2] F :=
    { toFun := fun x ↦ c * x
      map_add' := fun x y ↦ mul_add c x y
      map_smul' := fun a x ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        ring
      invFun := fun x ↦ c⁻¹ * x
      left_inv := fun x ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      right_inv := fun x ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] }
  simpa [e] using nonlinearityOrder_comp_affineEquiv r f e 0

private lemma totalDegree_prod_add_C_sub_prod_le {n : ℕ} (S : Finset (Fin n))
    (t : Fin n → ZMod 2) :
    ((∏ j ∈ S, (MvPolynomial.X j + MvPolynomial.C (t j)) : MvPolynomial (Fin n) (ZMod 2)) -
        ∏ j ∈ S, MvPolynomial.X j).totalDegree ≤ S.card - 1 := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    set P : MvPolynomial (Fin n) (ZMod 2) := ∏ j ∈ s, MvPolynomial.X j
    set P' : MvPolynomial (Fin n) (ZMod 2) :=
      ∏ j ∈ s, (MvPolynomial.X j + MvPolynomial.C (t j))
    have hid : (MvPolynomial.X a + MvPolynomial.C (t a)) * P' - MvPolynomial.X a * P =
        MvPolynomial.X a * (P' - P) + MvPolynomial.C (t a) * (P' - P) +
          MvPolynomial.C (t a) * P := by
      ring
    rw [hid]
    have hP : P.totalDegree ≤ s.card := by
      calc
        P.totalDegree ≤ ∑ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _j ∈ s, 1 := Finset.sum_le_sum fun j _ ↦ by rw [MvPolynomial.totalDegree_X]
        _ = s.card := by simp
    by_cases hs : s.card = 0
    · have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
      have hsub : P' - P = 0 := by simp [P, P', hs0]
      rw [hs0, Finset.card_empty, Nat.zero_add, Nat.sub_self, hsub, mul_zero, mul_zero,
        zero_add, zero_add]
      have hC : (MvPolynomial.C (t a) * P).totalDegree ≤
          (MvPolynomial.C (t a) : MvPolynomial (Fin n) (ZMod 2)).totalDegree + P.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      simp [P, hs0, MvPolynomial.totalDegree_C]
    · have h1 : (MvPolynomial.X a * (P' - P)).totalDegree ≤ s.card := by
        calc
          (MvPolynomial.X a * (P' - P)).totalDegree ≤
              (MvPolynomial.X a : MvPolynomial (Fin n) (ZMod 2)).totalDegree +
                (P' - P).totalDegree := MvPolynomial.totalDegree_mul _ _
          _ ≤ 1 + (s.card - 1) := by rw [MvPolynomial.totalDegree_X]; exact add_le_add le_rfl ih
          _ = s.card := by omega
      have h2 : (MvPolynomial.C (t a) * (P' - P)).totalDegree ≤ s.card := by
        calc
          (MvPolynomial.C (t a) * (P' - P)).totalDegree ≤
              (MvPolynomial.C (t a) : MvPolynomial (Fin n) (ZMod 2)).totalDegree +
                (P' - P).totalDegree := MvPolynomial.totalDegree_mul _ _
          _ ≤ 0 + (s.card - 1) := by rw [MvPolynomial.totalDegree_C]; exact add_le_add le_rfl ih
          _ ≤ s.card := by omega
      have h3 : (MvPolynomial.C (t a) * P).totalDegree ≤ s.card := by
        calc
          (MvPolynomial.C (t a) * P).totalDegree ≤
              (MvPolynomial.C (t a) : MvPolynomial (Fin n) (ZMod 2)).totalDegree +
                P.totalDegree := MvPolynomial.totalDegree_mul _ _
          _ ≤ 0 + s.card := by rw [MvPolynomial.totalDegree_C]; exact add_le_add le_rfl hP
          _ = s.card := zero_add _
      have hs1 : s.card + 1 - 1 = s.card := by omega
      rw [hs1]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)) h3)

/-- Taking a directional derivative lowers Reed–Muller degree by at least `1`. -/
theorem deriv_mem_rmCodeOver {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℤ} {f : F → ZMod 2} (hf : f ∈ rmCodeOver F r) (a : F) :
    deriv a f ∈ rmCodeOver F (r - 1) := by
  by_cases hr : r ≤ 0
  · rcases lt_or_eq_of_le hr with hlt | rfl
    · rw [rmCodeOver_of_neg F hlt, Submodule.mem_bot] at hf
      rw [hf, deriv_def]
      convert Submodule.zero_mem (rmCodeOver F (r - 1)) using 1
      ext x
      simp [CharTwo.add_self_eq_zero]
    · rw [mem_rmCodeOver_iff] at hf ⊢
      rw [TauCeti.reedMullerCode_def] at hf
      have hconst : ∀ g ∈ Submodule.span (ZMod 2)
          (TauCeti.monomialFun (ZMod 2) ''
            (TauCeti.reducedExponentsLE (Fintype.card (ZMod 2)) (0 : ℤ)
              (Module.finrank (ZMod 2) F) : Set (Fin (Module.finrank (ZMod 2) F) → ℕ))),
          ∀ u v, g u = g v := by
        intro g hg
        refine Submodule.span_induction ?_ (fun _ _ ↦ rfl)
          (fun x y _ _ hx hy u v ↦ by simp [hx u v, hy u v])
          (fun c x _ hx u v ↦ by simp [hx u v]) hg
        rintro _ ⟨i, hi, rfl⟩ u v
        rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff] at hi
        have hi0 : i = 0 := by
          ext j
          have hsum_le : ((∑ k, i k : ℕ) : ℤ) ≤ 0 := by
            have hhi := hi.2
            rwa [← Nat.cast_sum] at hhi
          have hsum : ∑ k, i k = 0 := by omega
          exact Finset.sum_eq_zero_iff.mp hsum j (Finset.mem_univ j)
        simp [hi0]
      rw [TauCeti.reedMullerCode_of_neg (ZMod 2) (by omega), Submodule.mem_bot]
      ext v
      have hx := hconst _ hf v ((Module.finBasis (ZMod 2) F).equivFun
        ((Module.finBasis (ZMod 2) F).equivFun.symm v + a))
      rw [LinearEquiv.symm_apply_apply] at hx
      simp only [deriv_apply, Pi.zero_apply]
      rw [← hx]
      exact CharTwo.add_self_eq_zero _
  · push Not at hr
    have hr1 : 0 ≤ r - 1 := by omega
    lift r - 1 to ℕ using hr1 with k hk
    have hr_eq : r = (k : ℤ) + 1 := by omega
    rw [hr_eq] at hf
    rw [mem_rmCodeOver_iff] at hf
    set n := Module.finrank (ZMod 2) F
    let B : Module.Basis (Fin n) (ZMod 2) F := Module.finBasis (ZMod 2) F
    let t : Fin n → ZMod 2 := B.equivFun a
    have hshift : ∀ g ∈ TauCeti.reedMullerCode (ZMod 2) ((k : ℤ) + 1) n,
        (fun v ↦ g v + g (v + t)) ∈ TauCeti.reedMullerCode (ZMod 2) (k : ℤ) n := by
      intro g hg
      rw [TauCeti.reedMullerCode_def] at hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨i, hi, rfl⟩
        rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff] at hi
        let S : Finset (Fin n) := Finset.univ.filter fun j ↦ i j = 1
        have hlt2 : ∀ j, i j < 2 := fun j ↦ by simpa [ZMod.card] using hi.1 j
        have hmon : ∀ v : Fin n → ZMod 2, TauCeti.monomialFun (ZMod 2) i v =
            ∏ j ∈ S, v j := by
          intro v
          rw [TauCeti.monomialFun_apply]
          have hprod : ∏ j : Fin n, v j ^ i j =
              ∏ j : Fin n, if i j = 1 then v j else 1 := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hij := hlt2 j
            interval_cases i j <;> simp
          rw [hprod, ← Finset.prod_filter]
        have hScard : S.card ≤ k + 1 := by
          have hsum : ∑ j : Fin n, i j = S.card := by
            have : ∀ j : Fin n, i j = if j ∈ S then 1 else 0 := fun j ↦ by
              have hij := hlt2 j
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              interval_cases i j <;> simp
            simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
              mul_one]
          have hsum_le : ((∑ j : Fin n, i j : ℕ) : ℤ) ≤ k + 1 := by
            have hhi := hi.2
            rwa [← Nat.cast_sum] at hhi
          omega
        let P : MvPolynomial (Fin n) (ZMod 2) :=
          (∏ j ∈ S, (MvPolynomial.X j + MvPolynomial.C (t j))) - ∏ j ∈ S, MvPolynomial.X j
        have hP_deg : P.totalDegree ≤ k :=
          (totalDegree_prod_add_C_sub_prod_le S t).trans (by omega)
        have heval : (fun v ↦ TauCeti.monomialFun (ZMod 2) i v +
            TauCeti.monomialFun (ZMod 2) i (v + t)) =
            TauCeti.evalFuncLinearMap (ZMod 2) n P := by
          ext v
          simp only [TauCeti.evalFuncLinearMap_apply, P, map_sub, map_prod, map_add,
            MvPolynomial.eval_X, MvPolynomial.eval_C, hmon, Pi.add_apply]
          rw [CharTwo.sub_eq_add, add_comm]
        rw [heval]
        exact TauCeti.eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2) hP_deg
      · convert Submodule.zero_mem (TauCeti.reedMullerCode (ZMod 2) (k : ℤ) n) using 1
        ext v; simp
      · intro x y _ _ hx hy
        convert Submodule.add_mem _ hx hy using 1
        ext v; simp only [Pi.add_apply]; ring
      · intro c x _ hx
        convert Submodule.smul_mem _ c hx using 1
        ext v; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hres := hshift _ hf
    rw [mem_rmCodeOver_iff]
    convert hres using 1
    ext v
    simp only [deriv_apply, t]
    congr 2
    calc
      B.equivFun.symm v + a
          = B.equivFun.symm v + B.equivFun.symm (B.equivFun a) := by
            rw [B.equivFun.symm_apply_apply]
      _ = B.equivFun.symm (v + B.equivFun a) := (map_add B.equivFun.symm _ _).symm

private lemma exists_mvPoly_linearMap_pow {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] :
    ∀ d : ℕ, ∀ (c : F) (φ : F →ₗ[ZMod 2] ZMod 2),
      ∃ P : MvPolynomial (Fin (Module.finrank (ZMod 2) F)) (ZMod 2),
        P.totalDegree ≤ binaryWeight d ∧
          ∀ v, MvPolynomial.eval v P =
            φ (c * ((Module.finBasis (ZMod 2) F).equivFun.symm v) ^ d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro c φ
    set n := Module.finrank (ZMod 2) F
    let B : Module.Basis (Fin n) (ZMod 2) F := Module.finBasis (ZMod 2) F
    rcases eq_or_ne d 0 with rfl | hd
    · refine ⟨MvPolynomial.C (φ c), by simp [binaryWeight_zero], fun v ↦ by simp⟩
    · rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
      · have hm_lt : m < 2 * m := by omega
        have _ := charP_two_of_algebra (F := F)
        let sqHom : F →ₗ[ZMod 2] F :=
          { toFun := fun y ↦ y ^ 2
            map_add' := fun x y ↦ by
              have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
              rw [add_sq, h2, zero_mul, zero_mul, add_zero]
            map_smul' := fun a y ↦ by
              have ha2 : ∀ z : ZMod 2, z ^ 2 = z := by decide
              rw [RingHom.id_apply, Algebra.smul_def, mul_pow, ← map_pow, ha2 a]
              simp [Algebra.smul_def] }
        let cMul : F →ₗ[ZMod 2] F :=
          { toFun := fun y ↦ c * y
            map_add' := fun x y ↦ mul_add c x y
            map_smul' := fun a y ↦ by rw [RingHom.id_apply, mul_smul_comm] }
        obtain ⟨P, hdeg, heval⟩ := ih m hm_lt 1 ((φ.comp cMul).comp sqHom)
        refine ⟨P, by simpa [binaryWeight_two_mul] using hdeg, fun v ↦ ?_⟩
        simpa [one_mul, cMul, sqHom, ← pow_mul, mul_comm 2 m] using heval v
      · have hm_lt : 2 * m < 2 * m + 1 := by omega
        have hstep : ∀ j : Fin n, ∃ Pj : MvPolynomial (Fin n) (ZMod 2),
            Pj.totalDegree ≤ binaryWeight (2 * m) ∧
              ∀ v, MvPolynomial.eval v Pj = φ ((c * B j) * (B.equivFun.symm v) ^ (2 * m)) :=
          fun j ↦ ih (2 * m) hm_lt (c * B j) φ
        choose Pj hPj_deg hPj_eval using hstep
        refine ⟨∑ j : Fin n, MvPolynomial.X j * Pj j, ?_, fun v ↦ ?_⟩
        · rw [binaryWeight_two_mul_add_one]
          refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h1 : (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 1 := by
            rw [MvPolynomial.totalDegree_X]
          have h2 : (Pj j).totalDegree ≤ binaryWeight m := by
            simpa [binaryWeight_two_mul] using hPj_deg j
          omega
        · rw [map_sum]
          have hv : B.equivFun.symm v = ∑ j : Fin n, v j • B j :=
            Module.Basis.equivFun_symm_apply B v
          calc
            ∑ j : Fin n, MvPolynomial.eval v (MvPolynomial.X j * Pj j)
                = ∑ j : Fin n, v j * φ ((c * B j) * (B.equivFun.symm v) ^ (2 * m)) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  simp only [map_mul, MvPolynomial.eval_X, hPj_eval j]
            _ = ∑ j : Fin n, φ ((v j • (c * B j)) * (B.equivFun.symm v) ^ (2 * m)) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [smul_mul_assoc, φ.map_smul, smul_eq_mul]
            _ = φ (∑ j : Fin n, (v j • (c * B j)) * (B.equivFun.symm v) ^ (2 * m)) := by
                  rw [← map_sum]
            _ = φ (c * (B.equivFun.symm v) ^ (2 * m + 1)) := by
                  congr 1
                  rw [pow_succ', mul_left_comm c (B.equivFun.symm v), hv, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [smul_mul_assoc, smul_mul_assoc, mul_comm c (B j), mul_assoc]

/-- A trace monomial $\mathrm{tr}_n(c x^d)$ has algebraic degree at most `binaryWeight d`. -/
theorem absTrace_mul_pow_mem_rmCodeOver {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (c : F) (d : ℕ) :
    (fun x : F ↦ absTrace F (c * x ^ d)) ∈ rmCodeOver F (binaryWeight d) := by
  obtain ⟨P, hdeg, heval⟩ := exists_mvPoly_linearMap_pow d c (absTraceLinearMap F)
  rw [mem_rmCodeOver_iff]
  have hfun : (fun v ↦ absTrace F (c * ((Module.finBasis (ZMod 2) F).equivFun.symm v) ^ d)) =
      TauCeti.evalFuncLinearMap (ZMod 2) (Module.finrank (ZMod 2) F) P := by
    ext v
    simp only [TauCeti.evalFuncLinearMap_apply, heval v, absTraceLinearMap_apply]
  rw [hfun]
  exact TauCeti.eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2) hdeg

/-- Linear trace maps $x \mapsto \mathrm{tr}_n(\alpha x)$ lie in $\mathrm{RM}(1, n)$. -/
lemma absTrace_mul_mem_rmCodeOver_one {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (α : F) : (fun x : F ↦ absTrace F (α * x)) ∈ rmCodeOver F 1 := by
  simpa [show binaryWeight 1 = 1 from by rw [show (1 : ℕ) = 2 * 0 + 1 by rfl,
    binaryWeight_two_mul_add_one, binaryWeight_zero]] using
    absTrace_mul_pow_mem_rmCodeOver α 1

/-- Characterization of $\mathrm{RM}(1, n)$ on `F → ZMod 2`: `g ∈ rmCodeOver F 1` iff
`g x = absTrace F (α * x) + c` for some `α : F` and `c : ZMod 2`. -/
theorem mem_rmCodeOver_one_iff {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {g : F → ZMod 2} :
    g ∈ rmCodeOver F 1 ↔ ∃ (α : F) (c : ZMod 2), g = fun x ↦ absTrace F (α * x) + c := by
  constructor
  · intro hg
    set n := Module.finrank (ZMod 2) F
    let B : Module.Basis (Fin n) (ZMod 2) F := Module.finBasis (ZMod 2) F
    rw [mem_rmCodeOver_iff, TauCeti.reedMullerCode_def] at hg
    have haff : ∀ h ∈ Submodule.span (ZMod 2)
        (TauCeti.monomialFun (ZMod 2) ''
          (TauCeti.reducedExponentsLE (Fintype.card (ZMod 2)) (1 : ℤ) n : Set (Fin n → ℕ))),
        ∃ (ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2), h = fun v ↦ ψ v + c := by
      intro h hh
      refine Submodule.span_induction ?_ ⟨0, 0, by ext v; simp⟩ ?_ ?_ hh
      · rintro _ ⟨i, hi, rfl⟩
        rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff] at hi
        have hsum : ∑ j : Fin n, i j ≤ 1 := by
          have hsum_le : ((∑ j : Fin n, i j : ℕ) : ℤ) ≤ 1 := by
            have hhi := hi.2
            rwa [← Nat.cast_sum] at hhi
          omega
        by_cases h0 : ∑ j : Fin n, i j = 0
        · have hi0 : i = 0 := by
            ext j
            exact Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j)
          refine ⟨0, 1, ?_⟩
          ext v
          simp [hi0]
        · have h1 : ∑ j : Fin n, i j = 1 := by omega
          have hex : ∃ j₀ : Fin n, i j₀ = 1 := by
            by_contra hnone
            push Not at hnone
            have hz : ∀ j : Fin n, i j = 0 := fun j ↦ by
              have hlt : i j < 2 := by simpa [ZMod.card] using hi.1 j
              have hne : i j ≠ 1 := hnone j
              omega
            simp [hz] at h1
          obtain ⟨j₀, hj₀⟩ := hex
          have hother : ∀ j ≠ j₀, i j = 0 := by
            intro j hj
            have hle : i j + i j₀ ≤ ∑ k : Fin n, i k := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), add_comm (i j₀)]
              refine Nat.add_le_add_right ?_ _
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
            omega
          refine ⟨LinearMap.proj j₀, 0, ?_⟩
          ext v
          simp only [LinearMap.proj_apply, add_zero, TauCeti.monomialFun_apply]
          rw [Fintype.prod_eq_single j₀ (fun j hj ↦ by rw [hother j hj, pow_zero]), hj₀, pow_one]
      · rintro _ _ _ _ ⟨ψ₁, c₁, rfl⟩ ⟨ψ₂, c₂, rfl⟩
        refine ⟨ψ₁ + ψ₂, c₁ + c₂, ?_⟩
        ext v; simp only [Pi.add_apply, LinearMap.add_apply]; ring
      · rintro a _ _ ⟨ψ, c, rfl⟩
        refine ⟨a • ψ, a * c, ?_⟩
        ext v; simp only [Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply]; ring
    obtain ⟨ψ, c, hψ⟩ := haff _ hg
    let φ : Module.Dual (ZMod 2) F := ψ.comp B.equivFun.toLinearMap
    let toDual : F →ₗ[ZMod 2] Module.Dual (ZMod 2) F :=
      { toFun := fun α ↦
          { toFun := fun x ↦ absTrace F (α * x)
            map_add' := fun x y ↦ by rw [mul_add, absTrace_add]
            map_smul' := fun r x ↦ by
              rw [RingHom.id_apply, Algebra.smul_def, mul_left_comm, ← Algebra.smul_def,
                absTrace_smul, smul_eq_mul] }
        map_add' := fun α₁ α₂ ↦ LinearMap.ext fun x ↦ by
          simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, add_mul, absTrace_add]
        map_smul' := fun r α ↦ LinearMap.ext fun x ↦ by
          change absTrace F ((r • α) * x) = r • absTrace F (α * x)
          rw [smul_mul_assoc, absTrace_smul, smul_eq_mul] }
    have hinj : Function.Injective toDual := by
      rw [injective_iff_map_eq_zero]
      intro α hα
      exact eq_zero_of_forall_absTrace_mul_eq_zero fun x ↦ LinearMap.congr_fun hα x
    have hsurj : Function.Surjective toDual :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := ZMod 2) (V := F)).symm).mp hinj
    obtain ⟨α, hα⟩ := hsurj φ
    refine ⟨α, c, ?_⟩
    ext x
    have hx := congrFun hψ (B.equivFun x)
    have hx' : g x = ψ (B.equivFun x) + c := by simpa [B] using hx
    have hφ : toDual α x = φ x := LinearMap.congr_fun hα x
    have hφ' : absTrace F (α * x) = ψ (B.equivFun x) := by
      simpa [toDual, φ] using hφ
    rw [hx', hφ']
  · rintro ⟨α, c, rfl⟩
    have h1 := absTrace_mul_mem_rmCodeOver_one α
    have h2 := const_mem_rmCodeOver F (r := 1) (by omega) c
    exact (rmCodeOver F 1).add_mem h1 h2

end ReedMullerAndDegrees

section PolarAndLinearKernel

/-- For a quadratic Boolean function `q`, `polarMap q` is additive in the first argument. -/
theorem polarMap_add_left_of_isQuadratic {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {q : F → ZMod 2} (hq : IsQuadraticFunction F q) (x₁ x₂ y : F) :
    polarMap q (x₁ + x₂) y = polarMap q x₁ y + polarMap q x₂ y := by
  have hder : deriv y q ∈ rmCodeOver F 1 := by
    simpa using deriv_mem_rmCodeOver ((isQuadraticFunction_iff F).mp hq) y
  obtain ⟨α, c, hαc⟩ := (mem_rmCodeOver_one_iff).mp hder
  have hpolar : ∀ u : F, polarMap q u y = absTrace F (α * u) := fun u ↦ by
    rw [polarMap_eq_deriv_add_deriv_zero, hαc]
    simp only [mul_zero, absTrace_zero, zero_add]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hpolar, hpolar, hpolar, mul_add, absTrace_add]

/-- The associated `ZMod 2`-bilinear form of a quadratic Boolean function. -/
noncomputable def polarBilin {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {q : F → ZMod 2} (hq : IsQuadraticFunction F q) : LinearMap.BilinForm (ZMod 2) F :=
  { toFun := fun x ↦
      { toFun := fun y ↦ polarMap q x y
        map_add' := fun y₁ y₂ ↦ by
          rw [polarMap_comm q x (y₁ + y₂), polarMap_add_left_of_isQuadratic hq,
            polarMap_comm q y₁ x, polarMap_comm q y₂ x]
        map_smul' := fun c y ↦ by
          have hc : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          rcases hc c with rfl | rfl
          · have hz : ∀ u v : ZMod 2, u + v + u + v = 0 := by decide
            simp [hz]
          · simp }
    map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ polarMap_add_left_of_isQuadratic hq x₁ x₂ y
    map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
      have hc : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hc c with rfl | rfl
      · have hz : ∀ u v : ZMod 2, u + u + v + v = 0 := by decide
        simp [hz]
      · simp }

lemma polarBilin_apply {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {q : F → ZMod 2} (hq : IsQuadraticFunction F q) (x y : F) :
    polarBilin hq x y = polarMap q x y := by
  rw [polarBilin]
  rfl

lemma polarBilin_isAlt {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {q : F → ZMod 2} (hq : IsQuadraticFunction F q) : (polarBilin hq).IsAlt :=
  fun x ↦ by rw [polarBilin_apply, polarMap_self]

/-- The linear kernel $\mathcal{E}_q$ of a quadratic function as a `Submodule (ZMod 2) F`. -/
noncomputable def linearKernelSubmodule {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {q : F → ZMod 2} (hq : IsQuadraticFunction F q) : Submodule (ZMod 2) F :=
  LinearMap.ker (polarBilin hq)

lemma linearKernelSubmodule_def {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {q : F → ZMod 2} (hq : IsQuadraticFunction F q) :
    linearKernelSubmodule hq = LinearMap.ker (polarBilin hq) := by
  rw [linearKernelSubmodule]

lemma mem_linearKernelSubmodule_iff {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {q : F → ZMod 2} (hq : IsQuadraticFunction F q) {b : F} :
    b ∈ linearKernelSubmodule hq ↔ b ∈ linearKernel F q := by
  rw [linearKernelSubmodule, LinearMap.mem_ker, mem_linearKernel_iff_polarMap_eq_zero]
  constructor
  · intro hb x
    rw [polarMap_comm, ← polarBilin_apply hq b x, hb]
    simp
  · intro hb
    ext x
    rw [polarBilin_apply, polarMap_comm, hb x]
    rfl

lemma coe_linearKernelSubmodule {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {q : F → ZMod 2} (hq : IsQuadraticFunction F q) :
    (linearKernelSubmodule hq : Set F) = linearKernel F q := by
  ext b
  exact mem_linearKernelSubmodule_iff hq

lemma card_linearKernelSubmodule {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {q : F → ZMod 2} (hq : IsQuadraticFunction F q) :
    Nat.card (linearKernelSubmodule hq) =
      2 ^ Module.finrank (ZMod 2) (linearKernelSubmodule hq) := by
  let _ : Fintype (linearKernelSubmodule hq) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, BooleanFunction.card_eq_two_pow_finrank]

/-- Repaired `Proposition \ref{equivalent}`: scaling `f` by a nonzero `a` scales the linear kernel
by `a⁻¹`, i.e., `b ∈ linearKernel F (fun x ↦ f (a * x)) ↔ a * b ∈ linearKernel F f`. -/
theorem linearKernel_comp_mul_left {F : Type*} [Field F] (f : F → ZMod 2) {a b : F}
    (ha : a ≠ 0) :
    b ∈ linearKernel F (fun x ↦ f (a * x)) ↔ a * b ∈ linearKernel F f := by
  simp only [mem_linearKernel_iff]
  have hmul : Function.Bijective (fun x : F ↦ a * x) :=
    ⟨fun x y h ↦ mul_left_cancel₀ ha h, fun y ↦ ⟨a⁻¹ * y, by
      dsimp only
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]⟩⟩
  have hderiv : ∀ c : ZMod 2,
      (∀ x : F, deriv b (fun y ↦ f (a * y)) x = c) ↔
        (∀ y : F, deriv (a * b) f y = c) := fun c ↦ by
    have hf' : ∀ x : F, deriv b (fun y ↦ f (a * y)) x = deriv (a * b) f (a * x) :=
      fun x ↦ deriv_comp_mul b a f x
    simp_rw [hf']
    exact (hmul.2.forall (p := fun y ↦ deriv (a * b) f y = c)).symm
  rw [hderiv 0, hderiv 1]

/-- Scaling by a nonzero field element preserves the dimension of the linear kernel of a
quadratic Boolean function. -/
theorem finrank_linearKernelSubmodule_comp_mul_left {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {q : F → ZMod 2} (hq : IsQuadraticFunction F q) {a : F} (ha : a ≠ 0)
    (hq' : IsQuadraticFunction F (fun x ↦ q (a * x))) :
    Module.finrank (ZMod 2) (linearKernelSubmodule hq') =
      Module.finrank (ZMod 2) (linearKernelSubmodule hq) := by
  let e : linearKernelSubmodule hq' ≃ₗ[ZMod 2] linearKernelSubmodule hq :=
    { toFun := fun b ↦ ⟨a * b.1, (mem_linearKernelSubmodule_iff hq).mpr
        ((linearKernel_comp_mul_left q ha).mp ((mem_linearKernelSubmodule_iff hq').mp b.2))⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add a x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (by
        change a * (r • x.1) = r • (a * x.1)
        rw [mul_smul_comm])
      invFun := fun b ↦ ⟨a⁻¹ * b.1, (mem_linearKernelSubmodule_iff hq').mpr
        ((linearKernel_comp_mul_left q ha).mpr (by
          rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
          exact (mem_linearKernelSubmodule_iff hq).mp b.2))⟩
      left_inv := fun b ↦ Subtype.ext (by
        dsimp only
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul])
      right_inv := fun b ↦ Subtype.ext (by
        dsimp only
        rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]) }
  exact e.finrank_eq

end PolarAndLinearKernel

end Papers.arxiv_2309_11229
