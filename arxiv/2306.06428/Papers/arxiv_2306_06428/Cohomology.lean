module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhash Mondal, Ripan Saha, "Nijenhuis
   operators on Leibniz algebras", arXiv:2306.06428, https://arxiv.org/abs/2306.06428, DOI:
   https://doi.org/10.1016/j.geomphys.2023.105057. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06428.OperatorCohomology
public import Papers.arxiv_2306_06428.BasicsAndExamples

import TauCeti.Data.Fin.Tuple.Basic

/-!
# Nijenhuis Cochain Map, Mapping-Cone Cohomology, and Low-Degree Interface

This module completes the formalization of Section 4 of Bibhash Mondal and Ripan Saha,
*Nijenhuis operators on Leibniz algebras* (`arXiv:2306.06428v1`):

1. **Nijenhuis cochain map**: defines `cochainPhi` recursively via `LinearMap.uncurryLeft`, proves
   its closed-form inclusion-exclusion formula `cochainPhi_apply` and coadjoint Lie derivative
   compatibility, and proves `cochainPhi_{n+1} ∘ δ^n = opCoboundary^n ∘ cochainPhi_n` in all
   degrees `n ≥ 0` (alongside `paperLiteralPhi` for the literal source display and counterexamples
   on `DemirLeibniz ℝ`).
2. **Mapping-cone cochain complex**: defines `NlaCochain`, `nlaCoboundary`, `nlaCocycles`,
   `nlaCoboundaries`, `nlaCohomology`, and `nlaCochainComplex`, and proves `nlaCoboundary² = 0`
   together with `nlaCohomologyEquivModuleCatHomology`.
3. **Curried low-degree interface**: defines `curriedPhi1`, `curriedPhi2`, `curriedOpD0`,
   `curriedOpD1`, `nlaD1`, `nlaD2`, low-degree currying equivalences, and `mkNlaCohomology2` for
   formal deformation theory and abelian extensions.

## Main declarations

- `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.cochainPhi`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.cochainPhi_apply`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.paperLiteralPhi`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.cochainPhi_comp_coboundary`.
- `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.NlaCochain`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.nlaCoboundary`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.nlaCoboundary_comp_nlaCoboundary`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.nlaCohomology`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.nlaCochainComplex`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.nlaCohomologyEquivModuleCatHomology`.
- `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.curriedPhi1`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.curriedPhi2`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.curriedOpD0`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.curriedOpD1`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.nlaD1`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.nlaD2`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.mkNlaCohomology2`.
- `Papers.arxiv_2306_06428.DemirLeibniz.not_paperLiteralPhi_intertwines_unadjustedOpCoboundary`,
  `Papers.arxiv_2306_06428.DemirLeibniz.not_cochainPhi_intertwines_unadjustedOpCoboundary`,
  `Papers.arxiv_2306_06428.DemirLeibniz.not_paperLiteralPhi_intertwines_opCoboundary`.

## Source correspondence

- `main.tex`, `\label{chap4}` (lines 441–503):
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.cochainPhi`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.paperLiteralPhi`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.cochainPhi_comp_coboundary`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.NlaCochain`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.nlaCoboundary`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.nlaCoboundary_comp_nlaCoboundary`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.nlaCohomology`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06428

open CategoryTheory

namespace NijenhuisLeibnizBimodule

universe u v w

/-! ### Nijenhuis cochain map and coboundary intertwining -/

section CochainPhi

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {N : L →ₗ[R] L}

/-- Nijenhuis cochain map `φ^n : C^n(L; V) →ₗ[R] C^n(L; V)` defined recursively via
`LinearMap.uncurryLeft`, acting as `id` in degree `0` and satisfying
`ι_x (φ^{n+1} f) = φ^n (ι_{N x} f) - B.op ∘ (φ^n (ι_x f))`. -/
def cochainPhi (B : NijenhuisLeibnizBimodule R L V N) :
    (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V
  | 0 => LinearMap.id
  | n + 1 =>
    { toFun := fun f ↦ LinearMap.uncurryLeft
        { toFun := fun x ↦
            B.cochainPhi n (LeibnizBimodule.leibnizInterior R (N x) f) -
              B.compOp n (B.cochainPhi n (LeibnizBimodule.leibnizInterior R x f))
          map_add' := fun _ _ ↦ by
            simp only [map_add, LeibnizBimodule.leibnizInterior_add]; abel
          map_smul' := fun _ _ ↦ by
            simp only [map_smul, LeibnizBimodule.leibnizInterior_smul, smul_sub, RingHom.id_apply] }
      map_add' := fun _ _ ↦ LeibnizBimodule.ext_of_leibnizInterior fun x ↦ by
        have h1 : ∀ h : L →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V,
            LeibnizBimodule.leibnizInterior R x h.uncurryLeft = h x := fun _ ↦ rfl
        rw [map_add, h1, h1, h1]; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add]; abel
      map_smul' := fun _ _ ↦ LeibnizBimodule.ext_of_leibnizInterior fun x ↦ by
        have h1 : ∀ h : L →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V,
            LeibnizBimodule.leibnizInterior R x h.uncurryLeft = h x := fun _ ↦ rfl
        rw [map_smul, h1, h1]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, RingHom.id_apply, smul_sub] }

@[simp] theorem cochainPhi_zero (B : NijenhuisLeibnizBimodule R L V N) :
    B.cochainPhi 0 = LinearMap.id := rfl

@[simp] theorem leibnizInterior_cochainPhi_succ (B : NijenhuisLeibnizBimodule R L V N) (n : ℕ)
    (x : L) (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) V) :
    LeibnizBimodule.leibnizInterior R x (B.cochainPhi (n + 1) f) =
      B.cochainPhi n (LeibnizBimodule.leibnizInterior R (N x) f) -
        B.op.compMultilinearMap (B.cochainPhi n (LeibnizBimodule.leibnizInterior R x f)) := rfl

private noncomputable def finsetSuccSumEquiv (n : ℕ) :
    Finset (Fin n) ⊕ Finset (Fin n) ≃ Finset (Fin (n + 1)) where
  toFun := Sum.elim (Finset.map ⟨Fin.succ, Fin.succ_injective n⟩)
    (fun T ↦ insert 0 (T.map ⟨Fin.succ, Fin.succ_injective n⟩))
  invFun S :=
    let T := S.preimage Fin.succ (Fin.succ_injective n).injOn
    if (0 : Fin (n + 1)) ∈ S then Sum.inr T else Sum.inl T
  left_inv s := by
    cases s with
    | inl T =>
      have h0 : (0 : Fin (n + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective n⟩ := by simp
      simp only [Sum.elim_inl, h0, ↓reduceIte, Sum.inl.injEq]; ext j; simp
    | inr T =>
      have h0 : (0 : Fin (n + 1)) ∈ insert 0 (T.map ⟨Fin.succ, Fin.succ_injective n⟩) :=
        Finset.mem_insert_self _ _
      simp only [Sum.elim_inr, h0, ↓reduceIte, Sum.inr.injEq]; ext j; simp
  right_inv S := by
    by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp only [h0, ↓reduceIte, Sum.elim_inr,
      Sum.elim_inl] <;> ext k <;> cases k using Fin.cases <;> simp [h0]

/-- Explicit closed-form inclusion-exclusion evaluation formula for `B.cochainPhi n f x`. -/
@[simp, grind =] theorem cochainPhi_apply (B : NijenhuisLeibnizBimodule R L V N) :
    ∀ (n : ℕ) (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V) (x : Fin n → L),
      B.cochainPhi n f x =
        ∑ S : Finset (Fin n),
          (-1 : ℤ) ^ S.card •
            (B.op ^ S.card) (f (fun i ↦ if i ∈ S then x i else N (x i)))
  | 0, f, x => by
    have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
    have hx : (fun i : Fin 0 ↦ if i ∈ (∅ : Finset (Fin 0)) then x i else N (x i)) = x :=
      Subsingleton.elim _ _
    rw [cochainPhi_zero, LinearMap.id_apply, Fintype.sum_unique, hdef, Finset.card_empty,
      pow_zero, one_zsmul, pow_zero, hx]; rfl
  | n + 1, f, x => by
    have hsplit := Fintype.sum_equiv (finsetSuccSumEquiv n).symm
      (fun S : Finset (Fin (n + 1)) ↦
        (-1 : ℤ) ^ S.card • (B.op ^ S.card) (f (fun i ↦ if i ∈ S then x i else N (x i))))
      (fun s : Finset (Fin n) ⊕ Finset (Fin n) ↦
        (-1 : ℤ) ^ (finsetSuccSumEquiv n s).card •
          (B.op ^ (finsetSuccSumEquiv n s).card)
            (f (fun i ↦ if i ∈ finsetSuccSumEquiv n s then x i else N (x i)))) (fun _ ↦ by simp)
    rw [hsplit, Fintype.sum_sum_type]
    have hL : (∑ T : Finset (Fin n),
        (-1 : ℤ) ^ (finsetSuccSumEquiv n (Sum.inl T)).card •
          (B.op ^ (finsetSuccSumEquiv n (Sum.inl T)).card)
            (f (fun i ↦ if i ∈ finsetSuccSumEquiv n (Sum.inl T) then x i else N (x i)))) =
        B.cochainPhi n (LeibnizBimodule.leibnizInterior R (N (x 0)) f) (Fin.tail x) := by
      rw [B.cochainPhi_apply n]; refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hcard : (finsetSuccSumEquiv n (Sum.inl T)).card = T.card := by simp [finsetSuccSumEquiv]
      have harg : (fun i : Fin (n + 1) ↦
          if i ∈ finsetSuccSumEquiv n (Sum.inl T) then x i else N (x i)) =
          Fin.cons (N (x 0)) (fun j : Fin n ↦ if j ∈ T then x j.succ else N (x j.succ)) := by
        ext i; cases i using Fin.cases <;> simp [finsetSuccSumEquiv]
      rw [hcard, harg]; rfl
    have hR : (∑ T : Finset (Fin n),
        (-1 : ℤ) ^ (finsetSuccSumEquiv n (Sum.inr T)).card •
          (B.op ^ (finsetSuccSumEquiv n (Sum.inr T)).card)
            (f (fun i ↦ if i ∈ finsetSuccSumEquiv n (Sum.inr T) then x i else N (x i)))) =
        -B.op (B.cochainPhi n (LeibnizBimodule.leibnizInterior R (x 0) f) (Fin.tail x)) := by
      rw [B.cochainPhi_apply n, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have h0 : (0 : Fin (n + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective n⟩ := by simp
      have hcard : (finsetSuccSumEquiv n (Sum.inr T)).card = T.card + 1 := by
        simp [finsetSuccSumEquiv, Finset.card_insert_of_notMem h0]
      have harg : (fun i : Fin (n + 1) ↦
          if i ∈ finsetSuccSumEquiv n (Sum.inr T) then x i else N (x i)) =
          Fin.cons (x 0) (fun j : Fin n ↦ if j ∈ T then x j.succ else N (x j.succ)) := by
        ext i; cases i using Fin.cases <;> simp [finsetSuccSumEquiv]
      rw [hcard, harg, pow_succ, mul_neg_one, neg_smul, map_zsmul, pow_succ']; rfl
    rw [hL, hR, ← sub_eq_add_neg]
    have hstep : B.cochainPhi (n + 1) f x =
        LeibnizBimodule.leibnizInterior R (x 0) (B.cochainPhi (n + 1) f) (Fin.tail x) := by
      rw [LeibnizBimodule.leibnizInterior_apply, Fin.cons_self_tail]
    rw [hstep, leibnizInterior_cochainPhi_succ, sub_apply,
      LinearMap.compMultilinearMap_apply]

/-- Degree-`0` evaluation formula `B.cochainPhi 0 f₀ x = f₀ x`. -/
theorem cochainPhi_zero_apply (B : NijenhuisLeibnizBimodule R L V N)
    (f₀ : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) V) (x : Fin 0 → L) :
    B.cochainPhi 0 f₀ x = f₀ x := rfl

/-- Degree-`1` evaluation formula `B.cochainPhi 1 f x = f ![N (x 0)] - B.op (f ![x 0])`. -/
theorem cochainPhi_one_apply (B : NijenhuisLeibnizBimodule R L V N)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ L) V) (x : Fin 1 → L) :
    B.cochainPhi 1 f x = f ![N (x 0)] - B.op (f ![x 0]) := by
  rw [show B.cochainPhi 1 f x = LeibnizBimodule.leibnizInterior R (x 0)
      (B.cochainPhi 1 f) (Fin.tail x) from by
    rw [LeibnizBimodule.leibnizInterior_apply, Fin.cons_self_tail],
    leibnizInterior_cochainPhi_succ, sub_apply, LinearMap.compMultilinearMap_apply,
    cochainPhi_zero_apply, cochainPhi_zero_apply, LeibnizBimodule.leibnizInterior_apply,
    LeibnizBimodule.leibnizInterior_apply]
  have hcons : ∀ a : L, Fin.cons a (Fin.tail x) = ![a] := fun a ↦ by ext i; fin_cases i; rfl
  rw [hcons, hcons]

/-- Degree-`2` evaluation formula for `B.cochainPhi 2`. -/
theorem cochainPhi_two_apply (B : NijenhuisLeibnizBimodule R L V N)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ L) V) (x : Fin 2 → L) :
    B.cochainPhi 2 f x =
      f ![N (x 0), N (x 1)] - B.op (f ![x 0, N (x 1)]) - B.op (f ![N (x 0), x 1]) +
        B.op (B.op (f ![x 0, x 1])) := by
  rw [show B.cochainPhi 2 f x = LeibnizBimodule.leibnizInterior R (x 0)
      (B.cochainPhi 2 f) (Fin.tail x) from by
    rw [LeibnizBimodule.leibnizInterior_apply, Fin.cons_self_tail],
    leibnizInterior_cochainPhi_succ, sub_apply, LinearMap.compMultilinearMap_apply,
    cochainPhi_one_apply, cochainPhi_one_apply, LeibnizBimodule.leibnizInterior_apply,
    LeibnizBimodule.leibnizInterior_apply, LeibnizBimodule.leibnizInterior_apply,
    LeibnizBimodule.leibnizInterior_apply]
  have htail : Fin.tail x 0 = x 1 := rfl
  have hcons : ∀ a b : L, Fin.cons a ![b] = ![a, b] := fun a b ↦ by ext i; fin_cases i <;> rfl
  rw [htail, hcons, hcons, hcons, hcons, map_sub]; abel

/-- Literal cochain map formula from the source text. -/
def paperLiteralPhi (B : NijenhuisLeibnizBimodule R L V N) :
    (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V
  | 0 => LinearMap.id
  | n + 1 =>
    { toFun := fun f ↦
        f.compLinearMap (fun _ ↦ N) -
          ∑ i : Fin (n + 1), B.op.compMultilinearMap
            (f.compLinearMap (Function.update (fun _ ↦ N) i LinearMap.id)) +
          B.op.compMultilinearMap (B.op.compMultilinearMap f)
      map_add' := fun _ _ ↦ by
        ext x
        simp only [add_apply, sub_apply, sum_apply,
          MultilinearMap.compLinearMap_apply, LinearMap.compMultilinearMap_apply, map_add,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun _ _ ↦ by
        ext x
        simp only [smul_apply, sub_apply, add_apply,
          sum_apply, MultilinearMap.compLinearMap_apply,
          LinearMap.compMultilinearMap_apply, map_smul, Finset.smul_sum, RingHom.id_apply,
          smul_sub, smul_add] }

@[simp] theorem paperLiteralPhi_zero_apply (B : NijenhuisLeibnizBimodule R L V N)
    (f₀ : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) V) (x : Fin 0 → L) :
    B.paperLiteralPhi 0 f₀ x = f₀ x := rfl

@[simp] theorem paperLiteralPhi_succ_apply (B : NijenhuisLeibnizBimodule R L V N) (n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) V) (x : Fin (n + 1) → L) :
    B.paperLiteralPhi (n + 1) f x =
      f (N ∘ x) - ∑ i : Fin (n + 1), B.op (f (Function.update (N ∘ x) i (x i))) +
        B.op (B.op (f x)) := by
  simp only [paperLiteralPhi, LinearMap.coe_mk, AddHom.coe_mk, add_apply,
    sub_apply, sum_apply, MultilinearMap.compLinearMap_apply,
    LinearMap.compMultilinearMap_apply]
  congr 2; refine congrArg (Finset.sum Finset.univ) (funext fun i ↦ ?_)
  refine congrArg B.op (congrArg f (funext fun j ↦ ?_))
  rcases eq_or_ne j i with rfl | hne <;> simp [Function.update_of_ne, *]

/-- Compatibility of `B.cochainPhi` with `coadjointLieDeriv` and `B.opLieDeriv`. -/
theorem cochainPhi_coadjointLieDeriv (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    ∀ (x : L) (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V),
      B.cochainPhi n (B.toLeibnizBimodule.coadjointLieDeriv n (N x) f) -
        B.op.compMultilinearMap (B.cochainPhi n (B.toLeibnizBimodule.coadjointLieDeriv n x f)) =
        B.opLieDeriv hN n x (B.cochainPhi n f) := by
  induction n with
  | zero => intro x f; ext v; simp
  | succ n ih =>
    intro x f; refine LeibnizBimodule.ext_of_leibnizInterior fun y ↦ ?_
    have hcomp_eq : ∀ (k : ℕ) (h : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V),
        B.op.compMultilinearMap h = B.compOp k h := fun _ _ ↦ rfl
    have hcommOp : ∀ h : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V,
        B.opLieDeriv hN n x (B.compOp n h) = B.compOp n (B.opLieDeriv hN n x h) :=
      fun h ↦ B.opLieDeriv_compOp hN n x h
    have hih1 := ih x (LeibnizBimodule.leibnizInterior R (N y) f)
    have hih2 := ih x (LeibnizBimodule.leibnizInterior R y f)
    rw [hcomp_eq] at hih1 hih2
    rw [map_sub, hcomp_eq (n + 1), leibnizInterior_compOp, leibnizInterior_cochainPhi_succ,
      leibnizInterior_cochainPhi_succ, B.toLeibnizBimodule.leibnizInterior_coadjointLieDeriv,
      B.toLeibnizBimodule.leibnizInterior_coadjointLieDeriv,
      B.toLeibnizBimodule.leibnizInterior_coadjointLieDeriv,
      B.toLeibnizBimodule.leibnizInterior_coadjointLieDeriv,
      B.leibnizInterior_opLieDeriv hN n x y (B.cochainPhi (n + 1) f),
      leibnizInterior_cochainPhi_succ, leibnizInterior_cochainPhi_succ,
      leibnizInterior_cochainPhi_succ, hN.map_nijenhuisBracket x y,
      nijenhuisBracket_apply]
    simp only [LeibnizBimodule.leibnizInterior_add, LeibnizBimodule.leibnizInterior_sub,
      hcomp_eq, map_add, map_sub, hcommOp]
    rw [← hih1, ← hih2]; simp only [map_sub]; abel

/-- Pointwise form of the cochain-map commutation relation:
`B.cochainPhi (n + 1) (B.toLeibnizBimodule.coboundary n f) =
  B.opCoboundary hN n (B.cochainPhi n f)`. -/
theorem cochainPhi_coboundary_apply (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    ∀ f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V,
      B.cochainPhi (n + 1) (B.toLeibnizBimodule.coboundary n f) =
        B.opCoboundary hN n (B.cochainPhi n f) := by
  induction n with
  | zero =>
    intro f₀; ext x
    rw [cochainPhi_one_apply, LeibnizBimodule.coboundary_zero_apply,
      LeibnizBimodule.coboundary_zero_apply, opCoboundary_zero_apply, cochainPhi_zero_apply]
    have h1 : (![N (x 0)] : Fin 1 → L) 0 = N (x 0) := rfl
    have h2 : (![x 0] : Fin 1 → L) 0 = x 0 := rfl
    rw [h1, h2, map_neg]; abel
  | succ n ih =>
    intro f; refine LeibnizBimodule.ext_of_leibnizInterior fun x ↦ ?_
    have hcomp_eq : ∀ (k : ℕ) (h : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V),
        B.op.compMultilinearMap h = B.compOp k h := fun _ _ ↦ rfl
    have hlie := B.cochainPhi_coadjointLieDeriv hN (n + 1) x f
    have hco := B.opCoboundary_compOp hN n (B.cochainPhi n (LeibnizBimodule.leibnizInterior R x f))
    rw [hcomp_eq] at hlie; rw [hcomp_eq (n + 1), hcomp_eq n] at hco
    rw [leibnizInterior_cochainPhi_succ,
      B.toLeibnizBimodule.leibnizInterior_coboundary_succ n (N x) f,
      B.toLeibnizBimodule.leibnizInterior_coboundary_succ n x f,
      B.leibnizInterior_opCoboundary_succ hN n x (B.cochainPhi (n + 1) f),
      leibnizInterior_cochainPhi_succ,
      hcomp_eq, map_sub, map_sub, ih, ih, map_sub, hcomp_eq, hco]
    simp only [map_sub]; rw [← hlie]; abel

/-- Operator form of the cochain-map commutation relation:
`(B.cochainPhi (n + 1)).comp (B.toLeibnizBimodule.coboundary n) =
  (B.opCoboundary hN n).comp (B.cochainPhi n)`. -/
theorem cochainPhi_comp_coboundary (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    (B.cochainPhi (n + 1)).comp (B.toLeibnizBimodule.coboundary n) =
      (B.opCoboundary hN n).comp (B.cochainPhi n) :=
  LinearMap.ext (B.cochainPhi_coboundary_apply hN n)

end CochainPhi

/-! ### Mapping-cone cochain complex and cohomology `H^n_{NLA}(L, V)` -/

section NlaCochainSpace

variable (R : Type u) (L : Type v) (V : Type w) [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

/-- Graded mapping-cone cochain spaces `C^n_{NLA}(L, V)` (`C^0_{LA}` in degree `0` and
`C^{n+1}_{LA} × C^n_{NO}` in degree `n + 1`). -/
def NlaCochain : ℕ → Type (max v w)
  | 0 => MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) V
  | n + 1 =>
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) V ×
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V

/-- Additive commutative group structure on `NlaCochain R L V n`. -/
instance instAddCommGroupNlaCochain (n : ℕ) : AddCommGroup (NlaCochain R L V n) :=
  match n with
  | 0 => inferInstanceAs (AddCommGroup (MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) V))
  | n + 1 => inferInstanceAs (AddCommGroup
      (MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) V ×
        MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V))

/-- `R`-module structure on `NlaCochain R L V n`. -/
instance instModuleNlaCochain (n : ℕ) : Module R (NlaCochain R L V n) :=
  match n with
  | 0 => inferInstanceAs (Module R (MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) V))
  | n + 1 => inferInstanceAs (Module R
      (MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) V ×
        MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V))

/-- Canonical `R`-linear identification `NlaCochain R L V 0 ≃ₗ[R] CL^0(L; V)`. -/
def nlaCochainZeroEquiv :
    NlaCochain R L V 0 ≃ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) V where
  toFun x := x; invFun x := x; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Canonical `R`-linear identification
`NlaCochain R L V (n + 1) ≃ₗ[R] CL^{n+1}(L; V) × CL^n(L; V)`. -/
def nlaCochainSuccEquiv (n : ℕ) : NlaCochain R L V (n + 1) ≃ₗ[R]
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) V ×
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V where
  toFun x := x; invFun x := x; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

end NlaCochainSpace

section NlaCochainComplex

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {N : L →ₗ[R] L}

/-- Mapping-cone differential `d^n : C^n_{NLA}(L, V) →ₗ[R] C^{n+1}_{NLA}(L, V)`. -/
def nlaCoboundary (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) :
    (n : ℕ) → NlaCochain R L V n →ₗ[R] NlaCochain R L V (n + 1)
  | 0 => (nlaCochainSuccEquiv R L V 0).symm.toLinearMap.comp
      (((B.toLeibnizBimodule.coboundary 0).prod (-B.cochainPhi 0)).comp
        (nlaCochainZeroEquiv R L V).toLinearMap)
  | n + 1 => (nlaCochainSuccEquiv R L V (n + 1)).symm.toLinearMap.comp
      ((((B.toLeibnizBimodule.coboundary (n + 1)).comp (LinearMap.fst R _ _)).prod
        ((-B.opCoboundary hN n).comp (LinearMap.snd R _ _) -
          (B.cochainPhi (n + 1)).comp (LinearMap.fst R _ _))).comp
        (nlaCochainSuccEquiv R L V n).toLinearMap)

@[simp] theorem nlaCoboundary_zero_apply (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (f₀ : NlaCochain R L V 0) :
    B.nlaCoboundary hN 0 f₀ =
      (nlaCochainSuccEquiv R L V 0).symm
        (B.toLeibnizBimodule.coboundary 0 (nlaCochainZeroEquiv R L V f₀),
          -B.cochainPhi 0 (nlaCochainZeroEquiv R L V f₀)) := rfl

@[simp] theorem nlaCoboundary_succ_apply (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) (p : NlaCochain R L V (n + 1)) :
    B.nlaCoboundary hN (n + 1) p =
      (nlaCochainSuccEquiv R L V (n + 1)).symm
        (B.toLeibnizBimodule.coboundary (n + 1) (nlaCochainSuccEquiv R L V n p).1,
          -B.opCoboundary hN n (nlaCochainSuccEquiv R L V n p).2 -
            B.cochainPhi (n + 1) (nlaCochainSuccEquiv R L V n p).1) := rfl

/-- Pointwise square-zero identity `d^{n+1} (d^n p) = 0` for the mapping-cone differential. -/
theorem nlaCoboundary_nlaCoboundary_apply (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) (p : NlaCochain R L V n) :
    B.nlaCoboundary hN (n + 1) (B.nlaCoboundary hN n p) = 0 := by
  cases n with
  | zero =>
    apply (nlaCochainSuccEquiv R L V 1).injective
    rw [nlaCoboundary_succ_apply, nlaCoboundary_zero_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, map_zero]
    apply Prod.ext
    · exact B.toLeibnizBimodule.coboundary_coboundary_apply 0 (nlaCochainZeroEquiv R L V p)
    · dsimp
      rw [map_neg, neg_neg, B.cochainPhi_coboundary_apply hN 0, cochainPhi_zero, LinearMap.id_apply]
      abel
  | succ n =>
    apply (nlaCochainSuccEquiv R L V (n + 2)).injective
    rw [nlaCoboundary_succ_apply, nlaCoboundary_succ_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, map_zero]
    apply Prod.ext
    · exact B.toLeibnizBimodule.coboundary_coboundary_apply (n + 1)
        (nlaCochainSuccEquiv R L V n p).1
    · dsimp; rw [map_sub, map_neg, neg_sub, B.opCoboundary_opCoboundary_apply hN n,
        B.cochainPhi_coboundary_apply hN (n + 1)]; abel

/-- Operator square-zero identity `(B.nlaCoboundary hN (n + 1)).comp (B.nlaCoboundary hN n) = 0`.
-/
@[simp] theorem nlaCoboundary_comp_nlaCoboundary (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    (B.nlaCoboundary hN (n + 1)).comp (B.nlaCoboundary hN n) = 0 :=
  LinearMap.ext (B.nlaCoboundary_nlaCoboundary_apply hN n)

/-- Degree-`n` Nijenhuis Leibniz cocycles `Z^n_{NLA}(L, V) := ker (B.nlaCoboundary hN n)`. -/
def nlaCocycles (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) : Submodule R (NlaCochain R L V n) :=
  LinearMap.ker (B.nlaCoboundary hN n)

theorem nlaCocycles_def (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    B.nlaCocycles hN n = LinearMap.ker (B.nlaCoboundary hN n) := rfl

@[simp, grind =] theorem mem_nlaCocycles_iff (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) {n : ℕ} (p : NlaCochain R L V n) :
    p ∈ B.nlaCocycles hN n ↔ B.nlaCoboundary hN n p = 0 := LinearMap.mem_ker

/-- Degree-`n` Nijenhuis Leibniz coboundaries `B^0_{NLA}(L, V) := ⊥` and
`B^{n+1}_{NLA}(L, V) := range (B.nlaCoboundary hN n)`. -/
def nlaCoboundaries (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) : (n : ℕ) → Submodule R (NlaCochain R L V n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (B.nlaCoboundary hN n)

@[simp] theorem nlaCoboundaries_zero (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) : B.nlaCoboundaries hN 0 = ⊥ := rfl

@[simp] theorem nlaCoboundaries_succ (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    B.nlaCoboundaries hN (n + 1) = LinearMap.range (B.nlaCoboundary hN n) := rfl

theorem mem_nlaCoboundaries_succ_iff (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) (p : NlaCochain R L V (n + 1)) :
    p ∈ B.nlaCoboundaries hN (n + 1) ↔
      ∃ q : NlaCochain R L V n, B.nlaCoboundary hN n q = p := LinearMap.mem_range

/-- Every Nijenhuis Leibniz coboundary is a cocycle (`B^n_{NLA}(L, V) ≤ Z^n_{NLA}(L, V)`). -/
theorem nlaCoboundaries_le_nlaCocycles (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    B.nlaCoboundaries hN n ≤ B.nlaCocycles hN n := by
  cases n with
  | zero => simp
  | succ n => exact LinearMap.range_le_ker_iff.mpr (B.nlaCoboundary_comp_nlaCoboundary hN n)

/-- Concrete degree-`n` Nijenhuis Leibniz cohomology `R`-module
`H^n_{NLA}(L, V) := Z^n_{NLA}(L, V) / B^n_{NLA}(L, V)`. -/
def nlaCohomology (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) : Type (max v w) :=
  B.nlaCocycles hN n ⧸ (B.nlaCoboundaries hN n).comap (B.nlaCocycles hN n).subtype

/-- Additive commutative group structure on `B.nlaCohomology hN n`. -/
instance instAddCommGroupNlaCohomology (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    AddCommGroup (B.nlaCohomology hN n) := Submodule.Quotient.addCommGroup _

/-- `R`-module structure on `B.nlaCohomology hN n`. -/
instance instModuleNlaCohomology (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    Module R (B.nlaCohomology hN n) := Submodule.Quotient.module _

/-- Quotient projection `Z^n_{NLA}(L, V) →ₗ[R] H^n_{NLA}(L, V)`. -/
def mkNlaCohomology (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    B.nlaCocycles hN n →ₗ[R] B.nlaCohomology hN n :=
  Submodule.mkQ ((B.nlaCoboundaries hN n).comap (B.nlaCocycles hN n).subtype)

theorem mkNlaCohomology_def (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    B.mkNlaCohomology hN n =
      Submodule.mkQ ((B.nlaCoboundaries hN n).comap (B.nlaCocycles hN n).subtype) := rfl

/-- Every Nijenhuis Leibniz cohomology class is represented by a cocycle. -/
theorem mkNlaCohomology_surjective (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    Function.Surjective (B.mkNlaCohomology hN n) := Submodule.mkQ_surjective _

@[simp, grind =] theorem mkNlaCohomology_eq_zero_iff (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) (z : B.nlaCocycles hN n) :
    B.mkNlaCohomology hN n z = 0 ↔ z.1 ∈ B.nlaCoboundaries hN n := Submodule.Quotient.mk_eq_zero _

/-- Two Nijenhuis Leibniz cocycles represent the same class iff their difference is a coboundary.
-/
theorem mkNlaCohomology_eq_iff (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) (z w : B.nlaCocycles hN n) :
    B.mkNlaCohomology hN n z = B.mkNlaCohomology hN n w ↔
      (z - w).1 ∈ B.nlaCoboundaries hN n := by
  rw [← sub_eq_zero, ← map_sub, mkNlaCohomology_eq_zero_iff]

/-- The nonnegatively graded Nijenhuis Leibniz cochain complex in `ModuleCat R`. -/
noncomputable def nlaCochainComplex (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (NlaCochain R L V n))
    (fun n ↦ ModuleCat.ofHom (B.nlaCoboundary hN n))
    (fun n ↦ ModuleCat.hom_ext (B.nlaCoboundary_comp_nlaCoboundary hN n))

/-- Canonical degree-`n` term isomorphism for `B.nlaCochainComplex hN`. -/
noncomputable def nlaCochainComplexXIso (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    (B.nlaCochainComplex hN).X n ≅ ModuleCat.of R (NlaCochain R L V n) := by
  unfold nlaCochainComplex; exact Iso.refl _

/-- Under `B.nlaCochainComplexXIso hN`, the differential is `B.nlaCoboundary hN n`. -/
@[reassoc] theorem nlaCochainComplex_d (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    (B.nlaCochainComplex hN).d n (n + 1) ≫ (B.nlaCochainComplexXIso hN (n + 1)).hom =
      (B.nlaCochainComplexXIso hN n).hom ≫ ModuleCat.ofHom (B.nlaCoboundary hN n) := by
  dsimp +instances [nlaCochainComplexXIso, nlaCochainComplex]; simp

/-- Canonical `R`-linear equivalence between concrete Nijenhuis Leibniz cohomology
`B.nlaCohomology hN n` and categorical homology `(B.nlaCochainComplex hN).homology n`. -/
noncomputable def nlaCohomologyEquivModuleCatHomology (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    B.nlaCohomology hN n ≃ₗ[R] (B.nlaCochainComplex hN).homology n := by
  have hZ : ∀ (k : ℕ) (z : NlaCochain R L V k),
      z ∈ B.nlaCocycles hN k ↔
        (B.nlaCochainComplex hN).d k (k + 1) ((B.nlaCochainComplexXIso hN k).inv z) = 0 :=
    fun k z ↦ by
      rw [mem_nlaCocycles_iff, (B.nlaCochainComplex hN).moduleCat_d_inv_eq_zero_iff
        (B.nlaCoboundary hN) (B.nlaCochainComplex_d hN) z]
  have hB := (B.nlaCochainComplex hN).moduleCat_mem_iff_exists_d_eq_inv (B.nlaCoboundaries hN)
    (B.nlaCoboundary hN) (B.nlaCochainComplex_d hN) (B.nlaCoboundaries_zero hN)
    (B.nlaCoboundaries_succ hN)
  let π := (B.nlaCochainComplex hN).moduleCatCohomologyClassOfIso
    (NlaCochain R L V) (B.nlaCocycles hN) (B.nlaCochainComplexXIso hN) hZ n
  have hker : (B.nlaCoboundaries hN n).comap (B.nlaCocycles hN n).subtype = LinearMap.ker π := by
    ext z; exact ((B.nlaCochainComplex hN).moduleCatCohomologyClassOfIso_eq_zero_iff
      (NlaCochain R L V) (B.nlaCocycles hN) (B.nlaCoboundaries hN)
      (B.nlaCochainComplexXIso hN) hZ hB n z).symm
  exact (Submodule.quotEquivOfEq _ _ hker).trans (π.quotKerEquivOfSurjective
    ((B.nlaCochainComplex hN).moduleCatCohomologyClassOfIso_surjective _ _ _ hZ n))

end NlaCochainComplex

/-! ### Curried degree-1 and degree-2 interface -/

section CurriedInterface

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {N : L →ₗ[R] L}

/-- Curried degree-`1` Nijenhuis cochain map `f ↦ f ∘ N - B.op ∘ f`. -/
def curriedPhi1 (B : NijenhuisLeibnizBimodule R L V N) : (L →ₗ[R] V) →ₗ[R] (L →ₗ[R] V) where
  toFun f := f.comp N - B.op.comp f
  map_add' _ _ := by ext x; simp; abel
  map_smul' _ _ := by ext x; simp [smul_sub]

@[simp] theorem curriedPhi1_apply (B : NijenhuisLeibnizBimodule R L V N)
    (f : L →ₗ[R] V) (x : L) : B.curriedPhi1 f x = f (N x) - B.op (f x) := rfl

/-- Curried degree-`2` Nijenhuis cochain map on `L →ₗ[R] L →ₗ[R] V`. -/
def curriedPhi2 (B : NijenhuisLeibnizBimodule R L V N) :
    (L →ₗ[R] L →ₗ[R] V) →ₗ[R] (L →ₗ[R] L →ₗ[R] V) where
  toFun ω := LinearMap.mk₂ R
    (fun x y ↦ ω (N x) (N y) - B.op (ω x (N y)) - B.op (ω (N x) y) + B.op (B.op (ω x y)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_add, smul_sub])
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_add,
      smul_sub]

@[simp] theorem curriedPhi2_apply (B : NijenhuisLeibnizBimodule R L V N)
    (ω : L →ₗ[R] L →ₗ[R] V) (x y : L) : B.curriedPhi2 ω x y =
      ω (N x) (N y) - B.op (ω x (N y)) - B.op (ω (N x) y) + B.op (B.op (ω x y)) := rfl

/-- Curried degree-`0` Nijenhuis operator differential
`v ↦ (x ↦ -B.ract v (N x) + B.op (B.ract v x))`. -/
def curriedOpD0 (B : NijenhuisLeibnizBimodule R L V N) : V →ₗ[R] (L →ₗ[R] V) where
  toFun v :=
    { toFun := fun x ↦ -B.ract v (N x) + B.op (B.ract v x)
      map_add' := fun _ _ ↦ by simp only [map_add, neg_add]; abel
      map_smul' := fun _ _ ↦ by simp only [map_smul, smul_neg, smul_add, RingHom.id_apply] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, neg_add]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_neg, smul_add,
      RingHom.id_apply]

@[simp] theorem curriedOpD0_apply (B : NijenhuisLeibnizBimodule R L V N) (v : V) (x : L) :
    B.curriedOpD0 v x = -B.ract v (N x) + B.op (B.ract v x) := rfl

@[simp] theorem curriedPhi1_d0 (B : NijenhuisLeibnizBimodule R L V N) (v : V) :
    B.curriedPhi1 (B.toLeibnizBimodule.d0 v) = B.curriedOpD0 v := by ext x; simp

/-- Curried degree-`1` Nijenhuis operator differential on `L →ₗ[R] V`. -/
def curriedOpD1 (B : NijenhuisLeibnizBimodule R L V N) :
    (L →ₗ[R] V) →ₗ[R] (L →ₗ[R] L →ₗ[R] V) where
  toFun g := LinearMap.mk₂ R
    (fun x y ↦ B.lact (N x) (g y) + B.ract (g x) (N y) -
      B.op (B.lact x (g y) + B.ract (g x) y - g ⁅x, y⁆) -
      g (nijenhuisBracket N x y))
    (fun _ _ _ ↦ by
      simp only [map_add, map_sub, LinearMap.add_apply, LeftLeibnizRing.add_lie]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, LeftLeibnizAlgebra.smul_lie,
      map_sub, map_add, smul_add, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, map_sub, LeftLeibnizRing.lie_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LeftLeibnizAlgebra.lie_smul, map_sub, map_add, smul_add,
      smul_sub])
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add, map_sub]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, map_smul, map_sub, map_add,
      RingHom.id_apply, smul_add, smul_sub]

@[simp] theorem curriedOpD1_apply (B : NijenhuisLeibnizBimodule R L V N)
    (g : L →ₗ[R] V) (x y : L) : B.curriedOpD1 g x y =
      B.lact (N x) (g y) + B.ract (g x) (N y) -
        B.op (B.lact x (g y) + B.ract (g x) y - g ⁅x, y⁆) -
        g (nijenhuisBracket N x y) := rfl

/-- Curried degree-`1` mapping-cone differential
`(f, v) ↦ (B.toLeibnizBimodule.d1 f, -B.curriedOpD0 v - B.curriedPhi1 f)`. -/
def nlaD1 (B : NijenhuisLeibnizBimodule R L V N) :
    ((L →ₗ[R] V) × V) →ₗ[R] ((L →ₗ[R] L →ₗ[R] V) × (L →ₗ[R] V)) where
  toFun p := (B.toLeibnizBimodule.d1 p.1, -B.curriedOpD0 p.2 - B.curriedPhi1 p.1)
  map_add' _ _ := Prod.ext (map_add _ _ _) (by simp; abel)
  map_smul' _ _ := Prod.ext (map_smul _ _ _) (by simp [smul_sub])

@[simp] theorem nlaD1_apply (B : NijenhuisLeibnizBimodule R L V N) (f : L →ₗ[R] V) (v : V) :
    B.nlaD1 (f, v) = (B.toLeibnizBimodule.d1 f, -B.curriedOpD0 v - B.curriedPhi1 f) := rfl

/-- Curried degree-`2` mapping-cone differential
`(ω, g) ↦ (B.toLeibnizBimodule.d2 ω, -B.curriedOpD1 g - B.curriedPhi2 ω)`. -/
def nlaD2 (B : NijenhuisLeibnizBimodule R L V N) :
    ((L →ₗ[R] L →ₗ[R] V) × (L →ₗ[R] V)) →ₗ[R]
      ((L →ₗ[R] L →ₗ[R] L →ₗ[R] V) × (L →ₗ[R] L →ₗ[R] V)) where
  toFun p := (B.toLeibnizBimodule.d2 p.1, -B.curriedOpD1 p.2 - B.curriedPhi2 p.1)
  map_add' _ _ := Prod.ext (map_add _ _ _) (by simp; abel)
  map_smul' _ _ := Prod.ext (map_smul _ _ _) (by simp [smul_sub])

@[simp] theorem nlaD2_apply (B : NijenhuisLeibnizBimodule R L V N)
    (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V) :
    B.nlaD2 (ω, g) = (B.toLeibnizBimodule.d2 ω, -B.curriedOpD1 g - B.curriedPhi2 ω) := rfl

/-- Gauge-shift invariance of `B.nlaD1`:
`B.nlaD1 (f, v) = B.nlaD1 (f + B.toLeibnizBimodule.d0 v, 0)`. -/
theorem nlaD1_eq_d1_zero (B : NijenhuisLeibnizBimodule R L V N) (f : L →ₗ[R] V) (v : V) :
    B.nlaD1 (f, v) = B.nlaD1 (f + B.toLeibnizBimodule.d0 v, 0) := by
  simp only [nlaD1_apply, map_add, map_zero, neg_zero, zero_sub,
    LeibnizBimodule.d1_d0_apply, add_zero, curriedPhi1_d0]
  ext x <;> simp; abel

variable (R L V) in
/-- Currying equivalence `NlaCochain R L V 1 ≃ₗ[R] (L →ₗ[R] V) × V`. -/
def nlaCochainOneEquiv : NlaCochain R L V 1 ≃ₗ[R] (L →ₗ[R] V) × V :=
  (nlaCochainSuccEquiv R L V 0).trans
    ((LeibnizBimodule.cochainOneEquiv R L V).prodCongr (LeibnizBimodule.cochainZeroEquiv R L V))

@[simp] theorem nlaCochainOneEquiv_apply (p : NlaCochain R L V 1) :
    nlaCochainOneEquiv R L V p =
      (LeibnizBimodule.cochainOneEquiv R L V (nlaCochainSuccEquiv R L V 0 p).1,
        LeibnizBimodule.cochainZeroEquiv R L V (nlaCochainSuccEquiv R L V 0 p).2) := rfl

@[simp] theorem nlaCochainOneEquiv_symm_apply (p : (L →ₗ[R] V) × V) :
    (nlaCochainOneEquiv R L V).symm p = (nlaCochainSuccEquiv R L V 0).symm
      ((LeibnizBimodule.cochainOneEquiv R L V).symm p.1,
        (LeibnizBimodule.cochainZeroEquiv R L V).symm p.2) := rfl

variable (R L V) in
/-- Currying equivalence `NlaCochain R L V 2 ≃ₗ[R] (L →ₗ[R] L →ₗ[R] V) × (L →ₗ[R] V)`. -/
def nlaCochainTwoEquiv : NlaCochain R L V 2 ≃ₗ[R] (L →ₗ[R] L →ₗ[R] V) × (L →ₗ[R] V) :=
  (nlaCochainSuccEquiv R L V 1).trans
    ((LeibnizBimodule.cochainTwoEquiv R L V).prodCongr (LeibnizBimodule.cochainOneEquiv R L V))

@[simp] theorem nlaCochainTwoEquiv_apply (p : NlaCochain R L V 2) :
    nlaCochainTwoEquiv R L V p =
      (LeibnizBimodule.cochainTwoEquiv R L V (nlaCochainSuccEquiv R L V 1 p).1,
        LeibnizBimodule.cochainOneEquiv R L V (nlaCochainSuccEquiv R L V 1 p).2) := rfl

@[simp] theorem nlaCochainTwoEquiv_symm_apply (p : (L →ₗ[R] L →ₗ[R] V) × (L →ₗ[R] V)) :
    (nlaCochainTwoEquiv R L V).symm p = (nlaCochainSuccEquiv R L V 1).symm
      ((LeibnizBimodule.cochainTwoEquiv R L V).symm p.1,
        (LeibnizBimodule.cochainOneEquiv R L V).symm p.2) := rfl

variable (R L V) in
/-- Currying equivalence
`NlaCochain R L V 3 ≃ₗ[R] (L →ₗ[R] L →ₗ[R] L →ₗ[R] V) × (L →ₗ[R] L →ₗ[R] V)`. -/
def nlaCochainThreeEquiv :
    NlaCochain R L V 3 ≃ₗ[R] (L →ₗ[R] L →ₗ[R] L →ₗ[R] V) × (L →ₗ[R] L →ₗ[R] V) :=
  (nlaCochainSuccEquiv R L V 2).trans
    ((LeibnizBimodule.cochainThreeEquiv R L V).prodCongr (LeibnizBimodule.cochainTwoEquiv R L V))

@[simp] theorem nlaCochainThreeEquiv_apply (p : NlaCochain R L V 3) :
    nlaCochainThreeEquiv R L V p =
      (LeibnizBimodule.cochainThreeEquiv R L V (nlaCochainSuccEquiv R L V 2 p).1,
        LeibnizBimodule.cochainTwoEquiv R L V (nlaCochainSuccEquiv R L V 2 p).2) := rfl

@[simp] theorem nlaCochainThreeEquiv_symm_apply
    (p : (L →ₗ[R] L →ₗ[R] L →ₗ[R] V) × (L →ₗ[R] L →ₗ[R] V)) :
    (nlaCochainThreeEquiv R L V).symm p = (nlaCochainSuccEquiv R L V 2).symm
      ((LeibnizBimodule.cochainThreeEquiv R L V).symm p.1,
        (LeibnizBimodule.cochainTwoEquiv R L V).symm p.2) := rfl

/-- Currying intertwines `B.cochainPhi 1` with `B.curriedPhi1`. -/
theorem cochainOneEquiv_cochainPhi_one (B : NijenhuisLeibnizBimodule R L V N)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ L) V) :
    LeibnizBimodule.cochainOneEquiv R L V (B.cochainPhi 1 f) =
      B.curriedPhi1 (LeibnizBimodule.cochainOneEquiv R L V f) := by
  ext x; rw [LeibnizBimodule.cochainOneEquiv_apply, cochainPhi_one_apply, curriedPhi1_apply,
    LeibnizBimodule.cochainOneEquiv_apply, LeibnizBimodule.cochainOneEquiv_apply]; rfl

/-- Currying intertwines `B.cochainPhi 2` with `B.curriedPhi2`. -/
theorem cochainTwoEquiv_cochainPhi_two (B : NijenhuisLeibnizBimodule R L V N)
    (ω : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ L) V) :
    LeibnizBimodule.cochainTwoEquiv R L V (B.cochainPhi 2 ω) =
      B.curriedPhi2 (LeibnizBimodule.cochainTwoEquiv R L V ω) := by
  ext x y; rw [LeibnizBimodule.cochainTwoEquiv_apply, cochainPhi_two_apply, curriedPhi2_apply,
    LeibnizBimodule.cochainTwoEquiv_apply, LeibnizBimodule.cochainTwoEquiv_apply,
    LeibnizBimodule.cochainTwoEquiv_apply, LeibnizBimodule.cochainTwoEquiv_apply]; rfl

/-- Currying intertwines `B.opCoboundary hN 0` with `B.curriedOpD0`. -/
theorem cochainOneEquiv_opCoboundary_zero (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (f₀ : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) V) :
    LeibnizBimodule.cochainOneEquiv R L V (B.opCoboundary hN 0 f₀) =
      B.curriedOpD0 (LeibnizBimodule.cochainZeroEquiv R L V f₀) := by
  ext x; rw [LeibnizBimodule.cochainOneEquiv_apply, opCoboundary_zero_apply, curriedOpD0_apply,
    LeibnizBimodule.cochainZeroEquiv_apply]; rfl

/-- Currying intertwines `B.opCoboundary hN 1` with `B.curriedOpD1`. -/
theorem cochainTwoEquiv_opCoboundary_one (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (g : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ L) V) :
    LeibnizBimodule.cochainTwoEquiv R L V (B.opCoboundary hN 1 g) =
      B.curriedOpD1 (LeibnizBimodule.cochainOneEquiv R L V g) := by
  ext x y; rw [LeibnizBimodule.cochainTwoEquiv_apply, opCoboundary_one_apply, curriedOpD1_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LeibnizBimodule.cochainOneEquiv_apply]

/-- Currying intertwines `B.nlaCoboundary hN 1` with `B.nlaD1`. -/
theorem nlaCochainTwoEquiv_nlaCoboundary_one (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (p : NlaCochain R L V 1) :
    nlaCochainTwoEquiv R L V (B.nlaCoboundary hN 1 p) = B.nlaD1 (nlaCochainOneEquiv R L V p) := by
  rw [nlaCoboundary_succ_apply, nlaCochainTwoEquiv_apply, LinearEquiv.apply_symm_apply,
    nlaCochainOneEquiv_apply]
  exact Prod.ext (B.toLeibnizBimodule.cochainTwoEquiv_coboundary_one _)
    (by simp [B.cochainOneEquiv_opCoboundary_zero hN, B.cochainOneEquiv_cochainPhi_one])

/-- Currying intertwines `B.nlaCoboundary hN 2` with `B.nlaD2`. -/
theorem nlaCochainThreeEquiv_nlaCoboundary_two (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (p : NlaCochain R L V 2) :
    nlaCochainThreeEquiv R L V (B.nlaCoboundary hN 2 p) =
      B.nlaD2 (nlaCochainTwoEquiv R L V p) := by
  rw [nlaCoboundary_succ_apply, nlaCochainThreeEquiv_apply, LinearEquiv.apply_symm_apply,
    nlaCochainTwoEquiv_apply]
  exact Prod.ext (B.toLeibnizBimodule.cochainThreeEquiv_coboundary_two _)
    (by simp [B.cochainTwoEquiv_opCoboundary_one hN, B.cochainTwoEquiv_cochainPhi_two])

/-- Degree-`1` to degree-`2` square-zero law for `B.nlaD2` and `B.nlaD1`. -/
theorem nlaD2_comp_nlaD1 (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) : B.nlaD2.comp B.nlaD1 = 0 := by
  apply LinearMap.ext; intro p
  have h := congrArg (nlaCochainThreeEquiv R L V)
    (B.nlaCoboundary_nlaCoboundary_apply hN 1 ((nlaCochainOneEquiv R L V).symm p))
  rw [nlaCochainThreeEquiv_nlaCoboundary_two, nlaCochainTwoEquiv_nlaCoboundary_one,
    LinearEquiv.apply_symm_apply, map_zero] at h
  exact h

/-- Degree-`2` Nijenhuis Leibniz cohomology class of a curried `2`-cocycle `(ω, g)` satisfying
`B.nlaD2 (ω, g) = 0`. -/
def mkNlaCohomology2 (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N)
    (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V) (h : B.nlaD2 (ω, g) = 0) :
    B.nlaCohomology hN 2 :=
  B.mkNlaCohomology hN 2
    ⟨(nlaCochainTwoEquiv R L V).symm (ω, g), by
      rw [mem_nlaCocycles_iff]; apply (nlaCochainThreeEquiv R L V).injective
      rw [nlaCochainThreeEquiv_nlaCoboundary_two, LinearEquiv.apply_symm_apply, h, map_zero]⟩

/-- Every degree-`2` Nijenhuis Leibniz cohomology class is represented by a curried `2`-cocycle
`(ω, g)`. -/
theorem mkNlaCohomology2_surjective (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) :
    ∀ c : B.nlaCohomology hN 2,
      ∃ (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V) (h : B.nlaD2 (ω, g) = 0),
        B.mkNlaCohomology2 hN ω g h = c := by
  intro c; obtain ⟨z, rfl⟩ := B.mkNlaCohomology_surjective hN 2 c
  let p := nlaCochainTwoEquiv R L V z.1
  have hp : B.nlaD2 (p.1, p.2) = 0 := by
    change B.nlaD2 (nlaCochainTwoEquiv R L V z.1) = 0
    rw [← B.nlaCochainThreeEquiv_nlaCoboundary_two hN z.1, (B.mem_nlaCocycles_iff hN z.1).mp z.2,
      map_zero]
  refine ⟨p.1, p.2, hp, ?_⟩
  simp only [mkNlaCohomology2]
  exact congrArg (B.mkNlaCohomology hN 2)
    (Subtype.ext ((nlaCochainTwoEquiv R L V).symm_apply_apply z.1))

/-- A curried `2`-cocycle `(ω, g)` represents `0` in `B.nlaCohomology hN 2` if and only if
`∃ ψ : L →ₗ[R] V, ω = B.toLeibnizBimodule.d1 ψ ∧ g = -B.curriedPhi1 ψ`. -/
@[simp] theorem mkNlaCohomology2_eq_zero_iff (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N)
    (ω : L →ₗ[R] L →ₗ[R] V) (g : L →ₗ[R] V) (h : B.nlaD2 (ω, g) = 0) :
    B.mkNlaCohomology2 hN ω g h = 0 ↔
      ∃ ψ : L →ₗ[R] V, ω = B.toLeibnizBimodule.d1 ψ ∧ g = -B.curriedPhi1 ψ := by
  rw [mkNlaCohomology2, mkNlaCohomology_eq_zero_iff, nlaCoboundaries_succ, LinearMap.mem_range]
  constructor
  · rintro ⟨q, hq⟩
    have hq' := congrArg (nlaCochainTwoEquiv R L V) hq
    rw [nlaCochainTwoEquiv_nlaCoboundary_one, LinearEquiv.apply_symm_apply,
      B.nlaD1_eq_d1_zero] at hq'
    refine ⟨(nlaCochainOneEquiv R L V q).1 +
        B.toLeibnizBimodule.d0 (nlaCochainOneEquiv R L V q).2,
      (congrArg Prod.fst hq').symm, ?_⟩
    simpa [nlaD1_apply] using (congrArg Prod.snd hq').symm
  · rintro ⟨ψ, rfl, rfl⟩
    refine ⟨(nlaCochainOneEquiv R L V).symm (ψ, 0), ?_⟩
    apply (nlaCochainTwoEquiv R L V).injective
    rw [nlaCochainTwoEquiv_nlaCoboundary_one, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]; simp

/-- Two curried `2`-cocycles `(ω₁, g₁)` and `(ω₂, g₂)` represent the same class in
`B.nlaCohomology hN 2` iff `(ω₁ - ω₂, g₁ - g₂) = (d1 ψ, -curriedPhi1 ψ)` for some
`ψ : L →ₗ[R] V`. -/
theorem mkNlaCohomology2_eq_iff (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N)
    (ω₁ ω₂ : L →ₗ[R] L →ₗ[R] V) (g₁ g₂ : L →ₗ[R] V)
    (h₁ : B.nlaD2 (ω₁, g₁) = 0) (h₂ : B.nlaD2 (ω₂, g₂) = 0) :
    B.mkNlaCohomology2 hN ω₁ g₁ h₁ = B.mkNlaCohomology2 hN ω₂ g₂ h₂ ↔
      ∃ ψ : L →ₗ[R] V, ω₁ - ω₂ = B.toLeibnizBimodule.d1 ψ ∧ g₁ - g₂ = -B.curriedPhi1 ψ := by
  have hsub : B.nlaD2 (ω₁ - ω₂, g₁ - g₂) = 0 := by
    have hp : (ω₁ - ω₂, g₁ - g₂) = (ω₁, g₁) - (ω₂, g₂) := rfl
    rw [hp, map_sub, h₁, h₂, sub_zero]
  have heq : B.mkNlaCohomology2 hN ω₁ g₁ h₁ - B.mkNlaCohomology2 hN ω₂ g₂ h₂ =
      B.mkNlaCohomology2 hN (ω₁ - ω₂) (g₁ - g₂) hsub := by
    simp only [mkNlaCohomology2, ← map_sub]; congr 1
  rw [← sub_eq_zero, heq, mkNlaCohomology2_eq_zero_iff]

end CurriedInterface

end NijenhuisLeibnizBimodule

/-! ### Counterexamples on `DemirLeibniz ℝ` for literal Section 4 formulas -/

namespace DemirLeibniz

section Section4Counterexamples

/-- On `DemirLeibniz ℝ` with `N = LinearMap.id` and the adjoint representation, the literal
formulas `paperLiteralPhi` and `unadjustedOpCoboundary` fail both the degree-`1` intertwining
identity `paperLiteralPhi 2 (δ^1 f) = unadjustedOpCoboundary 1 (paperLiteralPhi 1 f)` and the
mapping-cone square-zero law on `(f, 0)` for `f = cochainOneEquiv.symm LinearMap.id`. -/
theorem not_paperLiteralPhi_intertwines_unadjustedOpCoboundary :
    let hN := isNijenhuisOp_id (R := ℝ) (L := DemirLeibniz ℝ)
    let B := NijenhuisLeibnizBimodule.adjoint hN
    let f := (LeibnizBimodule.cochainOneEquiv ℝ (DemirLeibniz ℝ) (DemirLeibniz ℝ)).symm LinearMap.id
    B.paperLiteralPhi 2 (B.toLeibnizBimodule.coboundary 1 f) ≠
        B.unadjustedOpCoboundary hN 1 (B.paperLiteralPhi 1 f) ∧
      -B.unadjustedOpCoboundary hN 1 (-B.paperLiteralPhi 1 f) -
          B.paperLiteralPhi 2 (B.toLeibnizBimodule.coboundary 1 f) ≠ 0 := by
  intro hN B f
  have hf_apply : ∀ v : Fin 1 → DemirLeibniz ℝ, f v = v 0 := fun v ↦ by
    change (LeibnizBimodule.cochainOneEquiv ℝ (DemirLeibniz ℝ) (DemirLeibniz ℝ))
      ((LeibnizBimodule.cochainOneEquiv ℝ (DemirLeibniz ℝ) (DemirLeibniz ℝ)).symm LinearMap.id)
      (v 0) = v 0
    simp
  have hphi1 : B.paperLiteralPhi 1 f = f := by
    refine MultilinearMap.ext fun v ↦ ?_
    rw [NijenhuisLeibnizBimodule.paperLiteralPhi_succ_apply, Fin.sum_univ_one]
    have hup : Function.update ((LinearMap.id : DemirLeibniz ℝ →ₗ[ℝ] DemirLeibniz ℝ) ∘ v)
        0 (v 0) = v := funext fun j ↦ by fin_cases j; rfl
    have hid : ((LinearMap.id : DemirLeibniz ℝ →ₗ[ℝ] DemirLeibniz ℝ) ∘ v) = v := rfl
    rw [hup, hid]
    simp [B]
  have hlhs : B.paperLiteralPhi 2 (B.toLeibnizBimodule.coboundary 1 f) ![e₂ ℝ, e₂ ℝ] = 0 := by
    rw [NijenhuisLeibnizBimodule.paperLiteralPhi_succ_apply, Fin.sum_univ_two]
    have hid : ((LinearMap.id : DemirLeibniz ℝ →ₗ[ℝ] DemirLeibniz ℝ) ∘ ![e₂ ℝ, e₂ ℝ]) =
        ![e₂ ℝ, e₂ ℝ] := rfl
    have hu0 : Function.update ![e₂ ℝ, e₂ ℝ] 0 (![e₂ ℝ, e₂ ℝ] 0) = ![e₂ ℝ, e₂ ℝ] :=
      funext fun j ↦ by fin_cases j <;> rfl
    have hu1 : Function.update ![e₂ ℝ, e₂ ℝ] 1 (![e₂ ℝ, e₂ ℝ] 1) = ![e₂ ℝ, e₂ ℝ] :=
      funext fun j ↦ by fin_cases j <;> rfl
    rw [hid, hu0, hu1]
    simp [B]
    abel
  have hrhs :
      B.unadjustedOpCoboundary hN 1 (B.paperLiteralPhi 1 f) ![e₂ ℝ, e₂ ℝ] 0 = 1 := by
    have hvec : B.unadjustedOpCoboundary hN 1 f ![e₂ ℝ, e₂ ℝ] = e₁ ℝ := by
      rw [NijenhuisLeibnizBimodule.unadjustedOpCoboundary_apply,
        Fin.sum_univ_one, Fin.sum_univ_one]
      have hrem : (0 : Fin 2).removeNth ![e₂ ℝ, e₂ ℝ] = ![e₂ ℝ] :=
        funext fun j ↦ by fin_cases j; rfl
      have hinit : Fin.init ![e₂ ℝ, e₂ ℝ] = ![e₂ ℝ] :=
        funext fun j ↦ by fin_cases j; rfl
      have hIci : Finset.Ici (0 : Fin 1) = {0} := by ext j; fin_cases j; simp
      have hup : Function.update ![e₂ ℝ] (0 : Fin 1)
          (nijenhuisBracket
            (LinearMap.id : DemirLeibniz ℝ →ₗ[ℝ] DemirLeibniz ℝ) (e₂ ℝ) (e₂ ℝ)) =
          ![e₁ ℝ] :=
        funext fun j ↦ by fin_cases j; simp [lie_e₂_e₂]
      rw [hIci, Finset.sum_singleton]
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_zero, pow_zero, one_zsmul,
        Nat.reduceAdd, even_two, Even.neg_pow, one_pow, pow_one, neg_one_zsmul, Fin.last,
        Matrix.cons_val_zero, Matrix.cons_val_one, hrem, hinit, hup, hf_apply, B,
        NijenhuisLeibnizBimodule.deformedLact_apply, NijenhuisLeibnizBimodule.deformedRact_apply,
        NijenhuisLeibnizBimodule.adjoint_lact_apply, NijenhuisLeibnizBimodule.adjoint_ract_apply,
        NijenhuisLeibnizBimodule.adjoint_op, LinearMap.id_apply]
      ext <;> simp [lie_e₂_e₂]
    rw [hphi1, hvec, e₁_zero]
  refine ⟨fun hEq ↦ ?_, fun hSq ↦ ?_⟩
  · have h0 := congrArg (fun m ↦ m ![e₂ ℝ, e₂ ℝ] 0) hEq
    rw [hlhs, hrhs] at h0
    simp at h0
  · have h0 := congrArg (fun m ↦ m ![e₂ ℝ, e₂ ℝ] 0) hSq
    simp only [map_neg, neg_neg, _root_.sub_apply, sub_apply, hlhs, zero_apply,
      sub_zero, hrhs, _root_.zero_apply] at h0
    exact one_ne_zero h0

/-- On `DemirLeibniz ℝ` with `N = 2 • LinearMap.id` and the adjoint representation, even with the
corrected `cochainPhi`, the unadjusted coboundary `unadjustedOpCoboundary` fails
`cochainPhi 1 (δ^0 f₀) = unadjustedOpCoboundary 0 (cochainPhi 0 f₀)` in degree `0`. -/
theorem not_cochainPhi_intertwines_unadjustedOpCoboundary :
    let N : DemirLeibniz ℝ →ₗ[ℝ] DemirLeibniz ℝ := (2 : ℝ) • LinearMap.id
    let hN : IsNijenhuisOp N := isNijenhuisOp_smul_id 2
    let B := NijenhuisLeibnizBimodule.adjoint hN
    let f₀ := (LeibnizBimodule.cochainZeroEquiv ℝ (DemirLeibniz ℝ) (DemirLeibniz ℝ)).symm (e₂ ℝ)
    B.cochainPhi 1 (B.toLeibnizBimodule.coboundary 0 f₀) ≠
      B.unadjustedOpCoboundary hN 0 (B.cochainPhi 0 f₀) := by
  intro N hN B f₀ hEq
  have hf0 : ∀ v : Fin 0 → DemirLeibniz ℝ, f₀ v = e₂ ℝ := fun v ↦ by
    rw [Subsingleton.elim v 0]; rfl
  have hlhs : B.cochainPhi 1 (B.toLeibnizBimodule.coboundary 0 f₀) ![e₂ ℝ] 0 = 0 := by
    rw [NijenhuisLeibnizBimodule.cochainPhi_one_apply, LeibnizBimodule.coboundary_zero_apply,
      LeibnizBimodule.coboundary_zero_apply, hf0]
    simp [B, N, lie_e₂_e₂]
  have hrhs : B.unadjustedOpCoboundary hN 0 (B.cochainPhi 0 f₀) ![e₂ ℝ] 0 = -2 := by
    have hvec : B.unadjustedOpCoboundary hN 0 (B.cochainPhi 0 f₀) ![e₂ ℝ] = (-2 : ℝ) • e₁ ℝ := by
      rw [NijenhuisLeibnizBimodule.unadjustedOpCoboundary_apply]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, pow_one,
        neg_one_zsmul, NijenhuisLeibnizBimodule.cochainPhi_zero_apply, hf0, Fin.last,
        B, NijenhuisLeibnizBimodule.deformedRact_apply,
        NijenhuisLeibnizBimodule.adjoint_ract_apply, NijenhuisLeibnizBimodule.adjoint_op]
      ext <;> simp [N, lie_e₂_e₂]
    rw [hvec]
    simp
  have h0 := congrArg (fun m ↦ m ![e₂ ℝ] 0) hEq
  rw [hlhs, hrhs] at h0
  norm_num at h0

/-- On `DemirLeibniz ℝ` with `N = LinearMap.id` and the adjoint representation, even with the
sharp coboundary `opCoboundary`, the literal formula `paperLiteralPhi` fails
`paperLiteralPhi 1 (δ^0 f₀) = opCoboundary 0 (paperLiteralPhi 0 f₀)` in degree `0`. -/
theorem not_paperLiteralPhi_intertwines_opCoboundary :
    let hN := isNijenhuisOp_id (R := ℝ) (L := DemirLeibniz ℝ)
    let B := NijenhuisLeibnizBimodule.adjoint hN
    let f₀ := (LeibnizBimodule.cochainZeroEquiv ℝ (DemirLeibniz ℝ) (DemirLeibniz ℝ)).symm (e₂ ℝ)
    B.paperLiteralPhi 1 (B.toLeibnizBimodule.coboundary 0 f₀) ≠
      B.opCoboundary hN 0 (B.paperLiteralPhi 0 f₀) := by
  intro hN B f₀ hEq
  have hf0 : ∀ v : Fin 0 → DemirLeibniz ℝ, f₀ v = e₂ ℝ := fun v ↦ by
    rw [Subsingleton.elim v 0]; rfl
  have hlhs : B.paperLiteralPhi 1 (B.toLeibnizBimodule.coboundary 0 f₀) ![e₂ ℝ] 0 = -1 := by
    rw [NijenhuisLeibnizBimodule.paperLiteralPhi_succ_apply, Fin.sum_univ_one]
    have hid : ((LinearMap.id : DemirLeibniz ℝ →ₗ[ℝ] DemirLeibniz ℝ) ∘ ![e₂ ℝ]) = ![e₂ ℝ] := rfl
    have hup : Function.update ![e₂ ℝ] 0 (![e₂ ℝ] 0) = ![e₂ ℝ] :=
      funext fun j ↦ by fin_cases j; rfl
    rw [hid, hup, LeibnizBimodule.coboundary_zero_apply, hf0]
    simp [B, lie_e₂_e₂]
  have hrhs : B.opCoboundary hN 0 (B.paperLiteralPhi 0 f₀) ![e₂ ℝ] 0 = 0 := by
    rw [NijenhuisLeibnizBimodule.opCoboundary_zero_apply,
      NijenhuisLeibnizBimodule.paperLiteralPhi_zero_apply, hf0]
    simp [B]
  have h0 := congrArg (fun m ↦ m ![e₂ ℝ] 0) hEq
  rw [hlhs, hrhs] at h0
  norm_num at h0

end Section4Counterexamples

end DemirLeibniz

end Papers.arxiv_2306_06428
