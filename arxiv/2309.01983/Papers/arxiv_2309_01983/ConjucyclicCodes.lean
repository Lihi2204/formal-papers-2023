module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Md Ajaharul Hossain and Ramakrishna Bandi, "Quaternary Conjucyclic Codes with an Application to
EAQEC Codes", arXiv:2309.01983 (v1, 2023-09-05), https://arxiv.org/abs/2309.01983. Original paper
copyright (c) 2023 Md Ajaharul Hossain and Ramakrishna Bandi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import Papers.arxiv_2309_01983.TraceInnerProduct
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.Tactic.FinCases

/-!
# Additive Conjucyclic Codes and the Binary-to-Quaternary Isomorphism `Ψ`

This module formalizes the foundational theory of additive conjucyclic (ACC) codes from Section 3
(`acc_code.tex`, lines 236–263) of Md Ajaharul Hossain and Ramakrishna Bandi, *"Quaternary
Conjucyclic Codes with an Application to EAQEC Codes"* (`arXiv:2309.01983v1`), developing the
conjucyclic shift `T`, ACC codes, the `ZMod 2`-linear isomorphism
`Ψ : (Fin (2 * n) → ZMod 2) ≃ₗ[ZMod 2] (Fin n → F)`, the correspondence `C = Ψ(D)` with binary
cyclic codes `D` of length `2 * n`, and trace inner-product identities (`\label{innsep}`,
`\label{csccs}`).

## Main declarations

* `Papers.«arxiv-2309.01983».conjucyclicShiftEquiv`, `Papers.«arxiv-2309.01983».conjucyclicShift`,
  `Papers.«arxiv-2309.01983».IsConjucyclicCode`: the conjucyclic shift `T` and ACC codes over a
  field of order four, together with trace-inner-product invariance
  (`traceInner_conjucyclicShift`) and trace-dual closure (`IsConjucyclicCode.traceDual`).
* `Papers.«arxiv-2309.01983».psiLinearEquiv`: the `ZMod 2`-linear isomorphism between binary words
  of length `2 * n` and quaternary words of length `n`, intertwining `TauCeti.cyclicShift` with
  `conjucyclicShift` (`psiLinearEquiv_cyclicShift`).
* `Papers.«arxiv-2309.01983».isConjucyclicCode_map_psiLinearEquiv_iff`,
  `Papers.«arxiv-2309.01983».exists_isCyclicCode_map_eq_of_isConjucyclicCode`: correspondence
  between length-`n` quaternary ACC codes and length-`2 * n` binary cyclic codes.
* `Papers.«arxiv-2309.01983».traceInner_psiLinearEquiv` (`\label{innsep}`): inner-product
  preservation `⟨Ψ a, Ψ b⟩ = a ⬝ᵥ b`.
* `Papers.«arxiv-2309.01983».traceDual_map_psiLinearEquiv`: compatibility of `Ψ` with Euclidean
  and trace duality.
* `Papers.«arxiv-2309.01983».traceInner_conjucyclicShiftEquiv_pow_psiLinearEquiv`
  (`\label{csccs}`): shifted trace inner products `⟨T^i (Ψ a), T^j (Ψ b)⟩ = σ^i a ⬝ᵥ σ^j b`.

## Source correspondence

* `acc_code.tex` (`arXiv:2309.01983v1`), Section 3, lines 236–263:
  definitions of conjucyclic shift `T`, ACC codes, isomorphism `Ψ`, Proposition `\label{innsep}`,
  and Proposition `\label{csccs}`.
-/

public section

namespace Papers.arxiv_2309_01983

open Finset Matrix

/-! ### Conjucyclic shift and additive conjucyclic codes -/

noncomputable section ConjucyclicShift

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

private lemma conj_smul_zmodTwo (hF : Nat.card F = 4) (c : ZMod 2) (x : F) :
    conj hF (c • x) = c • conj hF x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hcases c with rfl | rfl <;> simp

omit [Algebra (ZMod 2) F] in
private lemma conjucyclicShift_leftInv_aux (hF : Nat.card F = 4) (n : ℕ) (v : Fin n → F) :
    (fun i : Fin n ↦
        if (i : ℕ) + 1 = n then
          conj hF ((fun j : Fin n ↦ if (j : ℕ) = 0 then
            conj hF (v ((TauCeti.cyclicShiftPerm n).symm j)) else
            v ((TauCeti.cyclicShiftPerm n).symm j)) (TauCeti.cyclicShiftPerm n i))
        else
          (fun j : Fin n ↦ if (j : ℕ) = 0 then
            conj hF (v ((TauCeti.cyclicShiftPerm n).symm j)) else
            v ((TauCeti.cyclicShiftPerm n).symm j)) (TauCeti.cyclicShiftPerm n i)) = v := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    ext i
    dsimp only
    by_cases him : (i : ℕ) = m
    · have hi_eq : i = Fin.last m := Fin.ext him
      subst hi_eq
      have hperm0 : TauCeti.cyclicShiftPerm (m + 1) (Fin.last m) = 0 := by
        ext
        rw [TauCeti.cyclicShiftPerm_apply_val, Fin.val_last, Nat.mod_self, Fin.val_zero]
      simp only [Fin.val_last, ↓reduceIte, hperm0, Fin.val_zero,
        TauCeti.cyclicShiftPerm_symm_zero, conj_conj]
    · have hi1 : (i : ℕ) + 1 ≠ m + 1 := by omega
      have hperm_pos : (TauCeti.cyclicShiftPerm (m + 1) i : ℕ) ≠ 0 := by
        rw [TauCeti.cyclicShiftPerm_apply_val, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [hi1, ↓reduceIte, hperm_pos, Equiv.symm_apply_apply]

omit [Algebra (ZMod 2) F] in
private lemma conjucyclicShift_rightInv_aux (hF : Nat.card F = 4) (n : ℕ) (v : Fin n → F) :
    (fun i : Fin n ↦
        if (i : ℕ) = 0 then
          conj hF ((fun j : Fin n ↦ if (j : ℕ) + 1 = n then
            conj hF (v (TauCeti.cyclicShiftPerm n j)) else
            v (TauCeti.cyclicShiftPerm n j)) ((TauCeti.cyclicShiftPerm n).symm i))
        else
          (fun j : Fin n ↦ if (j : ℕ) + 1 = n then
            conj hF (v (TauCeti.cyclicShiftPerm n j)) else
            v (TauCeti.cyclicShiftPerm n j)) ((TauCeti.cyclicShiftPerm n).symm i)) = v := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    ext i
    dsimp only
    by_cases hi0 : (i : ℕ) = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      have hperm_last : TauCeti.cyclicShiftPerm (m + 1) (Fin.last m) = 0 := by
        ext
        rw [TauCeti.cyclicShiftPerm_apply_val, Fin.val_last, Nat.mod_self, Fin.val_zero]
      simp only [Fin.val_zero, ↓reduceIte, TauCeti.cyclicShiftPerm_symm_zero, Fin.val_last,
        hperm_last, conj_conj]
    · have hperm_lt : ((TauCeti.cyclicShiftPerm (m + 1)).symm i : ℕ) + 1 ≠ m + 1 := by
        rw [TauCeti.cyclicShiftPerm_symm_apply_val,
          show (i : ℕ) + (m + 1 - 1) = ((i : ℕ) - 1) + (m + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [hi0, ↓reduceIte, hperm_lt, Equiv.apply_symm_apply]

/-- Underlying function of the right conjucyclic shift `T`. -/
def conjucyclicShiftFun (hF : Nat.card F = 4) (n : ℕ) (v : Fin n → F) (i : Fin n) : F :=
  if (i : ℕ) = 0 then conj hF (v ((TauCeti.cyclicShiftPerm n).symm i))
  else v ((TauCeti.cyclicShiftPerm n).symm i)

/-- Underlying inverse function of the right conjucyclic shift `T⁻¹`. -/
def conjucyclicShiftInvFun (hF : Nat.card F = 4) (n : ℕ) (v : Fin n → F) (i : Fin n) : F :=
  if (i : ℕ) + 1 = n then conj hF (v (TauCeti.cyclicShiftPerm n i))
  else v (TauCeti.cyclicShiftPerm n i)

/-- The right conjucyclic shift equivalence `T : (Fin n → F) ≃ₗ[ZMod 2] (Fin n → F)` sending
`(c_0, …, c_{n-1})` to `(conj c_{n-1}, c_0, …, c_{n-2})`. -/
def conjucyclicShiftEquiv (hF : Nat.card F = 4) (n : ℕ) : (Fin n → F) ≃ₗ[ZMod 2] (Fin n → F) where
  toFun := conjucyclicShiftFun hF n
  invFun := conjucyclicShiftInvFun hF n
  left_inv v := by exact conjucyclicShift_leftInv_aux hF n v
  right_inv v := by exact conjucyclicShift_rightInv_aux hF n v
  map_add' u v := by
    ext i
    dsimp only [conjucyclicShiftFun, Pi.add_apply]
    split_ifs <;> simp [map_add]
  map_smul' c v := by
    ext i
    dsimp only [conjucyclicShiftFun, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [conj_smul_zmodTwo hF]

/-- Defining equation for `conjucyclicShiftEquiv`. -/
theorem conjucyclicShiftEquiv_def (hF : Nat.card F = 4) (n : ℕ) :
    ⇑(conjucyclicShiftEquiv hF n) =
      fun (v : Fin n → F) (i : Fin n) ↦
        if (i : ℕ) = 0 then conj hF (v ((TauCeti.cyclicShiftPerm n).symm i))
        else v ((TauCeti.cyclicShiftPerm n).symm i) := by rfl

/-- Coordinate evaluation of `conjucyclicShiftEquiv`. -/
@[simp, grind =]
theorem conjucyclicShiftEquiv_apply (hF : Nat.card F = 4) (n : ℕ) (v : Fin n → F) (i : Fin n) :
    conjucyclicShiftEquiv hF n v i =
      if (i : ℕ) = 0 then conj hF (v ((TauCeti.cyclicShiftPerm n).symm i))
      else v ((TauCeti.cyclicShiftPerm n).symm i) := by rfl

/-- Coordinate evaluation of `(conjucyclicShiftEquiv hF n).symm`. -/
@[simp, grind =]
theorem conjucyclicShiftEquiv_symm_apply (hF : Nat.card F = 4) (n : ℕ) (v : Fin n → F)
    (i : Fin n) :
    (conjucyclicShiftEquiv hF n).symm v i =
      if (i : ℕ) + 1 = n then conj hF (v (TauCeti.cyclicShiftPerm n i))
      else v (TauCeti.cyclicShiftPerm n i) := by rfl

/-- At coordinate `0`, `conjucyclicShiftEquiv hF (m + 1) v` equals `conj hF (v (Fin.last m))`. -/
theorem conjucyclicShiftEquiv_apply_zero (hF : Nat.card F = 4) {m : ℕ} (v : Fin (m + 1) → F) :
    conjucyclicShiftEquiv hF (m + 1) v 0 = conj hF (v (Fin.last m)) := by
  simp

/-- At coordinate `j.succ`, `conjucyclicShiftEquiv hF (m + 1) v` equals `v j.castSucc`. -/
theorem conjucyclicShiftEquiv_apply_succ (hF : Nat.card F = 4) {m : ℕ} (v : Fin (m + 1) → F)
    (j : Fin m) :
    conjucyclicShiftEquiv hF (m + 1) v j.succ = v j.castSucc := by
  simp

private lemma conjucyclicShiftEquiv_pow_apply_of_le (hF : Nat.card F = 4) {n k : ℕ}
    (hk : k ≤ n) (v : Fin n → F) (i : Fin n) :
    ((conjucyclicShiftEquiv hF n ^ k) v) i =
      if h : (i : ℕ) < k then conj hF (v ⟨(i : ℕ) + n - k, by omega⟩)
      else v ⟨(i : ℕ) - k, by omega⟩ := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
    rfl
  | succ k ih =>
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      rw [pow_succ', mul_apply_eq_comp]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [conjucyclicShiftEquiv_apply_zero, ih (by omega) (Fin.last m)]
        have hklt : ¬ (Fin.last m : ℕ) < k := by simp; omega
        simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, hklt]
        congr 2
        exact Fin.ext (by simp only [Fin.val_last]; omega)
      · rw [conjucyclicShiftEquiv_apply_succ, ih (by omega) j.castSucc]
        simp only [Fin.val_succ, Fin.val_castSucc]
        by_cases hjk : (j : ℕ) < k
        · have h1 : (j : ℕ) + 1 < k + 1 := Nat.succ_lt_succ hjk
          simp only [hjk, h1, ↓reduceDIte]
          congr 2
          exact Fin.ext (by dsimp; omega)
        · have h1 : ¬ (j : ℕ) + 1 < k + 1 := fun h ↦ hjk (Nat.lt_of_succ_lt_succ h)
          simp only [hjk, h1, ↓reduceDIte]
          congr 1
          exact Fin.ext (by dsimp; omega)

/-- Iterating the conjucyclic shift `n` times conjugates every coordinate: `T^n(v) = conjVec hF v`.
-/
@[simp]
theorem conjucyclicShiftEquiv_pow_self (hF : Nat.card F = 4) (n : ℕ) (v : Fin n → F) :
    (conjucyclicShiftEquiv hF n ^ n) v = conjVec hF v := by
  ext i
  simp only [conjucyclicShiftEquiv_pow_apply_of_le hF le_rfl v i, i.2, ↓reduceDIte, conjVec_apply]
  congr 2
  exact Fin.ext (by dsimp; omega)

/-- Iterating the conjucyclic shift `2 * n` times returns the original vector: `T^{2n}(v) = v`. -/
@[simp]
theorem conjucyclicShiftEquiv_pow_two_mul_self (hF : Nat.card F = 4) (n : ℕ) (v : Fin n → F) :
    (conjucyclicShiftEquiv hF n ^ (2 * n)) v = v := by
  rw [two_mul, pow_add, mul_apply_eq_comp, conjucyclicShiftEquiv_pow_self,
    conjucyclicShiftEquiv_pow_self]
  ext i
  rw [conjVec_apply, conjVec_apply, conj_conj]

/-- The right conjucyclic shift endomorphism `T : (Fin n → F) →ₗ[ZMod 2] (Fin n → F)`. -/
def conjucyclicShift (hF : Nat.card F = 4) (n : ℕ) : (Fin n → F) →ₗ[ZMod 2] (Fin n → F) :=
  (conjucyclicShiftEquiv hF n).toLinearMap

/-- Defining equation for `conjucyclicShift`. -/
theorem conjucyclicShift_def (hF : Nat.card F = 4) (n : ℕ) :
    conjucyclicShift hF n = (conjucyclicShiftEquiv hF n).toLinearMap := by rfl

/-- Coordinate evaluation of `conjucyclicShift`. -/
@[simp, grind =]
theorem conjucyclicShift_apply (hF : Nat.card F = 4) (n : ℕ) (v : Fin n → F) (i : Fin n) :
    conjucyclicShift hF n v i =
      if (i : ℕ) = 0 then conj hF (v ((TauCeti.cyclicShiftPerm n).symm i))
      else v ((TauCeti.cyclicShiftPerm n).symm i) := by rfl

/-- An additive code `C : Submodule (ZMod 2) (Fin n → F)` is **additive conjucyclic (ACC)** if it
is closed under `conjucyclicShift hF n`. -/
def IsConjucyclicCode (hF : Nat.card F = 4) {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → F)) : Prop :=
  ∀ c ∈ C, conjucyclicShift hF n c ∈ C

/-- Definitional unfolding of `IsConjucyclicCode`. -/
theorem isConjucyclicCode_def (hF : Nat.card F = 4) {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → F)} :
    IsConjucyclicCode hF C ↔ ∀ c ∈ C, conjucyclicShift hF n c ∈ C := Iff.rfl

/-- Pointwise characterization of `IsConjucyclicCode`. -/
@[simp, grind =]
theorem isConjucyclicCode_iff (hF : Nat.card F = 4) {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → F)} :
    IsConjucyclicCode hF C ↔ ∀ c ∈ C, conjucyclicShift hF n c ∈ C := Iff.rfl

/-- `C` is conjucyclic if and only if `C.map (conjucyclicShift hF n) ≤ C`. -/
theorem isConjucyclicCode_iff_map_le (hF : Nat.card F = 4) {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → F)} :
    IsConjucyclicCode hF C ↔ C.map (conjucyclicShift hF n) ≤ C := by
  rw [isConjucyclicCode_iff, Submodule.map_le_iff_le_comap]
  rfl

/-- `C` is conjucyclic if and only if `C.map (conjucyclicShift hF n) = C`. -/
theorem isConjucyclicCode_iff_map_eq (hF : Nat.card F = 4) {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → F)} :
    IsConjucyclicCode hF C ↔ C.map (conjucyclicShift hF n) = C := by
  constructor
  · intro hC
    refine le_antisymm ((isConjucyclicCode_iff_map_le hF).mp hC) fun v hv ↦ ?_
    have hpow : ∀ k : ℕ, (conjucyclicShiftEquiv hF n ^ k) v ∈ C := fun k ↦ by
      induction k with
      | zero => simpa using hv
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        exact hC _ ih
    cases n with
    | zero => exact ⟨v, hv, Subsingleton.elim _ _⟩
    | succ m =>
      refine ⟨(conjucyclicShiftEquiv hF (m + 1) ^ (2 * (m + 1) - 1)) v, hpow _, ?_⟩
      change conjucyclicShiftEquiv hF (m + 1)
        ((conjucyclicShiftEquiv hF (m + 1) ^ (2 * (m + 1) - 1)) v) = v
      rw [← mul_apply_eq_comp, ← pow_succ',
        show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega,
        conjucyclicShiftEquiv_pow_two_mul_self]
  · exact fun h ↦ (isConjucyclicCode_iff_map_le hF).mpr h.le

/-- An ACC code is closed under arbitrary iterates `T^k` of the conjucyclic shift. -/
theorem IsConjucyclicCode.pow_mem (hF : Nat.card F = 4) {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → F)} (hC : IsConjucyclicCode hF C) {c : Fin n → F}
    (hc : c ∈ C) (k : ℕ) : (conjucyclicShiftEquiv hF n ^ k) c ∈ C := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hC _ ih

/-- Every ACC code is closed under coordinatewise conjugation `conjVec hF` (since `T^n = conjVec`).
-/
theorem IsConjucyclicCode.conjVec_mem (hF : Nat.card F = 4) {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → F)} (hC : IsConjucyclicCode hF C) {c : Fin n → F}
    (hc : c ∈ C) : conjVec hF c ∈ C := by
  rw [← conjucyclicShiftEquiv_pow_self hF n c]
  exact hC.pow_mem hF hc n

/-- The conjucyclic shift preserves the trace inner product on `Fin n → F`. -/
@[simp]
theorem traceInner_conjucyclicShift (hF : Nat.card F = 4) {n : ℕ} (u v : Fin n → F) :
    traceInner (conjucyclicShift hF n u) (conjucyclicShift hF n v) = traceInner u v := by
  cases n with
  | zero => simp [traceInner_def]
  | succ m =>
    rw [traceInner_def, traceInner_def, dotProduct, dotProduct, Fin.sum_univ_succ,
      Fin.sum_univ_castSucc]
    have hfirst : conjucyclicShift hF (m + 1) u 0 * conjucyclicShift hF (m + 1) v 0 =
        conj hF (u (Fin.last m) * v (Fin.last m)) := by
      simp [conjucyclicShift_def, map_mul]
    have hrest :
        (∑ j : Fin m, conjucyclicShift hF (m + 1) u j.succ *
            conjucyclicShift hF (m + 1) v j.succ) =
          ∑ j : Fin m, u j.castSucc * v j.castSucc := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [conjucyclicShift_def]
    rw [hfirst, hrest, map_add, map_add, trace_conj hF, add_comm]

/-- The trace dual `C^{\perp_{Tr}}` of an additive conjucyclic code is additive conjucyclic. -/
theorem IsConjucyclicCode.traceDual (hF : Nat.card F = 4) {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → F)} (hC : IsConjucyclicCode hF C) :
    IsConjucyclicCode hF (traceDual C) := by
  have hmap : C.map (conjucyclicShift hF n) = C := (isConjucyclicCode_iff_map_eq hF).mp hC
  intro y hy
  rw [mem_traceDual] at hy ⊢
  intro x hx
  rw [← hmap, Submodule.mem_map] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  rw [traceInner_conjucyclicShift hF]
  exact hy u hu

end ConjucyclicShift

/-! ### The `ZMod 2`-linear isomorphism `Ψ : (Fin (2 * n) → ZMod 2) ≃ₗ[ZMod 2] (Fin n → F)` -/

noncomputable section PsiMap

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

private lemma psiFun_leftInv (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (n : ℕ) (u : Fin (2 * n) → ZMod 2) :
    (fun j : Fin (2 * n) ↦
      if h : (j : ℕ) < n then
        Algebra.trace (ZMod 2) F (ω ^ 2 * (algebraMap (ZMod 2) F (u ⟨j, by omega⟩) +
          algebraMap (ZMod 2) F (u ⟨j, by omega⟩ + u ⟨j + n, by omega⟩) * ω))
      else
        Algebra.trace (ZMod 2) F (ω * (algebraMap (ZMod 2) F (u ⟨(j : ℕ) - n, by omega⟩) +
          algebraMap (ZMod 2) F
            (u ⟨(j : ℕ) - n, by omega⟩ + u ⟨(j : ℕ) - n + n, by omega⟩) * ω))) = u := by
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have htr1 : Algebra.trace (ZMod 2) F 1 = 0 := trace_one_eq_zero hF
  have htrω : Algebra.trace (ZMod 2) F ω = 1 := trace_root_eq_one hF hω
  have htrω2 : Algebra.trace (ZMod 2) F (ω ^ 2) = 1 := by
    rw [← conj_root hF, trace_conj hF, htrω]
  ext j
  split_ifs with hj
  · have hidx1 : (⟨(j : ℕ), by omega⟩ : Fin (2 * n)) = j := Fin.ext rfl
    set x := u ⟨j, by omega⟩
    set y := u ⟨j + n, by omega⟩
    have hexpr : ω ^ 2 * (algebraMap (ZMod 2) F x + algebraMap (ZMod 2) F (x + y) * ω) =
        x • ω ^ 2 + (x + y) • (1 : F) := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_one]
      calc
        ω ^ 2 * (algebraMap (ZMod 2) F x + algebraMap (ZMod 2) F (x + y) * ω)
            = algebraMap (ZMod 2) F x * ω ^ 2 + algebraMap (ZMod 2) F (x + y) * ω ^ 3 := by ring
        _ = algebraMap (ZMod 2) F x * ω ^ 2 + algebraMap (ZMod 2) F (x + y) := by rw [hω3, mul_one]
    rw [hexpr, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, htrω2, htr1]
    simp [x, hidx1]
  · have hjn : n ≤ (j : ℕ) := Nat.le_of_not_lt hj
    have hidx2 : (⟨(j : ℕ) - n + n, by omega⟩ : Fin (2 * n)) = j :=
      Fin.ext (Nat.sub_add_cancel hjn)
    set x := u ⟨(j : ℕ) - n, by omega⟩
    set y := u ⟨(j : ℕ) - n + n, by omega⟩
    have hexpr : ω * (algebraMap (ZMod 2) F x + algebraMap (ZMod 2) F (x + y) * ω) =
        x • ω + (x + y) • ω ^ 2 := by
      rw [Algebra.smul_def, Algebra.smul_def]
      ring
    rw [hexpr, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, htrω, htrω2]
    simp only [mul_one, y, hidx2]
    have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hcases x with hx | hx <;>
      rcases hcases (u j) with hu | hu <;>
      · simp only [hx, hu]
        decide

private lemma psiFun_rightInv (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (n : ℕ) (c : Fin n → F) :
    (fun i : Fin n ↦
      algebraMap (ZMod 2) F
          (if h : (⟨(i : ℕ), by omega⟩ : Fin (2 * n)).1 < n then
            Algebra.trace (ZMod 2) F (ω ^ 2 * c ⟨(⟨(i : ℕ), by omega⟩ : Fin (2 * n)).1, h⟩)
          else
            Algebra.trace (ZMod 2) F
              (ω * c ⟨(⟨(i : ℕ), by omega⟩ : Fin (2 * n)).1 - n, by omega⟩)) +
        algebraMap (ZMod 2) F
          ((if h : (⟨(i : ℕ), by omega⟩ : Fin (2 * n)).1 < n then
              Algebra.trace (ZMod 2) F (ω ^ 2 * c ⟨(⟨(i : ℕ), by omega⟩ : Fin (2 * n)).1, h⟩)
            else
              Algebra.trace (ZMod 2) F
                (ω * c ⟨(⟨(i : ℕ), by omega⟩ : Fin (2 * n)).1 - n, by omega⟩)) +
            (if h : (⟨(i : ℕ) + n, by omega⟩ : Fin (2 * n)).1 < n then
              Algebra.trace (ZMod 2) F (ω ^ 2 * c ⟨(⟨(i : ℕ) + n, by omega⟩ : Fin (2 * n)).1, h⟩)
            else
              Algebra.trace (ZMod 2) F
                (ω * c ⟨(⟨(i : ℕ) + n, by omega⟩ : Fin (2 * n)).1 - n, by omega⟩))) * ω) =
      c := by
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have h2 : (2 : F) = 0 := by
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    exact TauCeti.two_eq_zero_of_natCard_eq_four hF
  ext i
  dsimp only
  have hlt : (⟨(i : ℕ), by omega⟩ : Fin (2 * n)).1 < n := i.2
  have hnlt : ¬ ((⟨(i : ℕ) + n, by omega⟩ : Fin (2 * n)).1 < n) := by simp
  have hidx1 : (⟨(⟨(i : ℕ), by omega⟩ : Fin (2 * n)).1, hlt⟩ : Fin n) = i := Fin.ext rfl
  have hidx2 : (⟨(⟨(i : ℕ) + n, by omega⟩ : Fin (2 * n)).1 - n, by omega⟩ : Fin n) = i :=
    Fin.ext (by simp)
  simp only [hlt, hnlt, ↓reduceDIte, hidx1, hidx2]
  rw [map_add (algebraMap (ZMod 2) F),
    TauCeti.algebraMap_trace_eq_add_sq_of_natCard_eq_four hF (ω ^ 2 * c i),
    TauCeti.algebraMap_trace_eq_add_sq_of_natCard_eq_four hF (ω * c i)]
  have hω4 : ω ^ 4 = ω := by
    calc ω ^ 4 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω3, one_mul]
  have hω5 : ω ^ 5 = ω ^ 2 := by
    calc ω ^ 5 = ω ^ 3 * ω ^ 2 := by ring
      _ = ω ^ 2 := by rw [hω3, one_mul]
  calc
    ω ^ 2 * c i + (ω ^ 2 * c i) ^ 2 +
        (ω ^ 2 * c i + (ω ^ 2 * c i) ^ 2 + (ω * c i + (ω * c i) ^ 2)) * ω
        = (ω ^ 2 + ω ^ 3 + ω ^ 2) * c i + (ω ^ 4 + ω ^ 5 + ω ^ 3) * c i ^ 2 := by ring
    _ = (1 + ω ^ 2 * 2) * c i + (ω ^ 2 + ω + 1) * c i ^ 2 := by rw [hω3, hω4, hω5]; ring
    _ = c i := by rw [h2, hω]; ring

/-- The `ZMod 2`-linear isomorphism `Ψ : (Fin (2 * n) → ZMod 2) ≃ₗ[ZMod 2] (Fin n → F)`
sending `(u_0, …, u_{2n-1})` to `(u_0 + (u_0 + u_n)ω, …, u_{n-1} + (u_{n-1} + u_{2n-1})ω)`. -/
def psiLinearEquiv (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) :
    (Fin (2 * n) → ZMod 2) ≃ₗ[ZMod 2] (Fin n → F) where
  toFun u i := algebraMap (ZMod 2) F (u ⟨i, by omega⟩) +
    algebraMap (ZMod 2) F (u ⟨i, by omega⟩ + u ⟨i + n, by omega⟩) * ω
  invFun c j := if h : (j : ℕ) < n then Algebra.trace (ZMod 2) F (ω ^ 2 * c ⟨j, h⟩)
    else Algebra.trace (ZMod 2) F (ω * c ⟨(j : ℕ) - n, by omega⟩)
  left_inv u := by exact psiFun_leftInv hF hω n u
  right_inv c := by exact psiFun_rightInv hF hω n c
  map_add' u v := funext fun i ↦ by
    simp only [Pi.add_apply, map_add]
    ring
  map_smul' c u := funext fun i ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, map_mul, map_add, Algebra.smul_def]
    ring

/-- Defining equation for `psiLinearEquiv`. -/
theorem psiLinearEquiv_def (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) :
    ⇑(psiLinearEquiv hF hω n) =
      fun (u : Fin (2 * n) → ZMod 2) (i : Fin n) ↦
        algebraMap (ZMod 2) F (u ⟨i, by omega⟩) +
          algebraMap (ZMod 2) F (u ⟨i, by omega⟩ + u ⟨i + n, by omega⟩) * ω := by rfl

/-- Coordinate evaluation of `psiLinearEquiv`. -/
@[simp, grind =]
theorem psiLinearEquiv_apply (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ)
    (u : Fin (2 * n) → ZMod 2) (i : Fin n) :
    psiLinearEquiv hF hω n u i =
      algebraMap (ZMod 2) F (u ⟨i, by omega⟩) +
        algebraMap (ZMod 2) F (u ⟨i, by omega⟩ + u ⟨i + n, by omega⟩) * ω := by rfl

/-- Coordinate evaluation of `(psiLinearEquiv hF hω n).symm`. -/
@[simp, grind =]
theorem psiLinearEquiv_symm_apply (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ)
    (c : Fin n → F) (j : Fin (2 * n)) :
    (psiLinearEquiv hF hω n).symm c j =
      if h : (j : ℕ) < n then Algebra.trace (ZMod 2) F (ω ^ 2 * c ⟨j, h⟩)
      else Algebra.trace (ZMod 2) F (ω * c ⟨(j : ℕ) - n, by omega⟩) := by rfl

/-- `psiLinearEquiv` intertwines the binary cyclic shift on `2 * n` coordinates with the
quaternary conjucyclic shift on `n` coordinates: `Ψ (σ u) = T (Ψ u)`. -/
theorem psiLinearEquiv_cyclicShift (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (n : ℕ) (u : Fin (2 * n) → ZMod 2) :
    psiLinearEquiv hF hω n (TauCeti.cyclicShift (ZMod 2) (2 * n) u) =
      conjucyclicShift hF n (psiLinearEquiv hF hω n u) := by
  have h2 : (2 : F) = 0 := by
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    exact TauCeti.two_eq_zero_of_natCard_eq_four hF
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    ext i
    rw [psiLinearEquiv_apply, conjucyclicShift_def, LinearEquiv.coe_coe]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [conjucyclicShiftEquiv_apply_zero, psiLinearEquiv_apply]
      have hidx0 : (⟨(0 : Fin (m + 1)).1, by omega⟩ : Fin (2 * (m + 1))) = 0 := Fin.ext rfl
      have hidxn : (⟨(0 : Fin (m + 1)).1 + (m + 1), by omega⟩ : Fin (2 * (m + 1))) =
          (⟨m, by omega⟩ : Fin (2 * m + 1)).succ := Fin.ext (by simp)
      rw [hidx0, hidxn]
      have hs0 : TauCeti.cyclicShift (ZMod 2) (2 * (m + 1)) u 0 = u (Fin.last (2 * m + 1)) :=
        TauCeti.cyclicShift_apply_zero u
      have hsn : TauCeti.cyclicShift (ZMod 2) (2 * (m + 1)) u
          (⟨m, by omega⟩ : Fin (2 * m + 1)).succ =
            u (⟨m, by omega⟩ : Fin (2 * m + 1)).castSucc := by
        rw [TauCeti.cyclicShift_apply]
        congr 1
        ext
        rw [TauCeti.cyclicShiftPerm_symm_apply_val]
        simp only [Fin.val_succ, Fin.val_castSucc]
        have hmod : (m + 1 + (2 * (m + 1) - 1)) % (2 * (m + 1)) = m := by
          rw [show m + 1 + (2 * (m + 1) - 1) = m + 2 * (m + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact hmod
      rw [hs0, hsn]
      have hlast1 : Fin.last (2 * m + 1) =
          (⟨(Fin.last m : Fin (m + 1)).1 + (m + 1), by omega⟩ : Fin (2 * (m + 1))) :=
        Fin.ext (by simp [Fin.val_last]; omega)
      have hcast1 : (⟨m, by omega⟩ : Fin (2 * m + 1)).castSucc =
          (⟨(Fin.last m : Fin (m + 1)).1, by omega⟩ : Fin (2 * (m + 1))) :=
        Fin.ext (by simp [Fin.val_last])
      rw [hlast1, hcast1]
      set a := u ⟨(Fin.last m : Fin (m + 1)).1, by omega⟩
      set b := u ⟨(Fin.last m : Fin (m + 1)).1 + (m + 1), by omega⟩
      have hconj_map : ∀ z : ZMod 2, conj hF (algebraMap (ZMod 2) F z) =
          algebraMap (ZMod 2) F z := fun z ↦ by
        have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        rcases hcases z with rfl | rfl <;> simp
      simp only [map_add, map_mul, hconj_map, conj_root]
      have hsq : ω ^ 2 = 1 + ω := by
        calc ω ^ 2 = ω ^ 2 + (ω ^ 2 + ω + 1) := by rw [hω, add_zero]
          _ = 1 + ω + 2 * ω ^ 2 := by ring
          _ = 1 + ω := by rw [h2, zero_mul, add_zero]
      rw [hsq]
      calc
        algebraMap (ZMod 2) F b + (algebraMap (ZMod 2) F b + algebraMap (ZMod 2) F a) * ω
            = algebraMap (ZMod 2) F a +
                (algebraMap (ZMod 2) F a + algebraMap (ZMod 2) F b) * (1 + ω) -
                2 * (algebraMap (ZMod 2) F a) := by ring
        _ = algebraMap (ZMod 2) F a +
              (algebraMap (ZMod 2) F a + algebraMap (ZMod 2) F b) * (1 + ω) := by
          rw [h2, zero_mul, sub_zero]
    · rw [conjucyclicShiftEquiv_apply_succ, psiLinearEquiv_apply,
        TauCeti.cyclicShift_apply, TauCeti.cyclicShift_apply]
      have hperm1 : (TauCeti.cyclicShiftPerm (2 * (m + 1))).symm
          ⟨j.succ.1, by omega⟩ = ⟨j.castSucc.1, by omega⟩ := by
        ext
        rw [TauCeti.cyclicShiftPerm_symm_apply_val]
        simp only [Fin.val_succ, Fin.val_castSucc]
        rw [show (j : ℕ) + 1 + (2 * (m + 1) - 1) = (j : ℕ) + 2 * (m + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hperm2 : (TauCeti.cyclicShiftPerm (2 * (m + 1))).symm
          ⟨j.succ.1 + (m + 1), by omega⟩ = ⟨j.castSucc.1 + (m + 1), by omega⟩ := by
        ext
        rw [TauCeti.cyclicShiftPerm_symm_apply_val]
        simp only [Fin.val_succ, Fin.val_castSucc]
        rw [show (j : ℕ) + 1 + (m + 1) + (2 * (m + 1) - 1) =
          ((j : ℕ) + (m + 1)) + 2 * (m + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hperm1, hperm2]

/-- `[ACD, Eq. 7]`: For all `k : ℕ`, `Ψ (σ^k u) = T^k (Ψ u)`. -/
theorem psiLinearEquiv_cyclicShiftEquiv_pow (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (n k : ℕ) (u : Fin (2 * n) → ZMod 2) :
    psiLinearEquiv hF hω n ((TauCeti.cyclicShiftEquiv (ZMod 2) (2 * n) ^ k) u) =
      (conjucyclicShiftEquiv hF n ^ k) (psiLinearEquiv hF hω n u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change psiLinearEquiv hF hω n (TauCeti.cyclicShift (ZMod 2) (2 * n) _) =
      conjucyclicShift hF n _
    rw [psiLinearEquiv_cyclicShift hF hω, ih]

/-- A binary linear code `D` of length `2 * n` is cyclic if and only if `Ψ(D)` is an additive
conjucyclic code of length `n` over `F`. -/
theorem isConjucyclicCode_map_psiLinearEquiv_iff (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {n : ℕ} (D : TauCeti.LinearCode (ZMod 2) (Fin (2 * n))) :
    IsConjucyclicCode hF (D.map (psiLinearEquiv hF hω n).toLinearMap) ↔ TauCeti.IsCyclicCode D := by
  simp only [isConjucyclicCode_iff, TauCeti.isCyclicCode_iff, Submodule.mem_map,
    LinearEquiv.coe_toLinearMap, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨v, hv, heq⟩ := h u hu
    rw [← psiLinearEquiv_cyclicShift hF hω] at heq
    exact (psiLinearEquiv hF hω n).injective heq ▸ hv
  · exact ⟨TauCeti.cyclicShift (ZMod 2) (2 * n) u, h u hu, psiLinearEquiv_cyclicShift hF hω n u⟩

/-- Every additive conjucyclic code `C` of length `n` over `F` is the image `Ψ(D)` of a binary
cyclic code `D` of length `2 * n` (`acc_code.tex`, line 243). -/
theorem exists_isCyclicCode_map_eq_of_isConjucyclicCode (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {n : ℕ} {C : Submodule (ZMod 2) (Fin n → F)}
    (hC : IsConjucyclicCode hF C) :
    ∃ D : TauCeti.LinearCode (ZMod 2) (Fin (2 * n)),
      TauCeti.IsCyclicCode D ∧ D.map (psiLinearEquiv hF hω n).toLinearMap = C := by
  have hmap : (C.map (psiLinearEquiv hF hω n).symm.toLinearMap).map
      (psiLinearEquiv hF hω n).toLinearMap = C := by
    ext x; simp
  refine ⟨C.map (psiLinearEquiv hF hω n).symm.toLinearMap, ?_, hmap⟩
  rw [← isConjucyclicCode_map_psiLinearEquiv_iff hF hω, hmap]
  exact hC

/-- **Proposition (`\label{innsep}`, `[ACD, Lemma 6]`)**: For all `a, b ∈ (ZMod 2)^{2n}`,
`⟨Ψ a, Ψ b⟩ = a ⬝ᵥ b`. -/
theorem traceInner_psiLinearEquiv (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {n : ℕ} (a b : Fin (2 * n) → ZMod 2) :
    traceInner (psiLinearEquiv hF hω n a) (psiLinearEquiv hF hω n b) = a ⬝ᵥ b := by
  have htr1 : Algebra.trace (ZMod 2) F 1 = 0 := trace_one_eq_zero hF
  have htrω : Algebra.trace (ZMod 2) F ω = 1 := trace_root_eq_one hF hω
  have htrω2 : Algebra.trace (ZMod 2) F (ω ^ 2) = 1 := by
    rw [← conj_root hF, trace_conj hF, htrω]
  have hcoord : ∀ i : Fin n,
      Algebra.trace (ZMod 2) F (psiLinearEquiv hF hω n a i * psiLinearEquiv hF hω n b i) =
        a ⟨i, by omega⟩ * b ⟨i, by omega⟩ + a ⟨i + n, by omega⟩ * b ⟨i + n, by omega⟩ := by
    intro i
    simp only [psiLinearEquiv_apply]
    set x := a ⟨i, by omega⟩
    set y := a ⟨i + n, by omega⟩
    set z := b ⟨i, by omega⟩
    set w := b ⟨i + n, by omega⟩
    have hprod :
        (algebraMap (ZMod 2) F x + algebraMap (ZMod 2) F (x + y) * ω) *
            (algebraMap (ZMod 2) F z + algebraMap (ZMod 2) F (z + w) * ω) =
          (x * z) • (1 : F) + (x * (z + w) + (x + y) * z) • ω +
            ((x + y) * (z + w)) • ω ^ 2 := by
      simp only [Algebra.smul_def, map_mul, map_add, mul_one]
      ring
    rw [hprod, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, htr1, htrω, htrω2, mul_zero, zero_add, mul_one, mul_one]
    have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases hcases x with hx | hx <;>
      rcases hcases y with hy | hy <;>
      rcases hcases z with hz | hz <;>
      rcases hcases w with hw | hw <;>
      · simp only [hx, hy, hz, hw]
        decide
  rw [traceInner_def, dotProduct, map_sum]
  have hsum_left :
      (∑ i : Fin n, Algebra.trace (ZMod 2) F
        (psiLinearEquiv hF hω n a i * psiLinearEquiv hF hω n b i)) =
      (∑ i : Fin n, a ⟨i, by omega⟩ * b ⟨i, by omega⟩) +
        (∑ i : Fin n, a ⟨i + n, by omega⟩ * b ⟨i + n, by omega⟩) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord i
  rw [hsum_left, dotProduct]
  let g : ℕ → ZMod 2 := fun k ↦ if h : k < 2 * n then a ⟨k, h⟩ * b ⟨k, h⟩ else 0
  have hL : (∑ j : Fin (2 * n), a j * b j) = ∑ k ∈ Finset.range (n + n), g k := by
    rw [← two_mul, ← Fin.sum_univ_eq_sum_range g]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [g, j.2]
  have hR1 : (∑ i : Fin n, a ⟨i, by omega⟩ * b ⟨i, by omega⟩) = ∑ k ∈ Finset.range n, g k := by
    rw [← Fin.sum_univ_eq_sum_range g]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [g, show (i : ℕ) < 2 * n by omega]
  have hR2 : (∑ i : Fin n, a ⟨i + n, by omega⟩ * b ⟨i + n, by omega⟩) =
      ∑ k ∈ Finset.range n, g (n + k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g (n + k))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [g, show n + (i : ℕ) < 2 * n by omega, ↓reduceDIte]
    congr 2 <;> exact Fin.ext (by dsimp; omega)
  rw [hL, hR1, hR2, Finset.sum_range_add]

/-- `psiLinearEquiv` sends the Euclidean dual of `D` onto the trace dual of `Ψ(D)`. -/
theorem traceDual_map_psiLinearEquiv (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    {n : ℕ} (D : TauCeti.LinearCode (ZMod 2) (Fin (2 * n))) :
    traceDual (D.map (psiLinearEquiv hF hω n).toLinearMap) =
      (Submodule.euclideanDual D).map (psiLinearEquiv hF hω n).toLinearMap := by
  ext y
  obtain ⟨v, rfl⟩ := (psiLinearEquiv hF hω n).surjective y
  rw [mem_traceDual, Submodule.mem_map]
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, traceInner_psiLinearEquiv, Submodule.mem_euclideanDual]
  constructor
  · intro h
    refine ⟨v, fun x hx ↦ ?_, rfl⟩
    rw [dotProduct_comm]
    exact h x hx
  · rintro ⟨w, hw, heq⟩ u hu
    obtain rfl := (psiLinearEquiv hF hω n).injective heq
    rw [dotProduct_comm]
    exact hw u hu

/-- **Proposition (`\label{csccs}`)**: For `a, b ∈ (ZMod 2)^{2n}` and all `i, j ≥ 0`,
`T^i (Ψ a) ⊙_{Tr} T^j (Ψ b) = σ^i a ⬝ᵥ σ^j b`. -/
theorem traceInner_conjucyclicShiftEquiv_pow_psiLinearEquiv (hF : Nat.card F = 4) {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) {n : ℕ} (a b : Fin (2 * n) → ZMod 2) (i j : ℕ) :
    traceInner ((conjucyclicShiftEquiv hF n ^ i) (psiLinearEquiv hF hω n a))
        ((conjucyclicShiftEquiv hF n ^ j) (psiLinearEquiv hF hω n b)) =
      ((TauCeti.cyclicShiftEquiv (ZMod 2) (2 * n) ^ i) a) ⬝ᵥ
        ((TauCeti.cyclicShiftEquiv (ZMod 2) (2 * n) ^ j) b) := by
  rw [← psiLinearEquiv_cyclicShiftEquiv_pow hF hω n i a,
    ← psiLinearEquiv_cyclicShiftEquiv_pow hF hω n j b,
    traceInner_psiLinearEquiv]

end PsiMap

end Papers.arxiv_2309_01983
