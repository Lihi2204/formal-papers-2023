module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyung-Su Kim, Hosho Katsura, "Exact
   hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models",
   arXiv:2307.09500 (v1), https://arxiv.org/abs/2307.09500v1, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.013307. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2307_09500.FockInner

import Mathlib.GroupTheory.Perm.Fin

/-!
# `SU(N)` Flavor-Singlet States and Orthonormality on an `(N + 1)`-Site Subgraph

Formalization of the completely flavor-antisymmetric `SU(N)` flavor-singlet basis states `|i, FS⟩`
on an `(N + 1)`-site subgraph (Section II, , Eqs. (4)–(5) and (10), of
Kim and Katsura, `arXiv:2307.09500v1`), together with their orthonormality, linear independence,
and symmetry characterization of their span inside the signed permutation basis `{|σ⟩}`.

## Main declarations

* `extendPerm0` and API (`extendPerm0_zero`, `extendPerm0_succ`, `extendPerm0_symm_zero`,
  `extendPerm0_symm_succ`, `extendPerm0_one`, `extendPerm0_mul`, `extendPerm0_injective`,
  `sign_extendPerm0`): embedding `Equiv.Perm (Fin N)` into `Equiv.Perm (Fin (N + 1))` fixing `0`.
* `flavorSingletState`, `flavorSingletState_def`, `flavorSingletState_mem_singleHoleSubspace`:
  completely flavor-antisymmetric `SU(N)` flavor-singlet state `|i, FS⟩` with hole at `e i`
  (Eq. (5)).
* `permSignFactor_sq`, `fockBasis_repr_signedPermState`, `signedPermState_inner`,
  `linearIndependent_signedPermState`: coordinate representation, orthonormality, and linear
  independence of the signed permutation states `|σ⟩` (Eq. (4)).
* `flavorSingletState_inner`, `linearIndependent_flavorSingletState`,
  `mem_span_flavorSingletState_iff`, `exists_pos_eq_sum_flavorSingletState`: orthonormality,
  linear independence, `S_N`-invariance span characterization, and positive-coefficient expansion
  into flavor-singlet states (Eq. (10)).

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
  (Eqs. (4)–(5) and Eq. (10)).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_09500

section FlavorSinglets

/-- Embed `π : Equiv.Perm (Fin N)` into `Equiv.Perm (Fin (N + 1))` fixing `0`. -/
@[expose] def extendPerm0 {N : ℕ} (π : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N + 1)) where
  toFun := Fin.cases 0 (fun m ↦ (π m).succ)
  invFun := Fin.cases 0 (fun m ↦ (π.symm m).succ)
  left_inv x := by cases x using Fin.cases with | zero => rfl | succ m => simp
  right_inv x := by cases x using Fin.cases with | zero => rfl | succ m => simp

/-- `extendPerm0 π` fixes `0`. -/
@[simp]
theorem extendPerm0_zero {N : ℕ} (π : Equiv.Perm (Fin N)) : extendPerm0 π 0 = 0 := rfl

/-- Action of `extendPerm0 π` on `m.succ`. -/
@[simp]
theorem extendPerm0_succ {N : ℕ} (π : Equiv.Perm (Fin N)) (m : Fin N) :
    extendPerm0 π m.succ = (π m).succ := rfl

/-- `(extendPerm0 π).symm` fixes `0`. -/
@[simp]
theorem extendPerm0_symm_zero {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (extendPerm0 π).symm 0 = 0 := rfl

/-- Action of `(extendPerm0 π).symm` on `m.succ`. -/
@[simp]
theorem extendPerm0_symm_succ {N : ℕ} (π : Equiv.Perm (Fin N)) (m : Fin N) :
    (extendPerm0 π).symm m.succ = (π.symm m).succ := rfl

/-- `extendPerm0` maps the identity permutation to the identity permutation. -/
@[simp]
theorem extendPerm0_one {N : ℕ} : extendPerm0 (1 : Equiv.Perm (Fin N)) = 1 := by
  refine Equiv.ext fun x ↦ ?_
  cases x using Fin.cases <;> rfl

/-- `extendPerm0` is a group homomorphism. -/
@[simp]
theorem extendPerm0_mul {N : ℕ} (π₁ π₂ : Equiv.Perm (Fin N)) :
    extendPerm0 (π₁ * π₂) = extendPerm0 π₁ * extendPerm0 π₂ := by
  refine Equiv.ext fun x ↦ ?_
  cases x using Fin.cases <;> rfl

/-- `extendPerm0` is injective. -/
theorem extendPerm0_injective {N : ℕ} : Function.Injective (extendPerm0 (N := N)) := by
  intro π₁ π₂ h
  refine Equiv.ext fun m ↦ ?_
  simpa using congr_arg (fun σ ↦ σ m.succ) h

/-- `extendPerm0` preserves permutation sign. -/
@[simp]
theorem sign_extendPerm0 {N : ℕ} (π : Equiv.Perm (Fin N)) :
    Equiv.Perm.sign (extendPerm0 π) = Equiv.Perm.sign π := by
  have heq : extendPerm0 π = Equiv.Perm.decomposeFin.symm (0, π) := by
    refine Equiv.ext fun x ↦ ?_
    cases x using Fin.cases <;> simp [Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ]
  rw [heq, Equiv.Perm.decomposeFin.symm_sign]
  simp

private lemma existsUnique_extendPerm0_of_apply_zero {N : ℕ}
    {τ : Equiv.Perm (Fin (N + 1))} (h0 : τ 0 = 0) :
    ∃! π : Equiv.Perm (Fin N), extendPerm0 π = τ := by
  let toF : Fin N → Fin N := fun m ↦
    (τ m.succ).pred (fun hz ↦ Fin.succ_ne_zero m (τ.injective (hz.trans h0.symm)))
  let invF : Fin N → Fin N := fun m ↦
    (τ.symm m.succ).pred (fun hz ↦
      Fin.succ_ne_zero m (τ.symm.injective (hz.trans (τ.symm_apply_eq.mpr h0.symm).symm)))
  let π : Equiv.Perm (Fin N) :=
    { toFun := toF, invFun := invF
      left_inv := fun m ↦ by simp [toF, invF]
      right_inv := fun m ↦ by simp [toF, invF] }
  refine ⟨π, ?_, fun π' hπ' ↦ extendPerm0_injective (hπ'.trans ?_.symm)⟩
  · refine Equiv.ext fun x ↦ ?_
    cases x using Fin.cases with | zero => exact h0.symm | succ m => simp [π, toF]
  · refine Equiv.ext fun x ↦ ?_
    cases x using Fin.cases with | zero => exact h0 | succ m => simp [π, toF]

private lemma eq_extendPerm0_mul_swap {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    ∃ π : Equiv.Perm (Fin N), σ = extendPerm0 π * Equiv.swap (σ.symm 0) 0 := by
  obtain ⟨π, hπ, _⟩ := existsUnique_extendPerm0_of_apply_zero
    (by simp : (σ * Equiv.swap (σ.symm 0) 0) 0 = 0)
  exact ⟨π, by rw [hπ, mul_assoc, Equiv.swap_mul_self, mul_one]⟩

private lemma card_perm_apply_eq_zero {N : ℕ} (i : Fin (N + 1)) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (N + 1)) ↦ σ i = 0)).card =
      Nat.factorial N := by
  have hcard : Nat.factorial N = (Finset.univ : Finset (Equiv.Perm (Fin N))).card := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [eq_comm, hcard]
  refine Finset.card_bij
    (fun (π : Equiv.Perm (Fin N)) (_ : π ∈ (Finset.univ : Finset (Equiv.Perm (Fin N)))) ↦
      extendPerm0 π * Equiv.swap i 0) (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ extendPerm0_injective (mul_right_cancel h)) fun σ hσ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  obtain ⟨π, hπ, _⟩ := existsUnique_extendPerm0_of_apply_zero
    (by simp [hσ] : (σ * Equiv.swap i 0) 0 = 0)
  exact ⟨π, Finset.mem_univ _, by rw [hπ, mul_assoc, Equiv.swap_mul_self, mul_one]⟩

/-- The completely flavor-antisymmetric `SU(N)` flavor-singlet state `|i, FS⟩` with the hole
located at site `e i` (Eq. (5)). -/
@[expose] noncomputable def flavorSingletState {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (e : Fin (N + 1) ≃o V) (i : Fin (N + 1)) : FockSpace V N :=
  (Real.sqrt (Nat.factorial N))⁻¹ •
    ∑ σ : Equiv.Perm (Fin (N + 1)), if σ i = 0 then signedPermState e id σ else 0

/-- Definitional expansion of `flavorSingletState`. -/
theorem flavorSingletState_def {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (e : Fin (N + 1) ≃o V) (i : Fin (N + 1)) :
    flavorSingletState e i =
      (Real.sqrt (Nat.factorial N))⁻¹ •
        ∑ σ : Equiv.Perm (Fin (N + 1)), if σ i = 0 then signedPermState e id σ else 0 := rfl

section Orthonormality

variable {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}

/-- Every flavor-singlet state `flavorSingletState e i` lies in `SingleHoleSubspace`. -/
theorem flavorSingletState_mem_singleHoleSubspace (e : Fin (N + 1) ≃o V) (i : Fin (N + 1)) :
    flavorSingletState e i ∈ SingleHoleSubspace (V := V) (N := N) := by
  rw [flavorSingletState_def]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦ ?_)
  split_ifs
  · exact signedPermState_mem_singleHoleSubspace e id σ
  · exact Submodule.zero_mem _

/-- The square of `permSignFactor σ` is `1`. -/
theorem permSignFactor_sq {M : ℕ} (σ : Equiv.Perm (Fin (M + 1))) :
    permSignFactor σ * permSignFactor σ = 1 := by
  rw [permSignFactor_def]
  have h1 : ((-1 : ℝ) ^ ((σ.symm 0 : Fin (M + 1)) : ℕ)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have h2 : (Equiv.Perm.sign σ : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc
    (((-1 : ℝ) ^ ((σ.symm 0 : Fin (M + 1)) : ℕ)) * (Equiv.Perm.sign σ : ℝ)) *
        (((-1 : ℝ) ^ ((σ.symm 0 : Fin (M + 1)) : ℕ)) * (Equiv.Perm.sign σ : ℝ))
      = (((-1 : ℝ) ^ ((σ.symm 0 : Fin (M + 1)) : ℕ)) ^ 2) * ((Equiv.Perm.sign σ : ℝ) ^ 2) := by
        ring
    _ = 1 := by rw [h1, h2, mul_one]

private lemma permSingleHoleState_id_injective (e : Fin (N + 1) ≃o V) :
    Function.Injective (fun σ : Equiv.Perm (Fin (N + 1)) ↦
      (permSingleHoleState e id σ).toModeSet) := by
  intro σ₁ σ₂ hset
  have hst := SingleHoleState.toModeSet_injective hset
  refine Equiv.ext fun k ↦ ?_
  have hocc : (permSingleHoleState e id σ₁).occ (e k) =
      (permSingleHoleState e id σ₂).occ (e k) := by rw [hst]
  simp only [permSingleHoleState_occ_apply] at hocc
  obtain h01 | ⟨m₁, hm₁⟩ := Fin.eq_zero_or_eq_succ (σ₁ k) <;>
    obtain h02 | ⟨m₂, hm₂⟩ := Fin.eq_zero_or_eq_succ (σ₂ k)
  · exact h01.trans h02.symm
  · rw [h01, hm₂] at hocc; simp at hocc
  · rw [hm₁, h02] at hocc; simp at hocc
  · rw [hm₁, hm₂] at hocc; simp only [Fin.cases_succ, id_eq, Option.some.injEq] at hocc
    rw [hm₁, hm₂, hocc]

/-- Coordinates of `signedPermState e flavor σ` in `fockBasis`. -/
theorem fockBasis_repr_signedPermState {M : ℕ} (e : Fin (M + 1) ≃o V) (flavor : Fin M → Fin N)
    (σ : Equiv.Perm (Fin (M + 1))) (S : Finset (V ×ₗ Fin N)) :
    fockBasis.repr (signedPermState e flavor σ) S =
      if (permSingleHoleState e flavor σ).toModeSet = S then permSignFactor σ else 0 := by
  classical
  rw [signedPermState_def, map_smul, Module.Basis.repr_self]
  simp [Finsupp.single_apply, smul_eq_mul]

/-- The signed permutation states `signedPermState e id σ` are orthonormal under `fockInner`. -/
theorem signedPermState_inner (e : Fin (N + 1) ≃o V) (σ τ : Equiv.Perm (Fin (N + 1))) :
    fockInner (signedPermState e id σ) (signedPermState e id τ) = if σ = τ then 1 else 0 := by
  rw [signedPermState_def, signedPermState_def, fockInner_smul_left, fockInner_smul_right,
    fockInner_fockBasis]
  by_cases hστ : σ = τ
  · subst hστ; simp only [↓reduceIte]
    have hsq := permSignFactor_sq σ
    linarith [show permSignFactor σ * (permSignFactor σ * 1) =
      permSignFactor σ * permSignFactor σ by ring]
  · have hne : (permSingleHoleState e id σ).toModeSet ≠ (permSingleHoleState e id τ).toModeSet :=
      fun heq ↦ hστ (permSingleHoleState_id_injective e heq)
    simp [hστ, hne]

/-- The signed permutation states `signedPermState e id σ` are linearly independent over `ℝ`. -/
theorem linearIndependent_signedPermState (e : Fin (N + 1) ≃o V) :
    LinearIndependent ℝ (fun σ : Equiv.Perm (Fin (N + 1)) ↦ signedPermState e id σ) := by
  classical
  exact linearIndependent_of_fockInner_orthonormal _ (signedPermState_inner e)

/-- The flavor-singlet states `flavorSingletState e i` (`i : Fin (N + 1)`) are orthonormal under
`fockInner`. -/
theorem flavorSingletState_inner (e : Fin (N + 1) ≃o V) (i j : Fin (N + 1)) :
    fockInner (flavorSingletState e i) (flavorSingletState e j) = if i = j then 1 else 0 := by
  rw [flavorSingletState_def, flavorSingletState_def, fockInner_smul_left, fockInner_smul_right,
    fockInner_sum_left]
  simp_rw [fockInner_sum_right]
  have hterm : ∀ σ τ : Equiv.Perm (Fin (N + 1)),
      fockInner (if σ i = 0 then signedPermState e id σ else 0)
        (if τ j = 0 then signedPermState e id τ else 0) =
        if σ i = 0 ∧ τ j = 0 ∧ σ = τ then 1 else 0 := fun σ τ ↦ by
    by_cases hi : σ i = 0
    · by_cases hj : τ j = 0
      · by_cases hστ : σ = τ
        · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left ⟨hi, hj, hστ⟩]
          exact (signedPermState_inner e σ τ).trans (ite_eq_left hστ)
        · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_right (fun h ↦ hστ h.2.2)]
          exact (signedPermState_inner e σ τ).trans (ite_eq_right hστ)
      · have hcond : ¬ (σ i = 0 ∧ τ j = 0 ∧ σ = τ) := fun h ↦ hj h.2.1
        rw [ite_eq_right hj, ite_eq_right hcond, fockInner_zero_right]
    · have hcond : ¬ (σ i = 0 ∧ τ j = 0 ∧ σ = τ) := fun h ↦ hi h.1
      rw [ite_eq_right hi, ite_eq_right hcond, fockInner_zero_left]
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    have hsum : (∑ σ : Equiv.Perm (Fin (N + 1)), ∑ τ : Equiv.Perm (Fin (N + 1)),
        if σ i = 0 ∧ τ i = 0 ∧ σ = τ then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin (N + 1)) ↦ σ i = 0)).card : ℝ) := by
      have hinner_sum : ∀ σ : Equiv.Perm (Fin (N + 1)),
          (∑ τ : Equiv.Perm (Fin (N + 1)),
            if σ i = 0 ∧ τ i = 0 ∧ σ = τ then (1 : ℝ) else 0) =
            if σ i = 0 then 1 else 0 := fun σ ↦ by
        by_cases hσ : σ i = 0
        · rw [ite_eq_left hσ, Finset.sum_eq_single σ]
          · simp [hσ]
          · intro τ _ hτσ
            simp [show ¬ (σ i = 0 ∧ τ i = 0 ∧ σ = τ) from fun h ↦ hτσ h.2.2.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [ite_eq_right hσ]
          exact Finset.sum_eq_zero fun τ _ ↦ by
            simp [show ¬ (σ i = 0 ∧ τ i = 0 ∧ σ = τ) from fun h ↦ hσ h.1]
      simp_rw [hinner_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, card_perm_apply_eq_zero i]
    have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hsqrt : Real.sqrt (Nat.factorial N) * Real.sqrt (Nat.factorial N) =
        (Nat.factorial N : ℝ) := Real.mul_self_sqrt hfac_pos.le
    calc
      (Real.sqrt (Nat.factorial N))⁻¹ * ((Real.sqrt (Nat.factorial N))⁻¹ * (Nat.factorial N : ℝ))
        = (Real.sqrt (Nat.factorial N) * Real.sqrt (Nat.factorial N))⁻¹ *
            (Nat.factorial N : ℝ) := by ring
      _ = (Nat.factorial N : ℝ)⁻¹ * (Nat.factorial N : ℝ) := by rw [hsqrt]
      _ = 1 := inv_mul_cancel₀ hfac_pos.ne'
  · have hzero : ∀ σ τ : Equiv.Perm (Fin (N + 1)),
        (if σ i = 0 ∧ τ j = 0 ∧ σ = τ then (1 : ℝ) else 0) = 0 := fun σ τ ↦ by
      split_ifs with h
      · obtain ⟨hi, hj, rfl⟩ := h; exact absurd (σ.injective (hi.trans hj.symm)) hij
      · rfl
    simp [hij, hzero]

/-- The flavor-singlet states `flavorSingletState e i` (`i : Fin (N + 1)`) are linearly independent
over `ℝ`. -/
theorem linearIndependent_flavorSingletState (e : Fin (N + 1) ≃o V) :
    LinearIndependent ℝ (flavorSingletState e) := by
  classical
  exact linearIndependent_of_fockInner_orthonormal _ (flavorSingletState_inner e)

private lemma sum_flavorSingletState_expand (e : Fin (N + 1) ≃o V) (c : Fin (N + 1) → ℝ) :
    ∑ i : Fin (N + 1), c i • flavorSingletState e i =
      ∑ σ : Equiv.Perm (Fin (N + 1)),
        ((Real.sqrt (Nat.factorial N))⁻¹ * c (σ.symm 0)) • signedPermState e id σ := by
  classical
  simp_rw [flavorSingletState_def, smul_smul, Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hif : ∀ i : Fin (N + 1),
      (c i * (Real.sqrt (Nat.factorial N))⁻¹) •
        (if σ i = 0 then signedPermState e id σ else 0) =
        (if i = σ.symm 0 then (Real.sqrt (Nat.factorial N))⁻¹ * c i else 0) •
          signedPermState e id σ := fun i ↦ by
    split_ifs with hi hisymm hisymm2
    · ring
    · exact absurd ((Equiv.symm_apply_eq σ).mpr hi.symm).symm hisymm
    · exact absurd ((Equiv.symm_apply_eq σ).mp hisymm2.symm).symm hi
    · simp
  simp_rw [hif, ← Finset.sum_smul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

private lemma eq_sum_flavorSingletState_of_inv (e : Fin (N + 1) ≃o V)
    {A : Equiv.Perm (Fin (N + 1)) → ℝ}
    (hinv : ∀ (π : Equiv.Perm (Fin N)) (σ : Equiv.Perm (Fin (N + 1))),
      A (extendPerm0 π * σ) = A σ) :
    (∑ σ : Equiv.Perm (Fin (N + 1)), A σ • signedPermState e id σ) =
      ∑ i : Fin (N + 1),
        (Real.sqrt (Nat.factorial N) * A (Equiv.swap i 0)) • flavorSingletState e i := by
  rw [sum_flavorSingletState_expand]; refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1
  have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hsqrt_ne : Real.sqrt (Nat.factorial N) ≠ 0 := (Real.sqrt_pos.mpr hfac_pos).ne'
  obtain ⟨π, hσ_eq⟩ := eq_extendPerm0_mul_swap σ
  have hA_eq : A σ = A (Equiv.swap (σ.symm 0) 0) := by
    conv_lhs => rw [hσ_eq]; exact hinv π (Equiv.swap (σ.symm 0) 0)
  rw [hA_eq, ← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]

/-- A flavor-balanced superposition `∑ σ, A σ • signedPermState e id σ` lies in the span of the
flavor-singlet states `flavorSingletState e i` if and only if `A` is invariant under left
multiplication by `extendPerm0 π` for all `π : Equiv.Perm (Fin N)`. -/
theorem mem_span_flavorSingletState_iff (e : Fin (N + 1) ≃o V)
    (A : Equiv.Perm (Fin (N + 1)) → ℝ) :
    (∑ σ : Equiv.Perm (Fin (N + 1)), A σ • signedPermState e id σ) ∈
        Submodule.span ℝ (Set.range (flavorSingletState e)) ↔
      ∀ (π : Equiv.Perm (Fin N)) (σ : Equiv.Perm (Fin (N + 1))),
        A (extendPerm0 π * σ) = A σ := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩ π σ
    rw [sum_flavorSingletState_expand] at hc
    have hcoeff := Fintype.linearIndependent_iff.mp (linearIndependent_signedPermState e)
      (fun τ ↦ (Real.sqrt (Nat.factorial N))⁻¹ * c (τ.symm 0) - A τ)
      (by simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact hc)
    have h1 := sub_eq_zero.mp (hcoeff (extendPerm0 π * σ))
    have h2 := sub_eq_zero.mp (hcoeff σ)
    have hsymm : (extendPerm0 π * σ).symm 0 = σ.symm 0 := (Equiv.symm_apply_eq _).mpr (by simp)
    rw [hsymm] at h1; exact h1.symm.trans h2
  · intro hinv
    exact ⟨fun i ↦ Real.sqrt (Nat.factorial N) * A (Equiv.swap i 0),
      (eq_sum_flavorSingletState_of_inv e hinv).symm⟩

/-- If `A` is positive and `extendPerm0`-invariant, then `∑ σ, A σ • signedPermState e id σ` is a
strictly positive linear combination of `flavorSingletState e i` (Eq. (10)). -/
theorem exists_pos_eq_sum_flavorSingletState (e : Fin (N + 1) ≃o V)
    {A : Equiv.Perm (Fin (N + 1)) → ℝ} (hpos : ∀ σ, 0 < A σ)
    (hinv : ∀ (π : Equiv.Perm (Fin N)) (σ : Equiv.Perm (Fin (N + 1))),
      A (extendPerm0 π * σ) = A σ) :
    ∃ A_sing : Fin (N + 1) → ℝ, (∀ i, 0 < A_sing i) ∧
      (∑ σ : Equiv.Perm (Fin (N + 1)), A σ • signedPermState e id σ) =
        ∑ i : Fin (N + 1), A_sing i • flavorSingletState e i := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  exact ⟨fun i ↦ Real.sqrt (Nat.factorial N) * A (Equiv.swap i 0),
    fun i ↦ mul_pos (Real.sqrt_pos.mpr hfac_pos) (hpos _),
    eq_sum_flavorSingletState_of_inv e hinv⟩

end Orthonormality

end FlavorSinglets

end Papers.arxiv_2307_09500
