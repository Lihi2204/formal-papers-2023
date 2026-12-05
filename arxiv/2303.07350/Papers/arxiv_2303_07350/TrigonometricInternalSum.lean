module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Belousov, S. Derkachov, S. Kharchev, S.
   Khoroshkin, "Hypergeometric identities related to Ruijsenaars systems", arXiv:2303.07350,
   https://arxiv.org/abs/2303.07350, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.033.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/-
Copyright (c) 2026 The Formal Papers contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2303_07350.Combinatorics
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.Roots

/-!
# Permutation-Invariant Internal Sum for Trigonometric Kernel Scaling

Constancy of the permutation-summed internal diagonal factor arising in the `L → +∞` trigonometric
kernel scaling limit of Section 3 Comment 1 (`main.tex:498-500`) in N. Belousov, S. Derkachov,
S. Kharchev, and S. Khoroshkin, *Hypergeometric identities related to Ruijsenaars systems*
(`arXiv:2303.07350`).

## Main declarations

- `Papers.arxiv_2303_07350.trigInternalSum`: permutation sum of internal diagonal trigonometric
  factors on an `r`-element support set.
- `Papers.arxiv_2303_07350.trigInternalSum_eq_of_injective`: independence of `trigInternalSum`
  from the injective spectral tuple `u : Fin r → ℂ`.
- `Papers.arxiv_2303_07350.trigInternalConst`,
  `Papers.arxiv_2303_07350.trigInternalConst_self`: canonical constant value and evaluation `1`
  at the top stratum `r = K`.
- `Papers.arxiv_2303_07350.trigScaledWeight`,
  `Papers.arxiv_2303_07350.trigScaledWeight_self`: full combinatorial weight in the `L → +∞`
  expansion of `\label{p4}`, equal to `st ^ (K ^ 2)` at `r = K`.
-/

@[expose] public section

open scoped Finset Polynomial

namespace Papers.arxiv_2303_07350

private theorem eval_finset_sum_tis {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (z : R) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Polynomial.eval_add, Finset.sum_insert hi, ih]

/-- Internal permutation sum arising from the `L → +∞` limit of diagonal factors on an `r`-element
support set. -/
noncomputable def trigInternalSum {F : Type*} [Field F] (st : F) {r : ℕ}
    (S : Finset (Fin r → ℕ)) (u : Fin r → F) : F :=
  ∑ c ∈ S, ∏ i : Fin r, ∏ j ∈ Finset.univ.erase i,
    (if c i ≤ c j then st ^ (c i : ℤ)
     else st ^ (2 * (c j : ℤ) - (c i : ℤ)) * ((u i - st ^ 2 * u j) / (u i - u j)))

/-- Definitional unfolding of `trigInternalSum`. -/
theorem trigInternalSum_def {F : Type*} [Field F] (st : F) {r : ℕ}
    (S : Finset (Fin r → ℕ)) (u : Fin r → F) :
    trigInternalSum st S u =
      ∑ c ∈ S, ∏ i : Fin r, ∏ j ∈ Finset.univ.erase i,
        (if c i ≤ c j then st ^ (c i : ℤ)
         else st ^ (2 * (c j : ℤ) - (c i : ℤ)) * ((u i - st ^ 2 * u j) / (u i - u j))) := rfl

private theorem trigInternalSum_comp_perm {F : Type*} [Field F] (st : F) {r : ℕ}
    {S : Finset (Fin r → ℕ)} (hS : ∀ (c : Fin r → ℕ) (σ : Equiv.Perm (Fin r)), c ∈ S → c ∘ σ ∈ S)
    (τ : Equiv.Perm (Fin r)) (u : Fin r → F) :
    trigInternalSum st S (u ∘ τ) = trigInternalSum st S u := by
  simp only [trigInternalSum]
  refine Finset.sum_bij (fun c _ ↦ c ∘ τ.symm) (fun c hc ↦ hS c τ.symm hc)
    (fun c₁ _ c₂ _ h ↦ by ext i; simpa using congrFun h (τ i))
    (fun c hc ↦ ⟨c ∘ τ, hS c τ hc, by ext i; simp⟩) (fun c _ ↦ ?_)
  refine Fintype.prod_equiv τ _ _ fun i ↦ ?_
  refine Finset.prod_bij (fun j _ ↦ τ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ τ.injective h)
    (fun j hj ↦ ⟨τ.symm j, ?_, by simp⟩) (fun j _ ↦ by simp [Function.comp_apply])
  · exact Finset.mem_erase.mpr ⟨τ.injective.ne (Finset.ne_of_mem_erase hj), Finset.mem_univ _⟩
  · exact Finset.mem_erase.mpr
      ⟨fun h ↦ Finset.ne_of_mem_erase hj (by rw [← h]; simp), Finset.mem_univ _⟩

private theorem trigInternalSum_update_zero_eq {F : Type*} [Field F] {st : F} (hst : st ≠ 0)
    {r : ℕ} {S : Finset (Fin (r + 1) → ℕ)}
    (hS : ∀ (c : Fin (r + 1) → ℕ) (σ : Equiv.Perm (Fin (r + 1))), c ∈ S → c ∘ σ ∈ S)
    {u : Fin (r + 1) → F} (hu : ∀ p q : Fin r, p ≠ q → u p.succ ≠ u q.succ)
    {z₁ z₂ : F} (hz₁ : ∀ p : Fin r, z₁ ≠ u p.succ) (hz₂ : ∀ p : Fin r, z₂ ≠ u p.succ) :
    trigInternalSum st S (Function.update u 0 z₁) =
      trigInternalSum st S (Function.update u 0 z₂) := by
  classical
  let D : F[X] := ∏ p : Fin r, (Polynomial.X - Polynomial.C (u p.succ))
  let fac (v : Fin (r + 1) → F) (c : Fin (r + 1) → ℕ) (i j : Fin (r + 1)) : F :=
    if c i ≤ c j then st ^ (c i : ℤ)
    else st ^ (2 * (c j : ℤ) - (c i : ℤ)) * ((v i - st ^ 2 * v j) / (v i - v j))
  let rest (c : Fin (r + 1) → ℕ) : F :=
    ∏ p : Fin r, ∏ q ∈ Finset.univ.erase p, fac u c p.succ q.succ
  let coeffP (c : Fin (r + 1) → ℕ) (p : Fin r) : F :=
    if c p.succ < c 0 then st ^ (3 * (c p.succ : ℤ) - (c 0 : ℤ))
    else if c 0 < c p.succ then st ^ (3 * (c 0 : ℤ) - (c p.succ : ℤ) + 2)
    else st ^ (2 * (c 0 : ℤ))
  let scalar (c : Fin (r + 1) → ℕ) : F := rest c * ∏ p : Fin r, coeffP c p
  let linFactor (c : Fin (r + 1) → ℕ) (p : Fin r) : F[X] :=
    Polynomial.X - Polynomial.C
      (if c p.succ < c 0 then st ^ 2 * u p.succ
       else if c 0 < c p.succ then (st ^ 2)⁻¹ * u p.succ
       else u p.succ)
  let Mpoly (c : Fin (r + 1) → ℕ) : F[X] := ∏ p : Fin r, linFactor c p
  let N (c : Fin (r + 1) → ℕ) : F[X] := Polynomial.C (scalar c) * Mpoly c
  let lead : F := ∑ c ∈ S, scalar c
  let P : F[X] := (∑ c ∈ S, N c) - Polynomial.C lead * D
  have hD_monic : D.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hD_deg : D.natDegree = r := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
  have hM_monic : ∀ c, (Mpoly c).Monic := fun c ↦ by
    dsimp only [Mpoly, linFactor]
    exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hM_deg : ∀ c, (Mpoly c).natDegree = r := fun c ↦ by
    dsimp only [Mpoly, linFactor]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
  have hpair_eq : ∀ (c : Fin (r + 1) → ℕ) (p : Fin r) {z : F}, z ≠ u p.succ →
      coeffP c p * (linFactor c p).eval z =
        (z - u p.succ) *
          (fac (Function.update u 0 z) c 0 p.succ *
            fac (Function.update u 0 z) c p.succ 0) := fun c p {z} hzu ↦ by
    have hne1 : z - u p.succ ≠ 0 := sub_ne_zero.mpr hzu
    have hne2 : u p.succ - z ≠ 0 := sub_ne_zero.mpr hzu.symm
    have hst2 : st ^ 2 ≠ 0 := pow_ne_zero 2 hst
    simp only [coeffP, linFactor, fac, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Function.update_self, Function.update_of_ne (Fin.succ_ne_zero p)]
    rcases lt_trichotomy (c p.succ) (c 0) with hlt | heq | hgt
    · have hle1 : ¬ c 0 ≤ c p.succ := not_le_of_gt hlt
      have hle2 : c p.succ ≤ c 0 := le_of_lt hlt
      simp only [hlt, hle1, hle2, ↓reduceIte]
      have hexp : st ^ (3 * (c p.succ : ℤ) - (c 0 : ℤ)) =
          st ^ (2 * (c p.succ : ℤ) - (c 0 : ℤ)) * st ^ (c p.succ : ℤ) := by
        rw [← zpow_add₀ hst]; congr 1; ring
      rw [hexp]; field_simp [hne1]
    · simp only [heq, lt_irrefl, le_refl, ↓reduceIte]
      have hexp : st ^ (2 * (c 0 : ℤ)) = st ^ (c 0 : ℤ) * st ^ (c 0 : ℤ) := by
        rw [← zpow_add₀ hst]; congr 1; ring
      rw [hexp]; ring
    · have hle1 : c 0 ≤ c p.succ := le_of_lt hgt
      have hle2 : ¬ c p.succ ≤ c 0 := not_le_of_gt hgt
      have hnlt1 : ¬ c p.succ < c 0 := not_lt_of_gt hgt
      simp only [hnlt1, hgt, hle1, hle2, ↓reduceIte]
      have hexp : st ^ (3 * (c 0 : ℤ) - (c p.succ : ℤ) + 2) =
          st ^ (c 0 : ℤ) * st ^ (2 * (c 0 : ℤ) - (c p.succ : ℤ)) * st ^ 2 := by
        rw [← zpow_natCast st 2, ← zpow_add₀ hst, ← zpow_add₀ hst]; congr 1; ring
      rw [hexp]; field_simp [hne1, hne2, hst2]; ring
  have hterm_split : ∀ (v : Fin (r + 1) → F) (c : Fin (r + 1) → ℕ),
      (∀ p : Fin r, v p.succ = u p.succ) →
      (∏ i : Fin (r + 1), ∏ j ∈ Finset.univ.erase i, fac v c i j) =
        rest c * ∏ p : Fin r, (fac v c 0 p.succ * fac v c p.succ 0) := fun v c hv ↦ by
    rw [Fin.prod_univ_succ]
    have h0_er : (∏ j ∈ Finset.univ.erase (0 : Fin (r + 1)), fac v c 0 j) =
        ∏ p : Fin r, fac v c 0 p.succ := by
      refine (Finset.prod_bij (fun p _ ↦ p.succ)
        (fun p _ ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero p, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.succ_injective r h)
        (fun j hj ↦ by
          obtain ⟨p, rfl⟩ := Fin.eq_succ_of_ne_zero (Finset.ne_of_mem_erase hj)
          exact ⟨p, Finset.mem_univ p, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    have hsucc_er : (∏ p : Fin r, ∏ j ∈ Finset.univ.erase p.succ, fac v c p.succ j) =
        (∏ p : Fin r, fac v c p.succ 0) * rest c := by
      dsimp only [rest]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [← Finset.mul_prod_erase (Finset.univ.erase p.succ) _
        (Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero p).symm, Finset.mem_univ 0⟩)]
      congr 1
      refine (Finset.prod_bij (fun q _ ↦ q.succ) (fun q hq ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.succ_injective r h) (fun j hj ↦ ?_)
        (fun q _ ↦ by dsimp only [fac]; rw [hv p, hv q])).symm
      · exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero q,
          Finset.mem_erase.mpr ⟨Fin.succ_injective r |>.ne (Finset.ne_of_mem_erase hq),
            Finset.mem_univ _⟩⟩
      · have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        have hjp : j ≠ p.succ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        obtain ⟨q, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
        exact ⟨q, Finset.mem_erase.mpr ⟨fun hqp ↦ hjp (congrArg Fin.succ hqp), Finset.mem_univ _⟩,
          rfl⟩
    rw [h0_er, hsucc_er, Finset.prod_mul_distrib]; ring
  have hP_coeff : ∀ d : ℕ, r ≤ d → P.coeff d = 0 := fun d hd ↦ by
    simp only [P, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, N, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le hd with rfl | hgt
    · have hDc : D.coeff r = 1 := by rw [← hD_deg]; exact hD_monic.leadingCoeff
      have hMc : ∀ c, (Mpoly c).coeff r = 1 := fun c ↦ by
        rw [← hM_deg c]; exact (hM_monic c).leadingCoeff
      simp [hDc, hMc, lead]
    · have hDc : D.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hD_deg ▸ hgt)
      have hMc : ∀ c, (Mpoly c).coeff d = 0 := fun c ↦
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hM_deg c) ▸ hgt)
      simp [hDc, hMc]
  have hP_eval : ∀ p₀ : Fin r, P.eval (u p₀.succ) = 0 := fun p₀ ↦ by
    have hD0 : D.eval (u p₀.succ) = 0 := by
      simp only [D, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp)
    simp only [P, Polynomial.eval_sub, eval_finset_sum_tis, Polynomial.eval_mul,
      Polynomial.eval_C, hD0, mul_zero, sub_zero]
    let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 p₀.succ
    let u' : Fin (r + 1) → F := Function.update u 0 (u p₀.succ)
    have hu'_σ : ∀ i : Fin (r + 1), u' (σ i) = u' i := fun i ↦ by
      by_cases h0 : i = 0
      · subst h0; simp [σ, u', Fin.succ_ne_zero]
      · by_cases hp : i = p₀.succ
        · subst hp; simp [σ, u', Fin.succ_ne_zero]
        · rw [Equiv.swap_apply_of_ne_of_ne h0 hp]
    let core (c : Fin (r + 1) → ℕ) : F :=
      (∏ p ∈ Finset.univ.erase p₀, (u p₀.succ - u p.succ)) *
        ∏ i : Fin (r + 1), ∏ j ∈ (Finset.univ.erase i).filter
            (fun j ↦ ¬((i = 0 ∧ j = p₀.succ) ∨ (i = p₀.succ ∧ j = 0))),
          fac u' c i j
    have hcore_σ : ∀ c : Fin (r + 1) → ℕ, core (c ∘ σ) = core c := fun c ↦ by
      dsimp only [core]
      congr 1
      refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
      refine Finset.prod_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨σ j, ?_, Equiv.swap_apply_self 0 p₀.succ j⟩)
        (fun j _ ↦ by dsimp only [fac, Function.comp_apply]; simp [hu'_σ])
      · obtain ⟨hji, hnot⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨σ.injective.ne (Finset.ne_of_mem_erase hji), Finset.mem_univ _⟩,
            fun h ↦ hnot ?_⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨by have := congrArg σ h1; simpa [σ] using this,
            by have := congrArg σ h2; simpa [σ] using this⟩
        · exact Or.inl ⟨by have := congrArg σ h1; simpa [σ] using this,
            by have := congrArg σ h2; simpa [σ] using this⟩
      · obtain ⟨hji, hnot⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hji (by rw [← h]; simp [σ]),
            Finset.mem_univ _⟩, fun h ↦ hnot ?_⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨by rw [h1]; simp [σ], by have := congrArg σ h2; simpa [σ] using this⟩
        · exact Or.inl ⟨by rw [h1]; simp [σ], by have := congrArg σ h2; simpa [σ] using this⟩
    have hN_formula : ∀ c : Fin (r + 1) → ℕ, (N c).eval (u p₀.succ) =
        core c * (coeffP c p₀ * (linFactor c p₀).eval (u p₀.succ)) := fun c ↦ by
      by_cases heq0 : c 0 = c p₀.succ
      · have hlin0 : (linFactor c p₀).eval (u p₀.succ) = 0 := by simp [linFactor, heq0]
        have hM0 : (Mpoly c).eval (u p₀.succ) = 0 := by
          simp only [Mpoly, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ p₀) hlin0
        simp [N, hM0, hlin0]
      · simp only [N, scalar, Mpoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        rw [← Finset.mul_prod_erase Finset.univ (coeffP c) (Finset.mem_univ p₀),
          ← Finset.mul_prod_erase Finset.univ (fun p ↦ (linFactor c p).eval (u p₀.succ))
            (Finset.mem_univ p₀)]
        have her_eq : (∏ p ∈ Finset.univ.erase p₀, coeffP c p) *
              (∏ p ∈ Finset.univ.erase p₀, (linFactor c p).eval (u p₀.succ)) =
            (∏ p ∈ Finset.univ.erase p₀, (u p₀.succ - u p.succ)) *
              ∏ p ∈ Finset.univ.erase p₀, (fac u' c 0 p.succ * fac u' c p.succ 0) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun p hp ↦ hpair_eq c p
            (hu p₀ p (Finset.ne_of_mem_erase hp).symm)
        have hcore_split : (∏ i : Fin (r + 1), ∏ j ∈ (Finset.univ.erase i).filter
              (fun j ↦ ¬((i = 0 ∧ j = p₀.succ) ∨ (i = p₀.succ ∧ j = 0))), fac u' c i j) =
            rest c * ∏ p ∈ Finset.univ.erase p₀, (fac u' c 0 p.succ * fac u' c p.succ 0) := by
          rw [Fin.prod_univ_succ]
          have hf0 : (∏ j ∈ (Finset.univ.erase (0 : Fin (r + 1))).filter
                (fun j ↦ ¬(((0 : Fin (r + 1)) = 0 ∧ j = p₀.succ) ∨
                  ((0 : Fin (r + 1)) = p₀.succ ∧ j = 0))), fac u' c 0 j) =
              ∏ p ∈ Finset.univ.erase p₀, fac u' c 0 p.succ := by
            refine (Finset.prod_bij (fun p _ ↦ p.succ) (fun p hp ↦ ?_)
              (fun _ _ _ _ h ↦ Fin.succ_injective r h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
            · have hpp0 : p ≠ p₀ := Finset.ne_of_mem_erase hp
              refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Fin.succ_ne_zero p,
                Finset.mem_univ _⟩, fun h ↦ ?_⟩
              rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hpp0 (Fin.succ_injective r h2)
              · exact Fin.succ_ne_zero p₀ h1.symm
            · obtain ⟨hj_er, hnot⟩ := Finset.mem_filter.mp hj
              obtain ⟨p, rfl⟩ := Fin.eq_succ_of_ne_zero (Finset.ne_of_mem_erase hj_er)
              have hpp0 : p ≠ p₀ := fun h ↦ hnot (Or.inl ⟨rfl, congrArg Fin.succ h⟩)
              exact ⟨p, Finset.mem_erase.mpr ⟨hpp0, Finset.mem_univ _⟩, rfl⟩
          have hfsucc : (∏ p : Fin r, ∏ j ∈ (Finset.univ.erase p.succ).filter
                (fun j ↦ ¬((p.succ = 0 ∧ j = p₀.succ) ∨ (p.succ = p₀.succ ∧ j = 0))),
                fac u' c p.succ j) =
              (∏ p ∈ Finset.univ.erase p₀, fac u' c p.succ 0) * rest c := by
            dsimp only [rest]
            have hp0_split : (∏ p : Fin r, ∏ j ∈ (Finset.univ.erase p.succ).filter
                  (fun j ↦ ¬((p.succ = 0 ∧ j = p₀.succ) ∨ (p.succ = p₀.succ ∧ j = 0))),
                  fac u' c p.succ j) =
                ∏ p : Fin r, ((if p = p₀ then 1 else fac u' c p.succ 0) *
                  ∏ q ∈ Finset.univ.erase p, fac u c p.succ q.succ) := by
              refine Finset.prod_congr rfl fun p _ ↦ ?_
              by_cases hpp0 : p = p₀
              · subst hpp0; simp only [↓reduceIte, one_mul]
                refine (Finset.prod_bij (fun q _ ↦ q.succ) (fun q hq ↦ ?_)
                  (fun _ _ _ _ h ↦ Fin.succ_injective r h) (fun j hj ↦ ?_)
                  (fun q _ ↦ by
                    dsimp only [fac, u']
                    simp [Fin.succ_ne_zero])).symm
                · refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                    ⟨Fin.succ_injective r |>.ne (Finset.ne_of_mem_erase hq), Finset.mem_univ _⟩,
                    fun h ↦ ?_⟩
                  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact Fin.succ_ne_zero p h1
                  · exact Fin.succ_ne_zero q h2
                · obtain ⟨hj_er, hnot⟩ := Finset.mem_filter.mp hj
                  have hj0 : j ≠ 0 := fun h ↦ by subst h; simp at hnot
                  obtain ⟨q, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
                  exact ⟨q, Finset.mem_erase.mpr
                    ⟨fun hqp ↦ Finset.ne_of_mem_erase hj_er (congrArg Fin.succ hqp),
                      Finset.mem_univ _⟩, rfl⟩
              · simp only [hpp0, ↓reduceIte]
                have hmem0 : (0 : Fin (r + 1)) ∈ (Finset.univ.erase p.succ).filter
                    (fun j ↦ ¬((p.succ = 0 ∧ j = p₀.succ) ∨ (p.succ = p₀.succ ∧ j = 0))) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                    ⟨(Fin.succ_ne_zero p).symm, Finset.mem_univ _⟩, fun h ↦
                    h.elim (fun h1 ↦ Fin.succ_ne_zero p h1.1)
                      (fun h2 ↦ hpp0 (Fin.succ_injective r h2.1))⟩
                rw [← Finset.mul_prod_erase _ _ hmem0]
                congr 1
                refine (Finset.prod_bij (fun q _ ↦ q.succ) (fun q hq ↦ ?_)
                  (fun _ _ _ _ h ↦ Fin.succ_injective r h) (fun j hj ↦ ?_)
                  (fun q _ ↦ by
                    dsimp only [fac, u']
                    simp [Fin.succ_ne_zero])).symm
                · refine Finset.mem_erase.mpr ⟨Fin.succ_ne_zero q, Finset.mem_filter.mpr
                    ⟨Finset.mem_erase.mpr
                      ⟨Fin.succ_injective r |>.ne (Finset.ne_of_mem_erase hq), Finset.mem_univ _⟩,
                      fun h ↦ h.elim (fun h1 ↦ Fin.succ_ne_zero p h1.1)
                        (fun h2 ↦ Fin.succ_ne_zero q h2.2)⟩⟩
                · have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
                  have hj_er := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
                  obtain ⟨q, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
                  exact ⟨q, Finset.mem_erase.mpr
                    ⟨fun hqp ↦ Finset.ne_of_mem_erase hj_er (congrArg Fin.succ hqp),
                      Finset.mem_univ _⟩, rfl⟩
            rw [hp0_split, Finset.prod_mul_distrib]
            congr 1
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)]
            simp only [↓reduceIte, one_mul]
            exact Finset.prod_congr rfl fun p hp ↦ by simp [Finset.ne_of_mem_erase hp]
          rw [hf0, hfsucc, Finset.prod_mul_distrib]; ring
        dsimp only [core]
        calc rest c * (coeffP c p₀ * ∏ p ∈ Finset.univ.erase p₀, coeffP c p) *
              ((linFactor c p₀).eval (u p₀.succ) *
                ∏ p ∈ Finset.univ.erase p₀, (linFactor c p).eval (u p₀.succ))
            = rest c * ((∏ p ∈ Finset.univ.erase p₀, coeffP c p) *
                (∏ p ∈ Finset.univ.erase p₀, (linFactor c p).eval (u p₀.succ))) *
              (coeffP c p₀ * (linFactor c p₀).eval (u p₀.succ)) := by ring
          _ = (∏ p ∈ Finset.univ.erase p₀, (u p₀.succ - u p.succ)) *
              (rest c * ∏ p ∈ Finset.univ.erase p₀, (fac u' c 0 p.succ * fac u' c p.succ 0)) *
              (coeffP c p₀ * (linFactor c p₀).eval (u p₀.succ)) := by rw [her_eq]; ring
          _ = _ := by rw [← hcore_split]
    rw [Finset.sum_congr rfl fun c _ ↦ hN_formula c]
    let S_eq := S.filter (fun c ↦ c p₀.succ = c 0)
    let S_lt := S.filter (fun c ↦ c p₀.succ < c 0)
    let S_gt := S.filter (fun c ↦ c 0 < c p₀.succ)
    have hS_union : S = S_eq ∪ (S_lt ∪ S_gt) := by
      ext c; simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hc ↦ by
          rcases lt_trichotomy (c p₀.succ) (c 0) with h | h | h
          · exact Or.inr (Or.inl ⟨hc, h⟩)
          · exact Or.inl ⟨hc, h⟩
          · exact Or.inr (Or.inr ⟨hc, h⟩),
        fun h ↦ h.elim And.left (fun h' ↦ h'.elim And.left And.left)⟩
    have hdisj1 : Disjoint S_eq (S_lt ∪ S_gt) := by
      rw [Finset.disjoint_left]; intro c h1 h2
      simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hdisj2 : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]; intro c h1 h2
      simp only [S_lt, S_gt, Finset.mem_filter] at h1 h2; omega
    rw [hS_union, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have h0_eq : ∑ c ∈ S_eq, core c * (coeffP c p₀ * (linFactor c p₀).eval (u p₀.succ)) = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        have heq := (Finset.mem_filter.mp hc).2
        simp [linFactor, heq]
    have hbij_gt : ∑ c ∈ S_gt, core c * (coeffP c p₀ * (linFactor c p₀).eval (u p₀.succ)) =
        ∑ c ∈ S_lt, -(core c * (coeffP c p₀ * (linFactor c p₀).eval (u p₀.succ))) := by
      refine (Finset.sum_bij (fun c _ ↦ c ∘ σ) (fun c hc ↦ ?_)
        (fun c₁ _ c₂ _ h ↦ ?_) (fun c hc ↦ ?_) (fun c hc ↦ ?_)).symm
      · obtain ⟨hcS, hlt⟩ := Finset.mem_filter.mp hc
        exact Finset.mem_filter.mpr ⟨hS c σ hcS, by
          simpa [σ, Equiv.swap_apply_left, Equiv.swap_apply_right] using hlt⟩
      · ext i; simpa [σ] using congrFun h (σ i)
      · obtain ⟨hcS, hgt⟩ := Finset.mem_filter.mp hc
        refine ⟨c ∘ σ, Finset.mem_filter.mpr ⟨hS c σ hcS, by
          simpa [σ, Equiv.swap_apply_left, Equiv.swap_apply_right] using hgt⟩, ?_⟩
        ext i; simp [σ]
      · have hlt := (Finset.mem_filter.mp hc).2
        have hgt : (c ∘ σ) 0 < (c ∘ σ) p₀.succ := by
          simpa [σ, Equiv.swap_apply_left, Equiv.swap_apply_right] using hlt
        have hnlt : ¬ (c ∘ σ) p₀.succ < (c ∘ σ) 0 := not_lt_of_gt hgt
        rw [hcore_σ c]
        have hst2 : st ^ 2 ≠ 0 := pow_ne_zero 2 hst
        simp only [coeffP, linFactor, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          hlt, hnlt, hgt, ↓reduceIte]
        have hc0 : (c ∘ σ) 0 = c p₀.succ := by simp [σ]
        have hcp : (c ∘ σ) p₀.succ = c 0 := by simp [σ]
        rw [hc0, hcp, zpow_add₀ hst, zpow_two]
        field_simp [hst, hst2]; ring
    rw [h0_eq, zero_add, hbij_gt, Finset.sum_neg_distrib, add_neg_cancel]
  have hP_zero : P = 0 := by
    by_contra hPne
    have hdeg_lt : P.natDegree < r := by
      by_contra hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hPne (hP_coeff P.natDegree (le_of_not_gt hge))
    exact hPne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (f := fun p : Fin r ↦ u p.succ)
      (fun p₁ p₂ h ↦ by_contra fun hne ↦ hu p₁ p₂ hne h)
      hP_eval (by simpa using hdeg_lt))
  have heval_eq : ∀ {z : F}, (∀ p : Fin r, z ≠ u p.succ) →
      trigInternalSum st S (Function.update u 0 z) = lead := fun {z} hz ↦ by
    have hD_z : D.eval z ≠ 0 := by
      simp only [D, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ sub_ne_zero.mpr (hz p)
    have hD_z' : (∏ p : Fin r, (Polynomial.X - Polynomial.C (u p.succ)).eval z) ≠ 0 := by
      simpa only [D, Polynomial.eval_prod] using hD_z
    have hN_z : ∀ c : Fin (r + 1) → ℕ, (N c).eval z / D.eval z =
        ∏ i : Fin (r + 1), ∏ j ∈ Finset.univ.erase i, fac (Function.update u 0 z) c i j :=
      fun c ↦ by
        simp only [N, scalar, Mpoly, D, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod]
        rw [hterm_split (Function.update u 0 z) c
          (fun p ↦ Function.update_of_ne (Fin.succ_ne_zero p) _ _)]
        have hp_prod : (∏ p : Fin r, coeffP c p) * (∏ p : Fin r, (linFactor c p).eval z) =
            (∏ p : Fin r, (Polynomial.X - Polynomial.C (u p.succ)).eval z) *
              ∏ p : Fin r,
                (fac (Function.update u 0 z) c 0 p.succ *
                  fac (Function.update u 0 z) c p.succ 0) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact hpair_eq c p (hz p)
        calc rest c * (∏ p : Fin r, coeffP c p) * (∏ p : Fin r, (linFactor c p).eval z) /
              ∏ p : Fin r, (Polynomial.X - Polynomial.C (u p.succ)).eval z
            = (rest c * ((∏ p : Fin r, coeffP c p) * (∏ p : Fin r, (linFactor c p).eval z))) /
              ∏ p : Fin r, (Polynomial.X - Polynomial.C (u p.succ)).eval z := by ring
          _ = ((∏ p : Fin r, (Polynomial.X - Polynomial.C (u p.succ)).eval z) *
                (rest c * ∏ p : Fin r,
                  (fac (Function.update u 0 z) c 0 p.succ *
                    fac (Function.update u 0 z) c p.succ 0))) /
              ∏ p : Fin r, (Polynomial.X - Polynomial.C (u p.succ)).eval z := by
                rw [hp_prod]; ring
          _ = _ := mul_div_cancel_left₀ _ hD_z'
    have hev0 : P.eval z = 0 := by rw [hP_zero, Polynomial.eval_zero]
    simp only [P, Polynomial.eval_sub, eval_finset_sum_tis, Polynomial.eval_mul,
      Polynomial.eval_C] at hev0
    have hsum_z : (∑ c ∈ S, (N c).eval z) = lead * D.eval z := sub_eq_zero.mp hev0
    calc trigInternalSum st S (Function.update u 0 z)
        = ∑ c ∈ S, (N c).eval z / D.eval z :=
          Finset.sum_congr rfl fun c _ ↦ (hN_z c).symm
      _ = (∑ c ∈ S, (N c).eval z) / D.eval z := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      _ = (lead * D.eval z) / D.eval z := by rw [hsum_z]
      _ = lead := mul_div_cancel_right₀ _ hD_z
  exact (heval_eq hz₁).trans (heval_eq hz₂).symm

private theorem trigInternalSum_update_eq {F : Type*} [Field F] {st : F} (hst : st ≠ 0)
    {r : ℕ} {S : Finset (Fin r → ℕ)}
    (hS : ∀ (c : Fin r → ℕ) (σ : Equiv.Perm (Fin r)), c ∈ S → c ∘ σ ∈ S)
    (i₀ : Fin r) {u : Fin r → F} (hu : ∀ i j : Fin r, i ≠ j → j ≠ i₀ → i ≠ i₀ → u i ≠ u j)
    {z₁ z₂ : F} (hz₁ : ∀ j : Fin r, j ≠ i₀ → z₁ ≠ u j)
    (hz₂ : ∀ j : Fin r, j ≠ i₀ → z₂ ≠ u j) :
    trigInternalSum st S (Function.update u i₀ z₁) =
      trigInternalSum st S (Function.update u i₀ z₂) := by
  rcases r with _ | r
  · exact Fin.elim0 i₀
  · let τ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 i₀
    have hnot_i0 : ∀ p : Fin r, τ p.succ ≠ i₀ := fun p h ↦ by
      have h1 := congrArg τ h
      simp only [τ, Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
      exact Fin.succ_ne_zero p h1
    have hcomp : ∀ z : F, (Function.update u i₀ z) ∘ τ = Function.update (u ∘ τ) 0 z := fun z ↦ by
      ext j
      by_cases hj0 : j = 0
      · subst hj0; simp [τ]
      · obtain ⟨p, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
        simp [Fin.succ_ne_zero, hnot_i0 p]
    rw [← trigInternalSum_comp_perm st hS τ (Function.update u i₀ z₁),
      ← trigInternalSum_comp_perm st hS τ (Function.update u i₀ z₂), hcomp z₁, hcomp z₂]
    refine trigInternalSum_update_zero_eq hst hS
      (fun p q hpq ↦ hu (τ p.succ) (τ q.succ)
        (τ.injective.ne (Fin.succ_injective r |>.ne hpq)) (hnot_i0 q) (hnot_i0 p))
      (fun p ↦ hz₁ (τ p.succ) (hnot_i0 p))
      (fun p ↦ hz₂ (τ p.succ) (hnot_i0 p))

/-- For any `Equiv.Perm (Fin r)`-invariant set `S`, `trigInternalSum st S u` takes the same value
on all injective tuples `u : Fin r → ℂ`. -/
theorem trigInternalSum_eq_of_injective {st : ℂ} (hst : st ≠ 0) {r : ℕ}
    {S : Finset (Fin r → ℕ)}
    (hS : ∀ (c : Fin r → ℕ) (σ : Equiv.Perm (Fin r)), c ∈ S → c ∘ σ ∈ S)
    {u₁ u₂ : Fin r → ℂ} (hu₁ : ∀ i j, i ≠ j → u₁ i ≠ u₁ j)
    (hu₂ : ∀ i j, i ≠ j → u₂ i ≠ u₂ j) :
    trigInternalSum st S u₁ = trigInternalSum st S u₂ := by
  let B : ℝ := 1 + (∑ i : Fin r, ‖u₁ i‖) + (∑ i : Fin r, ‖u₂ i‖)
  let w : Fin r → ℂ := fun i ↦ ((B + (i.1 : ℝ) : ℝ) : ℂ)
  have hw_inj : ∀ i j : Fin r, i ≠ j → w i ≠ w j := fun i j hij heq ↦ by
    have hr := Complex.ofReal_injective heq
    have hi : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
    exact hij (Fin.ext (Nat.cast_injective hi))
  have hw_u1 : ∀ i j : Fin r, w i ≠ u₁ j := fun i j heq ↦ by
    have hle0 : 0 ≤ ∑ k : Fin r, ‖u₁ k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hle1 : ‖u₁ j‖ ≤ ∑ k : Fin r, ‖u₁ k‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    have hle2 : 0 ≤ ∑ k : Fin r, ‖u₂ k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hi_nn : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have hpos : 0 < B + (i.1 : ℝ) := by dsimp only [B]; linarith
    have hn : ‖w i‖ = B + (i.1 : ℝ) := by
      simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have heqn : ‖w i‖ = ‖u₁ j‖ := congrArg (‖·‖) heq
    dsimp only [B] at hn; linarith
  have hw_u2 : ∀ i j : Fin r, w i ≠ u₂ j := fun i j heq ↦ by
    have hle0 : 0 ≤ ∑ k : Fin r, ‖u₂ k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hle1 : 0 ≤ ∑ k : Fin r, ‖u₁ k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hle2 : ‖u₂ j‖ ≤ ∑ k : Fin r, ‖u₂ k‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    have hi_nn : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have hpos : 0 < B + (i.1 : ℝ) := by dsimp only [B]; linarith
    have hn : ‖w i‖ = B + (i.1 : ℝ) := by
      simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have heqn : ‖w i‖ = ‖u₂ j‖ := congrArg (‖·‖) heq
    dsimp only [B] at hn; linarith
  have hbridge : ∀ {v : Fin r → ℂ}, (∀ i j, i ≠ j → v i ≠ v j) → (∀ i j, w i ≠ v j) →
      ∀ s : Finset (Fin r),
        trigInternalSum st S (fun i ↦ if i ∈ s then v i else w i) = trigInternalSum st S w := by
    intro v hv hwv s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i₀ s hi₀ ih =>
      let cur : Fin r → ℂ := fun i ↦ if i ∈ s then v i else w i
      have hins_eq : (fun i ↦ if i ∈ insert i₀ s then v i else w i) =
          Function.update cur i₀ (v i₀) := by
        ext i; by_cases hi : i = i₀ <;> simp [cur, hi]
      have hcur_eq : cur = Function.update cur i₀ (w i₀) := by
        ext i; by_cases hi : i = i₀
        · subst hi; simp [cur, hi₀]
        · simp [hi]
      rw [hins_eq, trigInternalSum_update_eq hst hS i₀ (z₂ := w i₀) ?_ ?_ ?_, ← hcur_eq, ih]
      · intro i j hij _ _
        dsimp only [cur]
        split_ifs with h1 h2
        · exact hv i j hij
        · exact (hwv j i).symm
        · exact hwv i j
        · exact hw_inj i j hij
      · intro j hj; dsimp only [cur]
        split_ifs with h1
        · exact hv i₀ j hj.symm
        · exact (hwv j i₀).symm
      · intro j hj; dsimp only [cur]
        split_ifs with h1
        · exact hwv i₀ j
        · exact hw_inj i₀ j hj.symm
  have h1 := hbridge hu₁ hw_u1 Finset.univ
  have h2 := hbridge hu₂ hw_u2 Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at h1 h2
  exact h1.trans h2.symm

/-- Canonical `u`-independent value of `trigInternalSum st (weakCompositions r (K - r))`. -/
noncomputable def trigInternalConst (st : ℂ) (r K : ℕ) : ℂ :=
  trigInternalSum st (weakCompositions r (K - r)) (fun p : Fin r ↦ ((p.1 + 1 : ℕ) : ℂ))

/-- Definitional unfolding of `trigInternalConst`. -/
theorem trigInternalConst_def (st : ℂ) (r K : ℕ) :
    trigInternalConst st r K =
      trigInternalSum st (weakCompositions r (K - r)) (fun p : Fin r ↦ ((p.1 + 1 : ℕ) : ℂ)) :=
  rfl

/-- At the top stratum `r = K`, `trigInternalConst st K K = 1`. -/
theorem trigInternalConst_self (st : ℂ) (K : ℕ) : trigInternalConst st K K = 1 := by
  simp [trigInternalConst, trigInternalSum, weakCompositions_zero_right]

/-- Total combinatorial weight of the `r`-th kernel sum in the `L → +∞` limit of `\label{p4}`. -/
noncomputable def trigScaledWeight (st : ℂ) (K r : ℕ) : ℂ :=
  st ^ ((K : ℤ) + (r : ℤ) * ((K : ℤ) - (r : ℤ)) + (r : ℤ) * ((r : ℤ) - 1)) *
    trigInternalConst st r K

/-- Definitional unfolding of `trigScaledWeight`. -/
theorem trigScaledWeight_def (st : ℂ) (K r : ℕ) :
    trigScaledWeight st K r =
      st ^ ((K : ℤ) + (r : ℤ) * ((K : ℤ) - (r : ℤ)) + (r : ℤ) * ((r : ℤ) - 1)) *
        trigInternalConst st r K := rfl

/-- At `r = K`, the top weight equals `st ^ (K ^ 2)`. -/
theorem trigScaledWeight_self {st : ℂ} (_hst : st ≠ 0) (K : ℕ) :
    trigScaledWeight st K K = st ^ (K ^ 2) := by
  rw [trigScaledWeight, trigInternalConst_self, mul_one, ← zpow_natCast]
  congr 1; push_cast; ring

end Papers.arxiv_2303_07350

end
