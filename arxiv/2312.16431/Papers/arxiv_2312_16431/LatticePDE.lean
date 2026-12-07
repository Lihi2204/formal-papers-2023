module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "A higher-order
   generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
   $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry",
   arXiv:2312.16431 (v3), https://arxiv.org/abs/2312.16431. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Int.Basic
public import Papers.arxiv_2312_16431.Defs

import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# 2D Partial Difference System and Symmetries $\{\sigma, w, \mu\}$

Formalization of Section 2.1 of Nobutaka Nakazono,
*"A higher-order generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
$\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry"*,
`arXiv:2312.16431v3`.

## Main declarations

- `sigma_lattice2DPDE`, `w_lattice2DPDE`, `mu_lattice2DPDE`: invariance of `Lattice2DPDE` under
  the transformations $\{\sigma, w, \mu\}$.
- `State2D`, `sigma2D`, `sigma2DInv`, `w2D`, `mu2D`: full 2D lattice state and transformation
  operators.
- `w2D_involutive`, `mu2D_involutive`, `sigma2D_w2D_comm`, `sigma2D_mu2D_comm`,
  `w2D_mu2D_comm`, `sigma2D_infinite_order`: group relations `\eqref{eqn:relations_sigma_w_mu}`
  for $\{\sigma, w, \mu\}$.
- `lattice2DPDE_fourth_root_solution`, `lattice2DPDE_complex_nondegenerate`: explicit
  nonvanishing solutions of `Lattice2DPDE` with $\gamma \neq \delta$ over fields containing a
  primitive eighth root of unity and concretely over $\mathbb{C}$.

## Source correspondence

- Section 2.1 (`\label{subsection:system_CAC}`, `\eqref{eqns:PDEs_UV}`–
  `\eqref{eqn:relations_sigma_w_mu}`): `sigma_lattice2DPDE`, `w_lattice2DPDE`, `mu_lattice2DPDE`,
  `State2D`, `sigma2D`, `sigma2DInv`, `w2D`, `mu2D`, `w2D_involutive`, `mu2D_involutive`,
  `sigma2D_w2D_comm`, `sigma2D_mu2D_comm`, `w2D_mu2D_comm`, `sigma2D_infinite_order`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16431

section Symmetry2D

private lemma pde2DA_iff {K : Type*} [Field K] (α β : ℤ → K) (γ : K)
    (U : ℤ → ℤ → K) (l m : ℤ) :
    pde2DA α β γ U l m ↔
      U (l + 1) (m + 1) / U l m +
        gammaSeq γ (l + m) ^ 4 * (U l (m + 1) / U (l + 1) m) +
        α l * β m * gammaSeq γ (l + m) = 0 :=
  Iff.rfl

private lemma pde2DA'_iff {K : Type*} [Field K] (α β : ℤ → K) (δ : K)
    (V : ℤ → ℤ → K) (l m : ℤ) :
    pde2DA' α β δ V l m ↔
      V (l + 1) (m + 1) / V l m +
        gammaSeq δ (l + m) ^ 4 * (V l (m + 1) / V (l + 1) m) +
        α l * β m * gammaSeq δ (l + m) = 0 :=
  Iff.rfl

private lemma pde2DB_iff {K : Type*} [Field K] (β : ℤ → K) (γ δ : K)
    (U V : ℤ → ℤ → K) (l m : ℤ) :
    pde2DB β γ δ U V l m ↔
      if Even (l + m) then
        U l (m + 1) / V l m = V l (m + 1) / U l m
      else
        U l (m + 1) / V l m =
          (γ ^ 4 / δ ^ 4) *
            (V l (m + 1) / U l m + β m * δ ^ 4 * (γ - δ) / (γ * δ) ^ (l - 2 * m - 1)) :=
  Iff.rfl

private lemma pde2DC_iff {K : Type*} [Field K] (α : ℤ → K) (γ δ : K)
    (U V : ℤ → ℤ → K) (l m : ℤ) :
    pde2DC α γ δ U V l m ↔
      if Even (l + m) then
        U l m / V (l + 1) m =
          (γ ^ 3 / δ ^ 3) *
            (V l m / U (l + 1) m - δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m)))
      else
        U l m / V (l + 1) m =
          (γ / δ) *
            (U (l + 1) m / V l m + γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 1)))⁻¹ :=
  Iff.rfl

private lemma inv_rat_shift_eq {K : Type*} [Field K] {X Y C γ δ : K}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (h : X = (γ / δ) * (Y + C)⁻¹) :
    Y⁻¹ = (δ / γ) * (X⁻¹ - (δ / γ) * C)⁻¹ := by
  have hYC : Y + C ≠ 0 := fun hz ↦ by rw [hz, inv_zero, mul_zero] at h; exact hX h
  have h1 : Y + C = (γ / δ) * X⁻¹ := by
    calc
      Y + C = ((γ / δ) * (Y + C)⁻¹)⁻¹ * (γ / δ) := by field_simp
      _ = X⁻¹ * (γ / δ) := by rw [← h]
      _ = (γ / δ) * X⁻¹ := mul_comm _ _
  have h2 : X⁻¹ - (δ / γ) * C = (δ / γ) * Y := by
    have h1' : (δ / γ) * (Y + C) = X⁻¹ := by rw [h1]; field_simp
    linear_combination -h1'
  rw [h2]
  field_simp

private lemma even_neg_add_odd {x : ℤ} (k : ℤ) :
    Even (-x + (2 * k - 1)) ↔ ¬ Even x := by
  rw [Int.even_add, even_neg]
  have hodd : ¬ Even (2 * k - 1) := by
    intro ⟨m, hm⟩
    omega
  simp [hodd]

private lemma even_neg_add_even {x : ℤ} (k : ℤ) :
    Even (-x + 2 * k) ↔ Even x := by
  rw [Int.even_add, even_neg]
  simp

private lemma gammaSeq_inv_neg_shift {K : Type*} [Field K] (γ : K) (x k : ℤ) :
    gammaSeq γ⁻¹ x = gammaSeq γ (-x + (2 * k - 1)) := by
  by_cases hx : Even x
  · have hnx : ¬ Even (-x + (2 * k - 1)) := fun h ↦ ((even_neg_add_odd k).mp h) hx
    simp [hx, hnx]
  · have hnx : Even (-x + (2 * k - 1)) := (even_neg_add_odd k).mpr hx
    simp [hx, hnx]

/-- Invariance of the 2D partial difference system `Lattice2DPDE` under $\sigma$. -/
theorem sigma_lattice2DPDE {K : Type*} [Field K]
    (α β : ℤ → K) (γ δ : K) (U V : ℤ → ℤ → K)
    (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hPDE : Lattice2DPDE α β γ δ U V) :
    Lattice2DPDE (sigma2DAlpha γ δ α) (sigma2DBeta γ δ β) γ δ
      (sigma2DU U) (sigma2DU V) := by
  have hγδ : γ * δ ≠ 0 := mul_ne_zero hγ hδ
  rw [lattice2DPDE_def] at hPDE ⊢
  intro l m
  obtain ⟨hA, hAA, hB, hC⟩ := hPDE (l + 2) m
  have hpar : Even ((l + 2) + m) ↔ Even (l + m) := by
    rw [show (l + 2) + m = (l + m) + 2 from by ring]
    simp
  have hgγ : gammaSeq γ ((l + 2) + m) = gammaSeq γ (l + m) := by
    by_cases hlm : Even (l + m)
    · simp [hlm, hpar.mpr hlm]
    · have hlm2 : ¬ Even ((l + 2) + m) := fun h ↦ hlm (hpar.mp h)
      simp [hlm, hlm2]
  have hgδ : gammaSeq δ ((l + 2) + m) = gammaSeq δ (l + m) := by
    by_cases hlm : Even (l + m)
    · simp [hlm, hpar.mpr hlm]
    · have hlm2 : ¬ Even ((l + 2) + m) := fun h ↦ hlm (hpar.mp h)
      simp [hlm, hlm2]
  have hab : ((γ * δ) ^ (2 : ℤ) * α (l + 2)) * ((γ * δ) ^ (-2 : ℤ) * β m) =
      α (l + 2) * β m := by
    calc
      ((γ * δ) ^ (2 : ℤ) * α (l + 2)) * ((γ * δ) ^ (-2 : ℤ) * β m)
          = ((γ * δ) ^ (2 : ℤ) * (γ * δ) ^ (-2 : ℤ)) * (α (l + 2) * β m) := by ring
      _ = (γ * δ) ^ ((2 : ℤ) + (-2 : ℤ)) * (α (l + 2) * β m) := by
        rw [← zpow_add₀ hγδ]
      _ = α (l + 2) * β m := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pde2DA_iff] at hA ⊢
    simp only [sigma2DAlpha_apply, sigma2DBeta_apply, sigma2DU_apply]
    rw [show (l + 2) + 1 = l + 1 + 2 from by ring, hgγ] at hA
    rw [hab]
    exact hA
  · rw [pde2DA'_iff] at hAA ⊢
    simp only [sigma2DAlpha_apply, sigma2DBeta_apply, sigma2DU_apply]
    rw [show (l + 2) + 1 = l + 1 + 2 from by ring, hgδ] at hAA
    rw [hab]
    exact hAA
  · rw [pde2DB_iff] at hB ⊢
    simp only [sigma2DBeta_apply, sigma2DU_apply]
    by_cases hlm : Even (l + m)
    · have hlm2 : Even ((l + 2) + m) := hpar.mpr hlm
      simp only [hlm, ↓reduceIte]
      simp only [hlm2, ↓reduceIte] at hB
      exact hB
    · have hlm2 : ¬ Even ((l + 2) + m) := fun h ↦ hlm (hpar.mp h)
      simp only [hlm, ↓reduceIte]
      simp only [hlm2, ↓reduceIte] at hB
      rw [show (l + 2) - 2 * m - 1 = (l - 2 * m - 1) + 2 from by ring, zpow_add₀ hγδ] at hB
      have hE : (γ * δ) ^ (l - 2 * m - 1) ≠ 0 := zpow_ne_zero _ hγδ
      rw [hB]
      have hz2 : (γ * δ) ^ (-2 : ℤ) = ((γ * δ) ^ (2 : ℤ))⁻¹ := zpow_neg (γ * δ) 2
      rw [hz2]
      field_simp
  · rw [pde2DC_iff] at hC ⊢
    simp only [sigma2DAlpha_apply, sigma2DU_apply]
    rw [show l + 1 + 2 = (l + 2) + 1 from by ring]
    by_cases hlm : Even (l + m)
    · have hlm2 : Even ((l + 2) + m) := hpar.mpr hlm
      simp only [hlm, ↓reduceIte]
      simp only [hlm2, ↓reduceIte] at hC
      rw [show (l + 2) - 2 * m = (l - 2 * m) + 2 from by ring, zpow_add₀ hγδ] at hC
      have hden : ((γ * δ) ^ (2 : ℤ) * α (l + 2)) * (γ * δ) ^ (l - 2 * m) =
          α (l + 2) * ((γ * δ) ^ (l - 2 * m) * (γ * δ) ^ (2 : ℤ)) := by ring
      rw [hden]
      exact hC
    · have hlm2 : ¬ Even ((l + 2) + m) := fun h ↦ hlm (hpar.mp h)
      simp only [hlm, ↓reduceIte]
      simp only [hlm2, ↓reduceIte] at hC
      rw [show (l + 2) - 2 * m - 1 = (l - 2 * m - 1) + 2 from by ring, zpow_add₀ hγδ] at hC
      have hden : ((γ * δ) ^ (2 : ℤ) * α (l + 2)) * (γ * δ) ^ (l - 2 * m - 1) =
          α (l + 2) * ((γ * δ) ^ (l - 2 * m - 1) * (γ * δ) ^ (2 : ℤ)) := by ring
      rw [hden]
      exact hC

/-- Invariance of the 2D partial difference system `Lattice2DPDE` under $w$. -/
theorem w_lattice2DPDE {K : Type*} [Field K] (N : ℕ)
    (α β : ℤ → K) (γ δ : K) (U V : ℤ → ℤ → K)
    (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hU : ∀ l m : ℤ, U l m ≠ 0) (hV : ∀ l m : ℤ, V l m ≠ 0)
    (hPDE : Lattice2DPDE α β γ δ U V) :
    Lattice2DPDE (w2DAlpha N γ δ α) (w2DBeta N γ δ β) γ⁻¹ δ⁻¹
      (w2DU N U) (w2DU N V) := by
  have hγδ : γ * δ ≠ 0 := mul_ne_zero hγ hδ
  rw [lattice2DPDE_def] at hPDE ⊢
  intro l m
  have hab :
      ((γ * δ) ^ (2 * (N : ℤ) - 4) * α (-l + 2 * (N : ℤ))) *
        ((γ * δ) ^ (-2 * (N : ℤ) + 4) * β (-m - 1)) =
      α (-l + 2 * (N : ℤ)) * β (-m - 1) := by
    calc
      ((γ * δ) ^ (2 * (N : ℤ) - 4) * α (-l + 2 * (N : ℤ))) *
          ((γ * δ) ^ (-2 * (N : ℤ) + 4) * β (-m - 1))
          = ((γ * δ) ^ (2 * (N : ℤ) - 4) * (γ * δ) ^ (-2 * (N : ℤ) + 4)) *
              (α (-l + 2 * (N : ℤ)) * β (-m - 1)) := by ring
      _ = (γ * δ) ^ ((2 * (N : ℤ) - 4) + (-2 * (N : ℤ) + 4)) *
            (α (-l + 2 * (N : ℤ)) * β (-m - 1)) := by rw [← zpow_add₀ hγδ]
      _ = α (-l + 2 * (N : ℤ)) * β (-m - 1) := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hA := (hPDE (-l + 2 * (N : ℤ)) (-m - 1)).1
    rw [pde2DA_iff] at hA ⊢
    simp only [w2DAlpha_apply, w2DBeta_apply, w2DU_apply]
    have hg : gammaSeq γ⁻¹ (l + m) =
        gammaSeq γ ((-l + 2 * (N : ℤ)) + (-m - 1)) := by
      rw [show (-l + 2 * (N : ℤ)) + (-m - 1) = -(l + m) + (2 * (N : ℤ) - 1) from by ring]
      exact gammaSeq_inv_neg_shift γ (l + m) N
    rw [hg, hab]
    rw [show -(l + 1) + 2 * (N : ℤ) + 1 = -l + 2 * (N : ℤ) from by ring,
      show -(m + 1) = -m - 1 from by ring]
    rw [show (-m - 1) + 1 = -m from by ring] at hA
    rw [inv_div_inv, inv_div_inv]
    exact hA
  · have hAA := (hPDE (-l + 2 * (N : ℤ)) (-m - 1)).2.1
    rw [pde2DA'_iff] at hAA ⊢
    simp only [w2DAlpha_apply, w2DBeta_apply, w2DU_apply]
    have hd : gammaSeq δ⁻¹ (l + m) =
        gammaSeq δ ((-l + 2 * (N : ℤ)) + (-m - 1)) := by
      rw [show (-l + 2 * (N : ℤ)) + (-m - 1) = -(l + m) + (2 * (N : ℤ) - 1) from by ring]
      exact gammaSeq_inv_neg_shift δ (l + m) N
    rw [hd, hab]
    rw [show -(l + 1) + 2 * (N : ℤ) + 1 = -l + 2 * (N : ℤ) from by ring,
      show -(m + 1) = -m - 1 from by ring]
    rw [show (-m - 1) + 1 = -m from by ring] at hAA
    rw [inv_div_inv, inv_div_inv]
    exact hAA
  · set l₁ : ℤ := -l + 2 * (N : ℤ) + 1
    set m₁ : ℤ := -m - 1
    have hB := (hPDE l₁ m₁).2.2.1
    rw [pde2DB_iff] at hB ⊢
    simp only [w2DBeta_apply, w2DU_apply]
    have hpar : Even (l₁ + m₁) ↔ Even (l + m) := by
      rw [show l₁ + m₁ = -(l + m) + 2 * (N : ℤ) from by ring]
      exact even_neg_add_even N
    have hu1 : (U (-l + 2 * (N : ℤ) + 1) (-(m + 1)))⁻¹ /
        (V (-l + 2 * (N : ℤ) + 1) (-m))⁻¹ = V l₁ (m₁ + 1) / U l₁ m₁ := by
      rw [show -(m + 1) = m₁ from by ring, show -m = m₁ + 1 from by ring, inv_div_inv]
    have hu2 : (V (-l + 2 * (N : ℤ) + 1) (-(m + 1)))⁻¹ /
        (U (-l + 2 * (N : ℤ) + 1) (-m))⁻¹ = U l₁ (m₁ + 1) / V l₁ m₁ := by
      rw [show -(m + 1) = m₁ from by ring, show -m = m₁ + 1 from by ring, inv_div_inv]
    rw [hu1, hu2]
    by_cases hlm : Even (l + m)
    · have hlm1 : Even (l₁ + m₁) := hpar.mpr hlm
      simp only [hlm, ↓reduceIte]
      simp only [hlm1, ↓reduceIte] at hB
      exact hB.symm
    · have hlm1 : ¬ Even (l₁ + m₁) := fun h ↦ hlm (hpar.mp h)
      simp only [hlm, ↓reduceIte]
      simp only [hlm1, ↓reduceIte] at hB
      let E : K := (γ * δ) ^ (l₁ - 2 * m₁ - 1)
      have hE : E ≠ 0 := zpow_ne_zero _ hγδ
      change U l₁ (m₁ + 1) / V l₁ m₁ =
        (γ ^ 4 / δ ^ 4) * (V l₁ (m₁ + 1) / U l₁ m₁ + β m₁ * δ ^ 4 * (γ - δ) / E) at hB
      have hz : (γ * δ) ^ (-2 * (N : ℤ) + 4) / (γ⁻¹ * δ⁻¹) ^ (l - 2 * m - 1) =
          (γ * δ) ^ 5 / E := by
        rw [← mul_inv, inv_zpow, div_inv_eq_mul, ← zpow_add₀ hγδ,
          show (-2 * (N : ℤ) + 4) + (l - 2 * m - 1) = (5 : ℤ) - (l₁ - 2 * m₁ - 1) from by ring,
          zpow_sub₀ hγδ]
        have h5 : (γ * δ) ^ (5 : ℤ) = (γ * δ) ^ 5 := by norm_num
        rw [h5]
      have hpow : (γ * δ) ^ (-2 * (N : ℤ) + 4) * β m₁ * (δ⁻¹) ^ 4 * (γ⁻¹ - δ⁻¹) /
          (γ⁻¹ * δ⁻¹) ^ (l - 2 * m - 1) =
          β m₁ * (γ * δ) ^ 5 * (δ⁻¹) ^ 4 * (γ⁻¹ - δ⁻¹) / E := by
        calc
          (γ * δ) ^ (-2 * (N : ℤ) + 4) * β m₁ * (δ⁻¹) ^ 4 * (γ⁻¹ - δ⁻¹) /
              (γ⁻¹ * δ⁻¹) ^ (l - 2 * m - 1)
              = ((γ * δ) ^ (-2 * (N : ℤ) + 4) / (γ⁻¹ * δ⁻¹) ^ (l - 2 * m - 1)) *
                  (β m₁ * (δ⁻¹) ^ 4 * (γ⁻¹ - δ⁻¹)) := by ring
          _ = ((γ * δ) ^ 5 / E) * (β m₁ * (δ⁻¹) ^ 4 * (γ⁻¹ - δ⁻¹)) := by rw [hz]
          _ = β m₁ * (γ * δ) ^ 5 * (δ⁻¹) ^ 4 * (γ⁻¹ - δ⁻¹) / E := by ring
      rw [hpow, hB]
      field_simp
      ring
  · set l₂ : ℤ := -l + 2 * (N : ℤ)
    set m₂ : ℤ := -m
    have hC := (hPDE l₂ m₂).2.2.2
    rw [pde2DC_iff] at hC ⊢
    simp only [w2DAlpha_apply, w2DU_apply]
    have hpar : Even (l₂ + m₂) ↔ Even (l + m) := by
      rw [show l₂ + m₂ = -(l + m) + 2 * (N : ℤ) from by ring]
      exact even_neg_add_even N
    have hu1 : (U (-l + 2 * (N : ℤ) + 1) (-m))⁻¹ /
        (V (-(l + 1) + 2 * (N : ℤ) + 1) (-m))⁻¹ = V l₂ m₂ / U (l₂ + 1) m₂ := by
      rw [show -l + 2 * (N : ℤ) + 1 = l₂ + 1 from by ring,
        show -(l + 1) + 2 * (N : ℤ) + 1 = l₂ from by ring, show -m = m₂ from rfl, inv_div_inv]
    have hu2 : (V (-l + 2 * (N : ℤ) + 1) (-m))⁻¹ /
        (U (-(l + 1) + 2 * (N : ℤ) + 1) (-m))⁻¹ = U l₂ m₂ / V (l₂ + 1) m₂ := by
      rw [show -l + 2 * (N : ℤ) + 1 = l₂ + 1 from by ring,
        show -(l + 1) + 2 * (N : ℤ) + 1 = l₂ from by ring, show -m = m₂ from rfl, inv_div_inv]
    have hu3 : (U (-(l + 1) + 2 * (N : ℤ) + 1) (-m))⁻¹ /
        (V (-l + 2 * (N : ℤ) + 1) (-m))⁻¹ = V (l₂ + 1) m₂ / U l₂ m₂ := by
      rw [show -l + 2 * (N : ℤ) + 1 = l₂ + 1 from by ring,
        show -(l + 1) + 2 * (N : ℤ) + 1 = l₂ from by ring, show -m = m₂ from rfl, inv_div_inv]
    rw [hu1]
    by_cases hlm : Even (l + m)
    · rw [hu2]
      have hlm2 : Even (l₂ + m₂) := hpar.mpr hlm
      simp only [hlm, ↓reduceIte]
      simp only [hlm2, ↓reduceIte] at hC
      let E : K := (γ * δ) ^ (l₂ - 2 * m₂)
      have hE : E ≠ 0 := zpow_ne_zero _ hγδ
      change U l₂ m₂ / V (l₂ + 1) m₂ =
        (γ ^ 3 / δ ^ 3) * (V l₂ m₂ / U (l₂ + 1) m₂ - δ ^ 3 * (γ - δ) / (α l₂ * E)) at hC
      have hden : ((γ * δ) ^ (2 * (N : ℤ) - 4) * α l₂) * (γ⁻¹ * δ⁻¹) ^ (l - 2 * m) =
          α l₂ * (E / (γ * δ) ^ 4) := by
        rw [← mul_inv, inv_zpow, ← zpow_neg, mul_comm ((γ * δ) ^ (2 * (N : ℤ) - 4)),
          mul_assoc, ← zpow_add₀ hγδ,
          show (2 * (N : ℤ) - 4) + -(l - 2 * m) = (l₂ - 2 * m₂) - 4 from by ring,
          zpow_sub₀ hγδ]
        have h4 : (γ * δ) ^ (4 : ℤ) = (γ * δ) ^ 4 := by norm_num
        rw [h4]
      rw [hden, hC]
      by_cases hα : α l₂ = 0
      · simp only [hα, zero_mul, div_zero, sub_zero]
        field_simp
      · field_simp
        ring
    · rw [hu3]
      have hlm2 : ¬ Even (l₂ + m₂) := fun h ↦ hlm (hpar.mp h)
      simp only [hlm, ↓reduceIte]
      simp only [hlm2, ↓reduceIte] at hC
      let E : K := (γ * δ) ^ (l₂ - 2 * m₂ - 1)
      have hE : E ≠ 0 := zpow_ne_zero _ hγδ
      change U l₂ m₂ / V (l₂ + 1) m₂ =
        (γ / δ) * (U (l₂ + 1) m₂ / V l₂ m₂ + γ * (γ - δ) / (α l₂ * E))⁻¹ at hC
      have hden : ((γ * δ) ^ (2 * (N : ℤ) - 4) * α l₂) * (γ⁻¹ * δ⁻¹) ^ (l - 2 * m - 1) =
          α l₂ * (E / (γ * δ) ^ 2) := by
        rw [← mul_inv, inv_zpow, ← zpow_neg, mul_comm ((γ * δ) ^ (2 * (N : ℤ) - 4)),
          mul_assoc, ← zpow_add₀ hγδ,
          show (2 * (N : ℤ) - 4) + -(l - 2 * m - 1) = (l₂ - 2 * m₂ - 1) - 2 from by ring,
          zpow_sub₀ hγδ]
        have h2 : (γ * δ) ^ (2 : ℤ) = (γ * δ) ^ 2 := by norm_num
        rw [h2]
      have hmain := inv_rat_shift_eq (div_ne_zero (hU l₂ m₂) (hV (l₂ + 1) m₂))
        (div_ne_zero (hU (l₂ + 1) m₂) (hV l₂ m₂)) hγ hδ hC
      rw [inv_div] at hmain
      rw [hden, hmain, inv_div]
      congr 1
      · field_simp
      · congr 1
        by_cases hα : α l₂ = 0
        · simp [hα]
        · field_simp
          ring

/-- Invariance of the 2D partial difference system `Lattice2DPDE` under $\mu$. -/
theorem mu_lattice2DPDE {K : Type*} [Field K]
    (α β : ℤ → K) (γ δ : K) (U V : ℤ → ℤ → K)
    (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hU : ∀ l m : ℤ, U l m ≠ 0) (hV : ∀ l m : ℤ, V l m ≠ 0)
    (hPDE : Lattice2DPDE α β γ δ U V) :
    Lattice2DPDE α β δ γ V U := by
  have hγδ : γ * δ ≠ 0 := mul_ne_zero hγ hδ
  rw [lattice2DPDE_def] at hPDE ⊢
  intro l m
  obtain ⟨hA, hAA, hB, hC⟩ := hPDE l m
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pde2DA_iff]; rw [pde2DA'_iff] at hAA; exact hAA
  · rw [pde2DA'_iff]; rw [pde2DA_iff] at hA; exact hA
  · rw [pde2DB_iff] at hB ⊢
    by_cases hlm : Even (l + m)
    · simp only [hlm, ↓reduceIte] at hB ⊢
      exact hB.symm
    · simp only [hlm, ↓reduceIte] at hB ⊢
      have hE : (γ * δ) ^ (l - 2 * m - 1) ≠ 0 := zpow_ne_zero _ hγδ
      rw [mul_comm δ γ, hB]
      field_simp
      ring
  · rw [pde2DC_iff] at hC ⊢
    by_cases hlm : Even (l + m)
    · simp only [hlm, ↓reduceIte] at hC ⊢
      have hE : (γ * δ) ^ (l - 2 * m) ≠ 0 := zpow_ne_zero _ hγδ
      rw [mul_comm δ γ, hC]
      by_cases hα : α l = 0
      · simp only [hα, zero_mul, div_zero, sub_zero]
        field_simp
      · field_simp
        ring
    · simp only [hlm, ↓reduceIte] at hC ⊢
      have hE : (γ * δ) ^ (l - 2 * m - 1) ≠ 0 := zpow_ne_zero _ hγδ
      have hmain := inv_rat_shift_eq (div_ne_zero (hU l m) (hV (l + 1) m))
        (div_ne_zero (hU (l + 1) m) (hV l m)) hγ hδ hC
      rw [inv_div] at hmain
      rw [mul_comm δ γ, hmain, inv_div]
      congr 2
      by_cases hα : α l = 0
      · simp [hα]
      · field_simp
        ring

/-- Full 2D lattice state $(\alpha, \beta, \gamma, \delta, U, V)$. -/
abbrev State2D (K : Type*) : Type _ :=
  (ℤ → K) × (ℤ → K) × K × K × (ℤ → ℤ → K) × (ℤ → ℤ → K)

/-- Action of $\sigma$ on the full 2D lattice state $(\alpha, \beta, \gamma, \delta, U, V)$. -/
def sigma2D {K : Type*} [Field K] (s : State2D K) : State2D K :=
  (sigma2DAlpha s.2.2.1 s.2.2.2.1 s.1,
   sigma2DBeta s.2.2.1 s.2.2.2.1 s.2.1,
   s.2.2.1,
   s.2.2.2.1,
   sigma2DU s.2.2.2.2.1,
   sigma2DU s.2.2.2.2.2)

/-- Unfolding formula for `sigma2D`. -/
theorem sigma2D_def {K : Type*} [Field K] (s : State2D K) :
    sigma2D s =
      (sigma2DAlpha s.2.2.1 s.2.2.2.1 s.1,
       sigma2DBeta s.2.2.1 s.2.2.2.1 s.2.1,
       s.2.2.1,
       s.2.2.2.1,
       sigma2DU s.2.2.2.2.1,
       sigma2DU s.2.2.2.2.2) := by
  rfl

/-- Action of $\sigma^{-1}$ on the full 2D lattice state $(\alpha, \beta, \gamma, \delta, U, V)$. -/
def sigma2DInv {K : Type*} [Field K] (s : State2D K) : State2D K :=
  (fun k ↦ (s.2.2.1 * s.2.2.2.1) ^ (-2 : ℤ) * s.1 (k - 2),
   fun k ↦ (s.2.2.1 * s.2.2.2.1) ^ (2 : ℤ) * s.2.1 k,
   s.2.2.1,
   s.2.2.2.1,
   fun l m ↦ s.2.2.2.2.1 (l - 2) m,
   fun l m ↦ s.2.2.2.2.2 (l - 2) m)

/-- Unfolding formula for `sigma2DInv`. -/
theorem sigma2DInv_def {K : Type*} [Field K] (s : State2D K) :
    sigma2DInv s =
      (fun k ↦ (s.2.2.1 * s.2.2.2.1) ^ (-2 : ℤ) * s.1 (k - 2),
       fun k ↦ (s.2.2.1 * s.2.2.2.1) ^ (2 : ℤ) * s.2.1 k,
       s.2.2.1,
       s.2.2.2.1,
       fun l m ↦ s.2.2.2.2.1 (l - 2) m,
       fun l m ↦ s.2.2.2.2.2 (l - 2) m) := by
  rfl

/-- Action of $w$ on the full 2D lattice state $(\alpha, \beta, \gamma, \delta, U, V)$. -/
def w2D {K : Type*} [Field K] (N : ℕ) (s : State2D K) : State2D K :=
  (w2DAlpha N s.2.2.1 s.2.2.2.1 s.1,
   w2DBeta N s.2.2.1 s.2.2.2.1 s.2.1,
   s.2.2.1⁻¹,
   s.2.2.2.1⁻¹,
   w2DU N s.2.2.2.2.1,
   w2DU N s.2.2.2.2.2)

/-- Unfolding formula for `w2D`. -/
theorem w2D_def {K : Type*} [Field K] (N : ℕ) (s : State2D K) :
    w2D N s =
      (w2DAlpha N s.2.2.1 s.2.2.2.1 s.1,
       w2DBeta N s.2.2.1 s.2.2.2.1 s.2.1,
       s.2.2.1⁻¹,
       s.2.2.2.1⁻¹,
       w2DU N s.2.2.2.2.1,
       w2DU N s.2.2.2.2.2) := by
  rfl

/-- Action of $\mu$ on the full 2D lattice state $(\alpha, \beta, \gamma, \delta, U, V)$. -/
def mu2D {K : Type*} (s : State2D K) : State2D K :=
  (s.1, s.2.1, s.2.2.2.1, s.2.2.1, s.2.2.2.2.2, s.2.2.2.2.1)

/-- Unfolding formula for `mu2D`. -/
theorem mu2D_def {K : Type*} (s : State2D K) :
    mu2D s = (s.1, s.2.1, s.2.2.2.1, s.2.2.1, s.2.2.2.2.2, s.2.2.2.2.1) := by
  rfl

/-- Involutivity $w^2 = 1$ on 2D states with nonzero $\gamma, \delta$. -/
theorem w2D_involutive {K : Type*} [Field K] (N : ℕ) (s : State2D K)
    (hγ : s.2.2.1 ≠ 0) (hδ : s.2.2.2.1 ≠ 0) :
    w2D N (w2D N s) = s := by
  rcases s with ⟨α, β, γ, δ, U, V⟩
  change γ ≠ 0 at hγ
  change δ ≠ 0 at hδ
  have hγδ : γ * δ ≠ 0 := mul_ne_zero hγ hδ
  ext k
  · simp only [w2D, w2DAlpha_apply]
    rw [← mul_inv, inv_zpow, ← zpow_neg, ← mul_assoc, ← zpow_add₀ hγδ,
      show -(2 * (N : ℤ) - 4) + (2 * (N : ℤ) - 4) = 0 from by ring, zpow_zero, one_mul,
      show -(-k + 2 * (N : ℤ)) + 2 * (N : ℤ) = k from by ring]
  · simp only [w2D, w2DBeta_apply]
    rw [← mul_inv, inv_zpow, ← zpow_neg, ← mul_assoc, ← zpow_add₀ hγδ,
      show -(-2 * (N : ℤ) + 4) + (-2 * (N : ℤ) + 4) = 0 from by ring, zpow_zero, one_mul,
      show -(-k - 1) - 1 = k from by ring]
  · simp [w2D]
  · simp [w2D]
  · simp only [w2D, w2DU_apply, inv_inv]
    congr 1 <;> omega
  · simp only [w2D, w2DU_apply, inv_inv]
    congr 1 <;> omega

/-- Involutivity $\mu^2 = 1$ on 2D states. -/
theorem mu2D_involutive {K : Type*} (s : State2D K) :
    mu2D (mu2D s) = s := by
  rfl

/-- Dihedral relations $\sigma \circ w \circ \sigma = w$ and $\sigma \circ w = w \circ \sigma^{-1}$.
-/
theorem sigma2D_w2D_comm {K : Type*} [Field K] (N : ℕ) (s : State2D K)
    (hγ : s.2.2.1 ≠ 0) (hδ : s.2.2.2.1 ≠ 0) :
    sigma2D (w2D N (sigma2D s)) = w2D N s ∧
    sigma2D (w2D N s) = w2D N (sigma2DInv s) := by
  rcases s with ⟨α, β, γ, δ, U, V⟩
  change γ ≠ 0 at hγ
  change δ ≠ 0 at hδ
  have hγδ : γ * δ ≠ 0 := mul_ne_zero hγ hδ
  constructor
  · ext k
    · simp only [sigma2D, w2D, sigma2DAlpha_apply, w2DAlpha_apply]
      rw [← mul_inv, inv_zpow, ← zpow_neg, ← mul_assoc, ← zpow_add₀ hγδ,
        ← mul_assoc, ← zpow_add₀ hγδ]
      congr 1
      · congr 1; ring
      · congr 1; ring
    · simp only [sigma2D, w2D, sigma2DBeta_apply, w2DBeta_apply]
      rw [← mul_inv, inv_zpow, ← zpow_neg, ← mul_assoc, ← zpow_add₀ hγδ,
        ← mul_assoc, ← zpow_add₀ hγδ]
      congr 1; congr 1; ring
    · rfl
    · rfl
    · simp only [sigma2D, w2D, sigma2DU_apply, w2DU_apply]
      congr 2; omega
    · simp only [sigma2D, w2D, sigma2DU_apply, w2DU_apply]
      congr 2; omega
  · ext k
    · simp only [sigma2D, w2D, sigma2DInv, sigma2DAlpha_apply, w2DAlpha_apply]
      rw [← mul_inv, inv_zpow, ← zpow_neg, ← mul_assoc, ← zpow_add₀ hγδ,
        ← mul_assoc, ← zpow_add₀ hγδ]
      congr 1
      · congr 1; ring
      · congr 1; ring
    · simp only [sigma2D, w2D, sigma2DInv, sigma2DBeta_apply, w2DBeta_apply]
      rw [← mul_inv, inv_zpow, ← zpow_neg, ← mul_assoc, ← zpow_add₀ hγδ,
        ← mul_assoc, ← zpow_add₀ hγδ]
      congr 1; congr 1; ring
    · rfl
    · rfl
    · simp only [sigma2D, w2D, sigma2DInv, sigma2DU_apply, w2DU_apply]
      congr 2; omega
    · simp only [sigma2D, w2D, sigma2DInv, sigma2DU_apply, w2DU_apply]
      congr 2; omega

/-- Commutativity $\sigma \circ \mu = \mu \circ \sigma$. -/
theorem sigma2D_mu2D_comm {K : Type*} [Field K] (s : State2D K) :
    sigma2D (mu2D s) = mu2D (sigma2D s) := by
  rcases s with ⟨α, β, γ, δ, U, V⟩
  ext k <;> simp [sigma2D, mu2D, sigma2DAlpha_apply, sigma2DBeta_apply, mul_comm]

/-- Commutativity $w \circ \mu = \mu \circ w$. -/
theorem w2D_mu2D_comm {K : Type*} [Field K] (N : ℕ) (s : State2D K) :
    w2D N (mu2D s) = mu2D (w2D N s) := by
  rcases s with ⟨α, β, γ, δ, U, V⟩
  ext k <;> simp [w2D, mu2D, w2DAlpha_apply, w2DBeta_apply, mul_comm]

private lemma sigma2D_iterate_U {K : Type*} [Field K] (s : State2D K) (k : ℕ) (l m : ℤ) :
    ((sigma2D^[k]) s).2.2.2.2.1 l m = s.2.2.2.2.1 (l + 2 * (k : ℤ)) m := by
  induction k generalizing s l with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [sigma2D, sigma2DU_apply]
    rw [show l + 2 * (n : ℤ) + 2 = l + 2 * ↑(n + 1) from by push_cast; ring]

/-- Infinite order $\sigma^\infty = 1$: no positive iterate $\sigma^k$ ($k \ge 1$) equals the
identity transformation on 2D states. -/
theorem sigma2D_infinite_order (K : Type*) [Field K] {k : ℕ} (hk : 1 ≤ k) :
    (sigma2D (K := K))^[k] ≠ id := by
  intro hid
  let U0 : ℤ → ℤ → K := fun l _ ↦ if l = 0 then 1 else 0
  let s0 : State2D K := (fun _ ↦ 1, fun _ ↦ 1, 1, 1, U0, U0)
  have h1 : ((sigma2D^[k]) s0).2.2.2.2.1 0 0 = s0.2.2.2.2.1 0 0 := by
    rw [hid]
    rfl
  rw [sigma2D_iterate_U] at h1
  simp [s0, U0] at h1
  omega

/-- Over any field $K$ containing an element $\gamma$ with $\gamma^4 = -1$, the nonvanishing
configuration $\alpha_l = 1$, $\beta_m = 0$, $\delta = \gamma^{-1}$, $U_{l,m} = 1$, $V_{l,m} = 1$
satisfies `Lattice2DPDE`. -/
theorem lattice2DPDE_fourth_root_solution {K : Type*} [Field K] {γ : K} (hγ4 : γ ^ 4 = -1) :
    Lattice2DPDE (fun _ ↦ 1) (fun _ ↦ 0) γ γ⁻¹ (fun _ _ ↦ 1) (fun _ _ ↦ 1) := by
  have hγ : γ ≠ 0 := by
    intro hz
    rw [hz] at hγ4
    norm_num at hγ4
  have hδ4 : (γ⁻¹) ^ 4 = -1 := by
    rw [inv_pow, hγ4, inv_neg, inv_one]
  have hγδ1 : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ
  rw [lattice2DPDE_def]
  intro l m
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pde2DA_iff]
    by_cases hlm : Even (l + m) <;> simp [hlm, hγ4]
  · rw [pde2DA'_iff]
    by_cases hlm : Even (l + m) <;> simp [hlm, hγ4, hδ4]
  · rw [pde2DB_iff]
    by_cases hlm : Even (l + m) <;> simp [hlm, hγ4, hδ4]
  · rw [pde2DC_iff]
    by_cases hlm : Even (l + m)
    · simp only [hlm, ↓reduceIte, hγδ1, one_zpow, mul_one, div_one]
      field_simp
      linear_combination hγ4 - hγ4 * γ ^ 2
    · simp only [hlm, ↓reduceIte, hγδ1, one_zpow, mul_one, div_one]
      have h1 : (1 : K) + γ * (γ - γ⁻¹) = γ ^ 2 := by
        field_simp
        ring
      rw [h1]
      field_simp

/-- Concrete non-degenerate solution of `Lattice2DPDE` over $\mathbb{C}$ with $\gamma \neq \delta$,
$\gamma \neq 0$, $\delta \neq 0$, $\alpha_l \neq 0$, $U_{l,m} \neq 0$, and $V_{l,m} \neq 0$ at
every lattice site. -/
theorem lattice2DPDE_complex_nondegenerate :
    ∃ (α β : ℤ → ℂ) (γ δ : ℂ) (U V : ℤ → ℤ → ℂ),
      γ ≠ 0 ∧ δ ≠ 0 ∧ γ ≠ δ ∧
      (∀ l : ℤ, α l ≠ 0) ∧
      (∀ l m : ℤ, U l m ≠ 0) ∧
      (∀ l m : ℤ, V l m ≠ 0) ∧
      Lattice2DPDE α β γ δ U V := by
  let γ : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
  have hsqrt2_sq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    norm_cast
    exact Real.sqrt_ne_zero'.mpr (by norm_num)
  have hγ2 : γ ^ 2 = Complex.I := by
    dsimp only [γ]
    rw [div_pow, hsqrt2_sq]
    have hnum : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
      calc
        (1 + Complex.I) ^ 2 = 1 + 2 * Complex.I + Complex.I ^ 2 := by ring
        _ = 2 * Complex.I := by rw [Complex.I_sq]; ring
    rw [hnum]
    field_simp
  have hγ4 : γ ^ 4 = -1 := by
    calc
      γ ^ 4 = (γ ^ 2) ^ 2 := by ring
      _ = Complex.I ^ 2 := by rw [hγ2]
      _ = -1 := Complex.I_sq
  have hγ : γ ≠ 0 := by
    intro hz
    rw [hz] at hγ4
    norm_num at hγ4
  have hγδ : γ ≠ γ⁻¹ := by
    intro heq
    have h1 : γ ^ 2 = 1 := by
      calc
        γ ^ 2 = γ * γ := sq γ
        _ = γ * γ⁻¹ := by nth_rw 2 [heq]
        _ = 1 := mul_inv_cancel₀ hγ
    have h2 : γ ^ 4 = 1 := by
      calc
        γ ^ 4 = (γ ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h1]; norm_num
    rw [hγ4] at h2
    norm_num at h2
  exact ⟨fun _ ↦ 1, fun _ ↦ 0, γ, γ⁻¹, fun _ _ ↦ 1, fun _ _ ↦ 1,
    hγ, inv_ne_zero hγ, hγδ, fun _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero,
    fun _ _ ↦ one_ne_zero, lattice2DPDE_fourth_root_solution hγ4⟩

end Symmetry2D

end Papers.arxiv_2312_16431
