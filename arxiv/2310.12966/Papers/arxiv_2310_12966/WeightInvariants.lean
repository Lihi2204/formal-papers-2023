module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Bahayou, "Bialgebra Structures on
   Flat Lie Algebras and Their Poisson-Lie Groups", arXiv:2310.12966v2,
   https://arxiv.org/abs/2310.12966. Original paper copyright (c) 2023 Amine Bahayou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12966.TrivectorTools
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Invariant Trivectors on Flat Lie Algebras

Proposition 2.6 and `(H1)` sharpness counterexample (`arXiv:2310.12966v2`, Sections 2 & 5.2).

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 2 and Section 5.2.
-/

public section

namespace Papers.arxiv_2310_12966

/-! ### 5. Proposition 2.6 (Invariant Trivectors) and `s`-Invariant Trivectors -/

section TrivectorInvariants

variable (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ)

/-- Subspace `⋀^3 z` spanned by `z_i ∧ z_j ∧ z_k`. -/
@[expose] noncomputable def wedge3ZSubspace : Submodule ℝ (⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)) :=
  Submodule.span ℝ
    {t | ∃ i j k : Fin l₀,
      t = wedge3 (R := ℝ) (zVec k₀ l₀ m Λ i) (zVec k₀ l₀ m Λ j) (zVec k₀ l₀ m Λ k)}

/-- Subspace `⋀^3 a` spanned by `x ∧ y ∧ z` with `x, y, z ∈ a`. -/
@[expose] noncomputable def wedge3ASubspace : Submodule ℝ (⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)) :=
  Submodule.span ℝ
    {t | ∃ x ∈ aSubspace k₀ l₀ m Λ, ∃ y ∈ aSubspace k₀ l₀ m Λ, ∃ z ∈ aSubspace k₀ l₀ m Λ,
      t = wedge3 (R := ℝ) x y z}

/-- Subspace `⊕_ℓ z ∧ ℝ ω_ℓ` spanned by `z_j ∧ d_{2ℓ-1} ∧ d_{2ℓ}`. -/
@[expose] noncomputable def zWedgeAreaSubspace : Submodule ℝ (⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)) :=
  Submodule.span ℝ
    {t | ∃ (j : Fin l₀) (ℓ : Fin m),
      t = wedge3 (R := ℝ) (zVec k₀ l₀ m Λ j) (dOdd k₀ l₀ m Λ ℓ) (dEven k₀ l₀ m Λ ℓ)}

/-- Subspace `⊕_ℓ a ∧ ℝ ω_ℓ` spanned by `a ∧ d_{2ℓ-1} ∧ d_{2ℓ}` with `a ∈ a`. -/
@[expose] noncomputable def aWedgeAreaSubspace : Submodule ℝ (⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)) :=
  Submodule.span ℝ
    {t | ∃ a ∈ aSubspace k₀ l₀ m Λ, ∃ ℓ : Fin m,
      t = wedge3 (R := ℝ) a (dOdd k₀ l₀ m Λ ℓ) (dEven k₀ l₀ m Λ ℓ)}

/-- Subspace `⊕_ℓ s_ℓ ∧ ℝ ω_ℓ` spanned by `s ∧ d_{2ℓ-1} ∧ d_{2ℓ}` with `s ∈ s_ℓ`. -/
@[expose] noncomputable def sEllWedgeAreaSubspace :
    Submodule ℝ (⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)) :=
  Submodule.span ℝ
    {t | ∃ (ℓ : Fin m), ∃ s ∈ sEllSubspace k₀ l₀ m Λ ℓ,
      t = wedge3 (R := ℝ) s (dOdd k₀ l₀ m Λ ℓ) (dEven k₀ l₀ m Λ ℓ)}

/-- Subspace `⋀^3 u` spanned by `u₁ ∧ u₂ ∧ u₃` with `u₁, u₂, u₃ ∈ u`. -/
@[expose] noncomputable def wedge3USubspace : Submodule ℝ (⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)) :=
  Submodule.span ℝ
    {t | ∃ u₁ ∈ uSubspace k₀ l₀ m Λ, ∃ u₂ ∈ uSubspace k₀ l₀ m Λ, ∃ u₃ ∈ uSubspace k₀ l₀ m Λ,
      t = wedge3 (R := ℝ) u₁ u₂ u₃}

/-- Subspace `(⋀^3 g)^s` of `s`-invariant trivectors. -/
noncomputable def sInvariantWedge3 : Submodule ℝ (⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)) where
  carrier := {Θ | ∀ i : Fin k₀, adWedge3 (R := ℝ) (sVec k₀ l₀ m Λ i) Θ = 0}
  add_mem' {a b} ha hb i := by change adWedge3 (sVec k₀ l₀ m Λ i) (a + b) = 0; simp [ha i, hb i]
  zero_mem' i := by change adWedge3 (sVec k₀ l₀ m Λ i) 0 = 0; simp
  smul_mem' c {a} ha i := by change adWedge3 (sVec k₀ l₀ m Λ i) (c • a) = 0; simp [ha i]

variable {k₀ l₀ m Λ}

theorem mem_sInvariantWedge3_iff {Θ : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)} :
    Θ ∈ sInvariantWedge3 k₀ l₀ m Λ ↔ ∀ i : Fin k₀, adWedge3 (R := ℝ) (sVec k₀ l₀ m Λ i) Θ = 0 :=
  Iff.rfl

private lemma adWedge3_sVec_area (i : Fin k₀) (a : FlatLieAlgebra k₀ l₀ m Λ)
    (ha : a ∈ aSubspace k₀ l₀ m Λ) (ℓ : Fin m) :
    adWedge3 (R := ℝ) (sVec k₀ l₀ m Λ i)
      (wedge3 (R := ℝ) a (dOdd k₀ l₀ m Λ ℓ) (dEven k₀ l₀ m Λ ℓ)) = 0 := by
  rw [adWedge3_wedge3, bracket_eq_zero_of_mem_aSubspace (sVec_mem_aSubspace i) ha]
  simp [wedge3_zero_left, wedge3_neg_right, wedge3_smul_mid, wedge3_smul_right, wedge3_self_right]

private lemma pairWedge3_a_a_u_eq_zero {Θ : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hΘ : Θ ∈ sInvariantWedge3 k₀ l₀ m Λ) (hrow : ∀ j : Fin m, Λ j ≠ 0)
    (α β : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ))
    (hα : ∀ r, α ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ r) = 0)
    (hβ : ∀ r, β ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ r) = 0) (ℓ : Fin m) (p : Fin 2) :
    pairWedge3 α β (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, p)))) Θ = 0 := by
  obtain ⟨r, hr⟩ := row_nonzero_exists hrow ℓ
  fin_cases p
  · have h0 := congrArg (pairWedge3 α β (dEvenDual k₀ l₀ m Λ ℓ)) (hΘ r)
    rw [pairWedge3_adWedge3, hα r, hβ r, dEvenDual_comp_ad_sVec, pairWedge3_zero_left,
      pairWedge3_zero_mid, pairWedge3_smul_right, map_zero, zero_add, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_left hr
  · have h0 := congrArg (pairWedge3 α β (dOddDual k₀ l₀ m Λ ℓ)) (hΘ r)
    rw [pairWedge3_adWedge3, hα r, hβ r, dOddDual_comp_ad_sVec, pairWedge3_zero_left,
      pairWedge3_zero_mid, pairWedge3_smul_right, map_zero, zero_add, zero_add,
      neg_mul, neg_eq_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hr

private lemma pairWedge3_a_u_u_ne_eq_zero {Θ : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hΘ : Θ ∈ sInvariantWedge3 k₀ l₀ m Λ) (hnd : IsMultiplicityFreeWeights Λ)
    (α : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ))
    (hα : ∀ r, α ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ r) = 0)
    {i j : Fin m} (hij : i ≠ j) (p q : Fin 2) :
    pairWedge3 α (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (i, p))))
      (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (j, q)))) Θ = 0 := by
  have hneP : Λ j ≠ Λ i := by simpa [one_smul] using hnd i j hij 1 (Or.inl rfl)
  have hneN : Λ j ≠ -Λ i := by simpa [neg_one_smul] using hnd i j hij (-1) (Or.inr rfl)
  have hn1 : ∀ r, Λ j r * pairWedge3 α (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) Θ +
      Λ i r * pairWedge3 α (dEvenDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) Θ = 0 := fun r ↦ by
    have h0 := congrArg (pairWedge3 α (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j)) (hΘ r)
    rw [pairWedge3_adWedge3, hα r, dOddDual_comp_ad_sVec, dOddDual_comp_ad_sVec,
      pairWedge3_zero_left, pairWedge3_smul_mid, pairWedge3_smul_right, map_zero] at h0; linarith
  have hn2 : ∀ r, Λ i r * pairWedge3 α (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) Θ +
      Λ j r * pairWedge3 α (dEvenDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) Θ = 0 := fun r ↦ by
    have h0 := congrArg (pairWedge3 α (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)) (hΘ r)
    rw [pairWedge3_adWedge3, hα r, dEvenDual_comp_ad_sVec, dEvenDual_comp_ad_sVec,
      pairWedge3_zero_left, pairWedge3_smul_mid, pairWedge3_smul_right, map_zero] at h0; linarith
  have hm1 : ∀ r, Λ j r * pairWedge3 α (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) Θ +
      Λ i r * (-pairWedge3 α (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) Θ) = 0 := fun r ↦ by
    have h0 := congrArg (pairWedge3 α (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)) (hΘ r)
    rw [pairWedge3_adWedge3, hα r, dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec,
      pairWedge3_zero_left, pairWedge3_smul_mid, pairWedge3_smul_right, map_zero] at h0; linarith
  have hm2 : ∀ r, Λ i r * pairWedge3 α (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) Θ +
      Λ j r * (-pairWedge3 α (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) Θ) = 0 := fun r ↦ by
    have h0 := congrArg (pairWedge3 α (dEvenDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j)) (hΘ r)
    rw [pairWedge3_adWedge3, hα r, dEvenDual_comp_ad_sVec, dOddDual_comp_ad_sVec,
      pairWedge3_zero_left, pairWedge3_smul_mid, pairWedge3_smul_right, map_zero] at h0; linarith
  have hn := two_weight_system_zero hn1 hn2 hneP hneN
  have hm := two_weight_system_zero hm1 hm2 hneP hneN
  fin_cases p <;> fin_cases q
  · exact hm.1
  · exact hn.1
  · exact hn.2
  · exact neg_eq_zero.mp hm.2

private lemma pairWedge3_u_u_u_eq_zero {Θ : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hΘ : Θ ∈ sInvariantWedge3 k₀ l₀ m Λ) (hrow : ∀ j : Fin m, Λ j ≠ 0)
    (hnd : IsV2Nondegenerate Λ) (i j k : Fin m) (p q t : Fin 2) :
    pairWedge3 (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (i, p))))
      (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (j, q))))
      (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (k, t)))) Θ = 0 := by
  have hsame : ∀ a c : Fin m, ∀ p₁ q₁ t₁ : Fin 2,
      pairWedge3 (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (a, p₁))))
        (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (a, q₁))))
        (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (c, t₁)))) Θ = 0 := by
    intro a c p₁ q₁ t₁
    have h01 : ∀ t' : Fin 2, pairWedge3 (dOddDual k₀ l₀ m Λ a) (dEvenDual k₀ l₀ m Λ a)
        (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (c, t')))) Θ = 0 := fun t' ↦ by
      obtain ⟨r, hr⟩ := row_nonzero_exists hrow c
      fin_cases t'
      · have h0 := congrArg (pairWedge3 (dOddDual k₀ l₀ m Λ a) (dEvenDual k₀ l₀ m Λ a)
            (dEvenDual k₀ l₀ m Λ c)) (hΘ r)
        rw [pairWedge3_adWedge3, dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec,
          dEvenDual_comp_ad_sVec, pairWedge3_smul_left, pairWedge3_smul_mid, pairWedge3_smul_right,
          pairWedge3_self_left, pairWedge3_self_left, map_zero] at h0
        simp only [mul_zero, zero_add] at h0; exact (mul_eq_zero.mp h0).resolve_left hr
      · have h0 := congrArg (pairWedge3 (dOddDual k₀ l₀ m Λ a) (dEvenDual k₀ l₀ m Λ a)
            (dOddDual k₀ l₀ m Λ c)) (hΘ r)
        rw [pairWedge3_adWedge3, dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec,
          dOddDual_comp_ad_sVec, pairWedge3_smul_left, pairWedge3_smul_mid, pairWedge3_smul_right,
          pairWedge3_self_left, pairWedge3_self_left, map_zero] at h0
        simp only [mul_zero, zero_add, neg_mul, neg_eq_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left hr
    fin_cases p₁ <;> fin_cases q₁
    · exact pairWedge3_self_left _ _ Θ
    · exact h01 t₁
    · rw [pairWedge3_swap_left]; exact neg_eq_zero.mpr (h01 t₁)
    · exact pairWedge3_self_left _ _ Θ
  by_cases hij : i = j; · subst hij; exact hsame i k p q t
  by_cases hik : i = k; · subst hik; rw [pairWedge3_swap_right]; simp [hsame i j p t q]
  by_cases hjk : j = k
  · subst hjk; rw [pairWedge3_swap_left, pairWedge3_swap_right, pairWedge3_swap_left]
    simp [hsame j i t q p]
  have hnonres : ∀ ε₁ ε₂ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      ∃ r : Fin k₀, ε₁ * Λ i r + ε₂ * Λ j r + Λ k r ≠ 0 := by
    intro ε₁ ε₂ hε₁ hε₂; by_contra hall; push Not at hall
    have heq : Λ k = (-ε₁) • Λ i + (-ε₂) • Λ j := by
      ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hall r]
    exact hnd.2 i j k hij hik hjk (-ε₁) (-ε₂) (by rcases hε₁ with rfl | rfl <;> simp)
      (by rcases hε₂ with rfl | rfl <;> simp) heq
  have hsys := three_weight_system_zero (a := Λ i) (b := Λ j) (c := Λ k)
    (c000 := pairWedge3 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) (dOddDual k₀ l₀ m Λ k) Θ)
    (c100 := pairWedge3 (dEvenDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) (dOddDual k₀ l₀ m Λ k) Θ)
    (c010 := pairWedge3 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) (dOddDual k₀ l₀ m Λ k) Θ)
    (c001 := pairWedge3 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ k) Θ)
    (c110 := pairWedge3 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) (dOddDual k₀ l₀ m Λ k) Θ)
    (c101 := pairWedge3 (dEvenDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ k) Θ)
    (c011 := pairWedge3 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ k) Θ)
    (c111 := pairWedge3 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ k) Θ)
    (fun r ↦ by
      have h0 := congrArg (pairWedge3 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j)
        (dOddDual k₀ l₀ m Λ k)) (hΘ r)
      rw [pairWedge3_adWedge3] at h0; simp only [dOddDual_comp_ad_sVec, pairWedge3_smul_left,
        pairWedge3_smul_mid, pairWedge3_smul_right, map_zero] at h0; linarith)
    (fun r ↦ by
      have h0 := congrArg (pairWedge3 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)
        (dOddDual k₀ l₀ m Λ k)) (hΘ r)
      rw [pairWedge3_adWedge3] at h0; simp only [dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec,
        pairWedge3_smul_left, pairWedge3_smul_mid, pairWedge3_smul_right, map_zero] at h0; linarith)
    (fun r ↦ by
      have h0 := congrArg (pairWedge3 (dEvenDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j)
        (dEvenDual k₀ l₀ m Λ k)) (hΘ r)
      rw [pairWedge3_adWedge3] at h0; simp only [dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec,
        pairWedge3_smul_left, pairWedge3_smul_mid, pairWedge3_smul_right, map_zero] at h0; linarith)
    (fun r ↦ by
      have h0 := congrArg (pairWedge3 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)
        (dEvenDual k₀ l₀ m Λ k)) (hΘ r)
      rw [pairWedge3_adWedge3] at h0; simp only [dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec,
        pairWedge3_smul_left, pairWedge3_smul_mid, pairWedge3_smul_right, map_zero] at h0; linarith)
    (fun r ↦ by
      have h0 := congrArg (pairWedge3 (dEvenDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j)
        (dOddDual k₀ l₀ m Λ k)) (hΘ r)
      rw [pairWedge3_adWedge3] at h0; simp only [dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec,
        pairWedge3_smul_left, pairWedge3_smul_mid, pairWedge3_smul_right, map_zero] at h0; linarith)
    (fun r ↦ by
      have h0 := congrArg (pairWedge3 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)
        (dOddDual k₀ l₀ m Λ k)) (hΘ r)
      rw [pairWedge3_adWedge3] at h0; simp only [dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec,
        pairWedge3_smul_left, pairWedge3_smul_mid, pairWedge3_smul_right, map_zero] at h0; linarith)
    (fun r ↦ by
      have h0 := congrArg (pairWedge3 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j)
        (dEvenDual k₀ l₀ m Λ k)) (hΘ r)
      rw [pairWedge3_adWedge3] at h0; simp only [dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec,
        pairWedge3_smul_left, pairWedge3_smul_mid, pairWedge3_smul_right, map_zero] at h0; linarith)
    (fun r ↦ by
      have h0 := congrArg (pairWedge3 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)
        (dEvenDual k₀ l₀ m Λ k)) (hΘ r)
      rw [pairWedge3_adWedge3] at h0; simp only [dEvenDual_comp_ad_sVec, pairWedge3_smul_left,
        pairWedge3_smul_mid, pairWedge3_smul_right, map_zero] at h0; linarith)
    hnonres
  fin_cases p <;> fin_cases q <;> fin_cases t
  · exact hsys.1
  · exact hsys.2.2.2.1
  · exact hsys.2.2.1
  · exact hsys.2.2.2.2.2.2.1
  · exact hsys.2.1
  · exact hsys.2.2.2.2.2.1
  · exact hsys.2.2.2.2.1
  · exact hsys.2.2.2.2.2.2.2

private lemma isAOrU (idx : FlatLieIndex k₀ l₀ m) :
    (match idx with | Sum.inr (Sum.inr _) => False | _ => True) ∨
      ∃ (i : Fin m) (p : Fin 2), idx = Sum.inr (Sum.inr (i, p)) := by
  rcases idx with _ | _ | ⟨i, p⟩
  · exact Or.inl trivial
  · exact Or.inl trivial
  · exact Or.inr ⟨i, p, rfl⟩

private lemma isAIndex_mem_aSubspace (idx : FlatLieIndex k₀ l₀ m)
    (h : match idx with | Sum.inr (Sum.inr _) => False | _ => True) :
    flatLieBasis k₀ l₀ m Λ idx ∈ aSubspace k₀ l₀ m Λ := by
  rcases idx with i | j | ⟨_, _⟩
  · exact sVec_mem_aSubspace i
  · exact zVec_mem_aSubspace j
  · exact False.elim h

private lemma isAIndex_comp_ad_sVec (idx : FlatLieIndex k₀ l₀ m)
    (h : match idx with | Sum.inr (Sum.inr _) => False | _ => True) (r : Fin k₀) :
    coordDual k₀ l₀ m Λ idx ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ r) = 0 := by
  rcases idx with i | j | ⟨_, _⟩
  · exact sDual_comp_ad_sVec i r
  · exact zDual_comp_ad_sVec j r
  · exact False.elim h

private lemma isAIndex_comp_ad_dOdd (idx : FlatLieIndex k₀ l₀ m)
    (h : match idx with | Sum.inr (Sum.inr _) => False | _ => True) (k : Fin m) :
    coordDual k₀ l₀ m Λ idx ∘ₗ LieModule.toEnd ℝ _ _ (dOdd k₀ l₀ m Λ k) = 0 := by
  rcases idx with i | j | ⟨_, _⟩
  · exact sDual_comp_ad_dOdd i k
  · exact zDual_comp_ad_dOdd j k
  · exact False.elim h

private lemma sInvariantWedge3_le_aux (hrow : ∀ j : Fin m, Λ j ≠ 0)
    (hnd : IsMultiplicityFreeWeights Λ)
    {S : Submodule ℝ (⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ))}
    (hA : wedge3ASubspace k₀ l₀ m Λ ≤ S) (hAA : aWedgeAreaSubspace k₀ l₀ m Λ ≤ S)
    {Θ : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)} (hΘ : Θ ∈ sInvariantWedge3 k₀ l₀ m Λ)
    (hUUU : ∀ (i j k : Fin m) (p q t : Fin 2),
      pairWedge3 (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (i, p))))
        (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (j, q))))
        (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (k, t)))) Θ •
      wedge3 (R := ℝ) (flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inr (i, p))))
        (flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inr (j, q))))
        (flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inr (k, t)))) ∈ S) : Θ ∈ S := by
  have haau : ∀ x y : FlatLieIndex k₀ l₀ m, ∀ ℓ : Fin m, ∀ p : Fin 2,
      (match x with | Sum.inr (Sum.inr _) => False | _ => True) →
      (match y with | Sum.inr (Sum.inr _) => False | _ => True) →
      pairWedge3 (coordDual k₀ l₀ m Λ x) (coordDual k₀ l₀ m Λ y)
        (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, p)))) Θ = 0 :=
    fun x y ℓ p hx hy ↦ pairWedge3_a_a_u_eq_zero hΘ hrow _ _
      (isAIndex_comp_ad_sVec x hx) (isAIndex_comp_ad_sVec y hy) ℓ p
  have hauu : ∀ x : FlatLieIndex k₀ l₀ m, ∀ i j : Fin m, ∀ p q : Fin 2,
      (match x with | Sum.inr (Sum.inr _) => False | _ => True) →
      pairWedge3 (coordDual k₀ l₀ m Λ x)
        (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (i, p))))
        (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (j, q)))) Θ •
      wedge3 (R := ℝ) (flatLieBasis k₀ l₀ m Λ x)
        (flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inr (i, p))))
        (flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inr (j, q)))) ∈ S := by
    intro x i j p q hx
    by_cases hij : i = j
    · subst hij
      apply hAA; apply Submodule.smul_mem
      have hxA := isAIndex_mem_aSubspace x hx (Λ := Λ)
      fin_cases p <;> fin_cases q
      · change wedge3 _ (dOdd k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ i) ∈ _
        rw [wedge3_self_right]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨_, hxA, i, rfl⟩
      · change wedge3 _ (dEven k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ i) ∈ _
        rw [wedge3_swap_right]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨_, hxA, i, rfl⟩)
      · change wedge3 _ (dEven k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ i) ∈ _
        rw [wedge3_self_right]; exact Submodule.zero_mem _
    · rw [pairWedge3_a_u_u_ne_eq_zero hΘ hnd _ (isAIndex_comp_ad_sVec x hx) hij p q, zero_smul]
      exact Submodule.zero_mem _
  rw [← wedge3_reconstruct Θ]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦
    Submodule.sum_mem _ fun b _ ↦ Submodule.sum_mem _ fun c _ ↦ ?_)
  rcases isAOrU a with ha | ⟨i₁, p₁, rfl⟩ <;> rcases isAOrU b with hb | ⟨i₂, p₂, rfl⟩ <;>
    rcases isAOrU c with hc | ⟨i₃, p₃, rfl⟩
  · exact hA (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, isAIndex_mem_aSubspace _ ha,
      _, isAIndex_mem_aSubspace _ hb, _, isAIndex_mem_aSubspace _ hc, rfl⟩))
  · rw [haau _ _ _ _ ha hb, zero_smul]; exact Submodule.zero_mem _
  · rw [wedge3_term_swap_right, haau _ _ _ _ ha hc, zero_smul]; exact Submodule.zero_mem _
  · exact hauu _ _ _ _ _ ha
  · rw [wedge3_term_swap_left, wedge3_term_swap_right, haau _ _ _ _ hb hc, zero_smul]
    exact Submodule.zero_mem _
  · rw [wedge3_term_swap_left]; exact hauu _ _ _ _ _ hb
  · rw [wedge3_term_swap_right, wedge3_term_swap_left]; exact hauu _ _ _ _ _ hc
  · exact hUUU _ _ _ _ _ _

/-- Under `(H1)` alone (`IsMultiplicityFreeWeights Λ` and nonzero rows),
`(⋀^3 g)^s ≤ ⋀^3 a ⊔ (⊕_ℓ a ∧ ℝ ω_ℓ) ⊔ ⋀^3 u`. -/
theorem sInvariantWedge3_of_multFree (hrow : ∀ j : Fin m, Λ j ≠ 0)
    (hnd : IsMultiplicityFreeWeights Λ) :
    sInvariantWedge3 k₀ l₀ m Λ ≤
      wedge3ASubspace k₀ l₀ m Λ ⊔ aWedgeAreaSubspace k₀ l₀ m Λ ⊔ wedge3USubspace k₀ l₀ m Λ := by
  intro Θ hΘ
  refine sInvariantWedge3_le_aux hrow hnd (le_trans le_sup_left le_sup_left)
    (le_trans le_sup_right le_sup_left) hΘ fun i j k p q t ↦ ?_
  have hu : ∀ (ℓ : Fin m) (r : Fin 2),
      flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, r))) ∈ uSubspace k₀ l₀ m Λ := fun ℓ r ↦ by
    fin_cases r
    · exact dOdd_mem_uSubspace ℓ
    · exact dEven_mem_uSubspace ℓ
  exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, hu i p, _, hu j q, _, hu k t, rfl⟩))

/-- Equation `(eq:s-inv-3)`: under `∀ j, Λ j ≠ 0` and `IsV2Nondegenerate Λ`,
`(⋀^3 g)^s = ⋀^3 a ⊔ (⊕_ℓ a ∧ ℝ ω_ℓ)`. -/
theorem sInvariantWedge3_eq_of_nondeg (hrow : ∀ j : Fin m, Λ j ≠ 0)
    (hnd : IsV2Nondegenerate Λ) :
    sInvariantWedge3 k₀ l₀ m Λ = wedge3ASubspace k₀ l₀ m Λ ⊔ aWedgeAreaSubspace k₀ l₀ m Λ := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro Θ hΘ
    refine sInvariantWedge3_le_aux hrow hnd.1 le_sup_left le_sup_right hΘ fun i j k p q t ↦ ?_
    rw [pairWedge3_u_u_u_eq_zero hΘ hrow hnd, zero_smul]; exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨x, hx, y, hy, z, hz, rfl⟩
    rw [SetLike.mem_coe, mem_sInvariantWedge3_iff]; intro i
    rw [adWedge3_wedge3, bracket_eq_zero_of_mem_aSubspace (sVec_mem_aSubspace i) hx,
      bracket_eq_zero_of_mem_aSubspace (sVec_mem_aSubspace i) hy,
      bracket_eq_zero_of_mem_aSubspace (sVec_mem_aSubspace i) hz]
    simp [wedge3_zero_left, wedge3_zero_mid, wedge3_zero_right]
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨a, ha, ℓ, rfl⟩
    rw [SetLike.mem_coe, mem_sInvariantWedge3_iff]; intro i; exact adWedge3_sVec_area i a ha ℓ

private lemma adWedge3_basis_iff {Θ : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)} :
    Θ ∈ invariantWedge3 ℝ (FlatLieAlgebra k₀ l₀ m Λ) ↔
      (∀ i : Fin k₀, adWedge3 (R := ℝ) (sVec k₀ l₀ m Λ i) Θ = 0) ∧
      (∀ ℓ : Fin m, adWedge3 (R := ℝ) (dOdd k₀ l₀ m Λ ℓ) Θ = 0) ∧
      (∀ ℓ : Fin m, adWedge3 (R := ℝ) (dEven k₀ l₀ m Λ ℓ) Θ = 0) := by
  rw [mem_invariantWedge3_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ h _, fun ℓ ↦ h _, fun ℓ ↦ h _⟩, fun ⟨hs, ho, he⟩ x ↦ ?_⟩
  let f : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ) :=
    { toFun := fun u ↦ adWedge3 (R := ℝ) u Θ
      map_add' := fun a b ↦ by
        have h : adWedge3 (R := ℝ) (a + b) = adWedge3 (R := ℝ) a + adWedge3 (R := ℝ) b :=
          linearMap_wedge3_ext fun _ _ _ ↦ by
            simp only [LinearMap.add_apply, adWedge3_wedge3, add_lie, wedge3_add_left,
              wedge3_add_mid, wedge3_add_right]
            abel
        exact congrArg (fun g : ⋀[ℝ]^3 _ →ₗ[ℝ] ⋀[ℝ]^3 _ ↦ g Θ) h
      map_smul' := fun c a ↦ by
        have h : adWedge3 (R := ℝ) (c • a) = c • adWedge3 (R := ℝ) a :=
          linearMap_wedge3_ext fun _ _ _ ↦ by
            simp only [LinearMap.smul_apply, adWedge3_wedge3, smul_lie, wedge3_smul_left,
              wedge3_smul_mid, wedge3_smul_right, smul_add]
        exact congrArg (fun g : ⋀[ℝ]^3 _ →ₗ[ℝ] ⋀[ℝ]^3 _ ↦ g Θ) h }
  change f x = 0; rw [← (flatLieBasis k₀ l₀ m Λ).sum_repr x, map_sum]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_; rw [map_smul]
  suffices h0 : f (flatLieBasis k₀ l₀ m Λ idx) = 0 by rw [h0, smul_zero]
  rcases idx with i | j | ⟨ℓ, p⟩
  · exact hs i
  · have h : adWedge3 (R := ℝ) (zVec k₀ l₀ m Λ j) = 0 :=
      linearMap_wedge3_ext fun _ _ _ ↦ by
        simp [adWedge3_wedge3, wedge3_zero_left, wedge3_zero_mid, wedge3_zero_right]
    exact congrArg (fun g : ⋀[ℝ]^3 _ →ₗ[ℝ] ⋀[ℝ]^3 _ ↦ g Θ) h
  · fin_cases p
    · exact ho ℓ
    · exact he ℓ

private lemma sEll_wedge_area_mem_invariantWedge3 (ℓ : Fin m) {s : FlatLieAlgebra k₀ l₀ m Λ}
    (hs : s ∈ sEllSubspace k₀ l₀ m Λ ℓ) :
    wedge3 (R := ℝ) s (dOdd k₀ l₀ m Λ ℓ) (dEven k₀ l₀ m Λ ℓ) ∈
      invariantWedge3 ℝ (FlatLieAlgebra k₀ l₀ m Λ) := by
  rw [mem_sEllSubspace_iff] at hs
  rw [adWedge3_basis_iff]
  refine ⟨fun i ↦ adWedge3_sVec_area i s (Submodule.mem_sup_left hs.1) ℓ, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [adWedge3_wedge3, bracket_dOdd_dOdd, bracket_dOdd_dEven,
      show ⁅dOdd k₀ l₀ m Λ k, s⁆ = -weightFunctional Λ k s • dEven k₀ l₀ m Λ k by
        rw [← lie_skew, bracket_s_weightPlane k hs.1 (dOdd_mem_weightPlane k)]; simp [neg_smul],
      wedge3_smul_left]
    by_cases hkl : k = ℓ
    · subst hkl; simp [wedge3_self_outer, wedge3_zero_mid, wedge3_zero_right]
    · rw [hs.2 k hkl]; simp [wedge3_zero_mid, wedge3_zero_right]
  · have hdo : ⁅dEven k₀ l₀ m Λ k, dOdd k₀ l₀ m Λ ℓ⁆ = 0 := by
      rw [← lie_skew, bracket_dOdd_dEven, neg_zero]
    rw [adWedge3_wedge3, bracket_dEven_dEven, hdo,
      show ⁅dEven k₀ l₀ m Λ k, s⁆ = weightFunctional Λ k s • dOdd k₀ l₀ m Λ k by
        rw [← lie_skew, bracket_s_weightPlane k hs.1 (dEven_mem_weightPlane k)]; simp,
      wedge3_smul_left]
    by_cases hkl : k = ℓ
    · subst hkl; simp [wedge3_self_left, wedge3_zero_mid, wedge3_zero_right]
    · rw [hs.2 k hkl]; simp [wedge3_zero_mid, wedge3_zero_right]

private lemma pairWedge3_a_a_s_eq_zero (hΛ : IsCharacteristicMatrix Λ)
    {Θ : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hΘ : Θ ∈ invariantWedge3 ℝ (FlatLieAlgebra k₀ l₀ m Λ))
    (α β : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ))
    (hα : ∀ k, α ∘ₗ LieModule.toEnd ℝ _ _ (dOdd k₀ l₀ m Λ k) = 0)
    (hβ : ∀ k, β ∘ₗ LieModule.toEnd ℝ _ _ (dOdd k₀ l₀ m Λ k) = 0) (r : Fin k₀) :
    pairWedge3 α β (sDual k₀ l₀ m Λ r) Θ = 0 := by
  have hv : Λ.mulVecLin (fun q : Fin k₀ ↦ pairWedge3 α β (sDual k₀ l₀ m Λ q) Θ) =
      Λ.mulVecLin 0 := by
    ext k
    have h0 := congrArg (pairWedge3 α β (dEvenDual k₀ l₀ m Λ k))
      ((mem_invariantWedge3_iff.mp hΘ) (dOdd k₀ l₀ m Λ k))
    rw [pairWedge3_adWedge3, hα k, hβ k, dEvenDual_comp_ad_dOdd] at h0
    simp only [↓reduceIte, pairWedge3_zero_left, pairWedge3_zero_mid, map_zero, zero_add] at h0
    rw [← neg_one_smul ℝ, pairWedge3_smul_right, pairWedge3_sum_right, neg_one_mul,
      neg_eq_zero] at h0
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, pairWedge3_smul_right] using h0
  exact congrFun (charMatrix_mulVec_injective hΛ hv) r

private lemma prop_inv3_v2_rem_mem (hΛ : IsCharacteristicMatrix Λ) (hnd : IsV2Nondegenerate Λ)
    {Θ' : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hΘ'_inv : Θ' ∈ invariantWedge3 ℝ (FlatLieAlgebra k₀ l₀ m Λ))
    (hΘ'_sω0 : ∀ (r : Fin k₀) (ℓ : Fin m),
      pairWedge3 (sDual k₀ l₀ m Λ r) (dOddDual k₀ l₀ m Λ ℓ) (dEvenDual k₀ l₀ m Λ ℓ) Θ' = 0) :
    Θ' ∈ wedge3ZSubspace k₀ l₀ m Λ ⊔ zWedgeAreaSubspace k₀ l₀ m Λ := by
  have hΘ'_sinv : Θ' ∈ sInvariantWedge3 k₀ l₀ m Λ :=
    fun i ↦ (mem_invariantWedge3_iff.mp hΘ'_inv) (sVec k₀ l₀ m Λ i)
  have haas : ∀ x y : FlatLieIndex k₀ l₀ m, ∀ r : Fin k₀,
      (match x with | Sum.inr (Sum.inr _) => False | _ => True) →
      (match y with | Sum.inr (Sum.inr _) => False | _ => True) →
      pairWedge3 (coordDual k₀ l₀ m Λ x) (coordDual k₀ l₀ m Λ y)
        (coordDual k₀ l₀ m Λ (Sum.inl r)) Θ' = 0 := fun x y r hx hy ↦
    pairWedge3_a_a_s_eq_zero hΛ hΘ'_inv _ _
      (isAIndex_comp_ad_dOdd x hx) (isAIndex_comp_ad_dOdd y hy) r
  have haau : ∀ x y : FlatLieIndex k₀ l₀ m, ∀ ℓ : Fin m, ∀ p : Fin 2,
      (match x with | Sum.inr (Sum.inr _) => False | _ => True) →
      (match y with | Sum.inr (Sum.inr _) => False | _ => True) →
      pairWedge3 (coordDual k₀ l₀ m Λ x) (coordDual k₀ l₀ m Λ y)
        (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, p)))) Θ' = 0 :=
    fun x y ℓ p hx hy ↦ pairWedge3_a_a_u_eq_zero hΘ'_sinv hΛ.2.1 _ _
      (isAIndex_comp_ad_sVec x hx) (isAIndex_comp_ad_sVec y hy) ℓ p
  have hsuu : ∀ r i j p q, pairWedge3 (coordDual k₀ l₀ m Λ (Sum.inl r))
      (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (i, p))))
      (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (j, q)))) Θ' = 0 := by
    intro r i j p q; by_cases hij : i = j
    · subst hij; fin_cases p <;> fin_cases q
      · exact pairWedge3_self_right _ _ Θ'
      · exact hΘ'_sω0 r i
      · rw [pairWedge3_swap_right]; exact neg_eq_zero.mpr (hΘ'_sω0 r i)
      · exact pairWedge3_self_right _ _ Θ'
    · exact pairWedge3_a_u_u_ne_eq_zero hΘ'_sinv hnd.1 _ (sDual_comp_ad_sVec r) hij p q
  have hzuu : ∀ (j : Fin l₀) (i₁ i₂ : Fin m) (p q : Fin 2),
      pairWedge3 (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inl j)))
        (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (i₁, p))))
        (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (i₂, q)))) Θ' •
      wedge3 (R := ℝ) (flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inl j)))
        (flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inr (i₁, p))))
        (flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inr (i₂, q)))) ∈ zWedgeAreaSubspace k₀ l₀ m Λ := by
    intro j i₁ i₂ p q; by_cases hij : i₁ = i₂
    · subst hij; fin_cases p <;> fin_cases q
      · rw [pairWedge3_self_right, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, i₁, rfl⟩)
      · change _ • wedge3 (zVec k₀ l₀ m Λ j) (dEven k₀ l₀ m Λ i₁) (dOdd k₀ l₀ m Λ i₁) ∈ _
        rw [wedge3_swap_right]
        exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.subset_span ⟨j, i₁, rfl⟩))
      · rw [pairWedge3_self_right, zero_smul]; exact Submodule.zero_mem _
    · have h0 : pairWedge3 (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inl j)))
          (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (i₁, p))))
          (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (i₂, q)))) Θ' = 0 :=
        pairWedge3_a_u_u_ne_eq_zero hΘ'_sinv hnd.1 _ (zDual_comp_ad_sVec j) hij p q
      rw [h0, zero_smul]; exact Submodule.zero_mem _
  have haaa : ∀ x y z : FlatLieIndex k₀ l₀ m,
      (match x with | Sum.inr (Sum.inr _) => False | _ => True) →
      (match y with | Sum.inr (Sum.inr _) => False | _ => True) →
      (match z with | Sum.inr (Sum.inr _) => False | _ => True) →
      pairWedge3 (coordDual k₀ l₀ m Λ x) (coordDual k₀ l₀ m Λ y) (coordDual k₀ l₀ m Λ z) Θ' •
      wedge3 (R := ℝ) (flatLieBasis k₀ l₀ m Λ x) (flatLieBasis k₀ l₀ m Λ y)
        (flatLieBasis k₀ l₀ m Λ z) ∈
        wedge3ZSubspace k₀ l₀ m Λ ⊔ zWedgeAreaSubspace k₀ l₀ m Λ := by
    intro x y z hx hy hz
    rcases x with r | j₁ | ⟨_, _⟩
    · rw [wedge3_term_swap_left, wedge3_term_swap_right, haas _ _ r hy hz, zero_smul]
      exact Submodule.zero_mem _
    · rcases y with r | j₂ | ⟨_, _⟩
      · rw [wedge3_term_swap_right, haas _ _ r hx hz, zero_smul]; exact Submodule.zero_mem _
      · rcases z with r | j₃ | ⟨_, _⟩
        · rw [haas _ _ r hx hy, zero_smul]; exact Submodule.zero_mem _
        · exact Submodule.mem_sup_left (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨j₁, j₂, j₃, rfl⟩))
        · exact False.elim hz
      · exact False.elim hy
    · exact False.elim hx
  have hauu : ∀ x : FlatLieIndex k₀ l₀ m, ∀ i₁ i₂ : Fin m, ∀ p q : Fin 2,
      (match x with | Sum.inr (Sum.inr _) => False | _ => True) →
      pairWedge3 (coordDual k₀ l₀ m Λ x) (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (i₁, p))))
        (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (i₂, q)))) Θ' •
      wedge3 (R := ℝ) (flatLieBasis k₀ l₀ m Λ x)
        (flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inr (i₁, p))))
        (flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inr (i₂, q)))) ∈
        wedge3ZSubspace k₀ l₀ m Λ ⊔ zWedgeAreaSubspace k₀ l₀ m Λ := by
    intro x i₁ i₂ p q hx
    rcases x with r | j | ⟨_, _⟩
    · rw [hsuu r i₁ i₂ p q, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.mem_sup_right (hzuu j i₁ i₂ p q)
    · exact False.elim hx
  rw [← wedge3_reconstruct Θ']
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦
    Submodule.sum_mem _ fun b _ ↦ Submodule.sum_mem _ fun c _ ↦ ?_)
  rcases isAOrU a with ha | ⟨i₁, p₁, rfl⟩ <;> rcases isAOrU b with hb | ⟨i₂, p₂, rfl⟩ <;>
    rcases isAOrU c with hc | ⟨i₃, p₃, rfl⟩
  · exact haaa _ _ _ ha hb hc
  · rw [haau _ _ _ _ ha hb, zero_smul]; exact Submodule.zero_mem _
  · rw [wedge3_term_swap_right, haau _ _ _ _ ha hc, zero_smul]; exact Submodule.zero_mem _
  · exact hauu _ _ _ _ _ ha
  · rw [wedge3_term_swap_left, wedge3_term_swap_right, haau _ _ _ _ hb hc, zero_smul]
    exact Submodule.zero_mem _
  · rw [wedge3_term_swap_left]; exact hauu _ _ _ _ _ hb
  · rw [wedge3_term_swap_right, wedge3_term_swap_left]; exact hauu _ _ _ _ _ hc
  · rw [pairWedge3_u_u_u_eq_zero hΘ'_sinv hΛ.2.1 hnd, zero_smul]; exact Submodule.zero_mem _

/-- **Proposition 2.6** (`prop:inv3`, `eq:inv3`): under `IsCharacteristicMatrix Λ` and
`IsV2Nondegenerate Λ`, `(⋀^3 g)^g = ⋀^3 z ⊔ (⊕_ℓ z ∧ ℝ ω_ℓ) ⊔ (⊕_ℓ s_ℓ ∧ ℝ ω_ℓ)`. -/
theorem prop_inv3_v2 (hΛ : IsCharacteristicMatrix Λ) (hnd : IsV2Nondegenerate Λ) :
    invariantWedge3 ℝ (FlatLieAlgebra k₀ l₀ m Λ) =
      wedge3ZSubspace k₀ l₀ m Λ ⊔ zWedgeAreaSubspace k₀ l₀ m Λ ⊔
        sEllWedgeAreaSubspace k₀ l₀ m Λ := by
  refine le_antisymm ?_ (sup_le (sup_le ?_ ?_) ?_)
  · intro Θ hΘ
    let v : Fin m → FlatLieAlgebra k₀ l₀ m Λ := fun ℓ ↦
      ∑ r : Fin k₀,
        pairWedge3 (sDual k₀ l₀ m Λ r) (dOddDual k₀ l₀ m Λ ℓ) (dEvenDual k₀ l₀ m Λ ℓ) Θ •
          sVec k₀ l₀ m Λ r
    have hv_mem : ∀ ℓ : Fin m, v ℓ ∈ sEllSubspace k₀ l₀ m Λ ℓ := fun ℓ ↦
      (mem_sEllSubspace_iff ℓ).mpr
        ⟨Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (sVec_mem_sSubspace r),
         fun ℓ' hne ↦ by
        simp only [v, map_sum, map_smul, weightFunctional_sVec, smul_eq_mul]
        have h0 := congrArg (pairWedge3 (dEvenDual k₀ l₀ m Λ ℓ')
            (dOddDual k₀ l₀ m Λ ℓ) (dEvenDual k₀ l₀ m Λ ℓ))
          ((mem_invariantWedge3_iff.mp hΘ) (dOdd k₀ l₀ m Λ ℓ'))
        have hne' : ℓ ≠ ℓ' := Ne.symm hne
        rw [pairWedge3_adWedge3, dEvenDual_comp_ad_dOdd, dOddDual_comp_ad_dOdd,
          dEvenDual_comp_ad_dOdd] at h0
        simp only [↓reduceIte, hne', pairWedge3_zero_mid, pairWedge3_zero_right, map_zero,
          add_zero] at h0
        rw [← neg_one_smul ℝ, pairWedge3_smul_left, pairWedge3_sum_left, neg_one_mul,
          neg_eq_zero] at h0
        exact (Finset.sum_congr rfl fun r _ ↦ by rw [pairWedge3_smul_left, mul_comm]).trans h0⟩
    let Θ_sω := ∑ ℓ : Fin m, wedge3 (R := ℝ) (v ℓ) (dOdd k₀ l₀ m Λ ℓ) (dEven k₀ l₀ m Λ ℓ)
    have hΘ_sω_mem : Θ_sω ∈ sEllWedgeAreaSubspace k₀ l₀ m Λ :=
      Submodule.sum_mem _ fun ℓ _ ↦ Submodule.subset_span ⟨ℓ, v ℓ, hv_mem ℓ, rfl⟩
    let Θ' := Θ - Θ_sω
    have hΘ'_inv : Θ' ∈ invariantWedge3 ℝ (FlatLieAlgebra k₀ l₀ m Λ) :=
      Submodule.sub_mem _ hΘ (Submodule.sum_mem _ fun ℓ _ ↦
        sEll_wedge_area_mem_invariantWedge3 ℓ (hv_mem ℓ))
    have hΘ'_sω0 : ∀ (r : Fin k₀) (ℓ : Fin m),
        pairWedge3 (sDual k₀ l₀ m Λ r) (dOddDual k₀ l₀ m Λ ℓ) (dEvenDual k₀ l₀ m Λ ℓ) Θ' = 0 := by
      intro r ℓ
      simp only [Θ', map_sub, Θ_sω, map_sum, pairWedge3_wedge3, sDual_apply, dOddDual_apply,
        dEvenDual_apply, dOdd_apply, dEven_apply, Sum.inr.injEq, Prod.mk.injEq, Fin.zero_ne_one,
        Fin.zero_ne_one.symm, and_false, and_true, ↓reduceIte, mul_zero, sub_zero]
      have hcoord : ∀ x : Fin m, v x (Sum.inl r) =
          pairWedge3 (sDual k₀ l₀ m Λ r) (dOddDual k₀ l₀ m Λ x) (dEvenDual k₀ l₀ m Λ x) Θ :=
        fun x ↦ by
          change sDual k₀ l₀ m Λ r (v x) = _
          simp only [v, map_sum, map_smul, sDual_apply, sVec_apply, Sum.inl.injEq, smul_eq_mul,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hcoord]; rw [Finset.sum_eq_single ℓ]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ ℓ) h
    have hΘ'_mem := prop_inv3_v2_rem_mem hΛ hnd hΘ'_inv hΘ'_sω0
    rw [show Θ = Θ' + Θ_sω by simp [Θ']]
    exact Submodule.add_mem_sup hΘ'_mem hΘ_sω_mem
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨i, j, k, rfl⟩
    rw [SetLike.mem_coe, mem_invariantWedge3_iff]; intro x
    rw [adWedge3_wedge3, bracket_zVec_right, bracket_zVec_right, bracket_zVec_right]
    simp [wedge3_zero_left, wedge3_zero_mid, wedge3_zero_right]
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨j, ℓ, rfl⟩
    rw [SetLike.mem_coe, adWedge3_basis_iff]
    refine ⟨fun i ↦ adWedge3_sVec_area i (zVec k₀ l₀ m Λ j) (zVec_mem_aSubspace j) ℓ,
      fun k ↦ by
        rw [adWedge3_wedge3, bracket_zVec_right, bracket_dOdd_dOdd, bracket_dOdd_dEven]
        simp [wedge3_zero_left, wedge3_zero_mid, wedge3_zero_right],
      fun k ↦ by
        have hdo : ⁅dEven k₀ l₀ m Λ k, dOdd k₀ l₀ m Λ ℓ⁆ = 0 := by
          rw [← lie_skew, bracket_dOdd_dEven, neg_zero]
        rw [adWedge3_wedge3, bracket_zVec_right, hdo, bracket_dEven_dEven]
        simp [wedge3_zero_left, wedge3_zero_mid, wedge3_zero_right]⟩
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨ℓ, s, hs, rfl⟩
    exact sEll_wedge_area_mem_invariantWedge3 ℓ hs

end TrivectorInvariants

/-! ### 6. Non-Vacuity Witness and Sharpness Counterexample for (H1) -/

section Witnesses

/-- Concrete non-vacuity witness showing that `IsCharacteristicMatrix`, `IsV2Nondegenerate`, and
`IsStrictlyNonresonant` are jointly satisfiable (`k₀ = 1, l₀ = 1, m = 3, Λ = !![1; 3; 10]`). -/
theorem exists_v2_nondegenerate_flat_lie_algebra :
    ∃ (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ),
      0 < k₀ ∧ 0 < l₀ ∧ 3 ≤ m ∧
        IsCharacteristicMatrix Λ ∧ IsV2Nondegenerate Λ ∧ IsStrictlyNonresonant Λ := by
  let Λ : Matrix (Fin 3) (Fin 1) ℝ := !![(1 : ℝ); 3; 10]
  have hchar : IsCharacteristicMatrix Λ :=
    ⟨by omega,
     fun j h0 ↦ by have hj := congrFun h0 0; fin_cases j <;> simp [Λ] at hj,
     Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
       fin_cases i; simpa [Λ] using congrFun hg 0,
     Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
       fin_cases i; simpa [Λ] using congrFun hg 0⟩
  have hnd : IsV2Nondegenerate Λ :=
    ⟨fun i j hij ε hε heq ↦ by
       have h0 := congrFun heq 0
       fin_cases i <;> fin_cases j <;> rcases hε with rfl | rfl <;>
         simp_all [Λ, Matrix.of_apply] <;> norm_num at h0,
     fun i j k hij hik hjk a b ha hb heq ↦ by
       have h0 := congrFun heq 0
       fin_cases i <;> fin_cases j <;> fin_cases k <;>
         rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
         simp_all [Λ, Matrix.of_apply] <;> norm_num at h0⟩
  have hsr : IsStrictlyNonresonant Λ :=
    ⟨hnd, fun i j hij ε hε heq ↦ by
      have h0 := congrFun heq 0
      fin_cases i <;> fin_cases j <;> rcases hε with rfl | rfl <;>
        simp_all [Λ, Matrix.of_apply] <;> norm_num at h0⟩
  exact ⟨1, 1, 3, Λ, by omega, by omega, by omega, hchar, hnd, hsr⟩

/-- Sharpness counterexample for `(eq:s-inv-3)` under `(H1)` alone: for `k₀ = 1, l₀ = 0, m = 3`
and `Λ = !![1; 2; 3]` (`λ₁ + λ₂ = λ₃`), there exists a nonzero `s`-invariant (and `g`-invariant)
trivector in `⋀^3 u` outside `⋀^3 a ⊔ (⊕_ℓ a ∧ ℝ ω_ℓ)`. -/
theorem eq_s_inv_3_counterexample_of_H1 :
    let Λ : Matrix (Fin 3) (Fin 1) ℝ := !![1; 2; 3]
    IsCharacteristicMatrix Λ ∧
    IsMultiplicityFreeWeights Λ ∧
    ∃ Θ : ⋀[ℝ]^3 (FlatLieAlgebra 1 0 3 Λ),
      Θ ≠ 0 ∧
      Θ ∈ wedge3USubspace 1 0 3 Λ ∧
      Θ ∈ sInvariantWedge3 1 0 3 Λ ∧
      Θ ∈ invariantWedge3 ℝ (FlatLieAlgebra 1 0 3 Λ) ∧
      Θ ∉ wedge3ASubspace 1 0 3 Λ ⊔ aWedgeAreaSubspace 1 0 3 Λ := by
  intro Λ
  have hchar : IsCharacteristicMatrix Λ :=
    ⟨by omega,
     fun j h0 ↦ by have hj := congrFun h0 0; fin_cases j <;> simp [Λ] at hj,
     Fintype.linearIndependent_iff.mpr fun g hg i ↦ by fin_cases i; simpa [Λ] using congrFun hg 0,
     Fintype.linearIndependent_iff.mpr fun g hg i ↦ by fin_cases i; simpa [Λ] using congrFun hg 0⟩
  have hmf : IsMultiplicityFreeWeights Λ := fun i j hij ε hε heq ↦ by
    have h0 := congrFun heq 0
    fin_cases i <;> fin_cases j <;> rcases hε with rfl | rfl <;>
      simp_all [Λ, Matrix.of_apply] <;> norm_num at h0
  let O := dOdd 1 0 3 Λ; let E := dEven 1 0 3 Λ
  let Θ : ⋀[ℝ]^3 (FlatLieAlgebra 1 0 3 Λ) :=
    wedge3 (R := ℝ) (O 0) (O 1) (O 2) - wedge3 (R := ℝ) (E 0) (E 1) (O 2) +
    wedge3 (R := ℝ) (E 0) (O 1) (E 2) + wedge3 (R := ℝ) (O 0) (E 1) (E 2)
  have hpair : pairWedge3 (dOddDual 1 0 3 Λ 0) (dOddDual 1 0 3 Λ 1) (dOddDual 1 0 3 Λ 2) Θ = 1 := by
    simp [Θ, O, E, pairWedge3_wedge3]
  have hne : Θ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hpair; norm_num at hpair
  have hu : Θ ∈ wedge3USubspace 1 0 3 Λ :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.subset_span ⟨_, dOdd_mem_uSubspace 0, _, dOdd_mem_uSubspace 1,
        _, dOdd_mem_uSubspace 2, rfl⟩)
      (Submodule.subset_span ⟨_, dEven_mem_uSubspace 0, _, dEven_mem_uSubspace 1,
        _, dOdd_mem_uSubspace 2, rfl⟩))
      (Submodule.subset_span ⟨_, dEven_mem_uSubspace 0, _, dOdd_mem_uSubspace 1,
        _, dEven_mem_uSubspace 2, rfl⟩))
      (Submodule.subset_span ⟨_, dOdd_mem_uSubspace 0, _, dEven_mem_uSubspace 1,
        _, dEven_mem_uSubspace 2, rfl⟩)
  have hsinv : Θ ∈ sInvariantWedge3 1 0 3 Λ := fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [Θ, O, E, map_add, map_sub, adWedge3_wedge3, bracket_sVec_dOdd, bracket_sVec_dEven,
      wedge3_smul_left, wedge3_smul_mid, wedge3_smul_right]
    rw [show Λ 0 0 = 1 by simp [Λ], show Λ 1 0 = 2 by simp [Λ], show Λ 2 0 = 3 by simp [Λ]]
    module
  have hginv : Θ ∈ invariantWedge3 ℝ (FlatLieAlgebra 1 0 3 Λ) := by
    rw [adWedge3_basis_iff]
    refine ⟨hsinv, fun ℓ ↦ by
      simp [Θ, O, E, adWedge3_wedge3, wedge3_zero_left, wedge3_zero_mid, wedge3_zero_right],
      fun ℓ ↦ by
        have hdo : ∀ k : Fin 3, ⁅dEven 1 0 3 Λ ℓ, dOdd 1 0 3 Λ k⁆ = 0 := fun k ↦ by
          rw [← lie_skew, bracket_dOdd_dEven, neg_zero]
        simp [Θ, O, E, adWedge3_wedge3, hdo, wedge3_zero_left, wedge3_zero_mid,
          wedge3_zero_right]⟩
  have hnotmem : Θ ∉ wedge3ASubspace 1 0 3 Λ ⊔ aWedgeAreaSubspace 1 0 3 Λ := by
    intro hmem
    have ha0 : ∀ y ∈ aSubspace 1 0 3 Λ, ∀ k : Fin 3, dOddDual 1 0 3 Λ k y = 0 := fun y hy k ↦ by
      rw [mem_aSubspace_iff, Submodule.mem_sup] at hy
      rcases hy with ⟨s, hs, z, hz, rfl⟩; rw [map_add]
      have hs0 : dOddDual 1 0 3 Λ k s = 0 :=
        Submodule.span_induction (by rintro _ ⟨i, rfl⟩; simp) (by rw [map_zero])
          (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
          (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hs
      have hz0 : dOddDual 1 0 3 Λ k z = 0 :=
        Submodule.span_induction (by rintro _ ⟨j, rfl⟩; simp) (by rw [map_zero])
          (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
          (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hz
      rw [hs0, hz0, add_zero]
    rw [Submodule.mem_sup] at hmem; rcases hmem with ⟨x₁, hx₁, x₂, hx₂, hx⟩
    have h1 : pairWedge3 (dOddDual 1 0 3 Λ 0) (dOddDual 1 0 3 Λ 1) (dOddDual 1 0 3 Λ 2) x₁ = 0 :=
      Submodule.span_induction (by
          rintro _ ⟨u, hu, v, hv, w, hw, rfl⟩
          simp [pairWedge3_wedge3, ha0 u hu, ha0 v hv, ha0 w hw]) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hx₁
    have h2 : pairWedge3 (dOddDual 1 0 3 Λ 0) (dOddDual 1 0 3 Λ 1) (dOddDual 1 0 3 Λ 2) x₂ = 0 :=
      Submodule.span_induction (by rintro _ ⟨a, ha, ℓ, rfl⟩; simp [pairWedge3_wedge3, ha0 a ha])
        (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hx₂
    rw [← hx, map_add, h1, h2, add_zero] at hpair; norm_num at hpair
  exact ⟨hchar, hmf, Θ, hne, hu, hsinv, hginv, hnotmem⟩

end Witnesses

end Papers.arxiv_2310_12966
