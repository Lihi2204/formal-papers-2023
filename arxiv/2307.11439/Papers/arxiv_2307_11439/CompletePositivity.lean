module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2307_11439.PermCondExp

import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Complete Positivity of $\mathcal{E}_N$

Complete positivity of the finite-$N$ conditional expectation $\mathcal{E}_N$ both in matrix
form (`posSemidef_map_condExpMat`, `posSemidef_map_condExpN`) and in group-algebra coefficient
form (`condExpCoeff_completelyPositive_diag`).

## Main declarations

- `posSemidef_map_condExpMat`: complete positivity of the deterministic map `condExpMat`.
- `posSemidef_map_condExpN`: complete positivity of the expectation `condExpN`.
- `condExpCoeff_completelyPositive_diag`: complete positivity in the $\mathbb{C}[\mathfrak{S}_k]$
  formulation.

## Source correspondence

Formalizes Lemma `\label{lem:EN-cp}` of `arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2307_11439

section CompletePositivity

private lemma sum_perm_orbit_avg {N k : ℕ} (Z : (Fin k → Fin N) → (Fin k → Fin N) → ℂ) :
    (Nat.card (Equiv.Perm (Fin k)) : ℂ) *
        ∑ η : Equiv.Perm (Fin k), ∑ r, ∑ a, Z r a * star (Z (r ∘ ⇑η) (a ∘ ⇑η)) =
      ∑ r, ∑ a, (∑ η : Equiv.Perm (Fin k), Z (r ∘ ⇑η) (a ∘ ⇑η)) *
        star (∑ η : Equiv.Perm (Fin k), Z (r ∘ ⇑η) (a ∘ ⇑η)) := by
  let F : (Fin k → Fin N) → (Fin k → Fin N) → Equiv.Perm (Fin k) → Equiv.Perm (Fin k) → ℂ :=
    fun r a η₁ η₂ ↦ Z (r ∘ ⇑η₁) (a ∘ ⇑η₁) * star (Z (r ∘ ⇑η₂) (a ∘ ⇑η₂))
  have hexp : ∀ r a, (∑ η : Equiv.Perm (Fin k), Z (r ∘ ⇑η) (a ∘ ⇑η)) *
        star (∑ η : Equiv.Perm (Fin k), Z (r ∘ ⇑η) (a ∘ ⇑η)) =
      ∑ η₁, ∑ η₂, F r a η₁ η₂ := fun r a ↦ by
    rw [star_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  have hreord : (∑ r, ∑ a, ∑ η₁, ∑ η₂, F r a η₁ η₂) = ∑ η₁, ∑ η₂, ∑ r, ∑ a, F r a η₁ η₂ := by
    have h1 : (∑ r, ∑ a, ∑ η₁, ∑ η₂, F r a η₁ η₂) =
        ∑ p : (Fin k → Fin N) × (Fin k → Fin N),
          ∑ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k), F p.1 p.2 q.1 q.2 := by
      simp only [Fintype.sum_prod_type]
    have h2 : (∑ η₁, ∑ η₂, ∑ r, ∑ a, F r a η₁ η₂) =
        ∑ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ∑ p : (Fin k → Fin N) × (Fin k → Fin N), F p.1 p.2 q.1 q.2 := by
      simp only [Fintype.sum_prod_type]
    rw [h1, h2, Finset.sum_comm]
  rw [hreord]
  have hfix : ∀ η₁ : Equiv.Perm (Fin k), (∑ η₂, ∑ r, ∑ a, F r a η₁ η₂) =
      ∑ η : Equiv.Perm (Fin k), ∑ r, ∑ a, Z r a * star (Z (r ∘ ⇑η) (a ∘ ⇑η)) := fun η₁ ↦ by
    let eR : (Fin k → Fin N) ≃ (Fin k → Fin N) :=
      { toFun u := u ∘ ⇑η₁, invFun u := u ∘ ⇑η₁⁻¹,
        left_inv u := by funext x; simp, right_inv u := by funext x; simp }
    refine Fintype.sum_equiv (Equiv.mulLeft η₁⁻¹) _ _ fun η₂ ↦
      Fintype.sum_equiv eR _ _ fun r ↦ Fintype.sum_equiv eR _ _ fun a ↦ ?_
    have hc : ∀ u : Fin k → Fin N, (eR u) ∘ ⇑(η₁⁻¹ * η₂) = u ∘ ⇑η₂ := fun u ↦ by
      funext x; simp [eR]
    change Z (r ∘ ⇑η₁) (a ∘ ⇑η₁) * star (Z (r ∘ ⇑η₂) (a ∘ ⇑η₂)) =
      Z (eR r) (eR a) * star (Z ((eR r) ∘ ⇑(η₁⁻¹ * η₂)) ((eR a) ∘ ⇑(η₁⁻¹ * η₂)))
    rw [hc r, hc a]; rfl
  simp_rw [hfix, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

private lemma condExpMat_rankOne_quadForm_nonneg (N k p : ℕ)
    (v w : Fin p × (Fin k → Fin N) → ℂ) :
    (0 : ℂ) ≤ ∑ u : Fin p × (Fin k → Fin N), ∑ u' : Fin p × (Fin k → Fin N),
      star (w u) *
        condExpMat N k (Matrix.of fun r s ↦ v (u.1, r) * star (v (u'.1, s))) u.2 u'.2 * w u' := by
  classical
  let Z : (Fin k → Fin N) → (Fin k → Fin N) → ℂ := fun r a ↦
    ∑ i : Fin p, v (i, r) * star (w (i, a))
  have htr : ∀ (i j : Fin p) (η : Equiv.Perm (Fin k)),
      normTrace N k ((Matrix.of fun r s ↦ v (i, r) * star (v (j, s))) * (permMatrix N k η)ᴴ) =
        ((N : ℂ) ^ k)⁻¹ * ∑ r : Fin k → Fin N, v (i, r) * star (v (j, r ∘ ⇑η)) := fun i j η ↦ by
    rw [normTrace_def, permMatrix_conjTranspose, Matrix.trace]; congr 1
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, permMatrix_apply]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_eq_single (r ∘ ⇑η)
      (fun s _ hs ↦ by rw [ite_eq_right (fun h ↦ hs (by funext x; simpa using congr_fun h (η x))),
        mul_zero]) (by simp) |>.trans (by
      rw [ite_eq_left (by funext x; simp : (r ∘ ⇑η) ∘ ⇑η⁻¹ = r), mul_one])
  have hquad : (∑ u : Fin p × (Fin k → Fin N), ∑ u' : Fin p × (Fin k → Fin N),
      star (w u) *
        condExpMat N k (Matrix.of fun r s ↦ v (u.1, r) * star (v (u'.1, s))) u.2 u'.2 * w u') =
      ((N : ℂ) ^ k)⁻¹ * ∑ η : Equiv.Perm (Fin k),
        ∑ r, ∑ a, Z r a * star (Z (r ∘ ⇑η) (a ∘ ⇑η)) := by
    calc (∑ u : Fin p × (Fin k → Fin N), ∑ u' : Fin p × (Fin k → Fin N),
            star (w u) *
              condExpMat N k (Matrix.of fun r s ↦ v (u.1, r) * star (v (u'.1, s))) u.2 u'.2 *
              w u')
        = ∑ u : Fin p × (Fin k → Fin N), ∑ u' : Fin p × (Fin k → Fin N),
            ∑ η : Equiv.Perm (Fin k), star (w u) *
              (normTrace N k ((Matrix.of fun r s ↦ v (u.1, r) * star (v (u'.1, s))) *
                  (permMatrix N k η)ᴴ) * permMatrix N k η u.2 u'.2) * w u' := by
            simp only [condExpMat_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              Finset.mul_sum, Finset.sum_mul]
      _ = ∑ η : Equiv.Perm (Fin k), ∑ u : Fin p × (Fin k → Fin N),
            ∑ u' : Fin p × (Fin k → Fin N), star (w u) *
              (normTrace N k ((Matrix.of fun r s ↦ v (u.1, r) * star (v (u'.1, s))) *
                  (permMatrix N k η)ᴴ) * permMatrix N k η u.2 u'.2) * w u' := by
            simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin p × (Fin k → Fin N))))
              (t := (Finset.univ : Finset (Equiv.Perm (Fin k))))]
      _ = ∑ η : Equiv.Perm (Fin k), ∑ r, ∑ a,
            ((N : ℂ) ^ k)⁻¹ * (Z r a * star (Z (r ∘ ⇑η) (a ∘ ⇑η))) := by
            refine Finset.sum_congr rfl fun η _ ↦ ?_
            simp only [Fintype.sum_prod_type, htr, permMatrix_apply, mul_ite, mul_one, mul_zero,
              Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
              Finset.sum_mul]
            have hterm : ∀ i a j r,
                star (w (i, a)) * (((N : ℂ) ^ k)⁻¹ * (v (i, r) * star (v (j, r ∘ ⇑η)))) *
                  w (j, a ∘ ⇑η) =
                  ((N : ℂ) ^ k)⁻¹ *
                    ((v (i, r) * star (w (i, a))) *
                      star (v (j, r ∘ ⇑η) * star (w (j, a ∘ ⇑η)))) := fun i a j r ↦ by
              rw [star_mul, star_star]; ring
            simp_rw [hterm]
            calc (∑ i : Fin p, ∑ a : Fin k → Fin N, ∑ j : Fin p, ∑ r : Fin k → Fin N,
                    ((N : ℂ) ^ k)⁻¹ *
                      ((v (i, r) * star (w (i, a))) *
                        star (v (j, r ∘ ⇑η) * star (w (j, a ∘ ⇑η)))))
                = ∑ q₁ : Fin p × (Fin k → Fin N), ∑ q₂ : Fin p × (Fin k → Fin N),
                    ((N : ℂ) ^ k)⁻¹ *
                      ((v (q₁.1, q₂.2) * star (w (q₁.1, q₁.2))) *
                        star (v (q₂.1, q₂.2 ∘ ⇑η) * star (w (q₂.1, q₁.2 ∘ ⇑η)))) := by
                    simp only [Fintype.sum_prod_type]
              _ = ∑ q₂ : Fin p × (Fin k → Fin N), ∑ q₁ : Fin p × (Fin k → Fin N),
                    ((N : ℂ) ^ k)⁻¹ *
                      ((v (q₁.1, q₂.2) * star (w (q₁.1, q₁.2))) *
                        star (v (q₂.1, q₂.2 ∘ ⇑η) * star (w (q₂.1, q₁.2 ∘ ⇑η)))) :=
                    Finset.sum_comm
              _ = ∑ j : Fin p, ∑ r : Fin k → Fin N, ∑ i : Fin p, ∑ a : Fin k → Fin N,
                    ((N : ℂ) ^ k)⁻¹ *
                      ((v (i, r) * star (w (i, a))) *
                        star (v (j, r ∘ ⇑η) * star (w (j, a ∘ ⇑η)))) := by
                    simp only [Fintype.sum_prod_type]
              _ = ∑ r : Fin k → Fin N, ∑ a : Fin k → Fin N, ((N : ℂ) ^ k)⁻¹ *
                    ((∑ i : Fin p, v (i, r) * star (w (i, a))) *
                      star (∑ j : Fin p, v (j, r ∘ ⇑η) * star (w (j, a ∘ ⇑η)))) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun r _ ↦ ?_
                    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin p)))
                      (t := (Finset.univ : Finset (Fin k → Fin N)))]
                    refine Finset.sum_congr rfl fun a _ ↦ ?_
                    simp_rw [← Finset.mul_sum]; congr 1
                    simp only [Finset.sum_mul, star_sum, Finset.mul_sum]
              _ = ∑ r, ∑ a, ((N : ℂ) ^ k)⁻¹ * (Z r a * star (Z (r ∘ ⇑η) (a ∘ ⇑η))) := rfl
      _ = ((N : ℂ) ^ k)⁻¹ * ∑ η : Equiv.Perm (Fin k),
            ∑ r, ∑ a, Z r a * star (Z (r ∘ ⇑η) (a ∘ ⇑η)) := by
            simp_rw [← Finset.mul_sum]
  have hfac : (Nat.card (Equiv.Perm (Fin k)) : ℂ) ≠ 0 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  rw [hquad, show (∑ η : Equiv.Perm (Fin k), ∑ r, ∑ a, Z r a * star (Z (r ∘ ⇑η) (a ∘ ⇑η))) =
      ((Nat.card (Equiv.Perm (Fin k)) : ℂ))⁻¹ *
        ∑ r, ∑ a, (∑ η : Equiv.Perm (Fin k), Z (r ∘ ⇑η) (a ∘ ⇑η)) *
          star (∑ η : Equiv.Perm (Fin k), Z (r ∘ ⇑η) (a ∘ ⇑η)) by
    rw [← sum_perm_orbit_avg Z, inv_mul_cancel_left₀ hfac]]
  have hnonneg : ∀ r a, (0 : ℂ) ≤ (∑ η : Equiv.Perm (Fin k), Z (r ∘ ⇑η) (a ∘ ⇑η)) *
      star (∑ η : Equiv.Perm (Fin k), Z (r ∘ ⇑η) (a ∘ ⇑η)) := fun _ _ ↦ by
    rw [Complex.star_def, Complex.mul_conj']; norm_cast; positivity
  have hN : (0 : ℂ) ≤ ((N : ℂ) ^ k)⁻¹ := by
    rw [show ((N : ℂ) ^ k)⁻¹ = ((((N : ℝ) ^ k)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.le_def]
    exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; positivity, rfl⟩
  have hG : (0 : ℂ) ≤ (Nat.card (Equiv.Perm (Fin k)) : ℂ)⁻¹ := by
    rw [show (Nat.card (Equiv.Perm (Fin k)) : ℂ)⁻¹ =
      (((Nat.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.le_def]
    exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; positivity, rfl⟩
  exact mul_nonneg hN (mul_nonneg hG (Finset.sum_nonneg fun r _ ↦
    Finset.sum_nonneg fun a _ ↦ hnonneg r a))

/-- Complete positivity of the deterministic map `condExpMat`: for any `p : ℕ` and any positive
semidefinite block matrix `X` on `Fin p × (Fin k → Fin N)`, applying `condExpMat N k` to each
block preserves positive semidefiniteness. -/
theorem posSemidef_map_condExpMat (N k p : ℕ)
    {X : Matrix (Fin p × (Fin k → Fin N)) (Fin p × (Fin k → Fin N)) ℂ}
    (hX : X.PosSemidef) :
    (Matrix.of fun (i, a) (j, b) ↦
      condExpMat N k (Matrix.of fun r s ↦ X (i, r) (j, s)) a b).PosSemidef := by
  classical
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  let E : Matrix (Fin p × (Fin k → Fin N)) (Fin p × (Fin k → Fin N)) ℂ :=
    Matrix.of fun (i, a) (j, b) ↦ condExpMat N k (Matrix.of fun r s ↦ X (i, r) (j, s)) a b
  have hherm : E.IsHermitian := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [E, Matrix.conjTranspose_apply, Matrix.of_apply, condExpMat_def,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum, star_mul']
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun η ↦ ?_
    have hpm : star (permMatrix N k η b a) = permMatrix N k η⁻¹ a b := by
      rw [← permMatrix_conjTranspose, Matrix.conjTranspose_apply]
    have hblock :
        (Matrix.of fun r s ↦ X (i, r) (j, s)) = (Matrix.of fun r s ↦ X (j, r) (i, s))ᴴ := by
      ext r s; simpa using (congrFun (congrFun hX.1.eq (i, r)) (j, s)).symm
    have htr : star (normTrace N k ((Matrix.of fun r s ↦ X (j, r) (i, s)) * (permMatrix N k η)ᴴ)) =
        normTrace N k ((Matrix.of fun r s ↦ X (i, r) (j, s)) * (permMatrix N k η⁻¹)ᴴ) := by
      rw [normTrace_def, star_mul', star_inv₀, star_pow, star_natCast,
        ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ← hblock, ← permMatrix_conjTranspose, ← normTrace_def, normTrace_mul_comm]
      simp [permMatrix_conjTranspose]
    simpa [Equiv.inv_apply, mul_comm] using congrArg₂ (· * ·) htr hpm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  have hXentry : ∀ i j r s, X (i, r) (j, s) =
      ∑ t : Fin m, v t (i, r) * star (v t (j, s)) := fun i j r s ↦ by
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using congrFun (congrFun hv (i, r)) (j, s)
  have hdecomp : ∀ u u' : Fin p × (Fin k → Fin N), E u u' = ∑ t : Fin m,
      condExpMat N k (Matrix.of fun r s ↦ v t (u.1, r) * star (v t (u'.1, s))) u.2 u'.2 := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    simp only [E, Matrix.of_apply, condExpMat_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [← Finset.sum_mul]; congr 1
    have hlin : (Matrix.of fun r s ↦ X (i, r) (j, s)) =
        ∑ t : Fin m, Matrix.of fun r s ↦ v t (i, r) * star (v t (j, s)) := by
      ext r s; simp [hXentry, Matrix.sum_apply]
    rw [hlin, Finset.sum_mul, normTrace_def, Matrix.trace_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [normTrace_def]
  have hquad : star x ⬝ᵥ (E *ᵥ x) = ∑ t : Fin m, ∑ u, ∑ u', star (x u) *
      condExpMat N k (Matrix.of fun r s ↦ v t (u.1, r) * star (v t (u'.1, s))) u.2 u'.2 * x u' := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hdecomp, Finset.mul_sum, Finset.sum_mul]
    rw [← Fintype.sum_prod_type', Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]; exact Finset.sum_nonneg fun t _ ↦ condExpMat_rankOne_quadForm_nonneg N k p (v t) x

/-- Complete positivity of the finite-$N$ conditional expectation `condExpN`: for any `p : ℕ`
and any matrix-valued random variable `X` that is almost surely positive semidefinite and
entrywise integrable, blockwise application of `condExpN` is positive semidefinite. -/
theorem posSemidef_map_condExpN {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N k p : ℕ) (X : Ω → Matrix (Fin p × (Fin k → Fin N)) (Fin p × (Fin k → Fin N)) ℂ)
    (hX_psd : ∀ᵐ ω ∂μ, (X ω).PosSemidef)
    (hX_int : ∀ i j a b, Integrable (fun ω ↦ X ω (i, a) (j, b)) μ) :
    (Matrix.of fun (i, a) (j, b) ↦
      condExpN μ N k (fun ω ↦ Matrix.of fun r s ↦ X ω (i, r) (j, s)) a b).PosSemidef := by
  classical
  let E : Matrix (Fin p × (Fin k → Fin N)) (Fin p × (Fin k → Fin N)) ℂ :=
    Matrix.of fun (i, a) (j, b) ↦ condExpN μ N k (fun ω ↦ Matrix.of fun r s ↦ X ω (i, r) (j, s)) a b
  let Eω : Ω → Matrix (Fin p × (Fin k → Fin N)) (Fin p × (Fin k → Fin N)) ℂ := fun ω ↦
    Matrix.of fun (i, a) (j, b) ↦ condExpMat N k (Matrix.of fun r s ↦ X ω (i, r) (j, s)) a b
  have hEω_int : ∀ u v, Integrable (fun ω ↦ Eω ω u v) μ := fun ⟨i, a⟩ ⟨j, b⟩ ↦ by
    simp only [Eω, Matrix.of_apply, condExpMat_def, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    exact integrable_finsetSum _ fun η _ ↦
      (integrable_normTrace_mul_const (fun r s ↦ hX_int i j r s) _).mul_const _
  have hE_eq : ∀ u v, E u v = ∫ ω, Eω ω u v ∂μ := fun ⟨i, a⟩ ⟨j, b⟩ ↦ by
    simp only [E, Eω, Matrix.of_apply, condExpN_def, condExpMat_def, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, phiN_def]
    rw [integral_finsetSum (μ := μ) (Finset.univ : Finset (Equiv.Perm (Fin k)))
      (f := fun η ω ↦ normTrace N k ((Matrix.of fun r s ↦ X ω (i, r) (j, s)) *
          (permMatrix N k η)ᴴ) * permMatrix N k η a b)
      fun η _ ↦ (integrable_normTrace_mul_const (fun r s ↦ hX_int i j r s) _).mul_const _]
    exact Finset.sum_congr rfl fun η _ ↦ (integral_mul_const _ _).symm
  have hpsd_ae : ∀ᵐ ω ∂μ, (Eω ω).PosSemidef :=
    hX_psd.mono fun ω hω ↦ posSemidef_map_condExpMat N k p hω
  have hherm : E.IsHermitian := by
    ext u v; simp only [Matrix.conjTranspose_apply, hE_eq, Complex.star_def, ← integral_conj]
    exact integral_congr_ae (hpsd_ae.mono fun ω hω ↦ congrFun (congrFun hω.1.eq u) v)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  have hquad_eq : star x ⬝ᵥ (E *ᵥ x) = ∫ ω, star x ⬝ᵥ (Eω ω *ᵥ x) ∂μ := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hE_eq]
    have hmul : ∀ u, (star (x u) * ∑ v, (∫ ω, Eω ω u v ∂μ) * x v) =
        ∫ ω, star (x u) * ∑ v, Eω ω u v * x v ∂μ := fun u ↦ by
      have hsum : (∑ v, (∫ ω, Eω ω u v ∂μ) * x v) = ∫ ω, ∑ v, Eω ω u v * x v ∂μ := by
        rw [integral_finsetSum _ fun v _ ↦ (hEω_int u v).mul_const _]
        exact Finset.sum_congr rfl fun v _ ↦ (integral_mul_const (x v) (fun ω ↦ Eω ω u v)).symm
      rw [hsum, ← integral_const_mul]
    simp_rw [hmul]
    exact (integral_finsetSum _ fun u _ ↦
      (integrable_finsetSum _ fun v _ ↦ (hEω_int u v).mul_const _).const_mul _).symm
  rw [hquad_eq, Complex.le_def]
  have hnonneg : ∀ᵐ ω ∂μ, (0 : ℂ) ≤ star x ⬝ᵥ (Eω ω *ᵥ x) :=
    hpsd_ae.mono fun ω hω ↦ hω.dotProduct_mulVec_nonneg x
  have hint_q : Integrable (fun ω ↦ star x ⬝ᵥ (Eω ω *ᵥ x)) μ :=
    integrable_finsetSum _ fun u _ ↦
      (integrable_finsetSum _ fun v _ ↦ (hEω_int u v).mul_const _).const_mul _
  refine ⟨?_, ?_⟩
  · rw [← RCLike.re_eq_complex_re, ← integral_re hint_q]
    exact integral_nonneg_of_ae (hnonneg.mono fun ω hω ↦ (Complex.le_def.mp hω).1)
  · change (0 : ℝ) = (∫ ω, star x ⬝ᵥ (Eω ω *ᵥ x) ∂μ).im
    rw [← RCLike.im_eq_complex_im, ← integral_im hint_q]
    exact (integral_eq_zero_of_ae (hnonneg.mono fun ω hω ↦ (Complex.le_def.mp hω).2.symm)).symm


/-- Complete positivity of `condExpCoeff` in the group algebra formulation: for any `p : ℕ`,
random matrices `A i`, and coefficients `c i : MonoidAlgebra ℂ (Equiv.Perm (Fin k))`, the
identity coefficient of `∑ i j, c i * condExpCoeff μ N k (A i * (A j)ᴴ) * star (c j)` is
real and nonnegative. -/
theorem condExpCoeff_completelyPositive_diag {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N k p : ℕ) (A : Fin p → Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (hA_int : ∀ i j r s, Integrable (fun ω ↦ (A i ω * (A j ω)ᴴ) r s) μ)
    (c : Fin p → MonoidAlgebra ℂ (Equiv.Perm (Fin k))) :
    let groupAlgStar := fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin k)) ↦
      x.coeff.sum fun η z ↦ MonoidAlgebra.single η⁻¹ (star z)
    let val := (∑ i : Fin p, ∑ j : Fin p,
      c i * condExpCoeff μ N k (fun ω ↦ A i ω * (A j ω)ᴴ) * groupAlgStar (c j)).coeff 1
    0 ≤ val.re ∧ val.im = 0 := by
  classical
  intro groupAlgStar val
  let S : Ω → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ := fun ω ↦
    ∑ q : Fin p × Equiv.Perm (Fin k), ((c q.1).coeff q.2) • (permMatrix N k q.2 * A q.1 ω)
  have hcoeff_star : ∀ (x : MonoidAlgebra ℂ (Equiv.Perm (Fin k))) (τ : Equiv.Perm (Fin k)),
      (groupAlgStar x).coeff τ = star (x.coeff τ⁻¹) := fun x τ ↦ by
    simp only [groupAlgStar, Finsupp.sum, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
      Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single τ⁻¹ (fun η _ hη ↦ by simp [inv_eq_iff_eq_inv, hη])
      (fun h ↦ by simp [Finsupp.notMem_support_iff.mp h])]; simp
  have hexp_alg : ∀ x : MonoidAlgebra ℂ (Equiv.Perm (Fin k)),
      x = ∑ η : Equiv.Perm (Fin k), MonoidAlgebra.single η (x.coeff η) := fun x ↦ by
    apply MonoidAlgebra.coeff_injective; ext τ
    simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
  let T : (Fin p × Equiv.Perm (Fin k)) × (Fin p × Equiv.Perm (Fin k)) → Ω → ℂ := fun ⟨q₁, q₂⟩ ω ↦
    ((c q₁.1).coeff q₁.2 * star ((c q₂.1).coeff q₂.2)) *
      normTrace N k (permMatrix N k q₁.2 * (A q₁.1 ω * (A q₂.1 ω)ᴴ) * (permMatrix N k q₂.2)ᴴ)
  have hint_T : ∀ z, Integrable (T z) μ := fun ⟨⟨i, η₁⟩, ⟨j, η₂⟩⟩ ↦
    (integrable_normTrace_mul_const
      (integrable_const_mul_matrix (permMatrix N k η₁) (hA_int i j)) _).const_mul _
  have hcoeff1 : val = ∑ z, ∫ ω, T z ω ∂μ := by
    simp only [Fintype.sum_prod_type, T, integral_const_mul]
    dsimp only [val]; simp_rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, condExpCoeff_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← phiN_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [hexp_alg (c i), hexp_alg (groupAlgStar (c j))]
    simp only [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.finsetSum_apply,
      Finsupp.single_apply]
    have hrot : ∀ (f : Equiv.Perm (Fin k) → Equiv.Perm (Fin k) → Equiv.Perm (Fin k) → ℂ),
        (∑ η₂, ∑ η, ∑ η₁, f η₁ η η₂) = ∑ η₁, ∑ η₂, ∑ η, f η₁ η η₂ := fun f ↦ by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]; exact Finset.sum_comm
    rw [hrot]
    refine Finset.sum_congr rfl fun η₁ _ ↦ Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k)))
      (fun η₂ ↦ ∑ η, if η₁ * η * η₂ = 1 then
        (c i).coeff η₁ * phiN μ N k (fun ω ↦ A i ω * (A j ω)ᴴ * (permMatrix N k η)ᴴ) *
          (groupAlgStar (c j)).coeff η₂ else 0)
      (fun η₂ ↦ (c i).coeff η₁ * star ((c j).coeff η₂) *
        phiN μ N k (fun ω ↦ permMatrix N k η₁ * (A i ω * (A j ω)ᴴ) * (permMatrix N k η₂)ᴴ))
      fun η₂ ↦ ?_
    rw [Equiv.inv_apply, hcoeff_star, Finset.sum_eq_single (η₁⁻¹ * η₂⁻¹)
      (fun η _ hη ↦ ite_eq_right fun h ↦ hη (by
        have h' := congrArg (fun z ↦ η₁⁻¹ * z * η₂⁻¹) h; simpa [mul_assoc] using h')) (by simp),
      ite_eq_left (by group : η₁ * (η₁⁻¹ * η₂⁻¹) * η₂ = 1)]
    have hphi : phiN μ N k (fun ω ↦ A i ω * (A j ω)ᴴ * (permMatrix N k (η₁⁻¹ * η₂⁻¹))ᴴ) =
        phiN μ N k (fun ω ↦ permMatrix N k η₁ * (A i ω * (A j ω)ᴴ) * (permMatrix N k η₂⁻¹)ᴴ) := by
      rw [phiN_def, phiN_def]
      refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
      have hc := normTrace_conj_permMatrix N k η₁ η₂ 1 (A i ω * (A j ω)ᴴ)
      simp only [permMatrix_one, Matrix.conjTranspose_one, permMatrix_conjTranspose,
        mul_one] at hc
      simpa [permMatrix_conjTranspose, inv_inv] using hc.symm
    rw [hphi]; ring
  have htr_S : ∀ ω, normTrace N k (S ω * (S ω)ᴴ) = ∑ z, T z ω := fun ω ↦ by
    have hS : S ω * (S ω)ᴴ = ∑ z : (Fin p × Equiv.Perm (Fin k)) × (Fin p × Equiv.Perm (Fin k)),
        ((c z.1.1).coeff z.1.2 * star ((c z.2.1).coeff z.2.2)) •
          (permMatrix N k z.1.2 * (A z.1.1 ω * (A z.2.1 ω)ᴴ) * (permMatrix N k z.2.2)ᴴ) := by
      dsimp only [S]; rw [Matrix.conjTranspose_sum, Finset.sum_mul]
      rw [show (∑ x : Fin p × Equiv.Perm (Fin k),
            ((c x.1).coeff x.2 • (permMatrix N k x.2 * A x.1 ω)) *
              ∑ y : Fin p × Equiv.Perm (Fin k),
                ((c y.1).coeff y.2 • (permMatrix N k y.2 * A y.1 ω))ᴴ) =
          ∑ x : Fin p × Equiv.Perm (Fin k), ∑ y : Fin p × Equiv.Perm (Fin k),
            ((c x.1).coeff x.2 * star ((c y.1).coeff y.2)) •
              (permMatrix N k x.2 * (A x.1 ω * (A y.1 ω)ᴴ) * (permMatrix N k y.2)ᴴ) by
        refine Finset.sum_congr rfl fun q₁ _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q₂ _ ↦ by
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]]
      exact (Fintype.sum_prod_type (fun z : (Fin p × Equiv.Perm (Fin k)) ×
          (Fin p × Equiv.Perm (Fin k)) ↦
        ((c z.1.1).coeff z.1.2 * star ((c z.2.1).coeff z.2.2)) •
          (permMatrix N k z.1.2 * (A z.1.1 ω * (A z.2.1 ω)ᴴ) * (permMatrix N k z.2.2)ᴴ))).symm
    rw [hS, normTrace_def, Matrix.trace_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [Matrix.trace_smul, smul_eq_mul]; dsimp only [T]; rw [normTrace_def]; ring
  have hS_int : Integrable (fun ω ↦ normTrace N k (S ω * (S ω)ᴴ)) μ := by
    simp_rw [htr_S]; exact integrable_finsetSum _ fun z _ ↦ hint_T z
  have hval_eq : val = ∫ ω, normTrace N k (S ω * (S ω)ᴴ) ∂μ := by
    rw [hcoeff1, ← integral_finsetSum _ fun z _ ↦ hint_T z]; simp_rw [htr_S]
  have hpt : ∀ ω, 0 ≤ (normTrace N k (S ω * (S ω)ᴴ)).re ∧
      (normTrace N k (S ω * (S ω)ᴴ)).im = 0 := fun ω ↦ by
    have hreal : normTrace N k (S ω * (S ω)ᴴ) =
        ((((N : ℝ) ^ k)⁻¹ * ∑ r, ∑ s, ‖S ω r s‖ ^ 2 : ℝ) : ℂ) := by
      rw [normTrace_def, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_natCast, Complex.ofReal_sum]
    rw [hreal, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by positivity, rfl⟩
  rw [hval_eq]
  exact ⟨by
      rw [← RCLike.re_eq_complex_re, ← integral_re hS_int]
      exact integral_nonneg fun ω ↦ (hpt ω).1,
    by
      rw [← RCLike.im_eq_complex_im, ← integral_im hS_int]
      exact integral_eq_zero_of_ae (ae_of_all μ fun ω ↦ (hpt ω).2)⟩

end CompletePositivity

end Papers.arxiv_2307_11439
