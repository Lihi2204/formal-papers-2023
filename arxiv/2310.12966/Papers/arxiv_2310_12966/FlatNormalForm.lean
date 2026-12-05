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

public import Papers.arxiv_2310_12966.Defs
public import Papers.arxiv_2310_12966.FlatConnection
public import Mathlib.Algebra.Lie.Derivation.Basic

/-!
# Normal-Form Model Properties of Flat Lie Algebras

This module proves flatness, two-step solvability, outer scaling derivation, and characteristic
matrix nondegeneracy properties of the normal-form model `FlatLieAlgebra k₀ l₀ m Λ` supporting
Section 2 of Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie
Groups* (`arXiv:2310.12966v2`).

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 2.
-/

public section

namespace Papers.arxiv_2310_12966

/-! ### 1. Flatness and Structural Properties of the Normal-Form Model -/

section NormalFormProperties

variable {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}

@[simp] theorem FlatLieAlgebra.zero_apply (idx : FlatLieIndex k₀ l₀ m) :
    (0 : FlatLieAlgebra k₀ l₀ m Λ) idx = 0 := by rfl

@[simp] theorem FlatLieAlgebra.add_apply (x y : FlatLieAlgebra k₀ l₀ m Λ)
    (idx : FlatLieIndex k₀ l₀ m) : (x + y) idx = x idx + y idx := by rfl

@[simp] theorem FlatLieAlgebra.sub_apply (x y : FlatLieAlgebra k₀ l₀ m Λ)
    (idx : FlatLieIndex k₀ l₀ m) : (x - y) idx = x idx - y idx := by rfl

@[simp] theorem FlatLieAlgebra.bracket_apply (x y : FlatLieAlgebra k₀ l₀ m Λ)
    (idx : FlatLieIndex k₀ l₀ m) : ⁅x, y⁆ idx = flatLieBracket k₀ l₀ m Λ x y idx := by rfl

/-- Underlying function for the Levi-Civita connection `∇_x y` of `FlatLieAlgebra k₀ l₀ m Λ`. -/
def flatLeviCivitaConnFn (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ)
    (x y : FlatLieAlgebra k₀ l₀ m Λ) : FlatLieAlgebra k₀ l₀ m Λ :=
  fun idx ↦ match idx with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (j, ⟨0, _⟩)) =>
        -(∑ i : Fin k₀, Λ j i * (x (Sum.inl i) * y (Sum.inr (Sum.inr (j, 1)))))
    | Sum.inr (Sum.inr (j, ⟨1, _⟩)) =>
        ∑ i : Fin k₀, Λ j i * (x (Sum.inl i) * y (Sum.inr (Sum.inr (j, 0))))

@[simp] theorem flatLeviCivitaConnFn_apply_inl (x y : FlatLieAlgebra k₀ l₀ m Λ) (i : Fin k₀) :
    flatLeviCivitaConnFn k₀ l₀ m Λ x y (Sum.inl i) = 0 := by rfl

@[simp] theorem flatLeviCivitaConnFn_apply_inr_inl (x y : FlatLieAlgebra k₀ l₀ m Λ) (j : Fin l₀) :
    flatLeviCivitaConnFn k₀ l₀ m Λ x y (Sum.inr (Sum.inl j)) = 0 := by rfl

@[simp] theorem flatLeviCivitaConnFn_apply_dOdd (x y : FlatLieAlgebra k₀ l₀ m Λ) (j : Fin m) :
    flatLeviCivitaConnFn k₀ l₀ m Λ x y (Sum.inr (Sum.inr (j, 0))) =
      -(∑ i : Fin k₀, Λ j i * (x (Sum.inl i) * y (Sum.inr (Sum.inr (j, 1))))) := by rfl

@[simp] theorem flatLeviCivitaConnFn_apply_dEven (x y : FlatLieAlgebra k₀ l₀ m Λ) (j : Fin m) :
    flatLeviCivitaConnFn k₀ l₀ m Λ x y (Sum.inr (Sum.inr (j, 1))) =
      ∑ i : Fin k₀, Λ j i * (x (Sum.inl i) * y (Sum.inr (Sum.inr (j, 0)))) := by rfl

/-- Explicit formula for the Levi-Civita connection `∇_x y` of `FlatLieAlgebra k₀ l₀ m Λ`
with respect to `flatLieMetric` (`arXiv:2310.12966v2`, Theorem 2.1 `thm:milnor`):
`∇_{s_i} d_{2j-1} = Λ_{j,i} d_{2j}`, `∇_{s_i} d_{2j} = -Λ_{j,i} d_{2j-1}`, and zero on all other
basis pairs. -/
def flatLeviCivitaConn (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ) :
    FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] FlatLieAlgebra k₀ l₀ m Λ where
  toFun x :=
    { toFun := flatLeviCivitaConnFn k₀ l₀ m Λ x
      map_add' := fun y₁ y₂ ↦ by
        refine FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
        rw [FlatLieAlgebra.add_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ)]
        rcases idx with i | j | ⟨j, p⟩
        · simp only [flatLeviCivitaConnFn_apply_inl, add_zero]
        · simp only [flatLeviCivitaConnFn_apply_inr_inl, add_zero]
        · fin_cases p
          · change -(∑ i : Fin k₀, Λ j i * (x (Sum.inl i) *
                (y₁ (Sum.inr (Sum.inr (j, 1))) + y₂ (Sum.inr (Sum.inr (j, 1)))))) =
              -(∑ i : Fin k₀, Λ j i * (x (Sum.inl i) * y₁ (Sum.inr (Sum.inr (j, 1))))) +
              -(∑ i : Fin k₀, Λ j i * (x (Sum.inl i) * y₂ (Sum.inr (Sum.inr (j, 1)))))
            rw [← neg_add, ← Finset.sum_add_distrib]
            congr 1
            apply Finset.sum_congr rfl; intro i _; ring
          · change (∑ i : Fin k₀, Λ j i * (x (Sum.inl i) *
                (y₁ (Sum.inr (Sum.inr (j, 0))) + y₂ (Sum.inr (Sum.inr (j, 0)))))) =
              (∑ i : Fin k₀, Λ j i * (x (Sum.inl i) * y₁ (Sum.inr (Sum.inr (j, 0))))) +
              (∑ i : Fin k₀, Λ j i * (x (Sum.inl i) * y₂ (Sum.inr (Sum.inr (j, 0)))))
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _; ring
      map_smul' := fun c y ↦ by
        dsimp only [RingHom.id_apply]
        refine FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
        rw [FlatLieAlgebra.smul_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ)]
        rcases idx with i | j | ⟨j, p⟩
        · simp only [flatLeviCivitaConnFn_apply_inl, mul_zero]
        · simp only [flatLeviCivitaConnFn_apply_inr_inl, mul_zero]
        · fin_cases p
          · change -(∑ i : Fin k₀, Λ j i * (x (Sum.inl i) *
                (c * y (Sum.inr (Sum.inr (j, 1)))))) =
              c * -(∑ i : Fin k₀, Λ j i * (x (Sum.inl i) * y (Sum.inr (Sum.inr (j, 1)))))
            rw [mul_neg, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl; intro i _; ring
          · change (∑ i : Fin k₀, Λ j i * (x (Sum.inl i) *
                (c * y (Sum.inr (Sum.inr (j, 0)))))) =
              c * (∑ i : Fin k₀, Λ j i * (x (Sum.inl i) * y (Sum.inr (Sum.inr (j, 0)))))
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring }
  map_add' x₁ x₂ := by
    refine LinearMap.ext fun y ↦ FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
    rw [LinearMap.add_apply,
      FlatLieAlgebra.add_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ)]
    change flatLeviCivitaConnFn k₀ l₀ m Λ (x₁ + x₂) y idx =
      flatLeviCivitaConnFn k₀ l₀ m Λ x₁ y idx + flatLeviCivitaConnFn k₀ l₀ m Λ x₂ y idx
    rcases idx with i | j | ⟨j, p⟩
    · simp only [flatLeviCivitaConnFn_apply_inl, add_zero]
    · simp only [flatLeviCivitaConnFn_apply_inr_inl, add_zero]
    · fin_cases p
      · change -(∑ i : Fin k₀, Λ j i *
            ((x₁ (Sum.inl i) + x₂ (Sum.inl i)) * y (Sum.inr (Sum.inr (j, 1))))) =
          -(∑ i : Fin k₀, Λ j i * (x₁ (Sum.inl i) * y (Sum.inr (Sum.inr (j, 1))))) +
          -(∑ i : Fin k₀, Λ j i * (x₂ (Sum.inl i) * y (Sum.inr (Sum.inr (j, 1)))))
        rw [← neg_add, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl; intro i _; ring
      · change (∑ i : Fin k₀, Λ j i *
            ((x₁ (Sum.inl i) + x₂ (Sum.inl i)) * y (Sum.inr (Sum.inr (j, 0))))) =
          (∑ i : Fin k₀, Λ j i * (x₁ (Sum.inl i) * y (Sum.inr (Sum.inr (j, 0))))) +
          (∑ i : Fin k₀, Λ j i * (x₂ (Sum.inl i) * y (Sum.inr (Sum.inr (j, 0)))))
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
  map_smul' c x := by
    dsimp only [RingHom.id_apply]
    refine LinearMap.ext fun y ↦ FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
    rw [LinearMap.smul_apply,
      FlatLieAlgebra.smul_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ)]
    change flatLeviCivitaConnFn k₀ l₀ m Λ (c • x) y idx =
      c * flatLeviCivitaConnFn k₀ l₀ m Λ x y idx
    rcases idx with i | j | ⟨j, p⟩
    · simp only [flatLeviCivitaConnFn_apply_inl, mul_zero]
    · simp only [flatLeviCivitaConnFn_apply_inr_inl, mul_zero]
    · fin_cases p
      · change -(∑ i : Fin k₀, Λ j i *
            ((c * x (Sum.inl i)) * y (Sum.inr (Sum.inr (j, 1))))) =
          c * -(∑ i : Fin k₀, Λ j i * (x (Sum.inl i) * y (Sum.inr (Sum.inr (j, 1)))))
        rw [mul_neg, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro i _; ring
      · change (∑ i : Fin k₀, Λ j i *
            ((c * x (Sum.inl i)) * y (Sum.inr (Sum.inr (j, 0))))) =
          c * (∑ i : Fin k₀, Λ j i * (x (Sum.inl i) * y (Sum.inr (Sum.inr (j, 0)))))
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring

@[simp] theorem flatLeviCivitaConn_apply (x y : FlatLieAlgebra k₀ l₀ m Λ)
    (idx : FlatLieIndex k₀ l₀ m) :
    flatLeviCivitaConn k₀ l₀ m Λ x y idx = flatLeviCivitaConnFn k₀ l₀ m Λ x y idx := by rfl

lemma flatLieMetric_isSymm (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ) :
    (flatLieMetric k₀ l₀ m Λ).IsSymm :=
  ⟨fun x y ↦ by simp only [flatLieMetric_apply, mul_comm]⟩

lemma flatLieMetric_posDef (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ)
    (x : FlatLieAlgebra k₀ l₀ m Λ) (hx : x ≠ 0) :
    0 < flatLieMetric k₀ l₀ m Λ x x := by
  rw [flatLieMetric_apply]
  refine Finset.sum_pos' (fun idx _ ↦ mul_self_nonneg (x idx)) ?_
  have hex : ∃ idx : FlatLieIndex k₀ l₀ m, x idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (FlatLieAlgebra.ext k₀ l₀ m Λ hall)
  obtain ⟨idx, hidx⟩ := hex
  exact ⟨idx, Finset.mem_univ idx, mul_self_pos.mpr hidx⟩

lemma flatLieMetric_nondegenerate (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ) :
    (flatLieMetric k₀ l₀ m Λ).Nondegenerate := by
  have hsep : ∀ x : FlatLieAlgebra k₀ l₀ m Λ,
      (∀ y : FlatLieAlgebra k₀ l₀ m Λ, flatLieMetric k₀ l₀ m Λ x y = 0) → x = 0 := by
    intro x hx
    by_contra hne
    exact (flatLieMetric_posDef k₀ l₀ m Λ x hne).ne' (hx x)
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ by
    rw [(flatLieMetric_isSymm k₀ l₀ m Λ).eq]; exact hy x⟩

private lemma koszul_plane_identity {α : Type*} [Fintype α]
    (lam xs ys zs : α → ℝ) (xd0 yd0 zd0 xd1 yd1 zd1 : ℝ) :
    ((-∑ i, lam i * (xs i * yd1)) * zd0 +
        (∑ i, lam i * (xs i * yd0)) * zd1) +
      ((-∑ i, lam i * (xs i * yd1)) * zd0 +
        (∑ i, lam i * (xs i * yd0)) * zd1) =
    ((-∑ i, lam i * (xs i * yd1 - ys i * xd1)) * zd0 +
        (∑ i, lam i * (xs i * yd0 - ys i * xd0)) * zd1) +
      ((-∑ i, lam i * (zs i * xd1 - xs i * zd1)) * yd0 +
        (∑ i, lam i * (zs i * xd0 - xs i * zd0)) * yd1) +
      ((-∑ i, lam i * (zs i * yd1 - ys i * zd1)) * xd0 +
        (∑ i, lam i * (zs i * yd0 - ys i * zd0)) * xd1) := by
  simp only [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem leviCivitaConn_flatLieMetric_eq (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ) :
    leviCivitaConn (flatLieMetric k₀ l₀ m Λ) (flatLieMetric_nondegenerate k₀ l₀ m Λ) =
      flatLeviCivitaConn k₀ l₀ m Λ := by
  have his : LinearMap.IsLeviCivitaProduct (lieBracketBilin (FlatLieAlgebra k₀ l₀ m Λ))
      (flatLieMetric k₀ l₀ m Λ) (flatLeviCivitaConn k₀ l₀ m Λ) := by
    intro x y z
    change 2 • flatLieMetric k₀ l₀ m Λ (flatLeviCivitaConn k₀ l₀ m Λ x y) z =
      flatLieMetric k₀ l₀ m Λ ⁅x, y⁆ z + flatLieMetric k₀ l₀ m Λ ⁅z, x⁆ y +
        flatLieMetric k₀ l₀ m Λ ⁅z, y⁆ x
    simp only [flatLieMetric_apply,
      FlatLieAlgebra.bracket_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ)]
    have hsplit : ∀ f : FlatLieIndex k₀ l₀ m → ℝ,
        (∑ idx ∈ Finset.univ, f idx) =
          (∑ i : Fin k₀, f (Sum.inl i)) +
          (∑ j : Fin l₀, f (Sum.inr (Sum.inl j))) +
          (∑ j : Fin m, (f (Sum.inr (Sum.inr (j, 0))) + f (Sum.inr (Sum.inr (j, 1))))) := by
      intro f
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    rw [hsplit, hsplit, hsplit, hsplit]
    simp only [flatLeviCivitaConn_apply, flatLeviCivitaConnFn_apply_inl,
      flatLeviCivitaConnFn_apply_inr_inl, flatLeviCivitaConnFn_apply_dOdd,
      flatLeviCivitaConnFn_apply_dEven,
      flatLieBracket_inl, flatLieBracket_inr_inl, flatLieBracket_dOdd, flatLieBracket_dEven,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    simp only [two_nsmul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    exact koszul_plane_identity (fun i ↦ Λ j i) (fun i ↦ x (Sum.inl i))
      (fun i ↦ y (Sum.inl i)) (fun i ↦ z (Sum.inl i))
      (x (Sum.inr (Sum.inr (j, 0)))) (y (Sum.inr (Sum.inr (j, 0))))
      (z (Sum.inr (Sum.inr (j, 0)))) (x (Sum.inr (Sum.inr (j, 1))))
      (y (Sum.inr (Sum.inr (j, 1)))) (z (Sum.inr (Sum.inr (j, 1))))
  ext x y : 2
  rw [← sub_eq_zero]
  apply (flatLieMetric_nondegenerate k₀ l₀ m Λ).1
  intro z
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  have h1 := leviCivitaConn_apply_inner (flatLieMetric_nondegenerate k₀ l₀ m Λ) x y z
  have h2 := his x y z
  change 2 • flatLieMetric k₀ l₀ m Λ (flatLeviCivitaConn k₀ l₀ m Λ x y) z =
    flatLieMetric k₀ l₀ m Λ ⁅x, y⁆ z + flatLieMetric k₀ l₀ m Λ ⁅z, x⁆ y +
      flatLieMetric k₀ l₀ m Λ ⁅z, y⁆ x at h2
  simp only [two_nsmul] at h2
  linarith

private lemma curvature_plane_antisymm {α : Type*} [Fintype α]
    (lam a b : α → ℝ) (c : ℝ) :
    -((-∑ i, lam i * (a i * ∑ r, lam r * (b r * c))) -
      (-∑ i, lam i * (b i * ∑ r, lam r * (a r * c)))) = 0 := by
  simp only [Finset.mul_sum, sub_neg_eq_add, neg_add_rev, neg_neg]
  rw [Finset.sum_comm, neg_add_eq_zero]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Every normal-form model `FlatLieAlgebra k₀ l₀ m Λ` with its canonical basis metric
`flatLieMetric` is a flat Lie algebra (`arXiv:2310.12966v2`, Section 2.1–2.2, `thm:milnor`). -/
theorem isFlatLieAlgebra_flatLieAlgebra (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ) :
    IsFlatLieAlgebra (flatLieMetric k₀ l₀ m Λ) := by
  rw [isFlatLieAlgebra_iff_curvature_zero]
  refine ⟨flatLieMetric_isSymm k₀ l₀ m Λ, flatLieMetric_posDef k₀ l₀ m Λ,
    flatLieMetric_nondegenerate k₀ l₀ m Λ, fun x y z ↦ ?_⟩
  rw [leviCivitaConn_flatLieMetric_eq]
  refine FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
  simp only [FlatLieAlgebra.sub_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ),
    FlatLieAlgebra.zero_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ)]
  have hbr : ∀ i : Fin k₀, ⁅x, y⁆ (Sum.inl i) = 0 := fun i ↦ by
    rw [FlatLieAlgebra.bracket_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ), flatLieBracket_inl]
  rcases idx with i | j | ⟨j, p⟩
  · simp
  · simp
  · fin_cases p
    · change flatLeviCivitaConnFn k₀ l₀ m Λ ⁅x, y⁆ z (Sum.inr (Sum.inr (j, 0))) -
        (flatLeviCivitaConnFn k₀ l₀ m Λ x (flatLeviCivitaConnFn k₀ l₀ m Λ y z)
            (Sum.inr (Sum.inr (j, 0))) -
          flatLeviCivitaConnFn k₀ l₀ m Λ y (flatLeviCivitaConnFn k₀ l₀ m Λ x z)
            (Sum.inr (Sum.inr (j, 0)))) = 0
      dsimp only [flatLeviCivitaConnFn]
      simp_rw [hbr]
      simp only [mul_zero, zero_mul, Finset.sum_const_zero, neg_zero, zero_sub]
      exact curvature_plane_antisymm (fun i : Fin k₀ ↦ Λ j i)
        (fun i : Fin k₀ ↦ x (Sum.inl i)) (fun i : Fin k₀ ↦ y (Sum.inl i))
        (z (Sum.inr (Sum.inr (j, 0))))
    · change flatLeviCivitaConnFn k₀ l₀ m Λ ⁅x, y⁆ z (Sum.inr (Sum.inr (j, 1))) -
        (flatLeviCivitaConnFn k₀ l₀ m Λ x (flatLeviCivitaConnFn k₀ l₀ m Λ y z)
            (Sum.inr (Sum.inr (j, 1))) -
          flatLeviCivitaConnFn k₀ l₀ m Λ y (flatLeviCivitaConnFn k₀ l₀ m Λ x z)
            (Sum.inr (Sum.inr (j, 1)))) = 0
      dsimp only [flatLeviCivitaConnFn]
      simp_rw [hbr]
      simp only [mul_zero, zero_mul, Finset.sum_const_zero, zero_sub]
      have h0 := curvature_plane_antisymm (fun i : Fin k₀ ↦ Λ j i)
        (fun i : Fin k₀ ↦ x (Sum.inl i)) (fun i : Fin k₀ ↦ y (Sum.inl i))
        (z (Sum.inr (Sum.inr (j, 1))))
      rw [← h0]
      congr 1
      simp only [sub_eq_add_neg, mul_neg, Finset.sum_neg_distrib, neg_neg]

/-- Auxiliary property of normal-form flat Lie algebras (`arXiv:2310.12966v2`, Section 2.1–2.2,
`thm:milnor`): every flat Lie algebra in normal form is 2-step solvable
(`[[x, y], [z, w]] = 0` for all `x, y, z, w`). -/
theorem flatLieTwoStepSolvable (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ)
    (x y z w : FlatLieAlgebra k₀ l₀ m Λ) :
    ⁅⁅x, y⁆, ⁅z, w⁆⁆ = 0 := by
  refine FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
  simp only [FlatLieAlgebra.bracket_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ),
    FlatLieAlgebra.zero_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ)]
  rcases idx with i | j | ⟨j, p⟩
  · simp
  · simp
  · fin_cases p
    · change flatLieBracket k₀ l₀ m Λ ⁅x, y⁆ ⁅z, w⁆ (Sum.inr (Sum.inr (j, 0))) = 0
      simp [FlatLieAlgebra.bracket_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ)]
    · change flatLieBracket k₀ l₀ m Λ ⁅x, y⁆ ⁅z, w⁆ (Sum.inr (Sum.inr (j, 1))) = 0
      simp [FlatLieAlgebra.bracket_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ)]

/-- Indicator distinguishing the commutator basis indices `(j, 0)` and `(j, 1)` from
`\mathfrak{s} \oplus \mathfrak{z}`. -/
def isCommIdx {k₀ l₀ m : ℕ} : FlatLieIndex k₀ l₀ m → Bool
  | Sum.inr (Sum.inr _) => true
  | _ => false

/-- Underlying function of the commutator-scaling derivation `D`. -/
def flatLieScalingMap (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ)
    (x : FlatLieAlgebra k₀ l₀ m Λ) : FlatLieAlgebra k₀ l₀ m Λ :=
  fun idx ↦ if isCommIdx idx then x idx else 0

@[simp] theorem flatLieScalingMap_apply (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ)
    (x : FlatLieAlgebra k₀ l₀ m Λ) (idx : FlatLieIndex k₀ l₀ m) :
    flatLieScalingMap k₀ l₀ m Λ x idx = if isCommIdx idx then x idx else 0 := by rfl

/-- Auxiliary outer-derivation property (`arXiv:2310.12966v2`, Section 2.2): the linear
endomorphism `D` mapping `\mathfrak{s} \oplus \mathfrak{z}` to `0` and acting as the identity on
`[L, L]` is a derivation of `FlatLieAlgebra k₀ l₀ m Λ`. -/
def flatLieScalingDeriv (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ) :
    LieDerivation ℝ (FlatLieAlgebra k₀ l₀ m Λ) (FlatLieAlgebra k₀ l₀ m Λ) where
  toLinearMap :=
    { toFun := flatLieScalingMap k₀ l₀ m Λ
      map_add' := fun x y ↦ by
        refine FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
        simp only [flatLieScalingMap_apply,
          FlatLieAlgebra.add_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ)]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        refine FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
        simp only [flatLieScalingMap_apply,
          FlatLieAlgebra.smul_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ), RingHom.id_apply]
        split_ifs <;> simp }
  leibniz' x y := by
    refine FlatLieAlgebra.ext k₀ l₀ m Λ fun idx ↦ ?_
    simp only [FlatLieAlgebra.sub_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ),
      FlatLieAlgebra.bracket_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ)]
    rcases idx with i | j | ⟨j, p⟩
    · simp [isCommIdx]
    · simp [isCommIdx]
    · fin_cases p
      · change flatLieScalingMap k₀ l₀ m Λ ⁅x, y⁆ (Sum.inr (Sum.inr (j, 0))) =
          flatLieBracket k₀ l₀ m Λ x (flatLieScalingMap k₀ l₀ m Λ y) (Sum.inr (Sum.inr (j, 0))) -
          flatLieBracket k₀ l₀ m Λ y (flatLieScalingMap k₀ l₀ m Λ x) (Sum.inr (Sum.inr (j, 0)))
        simp only [flatLieScalingMap_apply, isCommIdx, ↓reduceIte, Bool.false_eq_true,
          FlatLieAlgebra.bracket_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ),
          flatLieBracket_dOdd, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, sub_eq_add_neg]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      · change flatLieScalingMap k₀ l₀ m Λ ⁅x, y⁆ (Sum.inr (Sum.inr (j, 1))) =
          flatLieBracket k₀ l₀ m Λ x (flatLieScalingMap k₀ l₀ m Λ y) (Sum.inr (Sum.inr (j, 1))) -
          flatLieBracket k₀ l₀ m Λ y (flatLieScalingMap k₀ l₀ m Λ x) (Sum.inr (Sum.inr (j, 1)))
        simp only [flatLieScalingMap_apply, isCommIdx, ↓reduceIte, Bool.false_eq_true,
          FlatLieAlgebra.bracket_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ),
          flatLieBracket_dEven, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, sub_eq_add_neg]
        refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem flatLieScalingDeriv_apply (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ)
    (x : FlatLieAlgebra k₀ l₀ m Λ) (idx : FlatLieIndex k₀ l₀ m) :
    flatLieScalingDeriv k₀ l₀ m Λ x idx = if isCommIdx idx then x idx else 0 := by
  rfl

/-- Auxiliary outer-derivation property (`arXiv:2310.12966v2`, Section 2.2): whenever `m ≥ 1`,
`flatLieScalingDeriv` is not an inner derivation `ad_w` (since `[w, d_1] \in \mathrm{span}\{d_2\}`
has zero `d_1`-component, whereas `D(d_1) = d_1`). -/
theorem flatLieScalingDeriv_not_inner (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ)
    (hm : 0 < m) :
    ¬ ∃ w : FlatLieAlgebra k₀ l₀ m Λ,
      ∀ x : FlatLieAlgebra k₀ l₀ m Λ, flatLieScalingDeriv k₀ l₀ m Λ x = ⁅w, x⁆ := by
  rintro ⟨w, hw⟩
  let j₀ : Fin m := ⟨0, hm⟩
  have h := congrArg (fun v : FlatLieAlgebra k₀ l₀ m Λ ↦ v (Sum.inr (Sum.inr (j₀, 0))))
    (hw (dOdd k₀ l₀ m Λ j₀))
  simp only [flatLieScalingDeriv_apply, isCommIdx, ↓reduceIte,
    FlatLieAlgebra.bracket_apply (k₀ := k₀) (l₀ := l₀) (m := m) (Λ := Λ)] at h
  simp [dOdd_apply] at h

end NormalFormProperties

/-! ### 2. Nondegeneracy Invariance and the 5-Dimensional Family `\mathfrak{g}_\alpha` -/

section NondegeneracyProperties

/-- Sufficient criterion for the multiplicity-free weight condition (`arXiv:2310.12966v2`,
Section 2.3, Definition 2.3): if for every `i ≠ j` there exists `k` with `Λ_{i, k}^2 ≠ Λ_{j, k}^2`,
then `λ_i ≠ ±λ_j`, so `Λ` is nondegenerate. -/
theorem isNondegenerateCharMatrix_of_exists_sq_ne {k₀ m : ℕ}
    (Λ : Matrix (Fin m) (Fin k₀) ℝ)
    (h : ∀ i j : Fin m, i ≠ j → ∃ k : Fin k₀, (Λ i k) ^ 2 ≠ (Λ j k) ^ 2) :
    IsNondegenerateCharMatrix Λ := by
  intro i j hij ε hε hrow
  obtain ⟨k, hk⟩ := h i j hij
  have hk' := congrFun hrow k
  rcases hε with rfl | rfl <;> simp [hk'] at hk

/-- Basis-invariance of multiplicity-free weights (`arXiv:2310.12966v2`, Section 2.3,
Definition 2.3 `def:nondeg`): `IsNondegenerateCharMatrix Λ` is invariant under right multiplication
`Λ * P` by an invertible matrix `P ∈ GL(k₀, ℝ)` (change of basis of `\mathfrak{s}`). -/
theorem isNondegenerateCharMatrix_mul_right {k₀ m : ℕ}
    (Λ : Matrix (Fin m) (Fin k₀) ℝ) (P : Matrix.GeneralLinearGroup (Fin k₀) ℝ) :
    IsNondegenerateCharMatrix (Λ * P.val) ↔ IsNondegenerateCharMatrix Λ := by
  have hrow_iff : ∀ (i j : Fin m) (c : ℝ),
      (fun k : Fin k₀ ↦ (Λ * P.val) i k) = (fun k : Fin k₀ ↦ c * (Λ * P.val) j k) ↔
        (fun k : Fin k₀ ↦ Λ i k) = (fun k : Fin k₀ ↦ c * Λ j k) := by
    intro i j c
    have hP : P.val * P.inv = 1 := Units.mul_inv P
    constructor
    · intro h
      ext k
      have h1 : ∑ r : Fin k₀, (Λ * P.val) i r * P.inv r k =
          ∑ r : Fin k₀, (c * (Λ * P.val) j r) * P.inv r k := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [congrFun h r]
      have hleft : ∑ r : Fin k₀, (Λ * P.val) i r * P.inv r k = Λ i k := by
        have hmul : ((Λ * P.val) * P.inv) i k = Λ i k := by
          rw [Matrix.mul_assoc, hP, Matrix.mul_one]
        simpa [Matrix.mul_apply] using hmul
      have hright : ∑ r : Fin k₀, (c * (Λ * P.val) j r) * P.inv r k = c * Λ j k := by
        have hmul : ((Λ * P.val) * P.inv) j k = Λ j k := by
          rw [Matrix.mul_assoc, hP, Matrix.mul_one]
        calc
          ∑ r : Fin k₀, (c * (Λ * P.val) j r) * P.inv r k
              = c * ∑ r : Fin k₀, (Λ * P.val) j r * P.inv r k := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
          _ = c * ((Λ * P.val) * P.inv) j k := by simp [Matrix.mul_apply]
          _ = c * Λ j k := by rw [hmul]
      rw [hleft, hright] at h1
      exact h1
    · intro h
      ext k
      simp only [Matrix.mul_apply, congrFun h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
  constructor
  · intro hΛP i j hij ε hε hrow
    exact hΛP i j hij ε hε ((hrow_iff j i ε).mpr hrow)
  · intro hΛ i j hij ε hε hrow
    exact hΛ i j hij ε hε ((hrow_iff j i ε).mp hrow)

private lemma exists_dotProduct_ne_zero_of_finset {k₀ : ℕ}
    (S : Finset (Fin k₀ → ℝ)) (hS : ∀ u ∈ S, u ≠ 0) :
    ∃ v : Fin k₀ → ℝ, ∀ u ∈ S, dotProduct u v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, fun u hu ↦ absurd hu (Finset.notMem_empty u)⟩
  | @insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih (fun u hu ↦ hS u (Finset.mem_insert_of_mem hu))
    have ha0 : a ≠ 0 := hS a (Finset.mem_insert_self a s)
    have hr : ∃ r : Fin k₀, a r ≠ 0 := by
      by_contra h
      push Not at h
      exact ha0 (funext h)
    obtain ⟨r, har⟩ := hr
    let w : Fin k₀ → ℝ := fun k ↦ if k = r then 1 else 0
    have haw : dotProduct a w ≠ 0 := by
      simpa [dotProduct, w] using har
    let bad : Finset ℝ :=
      (insert a s).image (fun u ↦ -(dotProduct u v) / dotProduct u w)
    let t : ℝ := (∑ x ∈ bad, |x|) + 1
    have ht_not_mem : t ∉ bad := by
      intro ht
      have hle : t ≤ ∑ x ∈ bad, |x| :=
        le_trans (le_abs_self t) (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) ht)
      linarith
    refine ⟨v + t • w, fun u hu hzero ↦ ?_⟩
    have hexp : dotProduct u v + t * dotProduct u w = 0 := by
      have hlin : dotProduct u (v + t • w) = dotProduct u v + t * dotProduct u w := by
        simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rwa [← hlin]
    by_cases huw : dotProduct u w = 0
    · rcases Finset.mem_insert.mp hu with rfl | hus
      · exact haw huw
      · rw [huw, mul_zero, add_zero] at hexp
        exact hv u hus hexp
    · have ht_eq : t = -(dotProduct u v) / dotProduct u w := by
        field_simp [huw]
        linarith
      exact ht_not_mem (ht_eq ▸ Finset.mem_image_of_mem _ hu)

private noncomputable def invertibleMatrixWithFirstCol {k₀ : ℕ} (hk₀ : 0 < k₀)
    (v : Fin k₀ → ℝ) (hv0 : v ⟨0, hk₀⟩ ≠ 0) :
    Matrix.GeneralLinearGroup (Fin k₀) ℝ := by
  let z₀ : Fin k₀ := ⟨0, hk₀⟩
  have hvz : v z₀ ≠ 0 := hv0
  let M : Matrix (Fin k₀) (Fin k₀) ℝ :=
    fun r c ↦ if c = z₀ then v r else if r = c then 1 else 0
  let N : Matrix (Fin k₀) (Fin k₀) ℝ :=
    fun r c ↦
      if c = z₀ then (if r = z₀ then (v z₀)⁻¹ else -(v r) / v z₀)
      else if r = c then 1 else 0
  refine ⟨M, N, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    by_cases hj : j = z₀
    · subst hj
      have hsum :
          ∑ k : Fin k₀, M i k * N k z₀ =
            M i z₀ * N z₀ z₀ + ∑ k ∈ Finset.univ.erase z₀, M i k * N k z₀ :=
        (Finset.add_sum_erase Finset.univ (fun k ↦ M i k * N k z₀) (Finset.mem_univ z₀)).symm
      rw [hsum]
      by_cases hi : i = z₀
      · subst hi
        have hzero : ∑ k ∈ Finset.univ.erase z₀, M z₀ k * N k z₀ = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkz : k ≠ z₀ := (Finset.mem_erase.mp hk).1
          simp [M, hkz, hkz.symm]
        rw [hzero, add_zero]
        simp [M, N, mul_inv_cancel₀ hvz]
      · have hpick : ∑ k ∈ Finset.univ.erase z₀, M i k * N k z₀ = -(v i) / v z₀ := by
          rw [Finset.sum_eq_single i]
          · simp [M, N, hi]
          · intro k hk hki
            have hkz : k ≠ z₀ := (Finset.mem_erase.mp hk).1
            simp [M, hkz, hki.symm]
          · intro hi'
            exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hi'
        rw [hpick]
        simp only [M, N, ↓reduceIte, hi]
        field_simp [hvz]
        ring
    · rw [Finset.sum_eq_single j]
      · simp [M, N, hj]
      · intro k _ hkj
        simp [N, hj, hkj]
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
  · ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    by_cases hj : j = z₀
    · subst hj
      have hsum :
          ∑ k : Fin k₀, N i k * M k z₀ =
            N i z₀ * M z₀ z₀ + ∑ k ∈ Finset.univ.erase z₀, N i k * M k z₀ :=
        (Finset.add_sum_erase Finset.univ (fun k ↦ N i k * M k z₀) (Finset.mem_univ z₀)).symm
      rw [hsum]
      by_cases hi : i = z₀
      · subst hi
        have hzero : ∑ k ∈ Finset.univ.erase z₀, N z₀ k * M k z₀ = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkz : k ≠ z₀ := (Finset.mem_erase.mp hk).1
          simp [N, hkz, hkz.symm]
        rw [hzero, add_zero]
        simp [M, N, inv_mul_cancel₀ hvz]
      · have hpick : ∑ k ∈ Finset.univ.erase z₀, N i k * M k z₀ = v i := by
          rw [Finset.sum_eq_single i]
          · simp [M, N, hi]
          · intro k hk hki
            have hkz : k ≠ z₀ := (Finset.mem_erase.mp hk).1
            simp [N, hkz, hki.symm]
          · intro hi'
            exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hi'
        rw [hpick]
        simp only [M, N, ↓reduceIte, hi]
        field_simp [hvz]
        ring
    · rw [Finset.sum_eq_single j]
      · simp [M, N, hj]
      · intro k _ hkj
        simp [M, hj, hkj]
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'

/-- Coordinate-free equivalence of multiplicity-free weights (`arXiv:2310.12966v2`, Section 2.3,
Definition 2.3 `def:nondeg`): `IsNondegenerateCharMatrix Λ` holds if and only if there exists an
invertible basis change `P ∈ GL(k₀, ℝ)` such that for every `i ≠ j` some column `k` satisfies
`((Λ * P.val) i k) ^ 2 ≠ ((Λ * P.val) j k) ^ 2`. -/
theorem isNondegenerateCharMatrix_iff_exists_basis_sq_ne {k₀ m : ℕ}
    (Λ : Matrix (Fin m) (Fin k₀) ℝ) :
    IsNondegenerateCharMatrix Λ ↔
      ∃ P : Matrix.GeneralLinearGroup (Fin k₀) ℝ,
        ∀ i j : Fin m, i ≠ j → ∃ k : Fin k₀,
          ((Λ * P.val) i k) ^ 2 ≠ ((Λ * P.val) j k) ^ 2 := by
  classical
  constructor
  · intro hnd
    by_cases hk₀ : k₀ = 0
    · subst hk₀
      refine ⟨1, fun i j hij ↦ ?_⟩
      exfalso
      apply hnd i j hij 1 (Or.inl rfl)
      ext k
      exact Fin.elim0 k
    · have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero hk₀
      let z₀ : Fin k₀ := ⟨0, hk₀_pos⟩
      let e₀ : Fin k₀ → ℝ := fun r ↦ if r = z₀ then 1 else 0
      let pairs : Finset (Fin m × Fin m) :=
        Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2
      let S : Finset (Fin k₀ → ℝ) :=
        insert e₀ ((pairs.image fun p ↦ Λ p.2 - Λ p.1) ∪ (pairs.image fun p ↦ Λ p.2 + Λ p.1))
      have hS : ∀ u ∈ S, u ≠ 0 := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · intro he
          have h1 : e₀ z₀ = 0 := congrFun he z₀
          simp [e₀] at h1
        · rcases Finset.mem_union.mp hu' with hsub | hadd
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hsub
            have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
            intro hzero
            apply hnd p.1 p.2 hij 1 (Or.inl rfl)
            rw [one_smul]
            exact sub_eq_zero.mp hzero
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hadd
            have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
            intro hzero
            apply hnd p.1 p.2 hij (-1) (Or.inr rfl)
            rw [neg_one_smul]
            exact eq_neg_of_add_eq_zero_left hzero
      obtain ⟨v, hv⟩ := exists_dotProduct_ne_zero_of_finset S hS
      have hv0 : v z₀ ≠ 0 := by
        have hdot := hv e₀ (Finset.mem_insert_self e₀ _)
        simpa [dotProduct, e₀] using hdot
      let P := invertibleMatrixWithFirstCol hk₀_pos v hv0
      refine ⟨P, fun i j hij ↦ ⟨z₀, fun hsq ↦ ?_⟩⟩
      have hmul : ∀ a : Fin m, (Λ * P.val) a z₀ = dotProduct (Λ a) v := fun a ↦ by
        rw [Matrix.mul_apply]
        simp [dotProduct, P, invertibleMatrixWithFirstCol, z₀]
      rw [hmul i, hmul j] at hsq
      have hprod :
          (dotProduct (Λ j) v - dotProduct (Λ i) v) *
            (dotProduct (Λ j) v + dotProduct (Λ i) v) = 0 := by
        nlinarith
      have hp_mem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      rcases mul_eq_zero.mp hprod with hsub | hadd
      · have hmem : Λ j - Λ i ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(i, j), hp_mem, rfl⟩))
        have hdot : dotProduct (Λ j - Λ i) v = dotProduct (Λ j) v - dotProduct (Λ i) v := by
          simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
        exact hv _ hmem (hdot.trans hsub)
      · have hmem : Λ j + Λ i ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(i, j), hp_mem, rfl⟩))
        have hdot : dotProduct (Λ j + Λ i) v = dotProduct (Λ j) v + dotProduct (Λ i) v := by
          simp [dotProduct, add_mul, Finset.sum_add_distrib]
        exact hv _ hmem (hdot.trans hadd)
  · rintro ⟨P, hP⟩
    exact (isNondegenerateCharMatrix_mul_right Λ P).mp
      (isNondegenerateCharMatrix_of_exists_sq_ne (Λ * P.val) hP)

/-- Characteristic matrix `Λ_α = !![1; α]` of the 5-dimensional flat Lie algebra
`\mathfrak{g}_\alpha = \mathrm{span}\{s\} \oplus \mathrm{span}\{d_1, d_2, d_3, d_4\}`
(`arXiv:2310.12966v2`, Section 2.3, illustrating Definition 2.3 `def:nondeg` and Remark 4.3). -/
def alphaCharMatrix (α : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  !![1; α]

/-- Multiplicity-free weight criterion for the 5-dimensional family `\mathfrak{g}_\alpha`
(`arXiv:2310.12966v2`, Section 2.3, `def:nondeg`): for `α ≠ 0`, `alphaCharMatrix α` satisfies
`IsNondegenerateCharMatrix` if and only if `α ≠ 1` and `α ≠ -1`. -/
theorem isNondegenerateCharMatrix_alphaCharMatrix_iff (α : ℝ) :
    IsNondegenerateCharMatrix (alphaCharMatrix α) ↔ α ≠ 1 ∧ α ≠ -1 := by
  constructor
  · intro hnd
    refine ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_⟩
    · apply hnd 0 1 (by decide) 1 (Or.inl rfl)
      ext k; fin_cases k; simp [alphaCharMatrix, h1]
    · apply hnd 0 1 (by decide) (-1) (Or.inr rfl)
      ext k; fin_cases k; simp [alphaCharMatrix, hm1]
  · rintro ⟨h1, hm1⟩
    refine isNondegenerateCharMatrix_of_exists_sq_ne (alphaCharMatrix α) fun i j hij ↦ ?_
    refine ⟨0, ?_⟩
    fin_cases i <;> fin_cases j <;> simp at hij
    · intro hsq
      change (1 : ℝ) ^ 2 = α ^ 2 at hsq
      rw [one_pow] at hsq
      rcases sq_eq_one_iff.mp hsq.symm with h | h
      · exact h1 h
      · exact hm1 h
    · intro hsq
      change α ^ 2 = (1 : ℝ) ^ 2 at hsq
      rw [one_pow] at hsq
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact h1 h
      · exact hm1 h

end NondegeneracyProperties

end Papers.arxiv_2310_12966
