module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On a
   conjecture of Levesque and Waldschmidt", arXiv:2306.11331, https://arxiv.org/abs/2306.11331v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumberField.SimplestCubic.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Simplest Cubic Order, Conjugates, and Thomas's Fundamental-Unit Theorem

This module formalizes the simplest cubic number field $K_n = \mathbb{Q}(\lambda_0)$, the
order $\mathbb{Z}[\lambda_0] \subset \mathbb{R}$, its three conjugate real embeddings, and
Thomas's fundamental-unit theorem (1979) showing that $\{\lambda_0, \lambda_2\}$ is a system
of fundamental units for $\mathbb{Z}[\lambda_0]^\times$ for every integer $n \ge 2$, together
with the $\mathbb{Z}$-linear independence of $\log \lambda_0$ and $\log |\lambda_2|$.

## Main declarations

* `Papers.arxiv_2306_11331.SimplestCubicField`,
  `Papers.arxiv_2306_11331.simplestCubicField_finrank`: the cubic subfield
  $\mathbb{Q}(\lambda_0) \subset \mathbb{R}$ and its degree
  $[\mathbb{Q}(\lambda_0) : \mathbb{Q}] = 3$.
* `Papers.arxiv_2306_11331.simplestCubicOrder`,
  `Papers.arxiv_2306_11331.simplestCubicOrder_def`: the simplest cubic order
  $\mathbb{Z}[\lambda_0] \subset \mathbb{R}$.
* `Papers.arxiv_2306_11331.simplestCubicRoot₀_mem_order`,
  `Papers.arxiv_2306_11331.simplestCubicRoot₁_mem_order`,
  `Papers.arxiv_2306_11331.simplestCubicRoot₂_mem_order`,
  `Papers.arxiv_2306_11331.simplestCubicUnit₀`,
  `Papers.arxiv_2306_11331.simplestCubicUnit₁`,
  `Papers.arxiv_2306_11331.simplestCubicUnit₂`: membership and unit structure of
  $\lambda_0, \lambda_1, \lambda_2$ in $\mathbb{Z}[\lambda_0]$.
* `Papers.arxiv_2306_11331.simplestCubicConj₁`,
  `Papers.arxiv_2306_11331.simplestCubicConj₂`: the cyclic conjugate real embeddings
  $\sigma_1, \sigma_2 : \mathbb{Z}[\lambda_0] \to \mathbb{R}$.
* `Papers.arxiv_2306_11331.log_simplestCubicRoot_int_linearIndependent`,
  `Papers.arxiv_2306_11331.simplestCubicOrder_unit_zpow_inj`,
  `Papers.arxiv_2306_11331.exists_simplestCubicOrder_unit_zpow`: $\mathbb{Z}$-linear
  independence of $\log \lambda_0, \log |\lambda_2|$, uniqueness of signed power
  representations, and Thomas's fundamental-unit theorem for $\mathbb{Z}[\lambda_0]^\times$
  for all $n \ge 2$.
-/

public section

namespace Papers.arxiv_2306_11331

open Polynomial PaperLib.Polynomial PaperLib.NumberField

/-! ### 1. The Simplest Cubic Field `ℚ(λ₀)` and Its Degree -/

/-- The simplest cubic number field `ℚ(λ₀) ⊆ ℝ`. -/
noncomputable abbrev SimplestCubicField (n : ℤ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ({simplestCubicRoot₀ n} : Set ℝ)

private lemma aeval_simplestCubic_rat (n : ℤ) (x : ℝ) :
    Polynomial.aeval x ((simplestCubic n).map (Int.castRingHom ℚ)) =
      ((simplestCubic n).map (Int.castRingHom ℝ)).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval_map]
  exact congrArg (fun f : ℤ →+* ℝ ↦ Polynomial.eval₂ f x (simplestCubic n))
    (Subsingleton.elim _ _)

private lemma isIntegral_rat_simplestCubicRoot₀ {n : ℤ} (hn : 2 ≤ n) :
    IsIntegral ℚ (simplestCubicRoot₀ n) := by
  refine ⟨(simplestCubic n).map (Int.castRingHom ℚ), (simplestCubic_monic n).map _, ?_⟩
  rw [← Polynomial.aeval_def, aeval_simplestCubic_rat]
  exact simplestCubicRoot₀_eval hn

private lemma minpoly_rat_simplestCubicRoot₀ {n : ℤ} (hn : 2 ≤ n) :
    minpoly ℚ (simplestCubicRoot₀ n) = (simplestCubic n).map (Int.castRingHom ℚ) := by
  refine (minpoly.eq_of_irreducible_of_monic (irreducible_simplestCubic_rat n) ?_
    ((simplestCubic_monic n).map _)).symm
  rw [aeval_simplestCubic_rat]
  exact simplestCubicRoot₀_eval hn

/-- For `n ≥ 2`, the simplest cubic field `ℚ(λ₀)` has degree `3` over `ℚ`. -/
theorem simplestCubicField_finrank {n : ℤ} (hn : 2 ≤ n) :
    Module.finrank ℚ (SimplestCubicField n) = 3 := by
  rw [SimplestCubicField, IntermediateField.adjoin.finrank (isIntegral_rat_simplestCubicRoot₀ hn),
    minpoly_rat_simplestCubicRoot₀ hn,
    Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int,
    simplestCubic_natDegree]

/-! ### 2. The Simplest Cubic Order `ℤ[λ₀]` and Integral Basis `{1, λ₀, λ₀²}` -/

/-- The simplest cubic order `ℤ[λ₀] ⊆ ℝ`. -/
noncomputable def simplestCubicOrder (n : ℤ) : Subring ℝ :=
  Subring.closure ({simplestCubicRoot₀ n} : Set ℝ)

/-- Definitional expansion of `simplestCubicOrder`. -/
theorem simplestCubicOrder_def (n : ℤ) :
    simplestCubicOrder n = Subring.closure ({simplestCubicRoot₀ n} : Set ℝ) := by
  rfl

private lemma root_cubic_rel {n : ℤ} {x : ℝ}
    (hx : ((simplestCubic n).map (Int.castRingHom ℝ)).eval x = 0) :
    x ^ 3 = ((n : ℝ) - 1) * x ^ 2 + ((n : ℝ) + 2) * x + 1 := by
  rw [simplestCubic_eval] at hx
  linarith

private lemma root_fourth_rel {n : ℤ} {x : ℝ}
    (hx : ((simplestCubic n).map (Int.castRingHom ℝ)).eval x = 0) :
    x ^ 4 = (((n : ℝ) - 1) ^ 2 + ((n : ℝ) + 2)) * x ^ 2 +
      (((n : ℝ) - 1) * ((n : ℝ) + 2) + 1) * x + ((n : ℝ) - 1) := by
  have h3 := root_cubic_rel hx
  calc
    x ^ 4 = x * x ^ 3 := by ring
    _ = x * (((n : ℝ) - 1) * x ^ 2 + ((n : ℝ) + 2) * x + 1) := by rw [h3]
    _ = ((n : ℝ) - 1) * x ^ 3 + ((n : ℝ) + 2) * x ^ 2 + x := by ring
    _ = ((n : ℝ) - 1) * (((n : ℝ) - 1) * x ^ 2 + ((n : ℝ) + 2) * x + 1) +
          ((n : ℝ) + 2) * x ^ 2 + x := by rw [h3]
    _ = _ := by ring

private lemma poly_mul_reduction {n : ℤ} {x : ℝ}
    (hx : ((simplestCubic n).map (Int.castRingHom ℝ)).eval x = 0)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    ((a₁ : ℝ) + (b₁ : ℝ) * x + (c₁ : ℝ) * x ^ 2) *
        ((a₂ : ℝ) + (b₂ : ℝ) * x + (c₂ : ℝ) * x ^ 2) =
      ((a₁ * a₂ + (b₁ * c₂ + c₁ * b₂) + c₁ * c₂ * (n - 1) : ℤ) : ℝ) +
      ((a₁ * b₂ + b₁ * a₂ + (b₁ * c₂ + c₁ * b₂) * (n + 2) +
          c₁ * c₂ * ((n - 1) * (n + 2) + 1) : ℤ) : ℝ) * x +
      ((a₁ * c₂ + b₁ * b₂ + c₁ * a₂ + (b₁ * c₂ + c₁ * b₂) * (n - 1) +
          c₁ * c₂ * ((n - 1) ^ 2 + (n + 2)) : ℤ) : ℝ) * x ^ 2 := by
  have h3 := root_cubic_rel hx
  have h4 := root_fourth_rel hx
  have hexp : ((a₁ : ℝ) + (b₁ : ℝ) * x + (c₁ : ℝ) * x ^ 2) *
        ((a₂ : ℝ) + (b₂ : ℝ) * x + (c₂ : ℝ) * x ^ 2) =
      (a₁ : ℝ) * a₂ + ((a₁ : ℝ) * b₂ + b₁ * a₂) * x +
        ((a₁ : ℝ) * c₂ + b₁ * b₂ + c₁ * a₂) * x ^ 2 +
        ((b₁ : ℝ) * c₂ + c₁ * b₂) * x ^ 3 + (c₁ : ℝ) * c₂ * x ^ 4 := by ring
  rw [hexp, h3, h4]
  push_cast
  ring

private lemma exists_order_coords {n : ℤ} (hn : 2 ≤ n) {w : ℝ} (hw : w ∈ simplestCubicOrder n) :
    ∃ a b c : ℤ, w = (a : ℝ) + (b : ℝ) * simplestCubicRoot₀ n +
      (c : ℝ) * simplestCubicRoot₀ n ^ 2 := by
  rw [simplestCubicOrder_def] at hw
  refine Subring.closure_induction (p := fun w _ ↦ ∃ a b c : ℤ,
    w = (a : ℝ) + (b : ℝ) * simplestCubicRoot₀ n + (c : ℝ) * simplestCubicRoot₀ n ^ 2)
    ?_ ?_ ?_ ?_ ?_ ?_ hw
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    refine ⟨0, 1, 0, ?_⟩
    simp [hx]
  · exact ⟨0, 0, 0, by norm_num⟩
  · exact ⟨1, 0, 0, by norm_num⟩
  · rintro x y _ _ ⟨a₁, b₁, c₁, hx⟩ ⟨a₂, b₂, c₂, hy⟩
    refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, ?_⟩
    rw [hx, hy]
    push_cast
    ring
  · rintro x _ ⟨a, b, c, hx⟩
    refine ⟨-a, -b, -c, ?_⟩
    rw [hx]
    push_cast
    ring
  · rintro x y _ _ ⟨a₁, b₁, c₁, hx⟩ ⟨a₂, b₂, c₂, hy⟩
    rw [hx, hy, poly_mul_reduction (simplestCubicRoot₀_eval hn)]
    exact ⟨_, _, _, rfl⟩

private lemma order_coords_unique {n : ℤ} (hn : 2 ≤ n) {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (h : (a₁ : ℝ) + (b₁ : ℝ) * simplestCubicRoot₀ n + (c₁ : ℝ) * simplestCubicRoot₀ n ^ 2 =
      (a₂ : ℝ) + (b₂ : ℝ) * simplestCubicRoot₀ n + (c₂ : ℝ) * simplestCubicRoot₀ n ^ 2) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  let p : ℚ[X] := C ((a₁ - a₂ : ℤ) : ℚ) + C ((b₁ - b₂ : ℤ) : ℚ) * X +
    C ((c₁ - c₂ : ℤ) : ℚ) * X ^ 2
  have hp_eval : Polynomial.aeval (simplestCubicRoot₀ n) p = 0 := by
    simp only [p, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast,
      Rat.cast_intCast]
    push_cast
    linarith
  have hdvd : minpoly ℚ (simplestCubicRoot₀ n) ∣ p := minpoly.dvd ℚ _ hp_eval
  have hdeg_min : (minpoly ℚ (simplestCubicRoot₀ n)).natDegree = 3 := by
    rw [minpoly_rat_simplestCubicRoot₀ hn,
      Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int,
      simplestCubic_natDegree]
  have hp_zero : p = 0 := by
    by_contra hp_ne
    have hle : (minpoly ℚ (simplestCubicRoot₀ n)).natDegree ≤ p.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hp_ne
    have hp_deg : p.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · rw [Polynomial.natDegree_C]; omega
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    omega
  have hc0 : p.coeff 0 = 0 := by rw [hp_zero]; simp
  have hc1 : p.coeff 1 = 0 := by rw [hp_zero]; simp
  have hc2 : p.coeff 2 = 0 := by rw [hp_zero]; simp
  simp only [p, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero,
    coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte] at hc0
  simp only [p, coeff_add, coeff_C_succ, zero_add, coeff_C_mul, coeff_X_one, mul_one,
    coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, mul_zero, add_zero] at hc1
  simp only [p, coeff_add, coeff_C_succ, zero_add, coeff_C_mul, coeff_X,
    coeff_X_pow, ↓reduceIte, mul_one] at hc2
  norm_num at hc2
  have ha : (a₁ - a₂ : ℤ) = 0 := by exact_mod_cast hc0
  have hb : (b₁ - b₂ : ℤ) = 0 := by exact_mod_cast hc1
  have hc : (c₁ - c₂ : ℤ) = 0 := by exact_mod_cast hc2
  exact ⟨by omega, by omega, by omega⟩

/-- Membership of `simplestCubicRoot₀ n` in `simplestCubicOrder n`. -/
theorem simplestCubicRoot₀_mem_order {n : ℤ} (_hn : 2 ≤ n) :
    simplestCubicRoot₀ n ∈ simplestCubicOrder n :=
  Subring.subset_closure (Set.mem_singleton _)

private lemma simplestCubicRoot₂_eq_poly {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₂ n =
      ((n + 1 : ℤ) : ℝ) + ((n - 1 : ℤ) : ℝ) * simplestCubicRoot₀ n -
        simplestCubicRoot₀ n ^ 2 := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  have h3 := root_cubic_rel (simplestCubicRoot₀_eval hn)
  rw [simplestCubicRoot₂_def]
  field_simp
  push_cast
  linarith

private lemma simplestCubicRoot₁_eq_poly {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₁ n =
      ((-2 : ℤ) : ℝ) + ((-n : ℤ) : ℝ) * simplestCubicRoot₀ n + simplestCubicRoot₀ n ^ 2 := by
  have hsum := simplestCubicRoot_sum_eq hn
  have h2 := simplestCubicRoot₂_eq_poly hn
  push_cast at h2 ⊢
  linarith

/-- Membership of `simplestCubicRoot₂ n` in `simplestCubicOrder n`. -/
theorem simplestCubicRoot₂_mem_order {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₂ n ∈ simplestCubicOrder n := by
  rw [simplestCubicRoot₂_eq_poly hn]
  have h0 := simplestCubicRoot₀_mem_order hn
  exact sub_mem (add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) h0)) (pow_mem h0 2)

/-- Membership of `simplestCubicRoot₁ n` in `simplestCubicOrder n`. -/
theorem simplestCubicRoot₁_mem_order {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₁ n ∈ simplestCubicOrder n := by
  rw [simplestCubicRoot₁_eq_poly hn]
  have h0 := simplestCubicRoot₀_mem_order hn
  exact add_mem (add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) h0)) (pow_mem h0 2)

/-- The unit `λ₀ ∈ (ℤ[λ₀])ˣ` for `n ≥ 2`. -/
noncomputable def simplestCubicUnit₀ (n : ℤ) (hn : 2 ≤ n) : (simplestCubicOrder n)ˣ where
  val := ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩
  inv := ⟨simplestCubicRoot₁ n * simplestCubicRoot₂ n,
    mul_mem (simplestCubicRoot₁_mem_order hn) (simplestCubicRoot₂_mem_order hn)⟩
  val_inv := Subtype.ext (by
    change simplestCubicRoot₀ n * (simplestCubicRoot₁ n * simplestCubicRoot₂ n) = 1
    linarith [simplestCubicRoot_prod_eq_one hn])
  inv_val := Subtype.ext (by
    change simplestCubicRoot₁ n * simplestCubicRoot₂ n * simplestCubicRoot₀ n = 1
    linarith [simplestCubicRoot_prod_eq_one hn])

/-- The unit `λ₁ ∈ (ℤ[λ₀])ˣ` for `n ≥ 2`. -/
noncomputable def simplestCubicUnit₁ (n : ℤ) (hn : 2 ≤ n) : (simplestCubicOrder n)ˣ where
  val := ⟨simplestCubicRoot₁ n, simplestCubicRoot₁_mem_order hn⟩
  inv := ⟨simplestCubicRoot₀ n * simplestCubicRoot₂ n,
    mul_mem (simplestCubicRoot₀_mem_order hn) (simplestCubicRoot₂_mem_order hn)⟩
  val_inv := Subtype.ext (by
    change simplestCubicRoot₁ n * (simplestCubicRoot₀ n * simplestCubicRoot₂ n) = 1
    linarith [simplestCubicRoot_prod_eq_one hn])
  inv_val := Subtype.ext (by
    change simplestCubicRoot₀ n * simplestCubicRoot₂ n * simplestCubicRoot₁ n = 1
    linarith [simplestCubicRoot_prod_eq_one hn])

/-- The unit `λ₂ ∈ (ℤ[λ₀])ˣ` for `n ≥ 2`. -/
noncomputable def simplestCubicUnit₂ (n : ℤ) (hn : 2 ≤ n) : (simplestCubicOrder n)ˣ where
  val := ⟨simplestCubicRoot₂ n, simplestCubicRoot₂_mem_order hn⟩
  inv := ⟨simplestCubicRoot₀ n * simplestCubicRoot₁ n,
    mul_mem (simplestCubicRoot₀_mem_order hn) (simplestCubicRoot₁_mem_order hn)⟩
  val_inv := Subtype.ext (by
    change simplestCubicRoot₂ n * (simplestCubicRoot₀ n * simplestCubicRoot₁ n) = 1
    linarith [simplestCubicRoot_prod_eq_one hn])
  inv_val := Subtype.ext (by
    change simplestCubicRoot₀ n * simplestCubicRoot₁ n * simplestCubicRoot₂ n = 1
    linarith [simplestCubicRoot_prod_eq_one hn])

@[simp]
theorem coe_simplestCubicUnit₀ (n : ℤ) (hn : 2 ≤ n) :
    ((simplestCubicUnit₀ n hn : simplestCubicOrder n) : ℝ) = simplestCubicRoot₀ n := by
  rfl

@[simp]
theorem coe_simplestCubicUnit₁ (n : ℤ) (hn : 2 ≤ n) :
    ((simplestCubicUnit₁ n hn : simplestCubicOrder n) : ℝ) = simplestCubicRoot₁ n := by
  rfl

@[simp]
theorem coe_simplestCubicUnit₂ (n : ℤ) (hn : 2 ≤ n) :
    ((simplestCubicUnit₂ n hn : simplestCubicOrder n) : ℝ) = simplestCubicRoot₂ n := by
  rfl

/-! ### 3. Conjugate Real Embeddings `σ₁, σ₂ : ℤ[λ₀] →+* ℝ` and Integer Norms -/

private noncomputable def orderCoords {n : ℤ} (hn : 2 ≤ n) (w : simplestCubicOrder n) :
    ℤ × ℤ × ℤ :=
  let a := Classical.choose (exists_order_coords hn w.2)
  let b := Classical.choose (Classical.choose_spec (exists_order_coords hn w.2))
  let c := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (exists_order_coords hn w.2)))
  (a, b, c)

private lemma orderCoords_spec {n : ℤ} (hn : 2 ≤ n) (w : simplestCubicOrder n) :
    (w : ℝ) = ((orderCoords hn w).1 : ℝ) +
      ((orderCoords hn w).2.1 : ℝ) * simplestCubicRoot₀ n +
      ((orderCoords hn w).2.2 : ℝ) * simplestCubicRoot₀ n ^ 2 :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_order_coords hn w.2)))

private lemma orderCoords_eq_of_eq {n : ℤ} (hn : 2 ≤ n) (w : simplestCubicOrder n)
    {a b c : ℤ}
    (h : (w : ℝ) = (a : ℝ) + (b : ℝ) * simplestCubicRoot₀ n +
      (c : ℝ) * simplestCubicRoot₀ n ^ 2) :
    orderCoords hn w = (a, b, c) := by
  obtain ⟨ha, hb, hc⟩ := order_coords_unique hn ((orderCoords_spec hn w).symm.trans h)
  exact Prod.ext ha (Prod.ext hb hc)

private noncomputable def evalAtRoot {n : ℤ} (hn : 2 ≤ n) (x : ℝ)
    (hx : ((simplestCubic n).map (Int.castRingHom ℝ)).eval x = 0) :
    simplestCubicOrder n →+* ℝ where
  toFun w := ((orderCoords hn w).1 : ℝ) + ((orderCoords hn w).2.1 : ℝ) * x +
    ((orderCoords hn w).2.2 : ℝ) * x ^ 2
  map_one' := by
    have h := orderCoords_eq_of_eq hn (1 : simplestCubicOrder n) (a := 1) (b := 0) (c := 0)
      (by simp)
    simp [h]
  map_zero' := by
    have h := orderCoords_eq_of_eq hn (0 : simplestCubicOrder n) (a := 0) (b := 0) (c := 0)
      (by simp)
    simp [h]
  map_add' u v := by
    have hu := orderCoords_spec hn u
    have hv := orderCoords_spec hn v
    have huv := orderCoords_eq_of_eq hn (u + v)
      (a := (orderCoords hn u).1 + (orderCoords hn v).1)
      (b := (orderCoords hn u).2.1 + (orderCoords hn v).2.1)
      (c := (orderCoords hn u).2.2 + (orderCoords hn v).2.2) (by
        change (u : ℝ) + (v : ℝ) = _
        rw [hu, hv]
        push_cast
        ring)
    simp only [huv]
    push_cast
    ring
  map_mul' u v := by
    have hu := orderCoords_spec hn u
    have hv := orderCoords_spec hn v
    set a₁ := (orderCoords hn u).1
    set b₁ := (orderCoords hn u).2.1
    set c₁ := (orderCoords hn u).2.2
    set a₂ := (orderCoords hn v).1
    set b₂ := (orderCoords hn v).2.1
    set c₂ := (orderCoords hn v).2.2
    have huv := orderCoords_eq_of_eq hn (u * v)
      (a := a₁ * a₂ + (b₁ * c₂ + c₁ * b₂) + c₁ * c₂ * (n - 1))
      (b := a₁ * b₂ + b₁ * a₂ + (b₁ * c₂ + c₁ * b₂) * (n + 2) +
        c₁ * c₂ * ((n - 1) * (n + 2) + 1))
      (c := a₁ * c₂ + b₁ * b₂ + c₁ * a₂ + (b₁ * c₂ + c₁ * b₂) * (n - 1) +
        c₁ * c₂ * ((n - 1) ^ 2 + (n + 2))) (by
        change (u : ℝ) * (v : ℝ) = _
        rw [hu, hv, poly_mul_reduction (simplestCubicRoot₀_eval hn)])
    simp only [huv]
    exact (poly_mul_reduction hx a₁ b₁ c₁ a₂ b₂ c₂).symm

/-- First conjugate real embedding `σ₁ : ℤ[λ₀] →+* ℝ` sending `λ₀ ↦ λ₁`. -/
noncomputable def simplestCubicConj₁ {n : ℤ} (hn : 2 ≤ n) : simplestCubicOrder n →+* ℝ :=
  evalAtRoot hn (simplestCubicRoot₁ n) (simplestCubicRoot₁_eval hn)

/-- Second conjugate real embedding `σ₂ : ℤ[λ₀] →+* ℝ` sending `λ₀ ↦ λ₂`. -/
noncomputable def simplestCubicConj₂ {n : ℤ} (hn : 2 ≤ n) : simplestCubicOrder n →+* ℝ :=
  evalAtRoot hn (simplestCubicRoot₂ n) (simplestCubicRoot₂_eval hn)

private lemma simplestCubicConj₁_of_coords {n : ℤ} (hn : 2 ≤ n) (w : simplestCubicOrder n)
    {a b c : ℤ}
    (h : (w : ℝ) = (a : ℝ) + (b : ℝ) * simplestCubicRoot₀ n +
      (c : ℝ) * simplestCubicRoot₀ n ^ 2) :
    simplestCubicConj₁ hn w =
      (a : ℝ) + (b : ℝ) * simplestCubicRoot₁ n + (c : ℝ) * simplestCubicRoot₁ n ^ 2 := by
  have hc := orderCoords_eq_of_eq hn w h
  change ((orderCoords hn w).1 : ℝ) + ((orderCoords hn w).2.1 : ℝ) * simplestCubicRoot₁ n +
    ((orderCoords hn w).2.2 : ℝ) * simplestCubicRoot₁ n ^ 2 = _
  rw [hc]

private lemma simplestCubicConj₂_of_coords {n : ℤ} (hn : 2 ≤ n) (w : simplestCubicOrder n)
    {a b c : ℤ}
    (h : (w : ℝ) = (a : ℝ) + (b : ℝ) * simplestCubicRoot₀ n +
      (c : ℝ) * simplestCubicRoot₀ n ^ 2) :
    simplestCubicConj₂ hn w =
      (a : ℝ) + (b : ℝ) * simplestCubicRoot₂ n + (c : ℝ) * simplestCubicRoot₂ n ^ 2 := by
  have hc := orderCoords_eq_of_eq hn w h
  change ((orderCoords hn w).1 : ℝ) + ((orderCoords hn w).2.1 : ℝ) * simplestCubicRoot₂ n +
    ((orderCoords hn w).2.2 : ℝ) * simplestCubicRoot₂ n ^ 2 = _
  rw [hc]

/-- `σ₁(λ₀) = λ₁`. -/
theorem simplestCubicConj₁_root₀ {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicConj₁ hn ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ =
      simplestCubicRoot₁ n := by
  rw [simplestCubicConj₁_of_coords hn _ (a := 0) (b := 1) (c := 0) (by simp)]
  simp

/-- `σ₂(λ₀) = λ₂`. -/
theorem simplestCubicConj₂_root₀ {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicConj₂ hn ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ =
      simplestCubicRoot₂ n := by
  rw [simplestCubicConj₂_of_coords hn _ (a := 0) (b := 1) (c := 0) (by simp)]
  simp

private lemma mobius_poly_eq {n : ℤ} {x : ℝ} (hx0 : x ≠ 0)
    (hx : ((simplestCubic n).map (Int.castRingHom ℝ)).eval x = 0) :
    ((n + 1 : ℤ) : ℝ) + ((n - 1 : ℤ) : ℝ) * x + ((-1 : ℤ) : ℝ) * x ^ 2 = -(x + 1) / x := by
  have h3 := root_cubic_rel hx
  field_simp
  push_cast
  linarith

/-- `σ₁(λ₂) = λ₀`. -/
theorem simplestCubicConj₁_root₂ {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicConj₁ hn ⟨simplestCubicRoot₂ n, simplestCubicRoot₂_mem_order hn⟩ =
      simplestCubicRoot₀ n := by
  have h2 := simplestCubicRoot₂_eq_poly hn
  rw [simplestCubicConj₁_of_coords hn _ (a := n + 1) (b := n - 1) (c := -1) (by
    change simplestCubicRoot₂ n = _
    rw [h2]; push_cast; ring)]
  have hr1_ne : simplestCubicRoot₁ n ≠ 0 := by
    have hprod := simplestCubicRoot_prod_eq_one hn
    intro h0; rw [h0, mul_zero, zero_mul] at hprod; norm_num at hprod
  rw [mobius_poly_eq hr1_ne (simplestCubicRoot₁_eval hn)]
  have hr0_pos := simplestCubicRoot₀_pos hn
  have hdef := simplestCubicRoot₁_def n
  rw [hdef]
  field_simp
  ring

/-- `σ₂(λ₂) = λ₁`. -/
theorem simplestCubicConj₂_root₂ {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicConj₂ hn ⟨simplestCubicRoot₂ n, simplestCubicRoot₂_mem_order hn⟩ =
      simplestCubicRoot₁ n := by
  have h2 := simplestCubicRoot₂_eq_poly hn
  rw [simplestCubicConj₂_of_coords hn _ (a := n + 1) (b := n - 1) (c := -1) (by
    change simplestCubicRoot₂ n = _
    rw [h2]; push_cast; ring)]
  have hr2_ne : simplestCubicRoot₂ n ≠ 0 := by
    have hprod := simplestCubicRoot_prod_eq_one hn
    intro h0; rw [h0, mul_zero] at hprod; norm_num at hprod
  rw [mobius_poly_eq hr2_ne (simplestCubicRoot₂_eval hn)]
  have h01 := simplestCubicRoot₁_eq_of_root₂ hn
  have hr0_pos := simplestCubicRoot₀_pos hn
  have h1def := simplestCubicRoot₁_def n
  have h2def := simplestCubicRoot₂_def n
  rw [h1def, h2def]
  field_simp
  ring

private lemma simplestCubicRoot_pair_sum {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₀ n * simplestCubicRoot₁ n +
      simplestCubicRoot₁ n * simplestCubicRoot₂ n +
      simplestCubicRoot₂ n * simplestCubicRoot₀ n = -((n : ℝ) + 2) := by
  have hev := congrArg (Polynomial.eval (1 : ℝ)) (simplestCubic_map_eq_prod hn)
  rw [simplestCubic_eval] at hev
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hev
  have hsum := simplestCubicRoot_sum_eq hn
  have hprod := simplestCubicRoot_prod_eq_one hn
  have hexp :
      (1 - simplestCubicRoot₀ n) * (1 - simplestCubicRoot₁ n) * (1 - simplestCubicRoot₂ n) =
        1 - (simplestCubicRoot₀ n + simplestCubicRoot₁ n + simplestCubicRoot₂ n) +
          (simplestCubicRoot₀ n * simplestCubicRoot₁ n +
            simplestCubicRoot₁ n * simplestCubicRoot₂ n +
            simplestCubicRoot₂ n * simplestCubicRoot₀ n) -
          simplestCubicRoot₀ n * simplestCubicRoot₁ n * simplestCubicRoot₂ n := by ring
  linarith

private lemma norm_order_mem_int {n : ℤ} (hn : 2 ≤ n) (w : simplestCubicOrder n) :
    ∃ m : ℤ, (w : ℝ) * simplestCubicConj₁ hn w * simplestCubicConj₂ hn w = (m : ℝ) := by
  set a := (orderCoords hn w).1
  set b := (orderCoords hn w).2.1
  set c := (orderCoords hn w).2.2
  have hw0 : (w : ℝ) = (a : ℝ) + (b : ℝ) * simplestCubicRoot₀ n +
      (c : ℝ) * simplestCubicRoot₀ n ^ 2 := orderCoords_spec hn w
  have hw1 : simplestCubicConj₁ hn w = (a : ℝ) + (b : ℝ) * simplestCubicRoot₁ n +
      (c : ℝ) * simplestCubicRoot₁ n ^ 2 := simplestCubicConj₁_of_coords hn w hw0
  have hw2 : simplestCubicConj₂ hn w = (a : ℝ) + (b : ℝ) * simplestCubicRoot₂ n +
      (c : ℝ) * simplestCubicRoot₂ n ^ 2 := simplestCubicConj₂_of_coords hn w hw0
  set e₁ : ℤ := n - 1
  set e₂ : ℤ := -(n + 2)
  set e₃ : ℤ := 1
  refine ⟨a ^ 3 + a ^ 2 * b * e₁ + a ^ 2 * c * (e₁ ^ 2 - 2 * e₂) +
      a * b ^ 2 * e₂ + a * b * c * (e₁ * e₂ - 3 * e₃) +
      a * c ^ 2 * (e₂ ^ 2 - 2 * e₁ * e₃) +
      b ^ 3 * e₃ + b ^ 2 * c * (e₁ * e₃) + b * c ^ 2 * (e₂ * e₃) + c ^ 3 * e₃ ^ 2, ?_⟩
  rw [hw0, hw1, hw2]
  have he1 : simplestCubicRoot₀ n + simplestCubicRoot₁ n + simplestCubicRoot₂ n = (e₁ : ℝ) := by
    simpa [e₁] using simplestCubicRoot_sum_eq hn
  have he2 : simplestCubicRoot₀ n * simplestCubicRoot₁ n +
      simplestCubicRoot₁ n * simplestCubicRoot₂ n +
      simplestCubicRoot₂ n * simplestCubicRoot₀ n = (e₂ : ℝ) := by
    simpa [e₂] using simplestCubicRoot_pair_sum hn
  have he3 : simplestCubicRoot₀ n * simplestCubicRoot₁ n * simplestCubicRoot₂ n = (e₃ : ℝ) := by
    simpa [e₃] using simplestCubicRoot_prod_eq_one hn
  push_cast
  rw [← he1, ← he2, ← he3]
  ring

private lemma unit_norm_abs_eq_one {n : ℤ} (hn : 2 ≤ n) (u : (simplestCubicOrder n)ˣ) :
    |(u : ℝ) * simplestCubicConj₁ hn (u : simplestCubicOrder n) *
      simplestCubicConj₂ hn (u : simplestCubicOrder n)| = 1 := by
  obtain ⟨m, hm⟩ := norm_order_mem_int hn (u : simplestCubicOrder n)
  obtain ⟨k, hk⟩ := norm_order_mem_int hn ((u⁻¹ : (simplestCubicOrder n)ˣ) : simplestCubicOrder n)
  have hmul : ((m : ℝ) * (k : ℝ)) = 1 := by
    rw [← hm, ← hk]
    have h0 : ((u : simplestCubicOrder n) : ℝ) *
        (((u⁻¹ : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) : ℝ) = 1 := by
      rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, OneMemClass.coe_one]
    have h1 : simplestCubicConj₁ hn (u : simplestCubicOrder n) *
        simplestCubicConj₁ hn ((u⁻¹ : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have h2 : simplestCubicConj₂ hn (u : simplestCubicOrder n) *
        simplestCubicConj₂ hn ((u⁻¹ : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    calc
      ((u : simplestCubicOrder n) : ℝ) * simplestCubicConj₁ hn (u : simplestCubicOrder n) *
          simplestCubicConj₂ hn (u : simplestCubicOrder n) *
          ((((u⁻¹ : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) : ℝ) *
            simplestCubicConj₁ hn ((u⁻¹ : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) *
            simplestCubicConj₂ hn ((u⁻¹ : (simplestCubicOrder n)ˣ) : simplestCubicOrder n))
        = (((u : simplestCubicOrder n) : ℝ) *
            (((u⁻¹ : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) : ℝ)) *
          (simplestCubicConj₁ hn (u : simplestCubicOrder n) *
            simplestCubicConj₁ hn ((u⁻¹ : (simplestCubicOrder n)ˣ) : simplestCubicOrder n)) *
          (simplestCubicConj₂ hn (u : simplestCubicOrder n) *
            simplestCubicConj₂ hn ((u⁻¹ : (simplestCubicOrder n)ˣ) : simplestCubicOrder n)) := by
          ring
      _ = 1 := by rw [h0, h1, h2]; ring
  have hmk : m * k = 1 := by exact_mod_cast hmul
  have hm_pm : m = 1 ∨ m = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hmk
  rw [hm]
  rcases hm_pm with rfl | rfl <;> norm_num

/-! ### 4. Linear Independence of `log λ₀` and `log |λ₂|` and Uniqueness -/

private lemma coe_units_inv_sc {n : ℤ} (u : (simplestCubicOrder n)ˣ) :
    (((u⁻¹ : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) : ℝ) = (u : ℝ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, OneMemClass.coe_one]

private lemma coe_units_zpow_sc {n : ℤ} (u : (simplestCubicOrder n)ˣ) (k : ℤ) :
    (((u ^ k : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) : ℝ) = (u : ℝ) ^ k := by
  rcases k with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      Subring.coe_pow]
  · rw [zpow_negSucc, zpow_negSucc, coe_units_inv_sc, Units.val_pow_eq_pow_val, Subring.coe_pow]

private lemma conj_units_inv {n : ℤ} (φ : simplestCubicOrder n →+* ℝ)
    (u : (simplestCubicOrder n)ˣ) :
    φ (u⁻¹ : (simplestCubicOrder n)ˣ) = (φ u)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]

private lemma conj_units_zpow {n : ℤ} (φ : simplestCubicOrder n →+* ℝ)
    (u : (simplestCubicOrder n)ˣ) (k : ℤ) :
    φ (u ^ k : (simplestCubicOrder n)ˣ) = (φ u) ^ k := by
  rcases k with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
  · rw [zpow_negSucc, zpow_negSucc, conj_units_inv, Units.val_pow_eq_pow_val, map_pow]

private lemma root₂_lt_neg_one_sc {n : ℤ} (hn : 2 ≤ n) : simplestCubicRoot₂ n < -1 := by
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  linarith [simplestCubicRoot₂_lt hn, one_div_pos.mpr hn0]

private lemma root₁_neg_sc {n : ℤ} (hn : 2 ≤ n) : simplestCubicRoot₁ n < 0 := by
  have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 := simplestCubicRoot₁_lt hn
  have h2 : -1 / ((n : ℝ) + 2) < 0 := by
    rw [neg_div]
    exact neg_neg_of_pos (one_div_pos.mpr hn0)
  exact h1.trans h2

/-- For `n ≥ 2`, `log λ₀` and `log |λ₂|` are `ℤ`-linearly independent. -/
theorem log_simplestCubicRoot_int_linearIndependent {n : ℤ} (hn : 2 ≤ n) {a b : ℤ}
    (h : (a : ℝ) * Real.log (simplestCubicRoot₀ n) +
      (b : ℝ) * Real.log |simplestCubicRoot₂ n| = 0) :
    a = 0 ∧ b = 0 := by
  have hr0_pos : 0 < simplestCubicRoot₀ n := simplestCubicRoot₀_pos hn
  have hr2_abs_pos : 0 < |simplestCubicRoot₂ n| :=
    abs_pos.mpr (by linarith [root₂_lt_neg_one_sc hn])
  have hr1_abs_pos : 0 < |simplestCubicRoot₁ n| := abs_pos.mpr (root₁_neg_sc hn).ne
  let u : (simplestCubicOrder n)ˣ :=
    simplestCubicUnit₀ n hn ^ a * simplestCubicUnit₂ n hn ^ b
  have hu_val : ((u : simplestCubicOrder n) : ℝ) =
      simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b := by
    simp only [u, Units.val_mul, Subring.coe_mul, coe_units_zpow_sc,
      coe_simplestCubicUnit₀, coe_simplestCubicUnit₂]
  have hu_abs : |((u : simplestCubicOrder n) : ℝ)| = 1 := by
    have hlog : Real.log |((u : simplestCubicOrder n) : ℝ)| = 0 := by
      rw [hu_val, abs_mul, abs_zpow, abs_zpow, abs_of_pos hr0_pos,
        Real.log_mul (zpow_ne_zero _ hr0_pos.ne') (zpow_ne_zero _ hr2_abs_pos.ne'),
        Real.log_zpow, Real.log_zpow, h]
    have hpos : 0 < |((u : simplestCubicOrder n) : ℝ)| :=
      abs_pos.mpr (by
        rw [hu_val]
        exact mul_ne_zero (zpow_ne_zero _ hr0_pos.ne')
          (zpow_ne_zero _ (by linarith [root₂_lt_neg_one_sc hn])))
    rw [← Real.exp_log hpos, hlog, Real.exp_zero]
  have hu_pm : (u : simplestCubicOrder n) = 1 ∨ (u : simplestCubicOrder n) = -1 := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hu_abs with h1 | h1
    · left; exact Subtype.ext h1
    · right; exact Subtype.ext h1
  have hconj1_abs : |simplestCubicConj₁ hn (u : simplestCubicOrder n)| = 1 := by
    rcases hu_pm with h1 | h1
    · rw [h1, map_one, abs_one]
    · rw [h1, map_neg, map_one, abs_neg, abs_one]
  have hconj1_eq : simplestCubicConj₁ hn (u : simplestCubicOrder n) =
      simplestCubicRoot₁ n ^ a * simplestCubicRoot₀ n ^ b := by
    simp only [u, Units.val_mul, map_mul, conj_units_zpow]
    have h0' : (simplestCubicUnit₀ n hn : simplestCubicOrder n) =
        ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ :=
      Subtype.ext (coe_simplestCubicUnit₀ n hn)
    have h2' : (simplestCubicUnit₂ n hn : simplestCubicOrder n) =
        ⟨simplestCubicRoot₂ n, simplestCubicRoot₂_mem_order hn⟩ :=
      Subtype.ext (coe_simplestCubicUnit₂ n hn)
    rw [h0', h2', simplestCubicConj₁_root₀ hn, simplestCubicConj₁_root₂ hn]
  have hlin2 : (a : ℝ) * Real.log |simplestCubicRoot₁ n| +
      (b : ℝ) * Real.log (simplestCubicRoot₀ n) = 0 := by
    have hlog1 : Real.log |simplestCubicConj₁ hn (u : simplestCubicOrder n)| = 0 := by
      rw [hconj1_abs, Real.log_one]
    rw [hconj1_eq, abs_mul, abs_zpow, abs_zpow, abs_of_pos hr0_pos,
      Real.log_mul (zpow_ne_zero _ hr1_abs_pos.ne') (zpow_ne_zero _ hr0_pos.ne'),
      Real.log_zpow, Real.log_zpow] at hlog1
    exact hlog1
  have hsum := log_abs_simplestCubicRoot_sum_eq_zero hn
  have hlog0_pos : 0 < Real.log (simplestCubicRoot₀ n) := by
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact (Real.log_pos hn1).trans (log_simplestCubicRoot₀_gt hn)
  have hdet : ((a : ℝ) ^ 2 - (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) *
      Real.log (simplestCubicRoot₀ n) = 0 := by
    have hlin2' : ((b : ℝ) - (a : ℝ)) * Real.log (simplestCubicRoot₀ n) -
        (a : ℝ) * Real.log |simplestCubicRoot₂ n| = 0 := by
      linear_combination hlin2 - (a : ℝ) * hsum
    linear_combination (a : ℝ) * h + (b : ℝ) * hlin2'
  have hquad : (a : ℝ) ^ 2 - (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 = 0 :=
    (mul_eq_zero.mp hdet).resolve_right hlog0_pos.ne'
  have hsq : (2 * (a : ℝ) - (b : ℝ)) ^ 2 + 3 * (b : ℝ) ^ 2 = 0 := by linarith
  have hb0 : (b : ℝ) = 0 := by nlinarith
  have ha0 : (a : ℝ) = 0 := by nlinarith
  exact ⟨by exact_mod_cast ha0, by exact_mod_cast hb0⟩

/-- Uniqueness of signed power representations `ε * λ₀^a * λ₂^b` for `n ≥ 2`. -/
theorem simplestCubicOrder_unit_zpow_inj {n : ℤ} (hn : 2 ≤ n)
    {ε₁ ε₂ a₁ b₁ a₂ b₂ : ℤ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (h : (ε₁ : ℝ) * simplestCubicRoot₀ n ^ a₁ * simplestCubicRoot₂ n ^ b₁ =
      (ε₂ : ℝ) * simplestCubicRoot₀ n ^ a₂ * simplestCubicRoot₂ n ^ b₂) :
    ε₁ = ε₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hr0_pos : 0 < simplestCubicRoot₀ n := simplestCubicRoot₀_pos hn
  have hr2_ne : simplestCubicRoot₂ n ≠ 0 := by linarith [root₂_lt_neg_one_sc hn]
  have hr2_abs_pos : 0 < |simplestCubicRoot₂ n| := abs_pos.mpr hr2_ne
  have hε1_abs : |(ε₁ : ℝ)| = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
  have hε2_abs : |(ε₂ : ℝ)| = 1 := by rcases hε₂ with rfl | rfl <;> norm_num
  have habs := congrArg (fun x : ℝ ↦ Real.log |x|) h
  simp only [abs_mul, abs_zpow, hε1_abs, hε2_abs, one_mul, abs_of_pos hr0_pos] at habs
  rw [Real.log_mul (zpow_ne_zero _ hr0_pos.ne') (zpow_ne_zero _ hr2_abs_pos.ne'),
    Real.log_mul (zpow_ne_zero _ hr0_pos.ne') (zpow_ne_zero _ hr2_abs_pos.ne'),
    Real.log_zpow, Real.log_zpow, Real.log_zpow, Real.log_zpow] at habs
  have hlin : ((a₁ - a₂ : ℤ) : ℝ) * Real.log (simplestCubicRoot₀ n) +
      ((b₁ - b₂ : ℤ) : ℝ) * Real.log |simplestCubicRoot₂ n| = 0 := by
    push_cast; linarith
  obtain ⟨ha, hb⟩ := log_simplestCubicRoot_int_linearIndependent hn hlin
  have ha_eq : a₁ = a₂ := by omega
  have hb_eq : b₁ = b₂ := by omega
  subst ha_eq; subst hb_eq
  have hne : simplestCubicRoot₀ n ^ a₁ * simplestCubicRoot₂ n ^ b₁ ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hr0_pos.ne') (zpow_ne_zero _ hr2_ne)
  have hε_eq : (ε₁ : ℝ) = (ε₂ : ℝ) := by
    have h' :
        ((ε₁ : ℝ) - (ε₂ : ℝ)) *
          (simplestCubicRoot₀ n ^ a₁ * simplestCubicRoot₂ n ^ b₁) = 0 := by
      linarith
    have := (mul_eq_zero.mp h').resolve_right hne
    linarith
  exact ⟨by exact_mod_cast hε_eq, rfl, rfl⟩

/-! ### 5. Thomas's Fundamental-Unit Theorem for `ℤ[λ₀]` (`n ≥ 2`) -/

private lemma disc_simplestCubicRoots {n : ℤ} (hn : 2 ≤ n) :
    ((simplestCubicRoot₀ n - simplestCubicRoot₁ n) *
      (simplestCubicRoot₁ n - simplestCubicRoot₂ n) *
      (simplestCubicRoot₂ n - simplestCubicRoot₀ n)) ^ 2 =
      ((n : ℝ) ^ 2 + (n : ℝ) + 7) ^ 2 := by
  have he1 := simplestCubicRoot_sum_eq hn
  have he2 := simplestCubicRoot_pair_sum hn
  have he3 := simplestCubicRoot_prod_eq_one hn
  set r0 := simplestCubicRoot₀ n
  set r1 := simplestCubicRoot₁ n
  set r2 := simplestCubicRoot₂ n
  have hpoly : ((r0 - r1) * (r1 - r2) * (r2 - r0)) ^ 2 =
      (r0 + r1 + r2) ^ 2 * (r0 * r1 + r1 * r2 + r2 * r0) ^ 2 -
        4 * (r0 * r1 + r1 * r2 + r2 * r0) ^ 3 -
        4 * (r0 + r1 + r2) ^ 3 * (r0 * r1 * r2) -
        27 * (r0 * r1 * r2) ^ 2 +
        18 * (r0 + r1 + r2) * (r0 * r1 + r1 * r2 + r2 * r0) * (r0 * r1 * r2) := by ring
  rw [hpoly, he1, he2, he3]
  ring

private lemma disc_order_ge {n : ℤ} (hn : 2 ≤ n) (w : simplestCubicOrder n)
    (hw_not_int : (orderCoords hn w).2.1 ≠ 0 ∨ (orderCoords hn w).2.2 ≠ 0) :
    ((n : ℝ) ^ 2 + (n : ℝ) + 7) ^ 2 ≤
      (((w : ℝ) - simplestCubicConj₁ hn w) *
        (simplestCubicConj₁ hn w - simplestCubicConj₂ hn w) *
        (simplestCubicConj₂ hn w - (w : ℝ))) ^ 2 := by
  set a := (orderCoords hn w).1
  set b := (orderCoords hn w).2.1
  set c := (orderCoords hn w).2.2
  have hw0 : (w : ℝ) = (a : ℝ) + (b : ℝ) * simplestCubicRoot₀ n +
      (c : ℝ) * simplestCubicRoot₀ n ^ 2 := orderCoords_spec hn w
  have hw1 : simplestCubicConj₁ hn w = (a : ℝ) + (b : ℝ) * simplestCubicRoot₁ n +
      (c : ℝ) * simplestCubicRoot₁ n ^ 2 := simplestCubicConj₁_of_coords hn w hw0
  have hw2 : simplestCubicConj₂ hn w = (a : ℝ) + (b : ℝ) * simplestCubicRoot₂ n +
      (c : ℝ) * simplestCubicRoot₂ n ^ 2 := simplestCubicConj₂_of_coords hn w hw0
  set X : ℤ := b + (n - 1) * c
  set Y : ℤ := c
  set P : ℤ := X ^ 3 - (n - 1) * X ^ 2 * Y - (n + 2) * X * Y ^ 2 - Y ^ 3
  have he1 := simplestCubicRoot_sum_eq hn
  have he2 := simplestCubicRoot_pair_sum hn
  have he3 := simplestCubicRoot_prod_eq_one hn
  have hfac : ((w : ℝ) - simplestCubicConj₁ hn w) *
        (simplestCubicConj₁ hn w - simplestCubicConj₂ hn w) *
        (simplestCubicConj₂ hn w - (w : ℝ)) =
      (simplestCubicRoot₀ n - simplestCubicRoot₁ n) *
        (simplestCubicRoot₁ n - simplestCubicRoot₂ n) *
        (simplestCubicRoot₂ n - simplestCubicRoot₀ n) * (P : ℝ) := by
    rw [hw0, hw1, hw2]
    have hstep :
        (((a : ℝ) + (b : ℝ) * simplestCubicRoot₀ n + (c : ℝ) * simplestCubicRoot₀ n ^ 2) -
            ((a : ℝ) + (b : ℝ) * simplestCubicRoot₁ n + (c : ℝ) * simplestCubicRoot₁ n ^ 2)) *
          (((a : ℝ) + (b : ℝ) * simplestCubicRoot₁ n + (c : ℝ) * simplestCubicRoot₁ n ^ 2) -
            ((a : ℝ) + (b : ℝ) * simplestCubicRoot₂ n + (c : ℝ) * simplestCubicRoot₂ n ^ 2)) *
          (((a : ℝ) + (b : ℝ) * simplestCubicRoot₂ n + (c : ℝ) * simplestCubicRoot₂ n ^ 2) -
            ((a : ℝ) + (b : ℝ) * simplestCubicRoot₀ n + (c : ℝ) * simplestCubicRoot₀ n ^ 2)) =
        (simplestCubicRoot₀ n - simplestCubicRoot₁ n) *
          (simplestCubicRoot₁ n - simplestCubicRoot₂ n) *
          (simplestCubicRoot₂ n - simplestCubicRoot₀ n) *
          (((b : ℝ) + (c : ℝ) * (simplestCubicRoot₀ n + simplestCubicRoot₁ n)) *
            ((b : ℝ) + (c : ℝ) * (simplestCubicRoot₁ n + simplestCubicRoot₂ n)) *
            ((b : ℝ) + (c : ℝ) * (simplestCubicRoot₂ n + simplestCubicRoot₀ n))) := by ring
    rw [hstep]
    congr 1
    have h01 : simplestCubicRoot₀ n + simplestCubicRoot₁ n = (n : ℝ) - 1 - simplestCubicRoot₂ n :=
      by linarith
    have h12 : simplestCubicRoot₁ n + simplestCubicRoot₂ n = (n : ℝ) - 1 - simplestCubicRoot₀ n :=
      by linarith
    have h20 : simplestCubicRoot₂ n + simplestCubicRoot₀ n = (n : ℝ) - 1 - simplestCubicRoot₁ n :=
      by linarith
    rw [h01, h12, h20]
    have hP : (P : ℝ) = ((X : ℝ) - (Y : ℝ) * simplestCubicRoot₂ n) *
        ((X : ℝ) - (Y : ℝ) * simplestCubicRoot₀ n) *
        ((X : ℝ) - (Y : ℝ) * simplestCubicRoot₁ n) := by
      simp only [P, X, Y]
      push_cast
      have hcubic : ∀ u v : ℝ,
          (u - v * simplestCubicRoot₂ n) * (u - v * simplestCubicRoot₀ n) *
            (u - v * simplestCubicRoot₁ n) =
          u ^ 3 - (simplestCubicRoot₀ n + simplestCubicRoot₁ n + simplestCubicRoot₂ n) * u ^ 2 * v +
            (simplestCubicRoot₀ n * simplestCubicRoot₁ n +
              simplestCubicRoot₁ n * simplestCubicRoot₂ n +
              simplestCubicRoot₂ n * simplestCubicRoot₀ n) * u * v ^ 2 -
            (simplestCubicRoot₀ n * simplestCubicRoot₁ n * simplestCubicRoot₂ n) * v ^ 3 := by
        intro u v; ring
      rw [hcubic, he1, he2, he3]
      ring
    rw [hP]
    simp only [X, Y]
    push_cast
    ring
  have hP_ne : P ≠ 0 := by
    intro hP0
    by_cases hc0 : c = 0
    · have hb0 : b ≠ 0 := hw_not_int.resolve_right (not_not.mpr hc0)
      have hX : X = b := by simp [X, hc0]
      have hY : Y = 0 := hc0
      simp only [P, hX, hY] at hP0
      ring_nf at hP0
      exact hb0 (eq_zero_of_pow_eq_zero hP0)
    · have hirr := irreducible_simplestCubic_rat n
      have hroot : ((simplestCubic n).map (Int.castRingHom ℚ)).eval ((X : ℚ) / (Y : ℚ)) = 0 := by
        rw [simplestCubic_eval]
        have hY0 : (Y : ℚ) ≠ 0 := by exact_mod_cast hc0
        have hP_rat : (X : ℚ) ^ 3 - ((n : ℚ) - 1) * (X : ℚ) ^ 2 * (Y : ℚ) -
            ((n : ℚ) + 2) * (X : ℚ) * (Y : ℚ) ^ 2 - (Y : ℚ) ^ 3 = 0 := by
          exact_mod_cast hP0
        field_simp
        linarith
      have hlin_dvd : Polynomial.X - Polynomial.C ((X : ℚ) / (Y : ℚ)) ∣
          (simplestCubic n).map (Int.castRingHom ℚ) :=
        Polynomial.dvd_iff_isRoot.mpr hroot
      obtain ⟨q, hq⟩ := hlin_dvd
      rcases hirr.isUnit_or_isUnit hq with hu | hu
      · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
        simp at hdeg
      · have hdeg_q := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hdeg_lhs : ((simplestCubic n).map (Int.castRingHom ℚ)).natDegree = 3 := by
          rw [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int,
            simplestCubic_natDegree]
        have hq_ne : q ≠ 0 := hu.ne_zero
        have hlin_ne : (Polynomial.X - Polynomial.C ((X : ℚ) / (Y : ℚ)) : ℚ[X]) ≠ 0 :=
          Polynomial.X_sub_C_ne_zero _
        have hdeg_rhs :
            ((Polynomial.X - Polynomial.C ((X : ℚ) / (Y : ℚ))) * q).natDegree = 1 := by
          rw [Polynomial.natDegree_mul hlin_ne hq_ne, Polynomial.natDegree_X_sub_C, hdeg_q]
        rw [hq] at hdeg_lhs
        omega
  have hP_sq : (1 : ℝ) ≤ (P : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ P ^ 2 := by
      have hpos : 0 < P ^ 2 := sq_pos_of_ne_zero hP_ne
      omega
    exact_mod_cast h1
  rw [hfac, mul_pow, disc_simplestCubicRoots hn]
  nlinarith [sq_nonneg ((n : ℝ) ^ 2 + (n : ℝ) + 7)]

private lemma disc_le_half_sum_sq_cube (x₀ x₁ x₂ : ℝ) :
    ((x₀ - x₁) * (x₁ - x₂) * (x₂ - x₀)) ^ 2 ≤ (1 / 2 : ℝ) * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) ^ 3 := by
  set d₁ : ℝ := x₀ - x₁
  set d₂ : ℝ := x₁ - x₂
  have hq_nonneg : 0 ≤ d₁ ^ 2 + d₁ * d₂ + d₂ ^ 2 := by
    have : d₁ ^ 2 + d₁ * d₂ + d₂ ^ 2 = (d₁ + d₂ / 2) ^ 2 + 3 / 4 * d₂ ^ 2 := by ring
    nlinarith [sq_nonneg (d₁ + d₂ / 2), sq_nonneg d₂]
  have hident : 4 * (d₁ ^ 2 + d₁ * d₂ + d₂ ^ 2) ^ 3 - 27 * d₁ ^ 2 * d₂ ^ 2 * (d₁ + d₂) ^ 2 =
      (d₁ - d₂) ^ 2 * (2 * d₁ + d₂) ^ 2 * (d₁ + 2 * d₂) ^ 2 := by ring
  have h1 : 27 * ((x₀ - x₁) * (x₁ - x₂) * (x₂ - x₀)) ^ 2 ≤
      4 * (d₁ ^ 2 + d₁ * d₂ + d₂ ^ 2) ^ 3 := by
    have hprod : ((x₀ - x₁) * (x₁ - x₂) * (x₂ - x₀)) ^ 2 = d₁ ^ 2 * d₂ ^ 2 * (d₁ + d₂) ^ 2 := by
      simp only [d₁, d₂]; ring
    rw [hprod]
    have hnn : 0 ≤ (d₁ - d₂) ^ 2 * (2 * d₁ + d₂) ^ 2 * (d₁ + 2 * d₂) ^ 2 := by positivity
    linarith
  have h2 : d₁ ^ 2 + d₁ * d₂ + d₂ ^ 2 ≤ (3 / 2 : ℝ) * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) := by
    have hdiff : (3 / 2 : ℝ) * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) - (d₁ ^ 2 + d₁ * d₂ + d₂ ^ 2) =
        (1 / 2 : ℝ) * (x₀ + x₁ + x₂) ^ 2 := by
      simp only [d₁, d₂]; ring
    nlinarith [sq_nonneg (x₀ + x₁ + x₂)]
  have h3 : (d₁ ^ 2 + d₁ * d₂ + d₂ ^ 2) ^ 3 ≤
      ((3 / 2 : ℝ) * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2)) ^ 3 :=
    pow_le_pow_left₀ hq_nonneg h2 3
  linarith [show 4 * ((3 / 2 : ℝ) * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2)) ^ 3 =
    27 * ((1 / 2 : ℝ) * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) ^ 3) by ring]

private lemma exists_shift_span_le_one (p q r : ℝ) (hsum : p + q + r = 0) :
    ∃ k₀ k₁ k₂ : ℤ, k₀ + k₁ + k₂ = 0 ∧
      |(p - k₀) - (q - k₁)| ≤ 1 ∧
      |(q - k₁) - (r - k₂)| ≤ 1 ∧
      |(r - k₂) - (p - k₀)| ≤ 1 := by
  let fp : ℝ := Int.fract p
  let fq : ℝ := Int.fract q
  let fr : ℝ := Int.fract r
  have hfp0 : 0 ≤ fp := Int.fract_nonneg p
  have hfp1 : fp < 1 := Int.fract_lt_one p
  have hfq0 : 0 ≤ fq := Int.fract_nonneg q
  have hfq1 : fq < 1 := Int.fract_lt_one q
  have hfr0 : 0 ≤ fr := Int.fract_nonneg r
  have hfr1 : fr < 1 := Int.fract_lt_one r
  let ip : ℤ := ⌊p⌋
  let iq : ℤ := ⌊q⌋
  let ir : ℤ := ⌊r⌋
  have hp_eq : p - (ip : ℝ) = fp := rfl
  have hq_eq : q - (iq : ℝ) = fq := rfl
  have hr_eq : r - (ir : ℝ) = fr := rfl
  have hfsum_int : fp + fq + fr = -((ip + iq + ir : ℤ) : ℝ) := by
    push_cast; linarith
  set s : ℤ := -(ip + iq + ir)
  have hfsum : fp + fq + fr = (s : ℝ) := by simpa [s] using hfsum_int
  have hs0 : 0 ≤ s := by
    have : (0 : ℝ) ≤ (s : ℝ) := by linarith
    exact_mod_cast this
  have hs2 : s ≤ 2 := by
    have : (s : ℝ) < 3 := by linarith
    have : s < 3 := by exact_mod_cast this
    omega
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hs_cases with hs | hs | hs
  · refine ⟨ip, iq, ir, by omega, ?_, ?_, ?_⟩
    · rw [hp_eq, hq_eq, abs_le]; constructor <;> linarith
    · rw [hq_eq, hr_eq, abs_le]; constructor <;> linarith
    · rw [hr_eq, hp_eq, abs_le]; constructor <;> linarith
  · rcases le_total fp fq with hpq | hqp
    · rcases le_total fq fr with hqr | hrq
      · refine ⟨ip, iq, ir + 1, by omega, ?_, ?_, ?_⟩
        · rw [hp_eq, hq_eq, abs_le]; constructor <;> linarith
        · push_cast; rw [abs_le]; constructor <;> linarith
        · push_cast; rw [abs_le]; constructor <;> linarith
      · refine ⟨ip, iq + 1, ir, by omega, ?_, ?_, ?_⟩
        · push_cast; rw [abs_le]; constructor <;> linarith
        · push_cast; rw [abs_le]; constructor <;> linarith
        · rw [hr_eq, hp_eq, abs_le]; constructor <;> linarith
    · rcases le_total fp fr with hpr | hrp
      · refine ⟨ip, iq, ir + 1, by omega, ?_, ?_, ?_⟩
        · rw [hp_eq, hq_eq, abs_le]; constructor <;> linarith
        · push_cast; rw [abs_le]; constructor <;> linarith
        · push_cast; rw [abs_le]; constructor <;> linarith
      · refine ⟨ip + 1, iq, ir, by omega, ?_, ?_, ?_⟩
        · push_cast; rw [abs_le]; constructor <;> linarith
        · rw [hq_eq, hr_eq, abs_le]; constructor <;> linarith
        · push_cast; rw [abs_le]; constructor <;> linarith
  · rcases le_total fp fq with hpq | hqp
    · rcases le_total fp fr with hpr | hrp
      · refine ⟨ip, iq + 1, ir + 1, by omega, ?_, ?_, ?_⟩
        · push_cast; rw [abs_le]; constructor <;> linarith
        · push_cast; rw [abs_le]; constructor <;> linarith
        · push_cast; rw [abs_le]; constructor <;> linarith
      · refine ⟨ip + 1, iq + 1, ir, by omega, ?_, ?_, ?_⟩
        · push_cast; rw [abs_le]; constructor <;> linarith
        · push_cast; rw [abs_le]; constructor <;> linarith
        · push_cast; rw [abs_le]; constructor <;> linarith
    · rcases le_total fq fr with hqr | hrq
      · refine ⟨ip + 1, iq, ir + 1, by omega, ?_, ?_, ?_⟩
        · push_cast; rw [abs_le]; constructor <;> linarith
        · push_cast; rw [abs_le]; constructor <;> linarith
        · push_cast; rw [abs_le]; constructor <;> linarith
      · refine ⟨ip + 1, iq + 1, ir, by omega, ?_, ?_, ?_⟩
        · push_cast; rw [abs_le]; constructor <;> linarith
        · push_cast; rw [abs_le]; constructor <;> linarith
        · push_cast; rw [abs_le]; constructor <;> linarith

private lemma exp_convex_three {α β γ x y z : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1) :
    Real.exp (α * x + β * y + γ * z) ≤
      α * Real.exp x + β * Real.exp y + γ * Real.exp z := by
  by_cases hαβ : α + β = 0
  · have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    have hγ1 : γ = 1 := by linarith
    simp [hα0, hβ0, hγ1]
  · have hpos : 0 < α + β := lt_of_le_of_ne (by linarith) (Ne.symm hαβ)
    have h1 : Real.exp ((α + β) * ((α / (α + β)) * x + (β / (α + β)) * y) + γ * z) ≤
        (α + β) * Real.exp ((α / (α + β)) * x + (β / (α + β)) * y) + γ * Real.exp z :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hpos.le hγ (by linarith)
    have h2 : Real.exp ((α / (α + β)) * x + (β / (α + β)) * y) ≤
        (α / (α + β)) * Real.exp x + (β / (α + β)) * Real.exp y :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (div_nonneg hα hpos.le)
        (div_nonneg hβ hpos.le) (by field_simp)
    have hcomb : (α + β) * ((α / (α + β)) * x + (β / (α + β)) * y) + γ * z =
        α * x + β * y + γ * z := by field_simp
    have hcomb2 : (α + β) * ((α / (α + β)) * Real.exp x + (β / (α + β)) * Real.exp y) =
        α * Real.exp x + β * Real.exp y := by field_simp
    rw [hcomb] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hpos.le]

private noncomputable def hexSum (A B p q r : ℝ) : ℝ :=
  Real.exp (2 * (p * A - r * B)) + Real.exp (2 * (q * A - p * B)) +
    Real.exp (2 * (r * A - q * B))

private lemma hexSum_cyclic (A B p q r : ℝ) :
    hexSum A B q r p = hexSum A B p q r := by
  simp only [hexSum]; ring

private lemma hexSum_le_max_of_ordered (A B p q r : ℝ)
    (hsum : p + q + r = 0) (hpq : q ≤ p) (hqr : r ≤ q) (hspan : p - r ≤ 1) :
    hexSum A B p q r ≤
      max (3 : ℝ) (max (hexSum A B (2 / 3) (-1 / 3) (-1 / 3))
        (hexSum A B (-2 / 3) (1 / 3) (1 / 3))) := by
  set α : ℝ := p - q
  set β : ℝ := q - r
  set γ : ℝ := 1 - (p - r)
  have hα : 0 ≤ α := by linarith
  have hβ : 0 ≤ β := by linarith
  have hγ : 0 ≤ γ := by linarith
  have hαβγ : α + β + γ = 1 := by simp only [α, β, γ]; ring
  have hr_eq : r = -(p + q) := by linarith
  have h1 : 2 * (p * A - r * B) =
      α * (2 * ((2 / 3 : ℝ) * A - (-1 / 3 : ℝ) * B)) +
      β * (2 * ((1 / 3 : ℝ) * A - (-2 / 3 : ℝ) * B)) + γ * 0 := by
    simp only [α, β, γ, hr_eq]; ring
  have h2 : 2 * (q * A - p * B) =
      α * (2 * ((-1 / 3 : ℝ) * A - (2 / 3 : ℝ) * B)) +
      β * (2 * ((1 / 3 : ℝ) * A - (1 / 3 : ℝ) * B)) + γ * 0 := by
    simp only [α, β, γ, hr_eq]; ring
  have h3 : 2 * (r * A - q * B) =
      α * (2 * ((-1 / 3 : ℝ) * A - (-1 / 3 : ℝ) * B)) +
      β * (2 * ((-2 / 3 : ℝ) * A - (1 / 3 : ℝ) * B)) + γ * 0 := by
    simp only [α, β, γ, hr_eq]; ring
  have he1 := exp_convex_three hα hβ hγ hαβγ
    (x := 2 * ((2 / 3 : ℝ) * A - (-1 / 3 : ℝ) * B))
    (y := 2 * ((1 / 3 : ℝ) * A - (-2 / 3 : ℝ) * B)) (z := 0)
  have he2 := exp_convex_three hα hβ hγ hαβγ
    (x := 2 * ((-1 / 3 : ℝ) * A - (2 / 3 : ℝ) * B))
    (y := 2 * ((1 / 3 : ℝ) * A - (1 / 3 : ℝ) * B)) (z := 0)
  have he3 := exp_convex_three hα hβ hγ hαβγ
    (x := 2 * ((-1 / 3 : ℝ) * A - (-1 / 3 : ℝ) * B))
    (y := 2 * ((-2 / 3 : ℝ) * A - (1 / 3 : ℝ) * B)) (z := 0)
  rw [← h1] at he1; rw [← h2] at he2; rw [← h3] at he3
  simp only [Real.exp_zero, mul_one] at he1 he2 he3
  have hcyc : hexSum A B (1 / 3) (1 / 3) (-2 / 3) = hexSum A B (-2 / 3) (1 / 3) (1 / 3) := by
    rw [hexSum_cyclic, hexSum_cyclic]
  set M := max (3 : ℝ) (max (hexSum A B (2 / 3) (-1 / 3) (-1 / 3))
    (hexSum A B (-2 / 3) (1 / 3) (1 / 3)))
  have hM3 : (3 : ℝ) ≤ M := le_max_left _ _
  have hMv1 : hexSum A B (2 / 3) (-1 / 3) (-1 / 3) ≤ M :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hMv2 : hexSum A B (1 / 3) (1 / 3) (-2 / 3) ≤ M := by
    rw [hcyc]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hsum_le : hexSum A B p q r ≤
      α * hexSum A B (2 / 3) (-1 / 3) (-1 / 3) +
      β * hexSum A B (1 / 3) (1 / 3) (-2 / 3) + γ * 3 := by
    simp only [hexSum]; linarith
  calc
    hexSum A B p q r ≤ α * hexSum A B (2 / 3) (-1 / 3) (-1 / 3) +
        β * hexSum A B (1 / 3) (1 / 3) (-2 / 3) + γ * 3 := hsum_le
    _ ≤ α * M + β * M + γ * M := by nlinarith
    _ = M := by nlinarith

private lemma hexSum_le_max_of_ordered_alt (A B p q r : ℝ)
    (hsum : p + q + r = 0) (hpr : r ≤ p) (hrq : q ≤ r) (hspan : p - q ≤ 1) :
    hexSum A B p q r ≤
      max (3 : ℝ) (max (hexSum A B (2 / 3) (-1 / 3) (-1 / 3))
        (hexSum A B (-2 / 3) (1 / 3) (1 / 3))) := by
  set α : ℝ := p - r
  set β : ℝ := r - q
  set γ : ℝ := 1 - (p - q)
  have hα : 0 ≤ α := by linarith
  have hβ : 0 ≤ β := by linarith
  have hγ : 0 ≤ γ := by linarith
  have hαβγ : α + β + γ = 1 := by simp only [α, β, γ]; ring
  have hr_eq : r = -(p + q) := by linarith
  have h1 : 2 * (p * A - r * B) =
      α * (2 * ((2 / 3 : ℝ) * A - (-1 / 3 : ℝ) * B)) +
      β * (2 * ((1 / 3 : ℝ) * A - (1 / 3 : ℝ) * B)) + γ * 0 := by
    simp only [α, β, γ, hr_eq]; ring
  have h2 : 2 * (q * A - p * B) =
      α * (2 * ((-1 / 3 : ℝ) * A - (2 / 3 : ℝ) * B)) +
      β * (2 * ((-2 / 3 : ℝ) * A - (1 / 3 : ℝ) * B)) + γ * 0 := by
    simp only [α, β, γ, hr_eq]; ring
  have h3 : 2 * (r * A - q * B) =
      α * (2 * ((-1 / 3 : ℝ) * A - (-1 / 3 : ℝ) * B)) +
      β * (2 * ((1 / 3 : ℝ) * A - (-2 / 3 : ℝ) * B)) + γ * 0 := by
    simp only [α, β, γ, hr_eq]; ring
  have he1 := exp_convex_three hα hβ hγ hαβγ
    (x := 2 * ((2 / 3 : ℝ) * A - (-1 / 3 : ℝ) * B))
    (y := 2 * ((1 / 3 : ℝ) * A - (1 / 3 : ℝ) * B)) (z := 0)
  have he2 := exp_convex_three hα hβ hγ hαβγ
    (x := 2 * ((-1 / 3 : ℝ) * A - (2 / 3 : ℝ) * B))
    (y := 2 * ((-2 / 3 : ℝ) * A - (1 / 3 : ℝ) * B)) (z := 0)
  have he3 := exp_convex_three hα hβ hγ hαβγ
    (x := 2 * ((-1 / 3 : ℝ) * A - (-1 / 3 : ℝ) * B))
    (y := 2 * ((1 / 3 : ℝ) * A - (-2 / 3 : ℝ) * B)) (z := 0)
  rw [← h1] at he1; rw [← h2] at he2; rw [← h3] at he3
  simp only [Real.exp_zero, mul_one] at he1 he2 he3
  have hcyc : hexSum A B (1 / 3) (-2 / 3) (1 / 3) = hexSum A B (-2 / 3) (1 / 3) (1 / 3) := by
    rw [← hexSum_cyclic]
  set M := max (3 : ℝ) (max (hexSum A B (2 / 3) (-1 / 3) (-1 / 3))
    (hexSum A B (-2 / 3) (1 / 3) (1 / 3)))
  have hM3 : (3 : ℝ) ≤ M := le_max_left _ _
  have hMv1 : hexSum A B (2 / 3) (-1 / 3) (-1 / 3) ≤ M :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hMv2 : hexSum A B (1 / 3) (-2 / 3) (1 / 3) ≤ M := by
    rw [hcyc]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hsum_le : hexSum A B p q r ≤
      α * hexSum A B (2 / 3) (-1 / 3) (-1 / 3) +
      β * hexSum A B (1 / 3) (-2 / 3) (1 / 3) + γ * 3 := by
    simp only [hexSum]; linarith
  calc
    hexSum A B p q r ≤ α * hexSum A B (2 / 3) (-1 / 3) (-1 / 3) +
        β * hexSum A B (1 / 3) (-2 / 3) (1 / 3) + γ * 3 := hsum_le
    _ ≤ α * M + β * M + γ * M := by nlinarith
    _ = M := by nlinarith

private lemma hexSum_le_max (A B p q r : ℝ) (hsum : p + q + r = 0)
    (hpq : |p - q| ≤ 1) (hqr : |q - r| ≤ 1) (hrp : |r - p| ≤ 1) :
    hexSum A B p q r ≤
      max (3 : ℝ) (max (hexSum A B (2 / 3) (-1 / 3) (-1 / 3))
        (hexSum A B (-2 / 3) (1 / 3) (1 / 3))) := by
  have hpq' := abs_le.mp hpq
  have hqr' := abs_le.mp hqr
  have hrp' := abs_le.mp hrp
  rcases le_total q p with hqp | hpq_le
  · rcases le_total r p with hrp_le | hpr_le
    · rcases le_total r q with hrq | hqr_le
      · exact hexSum_le_max_of_ordered A B p q r hsum hqp hrq (by linarith)
      · exact hexSum_le_max_of_ordered_alt A B p q r hsum hrp_le hqr_le (by linarith)
    · rw [← hexSum_cyclic, ← hexSum_cyclic]
      exact hexSum_le_max_of_ordered A B r p q (by linarith) hpr_le hqp (by linarith)
  · rcases le_total r q with hrq | hqr_le
    · rcases le_total r p with hrp_le | hpr_le
      · rw [← hexSum_cyclic]
        exact hexSum_le_max_of_ordered_alt A B q r p (by linarith) hpq_le hrp_le (by linarith)
      · rw [← hexSum_cyclic]
        exact hexSum_le_max_of_ordered A B q r p (by linarith) hrq hpr_le (by linarith)
    · rw [← hexSum_cyclic, ← hexSum_cyclic]
      exact hexSum_le_max_of_ordered_alt A B r p q (by linarith) hqr_le hpq_le (by linarith)

private lemma rpow_two_thirds_lt_of_sq_lt_cube {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x ^ 2 < y ^ 3) : x ^ (2 / 3 : ℝ) < y := by
  have h1 : (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  by_contra hge
  push Not at hge
  have hpow : y ^ 3 ≤ (x ^ (2 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ hy.le hge 3
  linarith

private lemma rpow_two_thirds_gt_of_cube_lt_sq {x y : ℝ} (hx : 0 < x)
    (h : y ^ 3 < x ^ 2) : y < x ^ (2 / 3 : ℝ) := by
  have h1 : (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  by_contra hle
  push Not at hle
  have hpow : (x ^ (2 / 3 : ℝ)) ^ 3 ≤ y ^ 3 :=
    pow_le_pow_left₀ (Real.rpow_nonneg hx.le _) hle 3
  linarith

private lemma hexSum_vertices_lt {n : ℤ} (hn : 2 ≤ n) :
    let A := Real.log (simplestCubicRoot₀ n)
    let B := Real.log |simplestCubicRoot₂ n|
    let D := (n : ℝ) ^ 2 + (n : ℝ) + 7
    (max (3 : ℝ) (max (hexSum A B (2 / 3) (-1 / 3) (-1 / 3))
      (hexSum A B (-2 / 3) (1 / 3) (1 / 3)))) ^ 3 < 2 * D ^ 2 := by
  intro A B D
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr0_pos : 0 < simplestCubicRoot₀ n := simplestCubicRoot₀_pos hn
  have hr2_lt : simplestCubicRoot₂ n < -1 := root₂_lt_neg_one_sc hn
  have hr2_abs_eq : |simplestCubicRoot₂ n| = (simplestCubicRoot₀ n + 1) / simplestCubicRoot₀ n := by
    rw [abs_of_neg (by linarith), simplestCubicRoot₂_def]; ring
  have hr2_abs_pos : 0 < |simplestCubicRoot₂ n| := abs_pos.mpr (by linarith)
  have hr0_gt_five_half : (5 / 2 : ℝ) < simplestCubicRoot₀ n := by
    have hgt := simplestCubicRoot₀_gt hn
    have hge : (5 / 2 : ℝ) ≤ (n : ℝ) + 1 / (n : ℝ) := by
      have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
      rw [show (n : ℝ) + 1 / (n : ℝ) = ((n : ℝ) ^ 2 + 1) / (n : ℝ) by field_simp]
      rw [le_div_iff₀ hn0]; nlinarith
    linarith
  have hr0_lt_add : simplestCubicRoot₀ n < (n : ℝ) + 1 := by
    have hlt := simplestCubicRoot₀_lt hn
    have hle : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn2
    linarith
  have hr2_abs_gt1 : 1 < |simplestCubicRoot₂ n| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hr2_abs_lt : |simplestCubicRoot₂ n| < 7 / 5 := by
    rw [hr2_abs_eq, div_lt_iff₀ hr0_pos]; linarith
  have hD_ge13 : (13 : ℝ) ≤ D := by simp only [D]; nlinarith
  have hD_pos : 0 < D := by linarith
  have hD23_pos : 0 < D ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hD_pos _
  have hD23_gt5 : (5 : ℝ) < D ^ (2 / 3 : ℝ) :=
    rpow_two_thirds_gt_of_cube_lt_sq hD_pos (by nlinarith)
  suffices hlt : max (3 : ℝ) (max (hexSum A B (2 / 3) (-1 / 3) (-1 / 3))
      (hexSum A B (-2 / 3) (1 / 3) (1 / 3))) < (5 / 4 : ℝ) * D ^ (2 / 3 : ℝ) by
    have hnn : 0 ≤ max (3 : ℝ) (max (hexSum A B (2 / 3) (-1 / 3) (-1 / 3))
        (hexSum A B (-2 / 3) (1 / 3) (1 / 3))) :=
      le_trans (by norm_num) (le_max_left _ _)
    have hcube : (max (3 : ℝ) (max (hexSum A B (2 / 3) (-1 / 3) (-1 / 3))
        (hexSum A B (-2 / 3) (1 / 3) (1 / 3)))) ^ 3 < ((5 / 4 : ℝ) * D ^ (2 / 3 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hlt hnn (by norm_num)
    have hD_cube : (D ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = D ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]; norm_num
    have hrhs : ((5 / 4 : ℝ) * D ^ (2 / 3 : ℝ)) ^ 3 = (125 / 64 : ℝ) * D ^ 2 := by
      rw [mul_pow, hD_cube]; norm_num
    rw [hrhs] at hcube
    nlinarith [sq_pos_of_pos hD_pos]
  have hexp_eq : ∀ {x : ℝ} (hx : 0 < x) (e : ℝ), Real.exp (e * Real.log x) = x ^ e := by
    intro x hx e; rw [Real.rpow_def_of_pos hx, mul_comm]
  have h1_lt : (3 : ℝ) < (5 / 4 : ℝ) * D ^ (2 / 3 : ℝ) := by linarith
  have hv1 : hexSum A B (2 / 3) (-1 / 3) (-1 / 3) < (5 / 4 : ℝ) * D ^ (2 / 3 : ℝ) := by
    simp only [hexSum]
    have ht1_eq : Real.exp (2 * ((2 / 3 : ℝ) * A - (-1 / 3 : ℝ) * B)) =
        (simplestCubicRoot₀ n ^ 2 * |simplestCubicRoot₂ n|) ^ (2 / 3 : ℝ) := by
      have harg : 2 * ((2 / 3 : ℝ) * A - (-1 / 3 : ℝ) * B) =
          (2 / 3 : ℝ) * Real.log (simplestCubicRoot₀ n ^ 2 * |simplestCubicRoot₂ n|) := by
        rw [Real.log_mul (pow_ne_zero 2 hr0_pos.ne') hr2_abs_pos.ne', Real.log_pow]
        simp only [A, B, Nat.cast_ofNat]; ring
      rw [harg, hexp_eq (mul_pos (sq_pos_of_pos hr0_pos) hr2_abs_pos)]
    have ht1_base : simplestCubicRoot₀ n ^ 2 * |simplestCubicRoot₂ n| < D := by
      have heq : simplestCubicRoot₀ n ^ 2 * |simplestCubicRoot₂ n| =
          simplestCubicRoot₀ n ^ 2 + simplestCubicRoot₀ n := by
        rw [hr2_abs_eq]; field_simp
      rw [heq]
      have hlt0 := simplestCubicRoot₀_lt hn
      have h2n : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn2
      have h4n2 : 4 / (n : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have hbound : ((n : ℝ) + 2 / (n : ℝ)) ^ 2 + ((n : ℝ) + 2 / (n : ℝ)) =
          (n : ℝ) ^ 2 + (n : ℝ) + 4 + 2 / (n : ℝ) + 4 / (n : ℝ) ^ 2 := by
        field_simp; ring
      have hsq : simplestCubicRoot₀ n ^ 2 < ((n : ℝ) + 2 / (n : ℝ)) ^ 2 :=
        pow_lt_pow_left₀ hlt0 hr0_pos.le (by norm_num)
      simp only [D]; linarith
    have ht1 : Real.exp (2 * ((2 / 3 : ℝ) * A - (-1 / 3 : ℝ) * B)) < D ^ (2 / 3 : ℝ) := by
      rw [ht1_eq]
      exact Real.rpow_lt_rpow (mul_nonneg (sq_nonneg _) hr2_abs_pos.le) ht1_base (by norm_num)
    -- Term 2: exp(-2/3 A - 4/3 B) = ((r0 * |r2|^2)⁻¹)^(2/3) < 11/20
    have ht2_eq : Real.exp (2 * ((-1 / 3 : ℝ) * A - (2 / 3 : ℝ) * B)) =
        ((simplestCubicRoot₀ n * |simplestCubicRoot₂ n| ^ 2)⁻¹) ^ (2 / 3 : ℝ) := by
      have harg : 2 * ((-1 / 3 : ℝ) * A - (2 / 3 : ℝ) * B) =
          (2 / 3 : ℝ) * Real.log ((simplestCubicRoot₀ n * |simplestCubicRoot₂ n| ^ 2)⁻¹) := by
        rw [Real.log_inv, Real.log_mul hr0_pos.ne' (pow_ne_zero 2 hr2_abs_pos.ne'), Real.log_pow]
        simp only [A, B, Nat.cast_ofNat]; ring
      rw [harg, hexp_eq (inv_pos.mpr (mul_pos hr0_pos (sq_pos_of_pos hr2_abs_pos)))]
    have ht2 : Real.exp (2 * ((-1 / 3 : ℝ) * A - (2 / 3 : ℝ) * B)) < 11 / 20 := by
      rw [ht2_eq]
      have hbase : (simplestCubicRoot₀ n * |simplestCubicRoot₂ n| ^ 2)⁻¹ < 2 / 5 := by
        rw [inv_lt_comm₀ (mul_pos hr0_pos (sq_pos_of_pos hr2_abs_pos)) (by norm_num)]
        have hsq1 : 1 < |simplestCubicRoot₂ n| ^ 2 := by nlinarith
        nlinarith
      refine (Real.rpow_lt_rpow (by positivity) hbase (by norm_num)).trans ?_
      exact rpow_two_thirds_lt_of_sq_lt_cube (by norm_num) (by norm_num) (by norm_num)
    -- Term 3: exp(-2/3 A + 2/3 B) = (|r2| / r0)^(2/3) < 7/10
    have ht3_eq : Real.exp (2 * ((-1 / 3 : ℝ) * A - (-1 / 3 : ℝ) * B)) =
        (|simplestCubicRoot₂ n| / simplestCubicRoot₀ n) ^ (2 / 3 : ℝ) := by
      have harg : 2 * ((-1 / 3 : ℝ) * A - (-1 / 3 : ℝ) * B) =
          (2 / 3 : ℝ) * Real.log (|simplestCubicRoot₂ n| / simplestCubicRoot₀ n) := by
        rw [Real.log_div hr2_abs_pos.ne' hr0_pos.ne']
        simp only [A, B]; ring
      rw [harg, hexp_eq (div_pos hr2_abs_pos hr0_pos)]
    have ht3 : Real.exp (2 * ((-1 / 3 : ℝ) * A - (-1 / 3 : ℝ) * B)) < 7 / 10 := by
      rw [ht3_eq]
      have hbase : |simplestCubicRoot₂ n| / simplestCubicRoot₀ n < 14 / 25 := by
        rw [div_lt_iff₀ hr0_pos]; linarith
      refine (Real.rpow_lt_rpow (by positivity) hbase (by norm_num)).trans ?_
      exact rpow_two_thirds_lt_of_sq_lt_cube (by norm_num) (by norm_num) (by norm_num)
    linarith
  -- Vertex 2: (-2/3, 1/3, 1/3)
  have hv2 : hexSum A B (-2 / 3) (1 / 3) (1 / 3) < (5 / 4 : ℝ) * D ^ (2 / 3 : ℝ) := by
    simp only [hexSum]
    have hratio : (n : ℝ) + 1 ≤ (3 / 13 : ℝ) * D := by
      simp only [D]
      nlinarith
    -- Term 1: exp(-4/3 A - 2/3 B) = ((r0^2 * |r2|)⁻¹)^(2/3) < 1/2
    have ht1_eq : Real.exp (2 * ((-2 / 3 : ℝ) * A - (1 / 3 : ℝ) * B)) =
        ((simplestCubicRoot₀ n ^ 2 * |simplestCubicRoot₂ n|)⁻¹) ^ (2 / 3 : ℝ) := by
      have harg : 2 * ((-2 / 3 : ℝ) * A - (1 / 3 : ℝ) * B) =
          (2 / 3 : ℝ) * Real.log ((simplestCubicRoot₀ n ^ 2 * |simplestCubicRoot₂ n|)⁻¹) := by
        rw [Real.log_inv, Real.log_mul (pow_ne_zero 2 hr0_pos.ne') hr2_abs_pos.ne', Real.log_pow]
        simp only [A, B, Nat.cast_ofNat]; ring
      rw [harg, hexp_eq (inv_pos.mpr (mul_pos (sq_pos_of_pos hr0_pos) hr2_abs_pos))]
    have ht1 : Real.exp (2 * ((-2 / 3 : ℝ) * A - (1 / 3 : ℝ) * B)) < 1 / 2 := by
      rw [ht1_eq]
      have hbase : (simplestCubicRoot₀ n ^ 2 * |simplestCubicRoot₂ n|)⁻¹ < 4 / 25 := by
        rw [inv_lt_comm₀ (mul_pos (sq_pos_of_pos hr0_pos) hr2_abs_pos) (by norm_num)]
        have hsq : (25 / 4 : ℝ) < simplestCubicRoot₀ n ^ 2 := by nlinarith
        nlinarith
      refine (Real.rpow_lt_rpow (by positivity) hbase (by norm_num)).trans ?_
      exact rpow_two_thirds_lt_of_sq_lt_cube (by norm_num) (by norm_num) (by norm_num)
    -- Term 2: exp(2/3 A + 4/3 B) = (r0 * |r2|^2)^(2/3) < (3/5) * D^(2/3)
    have ht2_eq : Real.exp (2 * ((1 / 3 : ℝ) * A - (-2 / 3 : ℝ) * B)) =
        (simplestCubicRoot₀ n * |simplestCubicRoot₂ n| ^ 2) ^ (2 / 3 : ℝ) := by
      have harg : 2 * ((1 / 3 : ℝ) * A - (-2 / 3 : ℝ) * B) =
          (2 / 3 : ℝ) * Real.log (simplestCubicRoot₀ n * |simplestCubicRoot₂ n| ^ 2) := by
        rw [Real.log_mul hr0_pos.ne' (pow_ne_zero 2 hr2_abs_pos.ne'), Real.log_pow]
        simp only [A, B, Nat.cast_ofNat]; ring
      rw [harg, hexp_eq (mul_pos hr0_pos (sq_pos_of_pos hr2_abs_pos))]
    have ht2 : Real.exp (2 * ((1 / 3 : ℝ) * A - (-2 / 3 : ℝ) * B)) <
        (3 / 5 : ℝ) * D ^ (2 / 3 : ℝ) := by
      rw [ht2_eq]
      have hbase : simplestCubicRoot₀ n * |simplestCubicRoot₂ n| ^ 2 < (147 / 325 : ℝ) * D := by
        have hsq : |simplestCubicRoot₂ n| ^ 2 < (7 / 5 : ℝ) ^ 2 :=
          pow_lt_pow_left₀ hr2_abs_lt hr2_abs_pos.le (by norm_num)
        have hm1 : simplestCubicRoot₀ n * |simplestCubicRoot₂ n| ^ 2 <
            ((n : ℝ) + 1) * (7 / 5 : ℝ) ^ 2 :=
          mul_lt_mul'' hr0_lt_add hsq hr0_pos.le (sq_nonneg _)
        linarith [show (3 / 13 : ℝ) * (7 / 5 : ℝ) ^ 2 = 147 / 325 by norm_num]
      calc
        (simplestCubicRoot₀ n * |simplestCubicRoot₂ n| ^ 2) ^ (2 / 3 : ℝ)
          < ((147 / 325 : ℝ) * D) ^ (2 / 3 : ℝ) :=
            Real.rpow_lt_rpow (by positivity) hbase (by norm_num)
        _ = (147 / 325 : ℝ) ^ (2 / 3 : ℝ) * D ^ (2 / 3 : ℝ) :=
            Real.mul_rpow (by norm_num) hD_pos.le
        _ < (3 / 5 : ℝ) * D ^ (2 / 3 : ℝ) := by
            gcongr
            exact rpow_two_thirds_lt_of_sq_lt_cube (by norm_num) (by norm_num) (by norm_num)
    -- Term 3: exp(2/3 A - 2/3 B) = (r0 / |r2|)^(2/3) < (2/5) * D^(2/3)
    have ht3_eq : Real.exp (2 * ((1 / 3 : ℝ) * A - (1 / 3 : ℝ) * B)) =
        (simplestCubicRoot₀ n / |simplestCubicRoot₂ n|) ^ (2 / 3 : ℝ) := by
      have harg : 2 * ((1 / 3 : ℝ) * A - (1 / 3 : ℝ) * B) =
          (2 / 3 : ℝ) * Real.log (simplestCubicRoot₀ n / |simplestCubicRoot₂ n|) := by
        rw [Real.log_div hr0_pos.ne' hr2_abs_pos.ne']
        simp only [A, B]; ring
      rw [harg, hexp_eq (div_pos hr0_pos hr2_abs_pos)]
    have ht3 : Real.exp (2 * ((1 / 3 : ℝ) * A - (1 / 3 : ℝ) * B)) <
        (2 / 5 : ℝ) * D ^ (2 / 3 : ℝ) := by
      rw [ht3_eq]
      have hbase : simplestCubicRoot₀ n / |simplestCubicRoot₂ n| < (3 / 13 : ℝ) * D := by
        have hlt1 : simplestCubicRoot₀ n / |simplestCubicRoot₂ n| < simplestCubicRoot₀ n := by
          rw [div_lt_iff₀ hr2_abs_pos]; nlinarith
        linarith
      calc
        (simplestCubicRoot₀ n / |simplestCubicRoot₂ n|) ^ (2 / 3 : ℝ)
          < ((3 / 13 : ℝ) * D) ^ (2 / 3 : ℝ) :=
            Real.rpow_lt_rpow (by positivity) hbase (by norm_num)
        _ = (3 / 13 : ℝ) ^ (2 / 3 : ℝ) * D ^ (2 / 3 : ℝ) :=
            Real.mul_rpow (by norm_num) hD_pos.le
        _ < (2 / 5 : ℝ) * D ^ (2 / 3 : ℝ) := by
            gcongr
            exact rpow_two_thirds_lt_of_sq_lt_cube (by norm_num) (by norm_num) (by norm_num)
    linarith
  exact max_lt h1_lt (max_lt hv1 hv2)

/-- Thomas's fundamental-unit theorem (1979): for every `n ≥ 2`, every unit `u ∈ (ℤ[λ₀])ˣ`
can be written as `u = ε * λ₀^a * λ₂^b` with `ε ∈ {1, -1}` and `a, b ∈ ℤ`. -/
theorem exists_simplestCubicOrder_unit_zpow {n : ℤ} (hn : 2 ≤ n) (u : (simplestCubicOrder n)ˣ) :
    ∃ (ε a b : ℤ), (ε = 1 ∨ ε = -1) ∧
      ((u : simplestCubicOrder n) : ℝ) =
        (ε : ℝ) * simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b := by
  set A : ℝ := Real.log (simplestCubicRoot₀ n)
  set B : ℝ := Real.log |simplestCubicRoot₂ n|
  have hr0_pos : 0 < simplestCubicRoot₀ n := simplestCubicRoot₀_pos hn
  have hr2_abs_pos : 0 < |simplestCubicRoot₂ n| :=
    abs_pos.mpr (by linarith [root₂_lt_neg_one_sc hn])
  have hr1_abs_pos : 0 < |simplestCubicRoot₁ n| := abs_pos.mpr (root₁_neg_sc hn).ne
  have hA_pos : 0 < A := by
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact (Real.log_pos hn1).trans (log_simplestCubicRoot₀_gt hn)
  have hB_pos : 0 < B := Real.log_pos (by
    rw [abs_of_neg (by linarith [root₂_lt_neg_one_sc hn])]; linarith [root₂_lt_neg_one_sc hn])
  have hdet_pos : 0 < A ^ 2 + A * B + B ^ 2 := by positivity
  -- Logarithmic coordinates of u
  set l₀ : ℝ := Real.log |((u : simplestCubicOrder n) : ℝ)|
  set l₁ : ℝ := Real.log |simplestCubicConj₁ hn (u : simplestCubicOrder n)|
  set r₀ : ℝ := (A * l₀ - B * l₁) / (A ^ 2 + A * B + B ^ 2)
  set r₂ : ℝ := ((A + B) * l₀ + A * l₁) / (A ^ 2 + A * B + B ^ 2)
  have hl0_eq : l₀ = r₀ * A + r₂ * B := by
    simp only [r₀, r₂]; field_simp; ring
  have hl1_eq : l₁ = (r₂ - r₀) * A - r₀ * B := by
    simp only [r₀, r₂]; field_simp; ring
  -- Shift (r₀, r₂ - r₀, -r₂) into the fundamental hexagon
  obtain ⟨k₀, k₁, k₂, hksum, hsp1, hsp2, hsp3⟩ :=
    exists_shift_span_le_one r₀ (r₂ - r₀) (-r₂) (by ring)
  set a : ℤ := k₀
  set b : ℤ := -k₂
  let v : (simplestCubicOrder n)ˣ :=
    u * (simplestCubicUnit₀ n hn ^ a * simplestCubicUnit₂ n hn ^ b)⁻¹
  have hv_norm := unit_norm_abs_eq_one hn v
  have hv0_ne : ((v : simplestCubicOrder n) : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul, abs_zero] at hv_norm; norm_num at hv_norm
  have hv1_ne : simplestCubicConj₁ hn (v : simplestCubicOrder n) ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul, abs_zero] at hv_norm; norm_num at hv_norm
  have hv2_ne : simplestCubicConj₂ hn (v : simplestCubicOrder n) ≠ 0 := by
    intro h0; rw [h0, mul_zero, abs_zero] at hv_norm; norm_num at hv_norm
  -- Compute log |v_0|, log |v_1|, log |v_2|
  have h0' : (simplestCubicUnit₀ n hn : simplestCubicOrder n) =
      ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ :=
    Subtype.ext (coe_simplestCubicUnit₀ n hn)
  have h2' : (simplestCubicUnit₂ n hn : simplestCubicOrder n) =
      ⟨simplestCubicRoot₂ n, simplestCubicRoot₂_mem_order hn⟩ :=
    Subtype.ext (coe_simplestCubicUnit₂ n hn)
  have hv0_eq : ((v : simplestCubicOrder n) : ℝ) =
      ((u : simplestCubicOrder n) : ℝ) *
        (simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b)⁻¹ := by
    simp only [v, Units.val_mul, Subring.coe_mul, coe_units_inv_sc,
      coe_units_zpow_sc, coe_simplestCubicUnit₀, coe_simplestCubicUnit₂]
  have hv1_eq : simplestCubicConj₁ hn (v : simplestCubicOrder n) =
      simplestCubicConj₁ hn (u : simplestCubicOrder n) *
        (simplestCubicRoot₁ n ^ a * simplestCubicRoot₀ n ^ b)⁻¹ := by
    simp only [v, Units.val_mul, map_mul, conj_units_inv, conj_units_zpow,
      h0', h2', simplestCubicConj₁_root₀ hn, simplestCubicConj₁_root₂ hn]
  have hu0_ne : ((u : simplestCubicOrder n) : ℝ) ≠ 0 := by
    have hun := unit_norm_abs_eq_one hn u
    intro h0; rw [h0, zero_mul, zero_mul, abs_zero] at hun; norm_num at hun
  have hu1_ne : simplestCubicConj₁ hn (u : simplestCubicOrder n) ≠ 0 := by
    have hun := unit_norm_abs_eq_one hn u
    intro h0; rw [h0, mul_zero, zero_mul, abs_zero] at hun; norm_num at hun
  set p : ℝ := r₀ - (k₀ : ℝ)
  set q : ℝ := (r₂ - r₀) - (k₁ : ℝ)
  set r : ℝ := (-r₂) - (k₂ : ℝ)
  have hpqr_sum : p + q + r = 0 := by
    simp only [p, q, r]
    have : (k₀ : ℝ) + (k₁ : ℝ) + (k₂ : ℝ) = 0 := by exact_mod_cast hksum
    linarith
  have hlv0 : Real.log |((v : simplestCubicOrder n) : ℝ)| = p * A - r * B := by
    rw [hv0_eq, abs_mul, abs_inv, abs_mul, abs_zpow, abs_zpow, abs_of_pos hr0_pos,
      Real.log_mul (abs_ne_zero.mpr hu0_ne)
        (inv_ne_zero (mul_ne_zero (zpow_ne_zero _ hr0_pos.ne') (zpow_ne_zero _ hr2_abs_pos.ne'))),
      Real.log_inv, Real.log_mul (zpow_ne_zero _ hr0_pos.ne') (zpow_ne_zero _ hr2_abs_pos.ne'),
      Real.log_zpow, Real.log_zpow]
    change l₀ + -((a : ℝ) * A + (b : ℝ) * B) = p * A - r * B
    rw [hl0_eq]
    simp only [p, r, a, b]
    push_cast
    ring
  have hlv1 : Real.log |simplestCubicConj₁ hn (v : simplestCubicOrder n)| = q * A - p * B := by
    rw [hv1_eq, abs_mul, abs_inv, abs_mul, abs_zpow, abs_zpow, abs_of_pos hr0_pos,
      Real.log_mul (abs_ne_zero.mpr hu1_ne)
        (inv_ne_zero (mul_ne_zero (zpow_ne_zero _ hr1_abs_pos.ne') (zpow_ne_zero _ hr0_pos.ne'))),
      Real.log_inv, Real.log_mul (zpow_ne_zero _ hr1_abs_pos.ne') (zpow_ne_zero _ hr0_pos.ne'),
      Real.log_zpow, Real.log_zpow]
    have hlog1 : Real.log |simplestCubicRoot₁ n| = -(A + B) := by
      have hsum := log_abs_simplestCubicRoot_sum_eq_zero hn
      change A + Real.log |simplestCubicRoot₁ n| + B = 0 at hsum
      linarith
    rw [hlog1]
    change l₁ + -((a : ℝ) * -(A + B) + (b : ℝ) * A) = q * A - p * B
    rw [hl1_eq]
    have hk : (k₁ : ℝ) = -(k₀ : ℝ) - (k₂ : ℝ) := by
      have : (k₀ : ℝ) + (k₁ : ℝ) + (k₂ : ℝ) = 0 := by exact_mod_cast hksum
      linarith
    simp only [p, q, a, b]
    push_cast
    rw [hk]
    ring
  have hlv2 : Real.log |simplestCubicConj₂ hn (v : simplestCubicOrder n)| = r * A - q * B := by
    have hlog_sum : Real.log |((v : simplestCubicOrder n) : ℝ)| +
        Real.log |simplestCubicConj₁ hn (v : simplestCubicOrder n)| +
        Real.log |simplestCubicConj₂ hn (v : simplestCubicOrder n)| = 0 := by
      have hprod_log : Real.log |((v : simplestCubicOrder n) : ℝ) *
          simplestCubicConj₁ hn (v : simplestCubicOrder n) *
          simplestCubicConj₂ hn (v : simplestCubicOrder n)| = 0 := by
        rw [hv_norm, Real.log_one]
      rw [abs_mul, abs_mul,
        Real.log_mul (mul_ne_zero (abs_ne_zero.mpr hv0_ne) (abs_ne_zero.mpr hv1_ne))
          (abs_ne_zero.mpr hv2_ne),
        Real.log_mul (abs_ne_zero.mpr hv0_ne) (abs_ne_zero.mpr hv1_ne)] at hprod_log
      exact hprod_log
    have hsum_AB : (p * A - r * B) + (q * A - p * B) + (r * A - q * B) = 0 := by
      have : (p + q + r) * (A - B) = 0 := by rw [hpqr_sum, zero_mul]
      linarith
    linarith
  -- Compute sum of squares v₀² + v₁² + v₂² = hexSum A B p q r
  have hsq_sum : ((v : simplestCubicOrder n) : ℝ) ^ 2 +
      (simplestCubicConj₁ hn (v : simplestCubicOrder n)) ^ 2 +
      (simplestCubicConj₂ hn (v : simplestCubicOrder n)) ^ 2 = hexSum A B p q r := by
    have hsq_exp : ∀ {x : ℝ}, x ≠ 0 → x ^ 2 = Real.exp (2 * Real.log |x|) := by
      intro x hx
      rw [mul_comm, Real.exp_mul, Real.exp_log (abs_pos.mpr hx)]
      norm_cast
      exact (sq_abs x).symm
    rw [hsq_exp hv0_ne, hsq_exp hv1_ne, hsq_exp hv2_ne, hlv0, hlv1, hlv2]
    rfl
  -- Deduce v ∈ ℤ (coordinates b_v = c_v = 0)
  have hv_int : (orderCoords hn (v : simplestCubicOrder n)).2.1 = 0 ∧
      (orderCoords hn (v : simplestCubicOrder n)).2.2 = 0 := by
    by_contra hnot
    have hnot' : (orderCoords hn (v : simplestCubicOrder n)).2.1 ≠ 0 ∨
        (orderCoords hn (v : simplestCubicOrder n)).2.2 ≠ 0 := by tauto
    have hdisc_lb := disc_order_ge hn (v : simplestCubicOrder n) hnot'
    have hdisc_ub := disc_le_half_sum_sq_cube ((v : simplestCubicOrder n) : ℝ)
      (simplestCubicConj₁ hn (v : simplestCubicOrder n))
      (simplestCubicConj₂ hn (v : simplestCubicOrder n))
    rw [hsq_sum] at hdisc_ub
    have hhex_le := hexSum_le_max A B p q r hpqr_sum hsp1 hsp2 hsp3
    have hhex_nn : 0 ≤ hexSum A B p q r := by
      simp only [hexSum]; positivity
    have hpow_le : (hexSum A B p q r) ^ 3 ≤
        (max (3 : ℝ) (max (hexSum A B (2 / 3) (-1 / 3) (-1 / 3))
          (hexSum A B (-2 / 3) (1 / 3) (1 / 3)))) ^ 3 :=
      pow_le_pow_left₀ hhex_nn hhex_le 3
    have hvert := hexSum_vertices_lt hn
    linarith
  -- Hence v = ε ∈ {1, -1}
  set ε : ℤ := (orderCoords hn (v : simplestCubicOrder n)).1
  have hv_eq_eps : ((v : simplestCubicOrder n) : ℝ) = (ε : ℝ) := by
    have hspec := orderCoords_spec hn (v : simplestCubicOrder n)
    rw [hv_int.1, hv_int.2] at hspec
    simpa [ε] using hspec
  have hε_pm : ε = 1 ∨ ε = -1 := by
    have hv_sub : (v : simplestCubicOrder n) = (ε : simplestCubicOrder n) := Subtype.ext (by
      simpa using hv_eq_eps)
    rw [hv_sub, map_intCast, map_intCast] at hv_norm
    have hε3 : |(ε : ℝ)| ^ 3 = 1 := by
      have : |(ε : ℝ) * (ε : ℝ) * (ε : ℝ)| = |(ε : ℝ)| ^ 3 := by
        rw [abs_mul, abs_mul]; ring
      simpa [this] using hv_norm
    have hε_abs : |(ε : ℝ)| = 1 := by
      nlinarith [abs_nonneg (ε : ℝ), sq_nonneg (|(ε : ℝ)| - 1)]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hε_abs with h1 | h1
    · left; exact_mod_cast h1
    · right; exact_mod_cast h1
  refine ⟨ε, a, b, hε_pm, ?_⟩
  have hprod_ne : simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hr0_pos.ne') (zpow_ne_zero _ (by linarith [root₂_lt_neg_one_sc hn]))
  rw [hv_eq_eps] at hv0_eq
  have hmul := congrArg (fun x ↦ x * (simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b)) hv0_eq
  rw [mul_assoc, inv_mul_cancel₀ hprod_ne, mul_one] at hmul
  linarith

end Papers.arxiv_2306_11331

end
