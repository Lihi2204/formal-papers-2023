module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Hyeong Lee, "Chemical Integration of
   ODEs using Idealized Abstract Solutions", arXiv:2301.09987 (v1),
   https://arxiv.org/abs/2301.09987v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09987.ReactionNetworks
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Sym.Sym2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Sum.Order
import Mathlib.Data.Sym.Card
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Polynomialization, General Quadraticization, and Bimolecular QSSA Reduction
Formalizes non-autonomous ODE reduction, Riccati quadratic characterization, Kerner
polynomialization, Lee's constructive quadraticization algorithm, and Wilhelm's QSSA bimolecular
reduction from Chapter 3 (`chapter4.tex:1-184`) and Appendix B (`appendix2.tex:126-232`) of
`arXiv:2301.09987v1`. Source discrepancies: None. -/

public section
namespace Papers.arxiv_2301_09987
open Finset MvPolynomial ODE Set

private lemma continuousOn_sum {ι : Type*} [Fintype ι] {s : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (f i) s) : ContinuousOn (fun t ↦ ∑ i : ι, f i t) s := by
  have h (u : Finset ι) : ContinuousOn (fun t ↦ ∑ i ∈ u, f i t) s := by
    induction u using Finset.cons_induction with
    | empty => simpa using continuousOn_const
    | cons a u _ ih => simp_rw [sum_cons]; exact (hf a).add ih
  exact h univ
private lemma zero_of_deriv_le {t₀ T : ℝ} {E E' q : ℝ → ℝ} (hEc : ContinuousOn E (Icc t₀ T))
    (hqc : ContinuousOn q (Icc t₀ T)) (hE0 : E t₀ = 0) (hEn : ∀ t ∈ Icc t₀ T, 0 ≤ E t)
    (hEd : ∀ t ∈ Ioo t₀ T, HasDerivAt E (E' t) t) (hle : ∀ t ∈ Ioo t₀ T, E' t ≤ q t * E t) :
    ∀ t ∈ Icc t₀ T, E t = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hqc
  refine fun t ht ↦ TauCeti.eq_zero_on_interval_of_deriv_le_mul (a := t₀) (b := T) (C := C) hEc
    (fun s hs ↦ (hEd s hs).differentiableAt) hE0 hEn (fun s hs ↦ ?_) ht
  rw [(hEd s hs).deriv]; have hn := (le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.trans_le (hC s (Ioo_subset_Icc_self hs)))
  exact (hle s hs).trans (mul_le_mul_of_nonneg_right hn (hEn s (Ioo_subset_Icc_self hs)))
private lemma zero_of_sq_sum_le {ι : Type*} [Fintype ι] {t₀ T : ℝ} {r r' : ι → ℝ → ℝ} {q : ℝ → ℝ}
    (hrc : ∀ k, ContinuousOn (r k) (Icc t₀ T)) (hqc : ContinuousOn q (Icc t₀ T))
    (hr0 : ∀ k, r k t₀ = 0) (hrd : ∀ t ∈ Ioo t₀ T, ∀ k, HasDerivAt (r k) (r' k t) t)
    (hle : ∀ t ∈ Ioo t₀ T, (∑ k, 2 * r k t * r' k t) ≤ q t * ∑ k, r k t ^ 2) :
    ∀ t ∈ Icc t₀ T, ∀ k, r k t = 0 := by
  have hz := zero_of_deriv_le (E := fun τ ↦ ∑ k : ι, r k τ ^ 2)
    (continuousOn_sum fun k ↦ (hrc k).pow 2) hqc (sum_eq_zero fun k _ ↦ by simp [hr0 k])
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun t ht ↦ HasDerivAt.fun_sum fun k _ ↦ by convert (hrd t ht k).pow 2 using 1; ring) hle
  exact fun t ht k ↦ sq_eq_zero_iff.mp (le_antisymm
    ((single_le_sum (fun j _ ↦ sq_nonneg (r j t)) (mem_univ k)).trans (hz t ht).le) (sq_nonneg _))
/-! ## 1. Non-Autonomous Reduction to Autonomous Form -/
section Autonomization
variable {σ : Type*}
/-- Autonomous drift on `Option σ → ℝ` adjoining a unit-rate clock coordinate `none`. -/
def autonomizeField (f : (σ → ℝ) → ℝ → (σ → ℝ)) (z : Option σ → ℝ) : Option σ → ℝ
  | none => 1 | some i => f (z ∘ some) (z none) i
@[simp] theorem autonomizeField_none (f : (σ → ℝ) → ℝ → (σ → ℝ)) (z : Option σ → ℝ) :
    autonomizeField f z none = 1 := by rfl
@[simp] theorem autonomizeField_some (f : (σ → ℝ) → ℝ → (σ → ℝ)) (z : Option σ → ℝ) (i : σ) :
    autonomizeField f z (some i) = f (z ∘ some) (z none) i := by rfl
/-- Lift a trajectory `x : ℝ → σ → ℝ` to `Option σ → ℝ` via `none ↦ t` and `some i ↦ x t i`. -/
def autonomizeLift (x : ℝ → σ → ℝ) (t : ℝ) : Option σ → ℝ | none => t | some i => x t i
@[simp] theorem autonomizeLift_none (x : ℝ → σ → ℝ) (t : ℝ) : autonomizeLift x t none = t := by rfl
@[simp] theorem autonomizeLift_some (x : ℝ → σ → ℝ) (t : ℝ) (i : σ) :
    autonomizeLift x t (some i) = x t i := by rfl
@[simp] theorem autonomizeLift_comp_some (x : ℝ → σ → ℝ) (t : ℝ) :
    autonomizeLift x t ∘ some = x t := by ext; rfl
/-- `x` solves `ẋ = f(x, t)` on `Icc t₀ T` iff `autonomizeLift x` solves `autonomizeField f`. -/
theorem autonomizeLift_hasDerivWithinAt_iff (f : (σ → ℝ) → ℝ → (σ → ℝ)) (x : ℝ → σ → ℝ) (t₀ T : ℝ) :
    (∀ t ∈ Icc t₀ T, ∀ i, HasDerivWithinAt (fun τ ↦ x τ i) (f (x t) t i) (Icc t₀ T) t) ↔
    (∀ t ∈ Icc t₀ T, ∀ o, HasDerivWithinAt (fun τ ↦ autonomizeLift x τ o)
      (autonomizeField f (autonomizeLift x t) o) (Icc t₀ T) t) := by
  exact ⟨fun hx t ht o ↦ Option.casesOn o
      (by simpa [autonomizeLift, autonomizeField] using (hasDerivAt_id' t).hasDerivWithinAt)
      (fun i ↦ by simpa [autonomizeLift, autonomizeField] using hx t ht i),
    fun hz t ht i ↦ by simpa [autonomizeLift, autonomizeField] using hz t ht (some i)⟩
/-- Bidirectional trajectory equivalence for `autonomizeField f` on nonempty `Icc t₀ T`. -/
theorem autonomizeField_trajectory_iff (f : (σ → ℝ) → ℝ → (σ → ℝ)) (z : ℝ → Option σ → ℝ)
    {t₀ T : ℝ} (hne : (Icc t₀ T).Nonempty) :
    ((∀ t ∈ Icc t₀ T, ∀ o, HasDerivWithinAt (fun τ ↦ z τ o) (autonomizeField f (z t) o)
      (Icc t₀ T) t) ∧ z t₀ none = t₀) ↔ ((∀ t ∈ Icc t₀ T, z t none = t) ∧ ∀ t ∈ Icc t₀ T, ∀ i : σ,
        HasDerivWithinAt (fun τ ↦ z τ (some i)) (f (z t ∘ some) t i) (Icc t₀ T) t) := by
  refine ⟨fun ⟨hz, hz0⟩ ↦ ?_, fun ⟨hc, hx⟩ ↦ ⟨fun t ht o ↦ Option.casesOn o
    (((hasDerivAt_id' t).hasDerivWithinAt).congr (fun τ hτ ↦ hc τ hτ) (hc t ht))
    (fun i ↦ by simpa [autonomizeField_some, hc t ht] using hx t ht i),
    hc t₀ (left_mem_Icc.mpr (nonempty_Icc.mp hne))⟩⟩
  have hzc : ContinuousOn (fun τ ↦ z τ none) (Icc t₀ T) :=
    fun s hs ↦ (hz s hs none).continuousWithinAt
  have hc : ∀ t ∈ Icc t₀ T, z t none = t := fun t ht ↦ sub_eq_zero.mp <|
    zero_of_sq_sum_le (ι := Unit) (r := fun _ ↦ (fun τ ↦ z τ none) - id) (r' := 0) (q := 0)
      (fun _ ↦ hzc.sub continuousOn_id) continuousOn_const (fun _ ↦ sub_eq_zero.mpr hz0)
      (fun s hs _ ↦ (((hz s (Ioo_subset_Icc_self hs) none).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)).sub (hasDerivAt_id s)).congr_deriv (by simp))
      (fun _ _ ↦ by simp) t ht ()
  exact ⟨hc, fun t ht i ↦ by simpa [autonomizeField_some, hc t ht] using hz t ht (some i)⟩
end Autonomization
/-! ## 2. Riccati / Quadratic Polynomial Characterization -/
section Riccati
variable {σ : Type*}
/-- A polynomial vector field `P` is *quadratic* if every coordinate has total degree `≤ 2`. -/
def IsQuadraticPolyField (P : PolyVectorField σ ℝ) : Prop := ∀ i : σ, (P i).totalDegree ≤ 2
theorem isQuadraticPolyField_def (P : PolyVectorField σ ℝ) :
    IsQuadraticPolyField P ↔ ∀ i : σ, (P i).totalDegree ≤ 2 := by rfl
/-- Riccati polynomial vector field `A^i + ∑_a B^i_a X_a + ∑_{a, b} C^i_{ab} X_a X_b`. -/
noncomputable def riccatiPolyField [Fintype σ] (A : σ → ℝ) (B : σ → σ → ℝ)
    (C_coef : σ → σ → σ → ℝ) : PolyVectorField σ ℝ :=
  fun i ↦ C (A i) + ∑ a : σ, C (B i a) * X a + ∑ a : σ, ∑ b : σ, C (C_coef i a b) * X a * X b
@[simp] theorem eval_riccatiPolyField [Fintype σ] (A : σ → ℝ) (B : σ → σ → ℝ)
    (C_coef : σ → σ → σ → ℝ) (x : σ → ℝ) (i : σ) : eval x (riccatiPolyField A B C_coef i) =
      A i + (∑ a : σ, B i a * x a) + ∑ a : σ, ∑ b : σ, C_coef i a b * x a * x b := by
  simp [riccatiPolyField]
/-- Every `riccatiPolyField` has total degree at most `2` in each coordinate. -/
theorem isQuadraticPolyField_riccatiPolyField [Fintype σ] (A : σ → ℝ) (B : σ → σ → ℝ)
    (C_coef : σ → σ → σ → ℝ) : IsQuadraticPolyField (riccatiPolyField A B C_coef) := fun i ↦ by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (by simp)
    (totalDegree_finsetSum_le fun a _ ↦ (totalDegree_mul _ _).trans (by simp)))) ?_)
  refine totalDegree_finsetSum_le fun a _ ↦ totalDegree_finsetSum_le fun b _ ↦
    (totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_mul _ _).trans (by simp))
      (by simp : (X b : MvPolynomial σ ℝ).totalDegree ≤ 1))
private lemma finsupp_deg_le_two_cases {α : σ →₀ ℕ} (h : (α.sum fun _ n ↦ n) ≤ 2) :
    α = 0 ∨ (∃ a, α = Finsupp.single a 1) ∨
      (∃ a b, α = Finsupp.single a 1 + Finsupp.single b 1) := by classical
  have hs (x : σ) : ((Finsupp.single x 1).sum fun _ m ↦ m) = 1 := Finsupp.sum_single_index rfl
  induction α using Finsupp.induction with
  | zero => exact Or.inl rfl
  | single_add a n β _ _ ih =>
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl] at h
    rcases ih (by omega) with rfl | ⟨b, rfl⟩ | ⟨b, c, rfl⟩
    · rcases (by simp at h; omega : n = 1 ∨ n = 2) with rfl | rfl
      · exact Or.inr (Or.inl ⟨a, by simp⟩)
      · exact Or.inr (Or.inr ⟨a, a, by ext x; simp [Finsupp.single_apply]; split_ifs <;> omega⟩)
    · rw [hs b] at h; exact (by omega : n = 1) ▸ Or.inr (Or.inr ⟨a, b, rfl⟩)
    · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hs b, hs c] at h; omega
/-- On a finite variable type, a polynomial vector field is quadratic iff it is Riccati. -/
theorem isQuadraticPolyField_iff_exists_riccati [Fintype σ] (P : PolyVectorField σ ℝ) :
    IsQuadraticPolyField P ↔ ∃ (A : σ → ℝ) (B : σ → σ → ℝ) (C_coef : σ → σ → σ → ℝ),
      P = riccatiPolyField A B C_coef := by classical
  refine ⟨fun hP ↦ ?_, fun ⟨A, B, C_coef, h⟩ ↦ h ▸ isQuadraticPolyField_riccatiPolyField A B C_coef⟩
  let IsRic (p : MvPolynomial σ ℝ) : Prop := ∃ (a₀ : ℝ) (b₀ : σ → ℝ) (c₀ : σ → σ → ℝ),
    p = C a₀ + (∑ a : σ, C (b₀ a) * X a) + ∑ a : σ, ∑ b : σ, C (c₀ a b) * X a * X b
  have hadd {p₁ p₂} (h₁ : IsRic p₁) (h₂ : IsRic p₂) : IsRic (p₁ + p₂) := by
    obtain ⟨a₁, b₁, c₁, rfl⟩ := h₁; obtain ⟨a₂, b₂, c₂, rfl⟩ := h₂
    exact ⟨a₁ + a₂, fun a ↦ b₁ a + b₂ a, fun a b ↦ c₁ a b + c₂ a b, by
      simp only [map_add, add_mul, sum_add_distrib]; ring⟩
  have hmon (α : σ →₀ ℕ) (r : ℝ) (hd : (α.sum fun _ n ↦ n) ≤ 2) : IsRic (monomial α r) := by
    rcases finsupp_deg_le_two_cases hd with rfl | ⟨u, rfl⟩ | ⟨u, v, rfl⟩
    · exact ⟨r, 0, 0, by simp⟩
    · refine ⟨0, fun a ↦ if a = u then r else 0, 0, ?_⟩
      rw [← C_mul_X_eq_monomial, sum_eq_single u] <;> [simp; (intro a _ ha; simp [ha]); simp]
    · refine ⟨0, 0, fun a b ↦ if a = u ∧ b = v then r else 0, ?_⟩
      have huv : monomial (Finsupp.single u 1 + Finsupp.single v 1) r = C r * X u * X v := by
        symm; rw [C_mul_X_eq_monomial, ← pow_one (X v), ← monomial_add_single]
      simp only [Pi.zero_apply, map_zero, zero_mul, sum_const_zero, add_zero, zero_add]
      rw [huv, sum_eq_single u, sum_eq_single v] <;> [simp; (intro b _ hbv; simp [hbv]); simp;
        (intro a _ hau; exact sum_eq_zero fun b _ ↦ by simp [hau]); simp]
  have hall (i : σ) : IsRic (P i) := (P i).as_sum ▸ Finset.sum_induction _ IsRic (fun _ _ ↦ hadd)
    ⟨0, 0, 0, by simp⟩ fun α hα ↦ hmon α _ ((le_totalDegree hα).trans (hP i))
  choose A B C_coef hABC using hall; exact ⟨A, B, C_coef, funext hABC⟩
end Riccati
/-! ## 3. Kerner Polynomialization of Trigonometric-Exponential Dynamics -/
section KernerExample
/-- Non-polynomial drift `ẋ₁ = cos(x₁) cos(x₂)`, `ẋ₂ = exp(x₁) exp(x₂)`. -/
noncomputable def kernerCosExpDrift (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.cos (x 0) * Real.cos (x 1), Real.exp (x 0) * Real.exp (x 1)]
/-- Cubic polynomial vector field from Kerner polynomialization of `kernerCosExpDrift`. -/
noncomputable def kernerCosExpPoly : PolyVectorField (Fin 8) ℝ :=
  ![X 2 * X 3, X 4 * X 5, -(X 2 * X 3 * X 6), -(X 4 * X 5 * X 7), X 2 * X 3 * X 4,
    X 4 * X 5 ^ 2, X 2 ^ 2 * X 3, X 3 * X 4 * X 5]
/-- Embedding `(x₁, x₂) ↦ (x₁, x₂, cos x₁, cos x₂, exp x₁, exp x₂, sin x₁, sin x₂)`. -/
noncomputable def kernerCosExpLift (x : Fin 2 → ℝ) : Fin 8 → ℝ := ![x 0, x 1, Real.cos (x 0),
  Real.cos (x 1), Real.exp (x 0), Real.exp (x 1), Real.sin (x 0), Real.sin (x 1)]
/-- Every coordinate of `kernerCosExpPoly` has total degree at most `3`. -/
theorem totalDegree_kernerCosExpPoly_le (j : Fin 8) : (kernerCosExpPoly j).totalDegree ≤ 3 := by
  have hX (i : Fin 8) : (X i : MvPolynomial (Fin 8) ℝ).totalDegree ≤ 1 := by simp
  have hm2 (a b : Fin 8) := (totalDegree_mul (X a) (X b)).trans (Nat.add_le_add (hX a) (hX b))
  have hm3 (a b c : Fin 8) := (totalDegree_mul _ _).trans (Nat.add_le_add (hm2 a b) (hX c))
  fin_cases j <;> [exact (hm2 2 3).trans (by omega); exact (hm2 4 5).trans (by omega);
    simpa [kernerCosExpPoly] using hm3 2 3 6; simpa [kernerCosExpPoly] using hm3 4 5 7;
    exact hm3 2 3 4; simpa [kernerCosExpPoly, sq, mul_assoc] using
      (totalDegree_mul _ _).trans (Nat.add_le_add (hX 4) (hm2 5 5));
    simpa [kernerCosExpPoly, sq] using hm3 2 2 3; exact hm3 3 4 5]
/-- Forward Kerner lift: trajectories of `kernerCosExpDrift` lift to `kernerCosExpPoly`. -/
theorem kernerCosExpLift_solves_poly {x : ℝ → Fin 2 → ℝ} {t₀ T : ℝ} (hx : ∀ t ∈ Icc t₀ T, ∀ i,
    HasDerivWithinAt (fun τ ↦ x τ i) (kernerCosExpDrift (x t) i) (Icc t₀ T) t) :
    ∀ t ∈ Icc t₀ T, ∀ j : Fin 8, HasDerivWithinAt (fun τ ↦ kernerCosExpLift (x τ) j)
      (eval (kernerCosExpLift (x t)) (kernerCosExpPoly j)) (Icc t₀ T) t := by
  intro t ht j; have hx0 := hx t ht 0; have hx1 := hx t ht 1
  dsimp only [kernerCosExpDrift, Matrix.cons_val_zero, Matrix.cons_val_one] at hx0 hx1
  have hd {f : ℝ → ℝ} {d : ℝ} (k : Fin 8) (hf : HasDerivWithinAt f d (Icc t₀ T) t)
      (hfn : (fun τ ↦ kernerCosExpLift (x τ) k) = f)
      (hdr : eval (kernerCosExpLift (x t)) (kernerCosExpPoly k) = d) :
      HasDerivWithinAt (fun τ ↦ kernerCosExpLift (x τ) k)
        (eval (kernerCosExpLift (x t)) (kernerCosExpPoly k)) (Icc t₀ T) t := hfn ▸ hdr ▸ hf
  fin_cases j <;> [refine hd 0 hx0 rfl ?_; refine hd 1 hx1 rfl ?_; refine hd 2 hx0.cos rfl ?_;
    refine hd 3 hx1.cos rfl ?_; refine hd 4 hx0.exp rfl ?_; refine hd 5 hx1.exp rfl ?_;
    refine hd 6 hx0.sin rfl ?_; refine hd 7 hx1.sin rfl ?_] <;>
    simp [kernerCosExpLift, kernerCosExpPoly] <;> ring
/-- Converse invariant-manifold preservation for `kernerCosExpPoly` on `Icc t₀ T`. -/
theorem kernerCosExpPoly_invariant_and_proj {z : ℝ → Fin 8 → ℝ} {x₀ : Fin 2 → ℝ} {t₀ T : ℝ}
    (hz : ∀ t ∈ Icc t₀ T, ∀ j, HasDerivWithinAt (fun τ ↦ z τ j) (eval (z t) (kernerCosExpPoly j))
      (Icc t₀ T) t) (hz0 : z t₀ = kernerCosExpLift x₀) :
    (∀ t ∈ Icc t₀ T, z t = kernerCosExpLift ![z t 0, z t 1]) ∧ ∀ t ∈ Icc t₀ T, ∀ i : Fin 2,
      HasDerivWithinAt (fun τ ↦ ![z τ 0, z τ 1] i)
        (kernerCosExpDrift ![z t 0, z t 1] i) (Icc t₀ T) t := by
  have hzc (j : Fin 8) : ContinuousOn (fun τ ↦ z τ j) (Icc t₀ T) :=
    fun t ht ↦ (hz t ht j).continuousWithinAt
  let u₁ := fun τ ↦ z τ 2 - Real.cos (z τ 0); let v₁ := fun τ ↦ z τ 6 - Real.sin (z τ 0)
  let u₂ := fun τ ↦ z τ 3 - Real.cos (z τ 1); let v₂ := fun τ ↦ z τ 7 - Real.sin (z τ 1)
  let e₁ := fun τ ↦ z τ 4 - Real.exp (z τ 0); let e₂ := fun τ ↦ z τ 5 - Real.exp (z τ 1)
  let E := fun τ ↦ u₁ τ ^ 2 + v₁ τ ^ 2 + u₂ τ ^ 2 + v₂ τ ^ 2 + e₁ τ ^ 2 + e₂ τ ^ 2
  have hc {f : ℝ → ℝ} (hf : Continuous f) (j k : Fin 8) :=
    ((hzc j).sub (hf.comp_continuousOn (hzc k))).pow 2
  let cc := Real.continuous_cos; let cs := Real.continuous_sin; let ce := Real.continuous_exp
  have hEc : ContinuousOn E (Icc t₀ T) := (((((hc cc 2 0).add (hc cs 6 0)).add (hc cc 3 1)).add
    (hc cs 7 1)).add (hc ce 4 0)).add (hc ce 5 1)
  have hzero := zero_of_deriv_le
    (E' := fun t ↦ 2 * z t 2 * z t 3 * e₁ t ^ 2 + 2 * z t 4 * z t 5 * e₂ t ^ 2)
    (q := fun τ ↦ 2 * |z τ 2 * z τ 3| + 2 * |z τ 4 * z τ 5|) hEc
    ((continuousOn_const.mul ((hzc 2).mul (hzc 3)).abs).add
      (continuousOn_const.mul ((hzc 4).mul (hzc 5)).abs))
    (by simp [E, u₁, v₁, u₂, v₂, e₁, e₂, hz0, kernerCosExpLift])
    (fun _ _ ↦ by dsimp [E]; positivity) (fun t ht ↦ by
      have ha (j : Fin 8) := (hz t (Ioo_subset_Icc_self ht) j).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      convert (((((((ha 2).sub (ha 0).cos).pow 2).add (((ha 6).sub (ha 0).sin).pow 2)).add
        (((ha 3).sub (ha 1).cos).pow 2)).add (((ha 7).sub (ha 1).sin).pow 2)).add
        (((ha 4).sub (ha 0).exp).pow 2)).add (((ha 5).sub (ha 1).exp).pow 2) using 1
      simp only [kernerCosExpPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_neg, map_mul, map_pow, eval_X, Pi.sub_apply]; dsimp only [u₁, v₁, u₂, v₂, e₁, e₂]; ring)
    fun t _ ↦ by
      have hs1 : 2 * z t 2 * z t 3 * e₁ t ^ 2 + 2 * z t 4 * z t 5 * e₂ t ^ 2 ≤
          (2 * |z t 2 * z t 3| + 2 * |z t 4 * z t 5|) * (e₁ t ^ 2 + e₂ t ^ 2) := by
        nlinarith [le_abs_self (z t 2 * z t 3), le_abs_self (z t 4 * z t 5),
          abs_nonneg (z t 2 * z t 3), abs_nonneg (z t 4 * z t 5)]
      have hs2 : e₁ t ^ 2 + e₂ t ^ 2 ≤ E t := by
        dsimp [E]; linarith [sq_nonneg (u₁ t), sq_nonneg (v₁ t), sq_nonneg (u₂ t), sq_nonneg (v₂ t)]
      exact hs1.trans (mul_le_mul_of_nonneg_left hs2 (by positivity))
  have hman : ∀ t ∈ Icc t₀ T, z t = kernerCosExpLift ![z t 0, z t 1] := fun t ht ↦ by
    have hE0 : u₁ t ^ 2 + v₁ t ^ 2 + u₂ t ^ 2 + v₂ t ^ 2 + e₁ t ^ 2 + e₂ t ^ 2 = 0 := hzero t ht
    dsimp only [u₁, v₁, u₂, v₂, e₁, e₂] at hE0
    have hzt {a b : ℝ} (h : (a - b) ^ 2 ≤ 0) : a = b :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
    ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, kernerCosExpLift,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> exact hzt (by nlinarith)
  refine ⟨hman, fun t ht i ↦ ?_⟩; have h := hz t ht ⟨i.1, by omega⟩; rw [hman t ht] at h
  fin_cases i <;> simpa [kernerCosExpPoly, kernerCosExpLift, kernerCosExpDrift] using h
end KernerExample
/-! ## 4. Constructive General Quadraticization Algorithm -/
section GeneralQuadraticization
variable {σ : Type*}
/-- Recursive variable-count upper bound `N_0 = N`, `N_{k + 1} = N_k + C(N_k + 1, 2)`. -/
def quadVarBound (N : ℕ) : ℕ → ℕ
  | 0 => N | k + 1 => quadVarBound N k + Nat.choose (quadVarBound N k + 1) 2
@[simp] theorem quadVarBound_zero (N : ℕ) : quadVarBound N 0 = N := by rfl
@[simp] theorem quadVarBound_succ (N k : ℕ) :
    quadVarBound N (k + 1) = quadVarBound N k + Nat.choose (quadVarBound N k + 1) 2 := by rfl
/-- Exact cardinality of the one-step quadraticized variable carrier `σ ⊕ Sym2 σ`. -/
theorem card_sum_sym2 (α : Type*) [Fintype α] :
    Fintype.card (α ⊕ Sym2 α) = Fintype.card α + Nat.choose (Fintype.card α + 1) 2 := by
  classical rw [Fintype.card_sum, Sym2.card]
/-- Quadratic monomial lift `x ↦ (x, η)` with `η_{ab} = x_a x_b` on `σ ⊕ Sym2 σ`. -/
def quadLift (x : σ → ℝ) : σ ⊕ Sym2 σ → ℝ :=
  Sum.elim x (Sym2.lift ⟨fun a b ↦ x a * x b, fun a b ↦ mul_comm (x a) (x b)⟩)
@[simp] theorem quadLift_inl (x : σ → ℝ) (a : σ) : quadLift x (Sum.inl a) = x a := by rfl
@[simp] theorem quadLift_inr_mk (x : σ → ℝ) (a b : σ) :
    quadLift x (Sum.inr s(a, b)) = x a * x b := by rfl
@[simp] theorem quadLift_comp_inl (x : σ → ℝ) : quadLift x ∘ Sum.inl = x := by ext; rfl
private def sym2OrdPair {α : Type*} [LinearOrder α] (q : Sym2 α) : α × α :=
  Sym2.lift ⟨fun a b ↦ if a ≤ b then (a, b) else (b, a), fun a b ↦ by
    dsimp only; rcases lt_trichotomy a b with hab | rfl | hba <;>
      [rw [ite_eq_left hab.le, ite_eq_right (not_le_of_gt hab)]; rfl;
       rw [ite_eq_right (not_le_of_gt hba), ite_eq_left hba.le]]⟩ q
private lemma mk_sym2OrdPair {α : Type*} [LinearOrder α] (q : Sym2 α) :
    s((sym2OrdPair q).1, (sym2OrdPair q).2) = q :=
  Sym2.ind (fun a b ↦ by dsimp [sym2OrdPair]; split_ifs <;> [rfl; exact Sym2.eq_swap]) q
private noncomputable def prodInl : List σ → MvPolynomial (σ ⊕ Sym2 σ) ℝ
  | [] => 1 | c :: cs => X (Sum.inl c) * prodInl cs
private noncomputable def reduceSingle : List σ → MvPolynomial (σ ⊕ Sym2 σ) ℝ
  | [] => 1 | [a] => X (Sum.inl a) | a :: b :: rest => X (Sum.inr s(a, b)) * prodInl rest
private noncomputable def reduceRightMul (l : List σ) (b : σ) : MvPolynomial (σ ⊕ Sym2 σ) ℝ :=
  match l with
  | [] => X (Sum.inl b) | [c₁] => X (Sum.inr s(c₁, b))
  | c₁ :: c₂ :: rest => match rest.reverse with
    | [] => X (Sum.inr s(c₁, c₂)) * X (Sum.inl b)
    | cLast :: revMid => X (Sum.inr s(c₁, c₂)) * prodInl revMid.reverse * X (Sum.inr s(cLast, b))
private noncomputable def mapMonomials [LinearOrder σ]
    (f : List σ → MvPolynomial (σ ⊕ Sym2 σ) ℝ) (p : MvPolynomial σ ℝ) :
    MvPolynomial (σ ⊕ Sym2 σ) ℝ := ∑ α ∈ p.support, C (p.coeff α) * f (α.toMultiset.sort (· ≤ ·))
/-- One step of Lee's constructive quadraticization algorithm on `σ ⊕ Sym2 σ`. -/
noncomputable def quadraticizeStep [LinearOrder σ] (P : PolyVectorField σ ℝ) :
    PolyVectorField (σ ⊕ Sym2 σ) ℝ
  | Sum.inl h => mapMonomials reduceSingle (P h)
  | Sum.inr q => let p := sym2OrdPair q; mapMonomials (fun l ↦ reduceRightMul l p.2) (P p.1) +
      mapMonomials (fun l ↦ reduceRightMul l.reverse p.1) (P p.2)
private lemma mapMonomials_deg_le [LinearOrder σ] {f : List σ → MvPolynomial (σ ⊕ Sym2 σ) ℝ}
    {p : MvPolynomial σ ℝ} {m d : ℕ} (hp : p.totalDegree ≤ m)
    (hf : ∀ l : List σ, l.length ≤ m → (f l).totalDegree ≤ d) :
    (mapMonomials f p).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun α hα ↦ (totalDegree_mul _ _).trans (by
    have hl : (α.toMultiset.sort (· ≤ ·)).length ≤ m := by
      rw [Multiset.length_sort, Finsupp.card_toMultiset]; exact (le_totalDegree hα).trans hp
    have hd := hf _ hl; simp only [totalDegree_C, zero_add]; omega)
private lemma mapMonomials_eval [LinearOrder σ] {f : List σ → MvPolynomial (σ ⊕ Sym2 σ) ℝ}
    (p : MvPolynomial σ ℝ) (x : σ → ℝ) (c : ℝ)
    (hf : ∀ l : List σ, eval (quadLift x) (f l) = (l.map x).prod * c) :
    eval (quadLift x) (mapMonomials f p) = eval x p * c := by
  have hprod (α : σ →₀ ℕ) :
      ((α.toMultiset.sort (· ≤ ·)).map x).prod = ∏ i ∈ α.support, x i ^ α i := by
    rw [← Finsupp.prod, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq]
    have hns (a : σ) (n : ℕ) : ((n • ({a} : Multiset σ)).map x).prod = x a ^ n := by
      induction n with | zero => simp | succ n ih => simp [succ_nsmul, pow_succ, ih]
    induction α using Finsupp.induction with
    | zero => simp
    | single_add a n β _ _ ih =>
      rw [map_add, Multiset.map_add, Multiset.prod_add, Finsupp.toMultiset_single, hns, ih,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun i m ↦ x i ^ m) (pow_zero _)]
  dsimp only [mapMonomials]; rw [map_sum, eval_eq, sum_mul]
  exact sum_congr rfl fun α _ ↦ by rw [map_mul, eval_C, hf, hprod, mul_assoc]
private lemma deg_prodInl : ∀ l : List σ, (prodInl l).totalDegree ≤ l.length
  | [] => by simp [prodInl]
  | c :: cs => (totalDegree_mul _ _).trans <| (Nat.add_le_add
      (by simp : (X (Sum.inl c) : MvPolynomial _ ℝ).totalDegree ≤ 1)
      (deg_prodInl cs)).trans (by simp; omega)
private lemma eval_prodInl (x : σ → ℝ) : ∀ l, eval (quadLift x) (prodInl l) = (l.map x).prod
  | [] => by simp [prodInl]
  | c :: cs => by rw [prodInl, map_mul, eval_X, quadLift_inl, eval_prodInl x cs]; rfl
private lemma deg_reduceSingle : ∀ l : List σ, (reduceSingle l).totalDegree ≤ max 1 (l.length - 1)
  | [] | [a] => by simp [reduceSingle]
  | a :: b :: rest => (totalDegree_mul _ _).trans <| (Nat.add_le_add
      (by simp : (X (Sum.inr s(a, b)) : MvPolynomial _ ℝ).totalDegree ≤ 1)
      (deg_prodInl rest)).trans (by simp; omega)
private lemma eval_reduceSingle (x : σ → ℝ) :
    ∀ l : List σ, eval (quadLift x) (reduceSingle l) = (l.map x).prod
  | [] | [a] => by simp [reduceSingle]
  | a :: b :: rest => by simp [reduceSingle, eval_prodInl, mul_assoc]
private lemma deg_reduceRightMul (l : List σ) (b : σ) :
    (reduceRightMul l b).totalDegree ≤ max 2 (l.length - 1) := by
  have hX (u : σ ⊕ Sym2 σ) : (X u : MvPolynomial (σ ⊕ Sym2 σ) ℝ).totalDegree ≤ 1 := by simp
  match l with
  | [] | [c₁] => exact (hX _).trans (by omega)
  | c₁ :: c₂ :: rest =>
    dsimp only [reduceRightMul, List.length_cons]; cases hr : rest.reverse with
    | nil => exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hX _) (hX _)).trans (by omega))
    | cons cLast revMid =>
      have hlen : rest.length = revMid.length + 1 := by
        have := congrArg List.length hr; simp at this; omega
      have h2 := deg_prodInl revMid.reverse; simp only [List.length_reverse] at h2
      have h12 := (totalDegree_mul (X (Sum.inr s(c₁, c₂))) _).trans (Nat.add_le_add (hX _) h2)
      exact (totalDegree_mul _ _).trans ((Nat.add_le_add h12 (hX _)).trans (by omega))
private lemma eval_reduceRightMul (x : σ → ℝ) (l : List σ) (b : σ) :
    eval (quadLift x) (reduceRightMul l b) = (l.map x).prod * x b := by
  match l with
  | [] | [c₁] => simp [reduceRightMul]
  | c₁ :: c₂ :: rest =>
    dsimp only [reduceRightMul]; cases hr : rest.reverse with
    | nil =>
      have hrest : rest = [] := by simpa using congrArg List.reverse hr
      subst hrest; simp [mul_assoc]
    | cons cLast revMid =>
      have hrest : rest = revMid.reverse ++ [cLast] := by simpa using congrArg List.reverse hr
      subst hrest; simp [eval_prodInl]; ring
private lemma prod_map_reverse (x : σ → ℝ) : ∀ l : List σ, (l.reverse.map x).prod = (l.map x).prod
  | [] => rfl
  | c :: cs => by
      rw [List.reverse_cons, List.map_append, List.prod_append, prod_map_reverse]; simp [mul_comm]
/-- Each step `quadraticizeStep P` reduces total degree at most `m` to at most `max 2 (m - 1)`. -/
theorem totalDegree_quadraticizeStep_le [LinearOrder σ] {P : PolyVectorField σ ℝ} {m : ℕ}
    (hP : ∀ i : σ, (P i).totalDegree ≤ m) (u : σ ⊕ Sym2 σ) :
    (quadraticizeStep P u).totalDegree ≤ max 2 (m - 1) := by
  cases u with
  | inl h => exact mapMonomials_deg_le (hP h) fun l _ ↦ (deg_reduceSingle l).trans (by omega)
  | inr q =>
    dsimp only [quadraticizeStep]; refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact mapMonomials_deg_le (hP _) fun l _ ↦ (deg_reduceRightMul l _).trans (by omega)
    · exact mapMonomials_deg_le (hP _) fun l _ ↦
        (deg_reduceRightMul l.reverse _).trans (by simp; omega)
@[simp] theorem eval_quadraticizeStep_inl [LinearOrder σ] (P : PolyVectorField σ ℝ) (x : σ → ℝ)
    (h : σ) : eval (quadLift x) (quadraticizeStep P (Sum.inl h)) = eval x (P h) := by
  simpa [quadraticizeStep] using
    mapMonomials_eval (P h) x 1 fun l ↦ by rw [eval_reduceSingle, mul_one]
@[simp] theorem eval_quadraticizeStep_inr [LinearOrder σ] (P : PolyVectorField σ ℝ) (x : σ → ℝ)
    (a b : σ) : eval (quadLift x) (quadraticizeStep P (Sum.inr s(a, b))) =
      eval x (P a) * x b + x a * eval x (P b) := by
  have hR (u v) := mapMonomials_eval (P u) x (x v) fun l ↦ eval_reduceRightMul x l v
  have hL (u v) := mapMonomials_eval (f := fun l ↦ reduceRightMul l.reverse v) (P u) x (x v)
    fun l ↦ by rw [eval_reduceRightMul, prod_map_reverse]
  dsimp only [quadraticizeStep, sym2OrdPair, Sym2.lift_mk]; rw [map_add, hR, hL]; split_ifs <;> ring
/-- Forward trajectory lift for `quadraticizeStep` on `Icc t₀ T`. -/
theorem quadLift_solves_quadraticizeStep [LinearOrder σ] (P : PolyVectorField σ ℝ) {x : ℝ → σ → ℝ}
    {t₀ T : ℝ} (hx : ∀ t ∈ Icc t₀ T, ∀ i,
      HasDerivWithinAt (fun τ ↦ x τ i) (eval (x t) (P i)) (Icc t₀ T) t) :
    ∀ t ∈ Icc t₀ T, ∀ u, HasDerivWithinAt (fun τ ↦ quadLift (x τ) u)
      (eval (quadLift (x t)) (quadraticizeStep P u)) (Icc t₀ T) t := by
  exact fun t ht u ↦ Sum.casesOn u (fun h ↦ eval_quadraticizeStep_inl P (x t) h ▸ hx t ht h)
    (Sym2.ind fun a b ↦ eval_quadraticizeStep_inr P (x t) a b ▸ (hx t ht a).mul (hx t ht b))
private lemma sq_lipschitz {τ : Type*} [Fintype τ] (p : MvPolynomial τ ℝ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ M ≥ 0, ∃ K ≥ 0, ∀ u v : τ → ℝ, (∀ k, |u k| ≤ B) → (∀ k, |v k| ≤ B) →
      |eval u p| ≤ M ∧ (eval u p - eval v p) ^ 2 ≤ K * ∑ k : τ, (u k - v k) ^ 2 := by
  have sq_le {a b : ℝ} (ha : |a| ≤ b) (hb : 0 ≤ b) : a ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs, sq, sq]; exact mul_le_mul ha ha (abs_nonneg _) hb
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨|c|, abs_nonneg c, 0, le_rfl, fun _ _ _ _ ↦ ⟨by simp, by simp⟩⟩
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨M₁, hM₁, K₁, hK₁, h₁⟩ := ih₁; obtain ⟨M₂, hM₂, K₂, hK₂, h₂⟩ := ih₂
    refine ⟨M₁ + M₂, by positivity, 2 * K₁ + 2 * K₂, by positivity, fun u v hu hv ↦ ⟨?_, ?_⟩⟩
    · rw [map_add]; exact (abs_add_le _ _).trans (add_le_add (h₁ u v hu hv).1 (h₂ u v hu hv).1)
    · have d₁ := (h₁ u v hu hv).2; have d₂ := (h₂ u v hu hv).2; simp only [map_add]
      nlinarith [sq_nonneg ((eval u p₁ - eval v p₁) - (eval u p₂ - eval v p₂))]
  | mul_X p₁ i ih =>
    obtain ⟨M₁, hM₁, K₁, hK₁, h₁⟩ := ih
    refine ⟨M₁ * B, mul_nonneg hM₁ hB, 2 * B ^ 2 * K₁ + 2 * M₁ ^ 2, by positivity,
      fun u v hu hv ↦ ⟨?_, ?_⟩⟩
    · rw [map_mul, eval_X, abs_mul]; exact mul_le_mul (h₁ u v hu hv).1 (hu i) (abs_nonneg _) hM₁
    · have h1 := mul_le_mul (sq_le (hu i) hB) (h₁ u v hu hv).2 (sq_nonneg _) (sq_nonneg B)
      have h2 := mul_le_mul (sq_le (h₁ v v hv hv).1 hM₁)
        (single_le_sum (fun k _ ↦ sq_nonneg (u k - v k)) (mem_univ i)) (sq_nonneg _) (sq_nonneg M₁)
      simp only [map_mul, eval_X]
      nlinarith [sq_nonneg (u i * (eval u p₁ - eval v p₁) - eval v p₁ * (u i - v i))]
/-- Converse invariant-manifold and projection theorem for `quadraticizeStep` on `Icc t₀ T`. -/
theorem quadraticizeStep_invariant_and_proj [Finite σ] [LinearOrder σ] (P : PolyVectorField σ ℝ)
    {z : ℝ → σ ⊕ Sym2 σ → ℝ} {t₀ T : ℝ} (hz : ∀ t ∈ Icc t₀ T, ∀ u,
      HasDerivWithinAt (fun τ ↦ z τ u) (eval (z t) (quadraticizeStep P u)) (Icc t₀ T) t)
    (hz0 : z t₀ = quadLift (z t₀ ∘ Sum.inl)) :
    (∀ t ∈ Icc t₀ T, z t = quadLift (z t ∘ Sum.inl)) ∧ ∀ t ∈ Icc t₀ T, ∀ i : σ,
      HasDerivWithinAt (fun τ ↦ z τ (Sum.inl i)) (eval (z t ∘ Sum.inl) (P i)) (Icc t₀ T) t := by
  let _ : Fintype σ := Fintype.ofFinite σ; let Q := quadraticizeStep P
  let zLift : ℝ → σ ⊕ Sym2 σ → ℝ := fun τ ↦ quadLift (z τ ∘ Sum.inl)
  let w : ℝ → Sym2 σ → ℝ := fun τ q ↦ z τ (Sum.inr q) - zLift τ (Sum.inr q)
  let D : Sym2 σ → MvPolynomial (σ ⊕ Sym2 σ) ℝ := Sym2.lift ⟨fun a b ↦
    Q (Sum.inr s(a, b)) - (Q (Sum.inl a) * X (Sum.inl b) + X (Sum.inl a) * Q (Sum.inl b)),
    fun a b ↦ by dsimp only; rw [Sym2.eq_swap]; ring⟩
  have hzc (u : σ ⊕ Sym2 σ) : ContinuousOn (fun τ ↦ z τ u) (Icc t₀ T) :=
    fun t ht ↦ (hz t ht u).continuousWithinAt
  have hzLc (u : σ ⊕ Sym2 σ) : ContinuousOn (fun τ ↦ zLift τ u) (Icc t₀ T) := Sum.casesOn u
    (fun i ↦ hzc (Sum.inl i)) (Sym2.ind fun a b ↦ (hzc (Sum.inl a)).mul (hzc (Sum.inl b)))
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_sum (f := fun u τ ↦ |z τ u| + |zLift τ u|) fun u ↦ (hzc u).abs.add (hzLc u).abs)
  let B : ℝ := max 0 B₀
  have hBz : ∀ t ∈ Icc t₀ T, ∀ u, |z t u| ≤ B ∧ |zLift t u| ≤ B := fun t ht u ↦ by
    have hle := single_le_sum (f := fun v ↦ |z t v| + |zLift t v|)
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_univ u)
    have hn := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hB₀ t ht))
    have hgt : |z t u| + |zLift t u| ≤ B := hle.trans (hn.trans (le_max_right 0 B₀))
    exact ⟨by linarith [abs_nonneg (zLift t u)], by linarith [abs_nonneg (z t u)]⟩
  have hK := fun q ↦ (sq_lipschitz (D q) B (le_max_left 0 B₀)).choose_spec.2
  have hD0 (t : ℝ) (q : Sym2 σ) : eval (zLift t) (D q) = 0 := Sym2.ind (fun a b ↦ by
    dsimp only [D, Sym2.lift_mk, zLift, Q]; simp only [map_sub, map_add, map_mul, eval_X,
      quadLift_inl, eval_quadraticizeStep_inr, eval_quadraticizeStep_inl]; ring) q
  have hw0 : ∀ t ∈ Icc t₀ T, ∀ q : Sym2 σ, w t q = 0 :=
    zero_of_sq_sum_le (r := fun q τ ↦ w τ q) (r' := fun q t ↦ eval (z t) (D q))
      (q := fun _ ↦ 1 + ∑ q : Sym2 σ, (hK q).choose)
      (fun q ↦ (hzc (Sum.inr q)).sub (hzLc (Sum.inr q))) continuousOn_const
      (fun q ↦ sub_eq_zero.mpr (congrFun hz0 (Sum.inr q))) (fun t ht q ↦ by
        have hza (u) := (hz t (Ioo_subset_Icc_self ht) u).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
        exact Sym2.ind (fun a b ↦ ((hza (Sum.inr s(a, b))).sub
          ((hza (Sum.inl a)).mul (hza (Sum.inl b)))).congr_deriv (by
            dsimp only [D, Sym2.lift_mk]; simp only [map_sub, map_add, map_mul, eval_X]; ring)) q)
      fun t ht ↦ by
        have htm := Ioo_subset_Icc_self ht
        have hdiff : (∑ k : σ ⊕ Sym2 σ, (z t k - zLift t k) ^ 2) = ∑ r : Sym2 σ, w t r ^ 2 := by
          rw [Fintype.sum_sum_type]; simp [zLift, w]
        refine (sum_le_sum (g := fun q ↦ w t q ^ 2 + (hK q).choose * ∑ r : Sym2 σ, w t r ^ 2)
          fun q _ ↦ ?_).trans_eq (by rw [sum_add_distrib, ← sum_mul]; ring)
        have hs := ((hK q).choose_spec.2 (z t) (zLift t)
          (fun k ↦ (hBz t htm k).1) (fun k ↦ (hBz t htm k).2)).2
        rw [hD0 t q, sub_zero, hdiff] at hs; nlinarith [sq_nonneg (w t q - eval (z t) (D q))]
  have hman : ∀ t ∈ Icc t₀ T, z t = quadLift (z t ∘ Sum.inl) := fun t ht ↦ by
    ext u; cases u with | inl _ => rfl | inr q => exact sub_eq_zero.mp (hw0 t ht q)
  exact ⟨hman, fun t ht i ↦ by
    have hzi := hz t ht (Sum.inl i); rwa [hman t ht, eval_quadraticizeStep_inl] at hzi⟩
/-- Carrier type of variables after `k` steps of `quadraticizeStep`. -/
@[expose] def IteratedQuadCarrier (σ : Type*) : ℕ → Type _
  | 0 => σ | k + 1 => IteratedQuadCarrier σ k ⊕ Sym2 (IteratedQuadCarrier σ k)
/-- `Fintype` instance on `IteratedQuadCarrier σ k` induced recursively from `[Fintype σ]`. -/
instance instFintypeIteratedQuadCarrier [Fintype σ] : ∀ k : ℕ, Fintype (IteratedQuadCarrier σ k)
  | 0 => inferInstanceAs (Fintype σ) | k + 1 => let _ := instFintypeIteratedQuadCarrier k
      inferInstanceAs (Fintype (IteratedQuadCarrier σ k ⊕ Sym2 (IteratedQuadCarrier σ k)))
/-- Exact cardinality of `IteratedQuadCarrier σ k` matches `quadVarBound (Fintype.card σ) k`. -/
theorem card_iteratedQuadCarrier [Fintype σ] :
    ∀ k : ℕ, Fintype.card (IteratedQuadCarrier σ k) = quadVarBound (Fintype.card σ) k
  | 0 => rfl
  | k + 1 => let _ := instFintypeIteratedQuadCarrier (σ := σ) k
      (card_sum_sym2 (IteratedQuadCarrier σ k)).trans
        (by rw [card_iteratedQuadCarrier k, quadVarBound_succ])
private abbrev linearOrderSumSym2 {α : Type*} (hα : LinearOrder α) : LinearOrder (α ⊕ Sym2 α) :=
  let _ := hα
  LinearOrder.lift' (fun u : α ⊕ Sym2 α ↦ toLex (Sum.map id (fun q ↦ toLex (sym2OrdPair q)) u))
    fun u₁ u₂ h ↦ by have h' := ofLex_inj.mp h; match u₁, u₂ with
      | .inl _, .inl _ => exact congrArg Sum.inl (Sum.inl.inj h')
      | .inl _, .inr _ | .inr _, .inl _ => cases h'
      | .inr q₁, .inr q₂ =>
        congr 1; rw [← mk_sym2OrdPair q₁, ← mk_sym2OrdPair q₂, ofLex_inj.mp (Sum.inr.inj h')]
@[instance_reducible] private def ordIteratedQuad [LinearOrder σ] :
    ∀ k : ℕ, LinearOrder (IteratedQuadCarrier σ k)
  | 0 => inferInstanceAs (LinearOrder σ) | k + 1 => linearOrderSumSym2 (ordIteratedQuad k)
/-- Iterated lift of a base state `x : σ → ℝ` into `IteratedQuadCarrier σ k`. -/
def iteratedQuadLift (x : σ → ℝ) : ∀ k : ℕ, IteratedQuadCarrier σ k → ℝ
  | 0 => x | k + 1 => quadLift (iteratedQuadLift x k)
/-- Iterated base projection from `IteratedQuadCarrier σ k → ℝ` back to `σ → ℝ`. -/
def iteratedQuadProj : ∀ k : ℕ, (IteratedQuadCarrier σ k → ℝ) → (σ → ℝ)
  | 0 => id | k + 1 => fun z ↦ iteratedQuadProj k (z ∘ Sum.inl)
@[simp] theorem iteratedQuadProj_iteratedQuadLift (x : σ → ℝ) :
    ∀ k : ℕ, iteratedQuadProj k (iteratedQuadLift x k) = x
  | 0 => rfl
  | k + 1 => by
      change iteratedQuadProj k (quadLift (iteratedQuadLift x k) ∘ Sum.inl) = x
      rw [quadLift_comp_inl]; exact iteratedQuadProj_iteratedQuadLift x k
/-- `k`-fold iteration of `quadraticizeStep` on `IteratedQuadCarrier σ k`. -/
noncomputable def iteratedQuadraticize [LinearOrder σ] (P : PolyVectorField σ ℝ) :
    ∀ k : ℕ, PolyVectorField (IteratedQuadCarrier σ k) ℝ
  | 0 => P | k + 1 => @quadraticizeStep (IteratedQuadCarrier σ k) (ordIteratedQuad k)
      (iteratedQuadraticize P k)
/-- After `k` quadraticization steps, degree at most `m` reduces to at most `max 2 (m - k)`. -/
theorem totalDegree_iteratedQuadraticize_le [LinearOrder σ] {P : PolyVectorField σ ℝ} {m : ℕ}
    (hP : ∀ i : σ, (P i).totalDegree ≤ m) :
    ∀ (k : ℕ) (u : IteratedQuadCarrier σ k),
      (iteratedQuadraticize P k u).totalDegree ≤ max 2 (m - k)
  | 0, u => (hP u).trans (by omega)
  | k + 1, u => (@totalDegree_quadraticizeStep_le _ (ordIteratedQuad k) (iteratedQuadraticize P k)
      (max 2 (m - k)) (totalDegree_iteratedQuadraticize_le hP k) u).trans (by omega)
/-- Predicate that `x : ℝ → σ → ℝ` solves the polynomial ODE `ẋ = P(x)` on `Icc t₀ T`. -/
def IsPolyOdeSolOn (P : PolyVectorField σ ℝ) (x : ℝ → σ → ℝ) (t₀ T : ℝ) : Prop :=
  ∀ t ∈ Icc t₀ T, ∀ i : σ, HasDerivWithinAt (fun τ ↦ x τ i) (eval (x t) (P i)) (Icc t₀ T) t
@[simp] theorem isPolyOdeSolOn_iff (P : PolyVectorField σ ℝ) (x : ℝ → σ → ℝ) (t₀ T : ℝ) :
    IsPolyOdeSolOn P x t₀ T ↔ ∀ t ∈ Icc t₀ T, ∀ i : σ,
      HasDerivWithinAt (fun τ ↦ x τ i) (eval (x t) (P i)) (Icc t₀ T) t := by rfl
/-- Bidirectional ODE trajectory equivalence between `P` and `iteratedQuadraticize P k`. -/
def HasIteratedQuadEquiv [LinearOrder σ] (P : PolyVectorField σ ℝ) (k : ℕ) (t₀ T : ℝ) : Prop :=
  (∀ x, IsPolyOdeSolOn P x t₀ T →
    IsPolyOdeSolOn (iteratedQuadraticize P k) (fun τ ↦ iteratedQuadLift (x τ) k) t₀ T) ∧
  ∀ z, IsPolyOdeSolOn (iteratedQuadraticize P k) z t₀ T →
    z t₀ = iteratedQuadLift (iteratedQuadProj k (z t₀)) k →
    (∀ t ∈ Icc t₀ T, z t = iteratedQuadLift (iteratedQuadProj k (z t)) k) ∧
    IsPolyOdeSolOn P (fun τ ↦ iteratedQuadProj k (z τ)) t₀ T
/-- Forward and converse ODE trajectory equivalence across `k` iterations of quadraticization. -/
theorem iteratedQuadraticize_trajectory_equiv [Finite σ] [LinearOrder σ] (P : PolyVectorField σ ℝ)
    (k : ℕ) (t₀ T : ℝ) : HasIteratedQuadEquiv P k t₀ T := by
  let _ : Fintype σ := Fintype.ofFinite σ; induction k with
  | zero => exact ⟨fun _ hx ↦ hx, fun _ hz _ ↦ ⟨fun _ _ ↦ rfl, hz⟩⟩
  | succ k ih =>
    let _ := instFintypeIteratedQuadCarrier (σ := σ) k; let _ := ordIteratedQuad (σ := σ) k
    refine ⟨fun x hx ↦ quadLift_solves_quadraticizeStep (iteratedQuadraticize P k) (ih.1 x hx),
      fun z hz hz0 ↦ ?_⟩
    let z' : ℝ → IteratedQuadCarrier σ k ⊕ Sym2 (IteratedQuadCarrier σ k) → ℝ := z
    have hz0' : z' t₀ = quadLift (iteratedQuadLift (iteratedQuadProj k (z' t₀ ∘ Sum.inl)) k) := hz0
    have hz0_inl : z' t₀ ∘ Sum.inl = iteratedQuadLift (iteratedQuadProj k (z' t₀ ∘ Sum.inl)) k := by
      have h1 := congrArg (· ∘ Sum.inl) hz0'; rwa [quadLift_comp_inl] at h1
    obtain ⟨hm1, hp1⟩ := quadraticizeStep_invariant_and_proj (iteratedQuadraticize P k) hz
      (hz0'.trans (congrArg quadLift hz0_inl.symm))
    obtain ⟨hmk, hpk⟩ := ih.2 (fun τ ↦ z' τ ∘ Sum.inl) hp1 hz0_inl
    exact ⟨fun t ht ↦ (hm1 t ht).trans (congrArg quadLift (hmk t ht)), hpk⟩
/-- Complete general quadraticization theorem on `Fin N`: `m - 2` steps give an equivalent
`IsQuadraticPolyField` system of dimension `quadVarBound N (m - 2)`. -/
theorem iteratedQuadraticize_quadratic_and_equiv {N m : ℕ} (P : PolyVectorField (Fin N) ℝ)
    (hP : ∀ i : Fin N, (P i).totalDegree ≤ m) (t₀ T : ℝ) :
    IsQuadraticPolyField (iteratedQuadraticize P (m - 2)) ∧
    Fintype.card (IteratedQuadCarrier (Fin N) (m - 2)) = quadVarBound N (m - 2) ∧
    HasIteratedQuadEquiv P (m - 2) t₀ T := by
  exact ⟨fun u ↦ (totalDegree_iteratedQuadraticize_le hP (m - 2) u).trans (by omega),
    by simpa using card_iteratedQuadCarrier (σ := Fin N) (m - 2),
    iteratedQuadraticize_trajectory_equiv P (m - 2) t₀ T⟩
/-- Sample cubic polynomial vector field `ẋ₁ = x₁ x₂²`, `ẋ₂ = x₃²`, `ẋ₃ = 1`. -/
noncomputable def exampleCubicB21 : PolyVectorField (Fin 3) ℝ := ![X 0 * X 1 ^ 2, X 2 ^ 2, 1]
/-- One step of `quadraticizeStep` reduces `exampleCubicB21` to Example B.2.1's quadratic system. -/
theorem isQuadraticPolyField_quadraticizeStep_exampleCubicB21 :
    let Q := quadraticizeStep exampleCubicB21
    IsQuadraticPolyField Q ∧ Q (Sum.inl 0) = X (Sum.inr s(0, 1)) * X (Sum.inl 1) ∧
    Q (Sum.inl 1) = X (Sum.inr s(2, 2)) ∧ Q (Sum.inl 2) = 1 ∧ Q (Sum.inr s(0, 1)) =
      X (Sum.inr s(0, 1)) * X (Sum.inr s(1, 1)) + X (Sum.inl 0) * X (Sum.inr s(2, 2)) := by
  dsimp only; have hquad : IsQuadraticPolyField (quadraticizeStep exampleCubicB21) :=
    totalDegree_quadraticizeStep_le (m := 3) fun i ↦ by
      fin_cases i <;> [exact (totalDegree_mul _ _).trans (by simp);
        exact (by simp : (X 2 ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2).trans (by omega);
        simp [exampleCubicB21]]
  have hmap (f : List (Fin 3) → MvPolynomial (Fin 3 ⊕ Sym2 (Fin 3)) ℝ) (α : Fin 3 →₀ ℕ) :
      mapMonomials f (monomial α (1 : ℝ)) = f (α.toMultiset.sort (· ≤ ·)) := by
    simp [mapMonomials, support_monomial]
  let α₀ : Fin 3 →₀ ℕ := Finsupp.single 0 1 + (Finsupp.single 1 1 + Finsupp.single 1 1)
  let α₁ : Fin 3 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 2 1
  have hp0 : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 3) ℝ) = monomial α₀ 1 := by
    simp only [sq, X, monomial_mul_monomial, one_mul, α₀]
  have hp1 : (X 2 ^ 2 : MvPolynomial (Fin 3) ℝ) = monomial α₁ 1 := by
    simp only [sq, X, monomial_mul_monomial, one_mul, α₁]
  have hs0 : α₀.toMultiset.sort (· ≤ ·) = [0, 1, 1] := by
    rw [(by ext x; fin_cases x <;> simp [α₀] : α₀.toMultiset = 0 ::ₘ 1 ::ₘ {1}),
      Multiset.sort_cons 0 _ _ (by simp), Multiset.sort_cons 1 _ _ (by simp),
      Multiset.sort_singleton]
  have hs1 : α₁.toMultiset.sort (· ≤ ·) = [2, 2] := by
    rw [(by ext x; fin_cases x <;> simp [α₁] : α₁.toMultiset = 2 ::ₘ {2}),
      Multiset.sort_cons 2 _ _ (by simp), Multiset.sort_singleton]
  refine ⟨hquad, by simp [quadraticizeStep, exampleCubicB21, hp0, hmap, hs0, reduceSingle, prodInl],
    by simp [quadraticizeStep, exampleCubicB21, hp1, hmap, hs1, reduceSingle, prodInl], ?_, ?_⟩
  · rw [quadraticizeStep, (by rfl : exampleCubicB21 2 = monomial 0 1), hmap]; simp [reduceSingle]
  · simp [quadraticizeStep, sym2OrdPair, (by decide : (0 : Fin 3) ≤ 1), exampleCubicB21, hp0, hp1,
      hmap, hs0, hs1, reduceRightMul, prodInl]; ring
end GeneralQuadraticization
/-! ## 5. Wilhelm QSSA Trimolecular-to-Bimolecular Reduction -/
section WilhelmQssa
open MassActionNetwork
variable {ι σ : Type*}
/-- Single-reaction trimolecular mass-action network on `Fin 3 ⊕ ι`. -/
def trimolecularNetwork (νMinus νPlus : Fin 3 → ℕ) (νProd : ι → ℕ) (k' : ℝ) :
    MassActionNetwork (Fin 3 ⊕ ι) (Fin 2) (Fin 1) ℝ where
  complexMatrix
    | Sum.inl a, 0 => νMinus a | Sum.inr _, 0 => 0
    | Sum.inl a, 1 => νPlus a | Sum.inr ℓ, 1 => νProd ℓ
  sourceComplex _ := 0; targetComplex _ := 1; rate _ := k'
/-- Reaction order and deterministic reaction rate equations of `trimolecularNetwork`. -/
theorem massActionDrift_trimolecularNetwork [Fintype ι] (νMinus νPlus : Fin 3 → ℕ) (νProd : ι → ℕ)
    (k' : ℝ) (x : Fin 3 ⊕ ι → ℝ) : let N := trimolecularNetwork νMinus νPlus νProd k'
    let m := x (Sum.inl 0) ^ νMinus 0 * x (Sum.inl 1) ^ νMinus 1 * x (Sum.inl 2) ^ νMinus 2
    reactionOrder N 0 = νMinus 0 + νMinus 1 + νMinus 2 ∧
    (∀ a, N.massActionDrift x (Sum.inl a) = ((νPlus a : ℝ) - (νMinus a : ℝ)) * k' * m) ∧
    (∀ ℓ, N.massActionDrift x (Sum.inr ℓ) = (νProd ℓ : ℝ) * k' * m) := by
  dsimp only; have hf : (trimolecularNetwork νMinus νPlus νProd k').massActionFlux x 0 =
      k' * (x (Sum.inl 0) ^ νMinus 0 * x (Sum.inl 1) ^ νMinus 1 * x (Sum.inl 2) ^ νMinus 2) := by
    simp [massActionFlux_def, complexMonomial_def, trimolecularNetwork, Fintype.prod_sum_type,
      Fin.prod_univ_three, mul_assoc]
  refine ⟨by simp [reactionOrder_def, trimolecularNetwork, Fintype.sum_sum_type, Fin.sum_univ_three,
    add_assoc], fun a ↦ ?_, fun ℓ ↦ ?_⟩ <;> {
      rw [massActionDrift_apply, Fin.sum_univ_one, hf]; simp [trimolecularNetwork]; ring }
/-- Wilhelm's 3-reaction bimolecular network on `Option σ` (`none` = fast intermediate `Z`). -/
def wilhelmBimolecularNetwork [DecidableEq σ] (i j k : σ) (νi νj νk νz : ℕ) (νRest : σ → ℕ)
    (k₁ k₂ k₃ : ℝ) : MassActionNetwork (Option σ) (Fin 4) (Fin 3) ℝ where
  complexMatrix
    | none, 0 => 0 | some s, 0 => (if s = i then 1 else 0) + (if s = j then 1 else 0)
    | none, 1 => 1 | some _, 1 => 0
    | none, 2 => 1 | some s, 2 => if s = k then 1 else 0
    | none, 3 => νz | some s, 3 => (if s = i then νi else 0) + (if s = j then νj else 0) +
        (if s = k then νk else 0) + (if s ≠ i ∧ s ≠ j ∧ s ≠ k then νRest s else 0)
  sourceComplex | 0 => 0 | 1 => 1 | 2 => 2
  targetComplex | 0 => 1 | 1 => 0 | 2 => 3
  rate | 0 => k₁ | 1 => k₂ | 2 => k₃
/-- State vector `(x, z)` on `Option σ` assigning `z` to `none` and `x s` to `some s`. -/
def wilhelmState (x : σ → ℝ) (z : ℝ) : Option σ → ℝ | none => z | some s => x s
@[simp] theorem wilhelmState_none (x : σ → ℝ) (z : ℝ) : wilhelmState x z none = z := by rfl
@[simp] theorem wilhelmState_some (x : σ → ℝ) (z : ℝ) (s : σ) :
    wilhelmState x z (some s) = x s := by rfl
/-- Every reaction in `wilhelmBimolecularNetwork` is at most bimolecular (`reactionOrder ≤ 2`). -/
theorem reactionOrder_wilhelmBimolecularNetwork_le_two [Fintype σ] [DecidableEq σ]
    (i j k : σ) (νi νj νk νz : ℕ) (νRest : σ → ℕ) (k₁ k₂ k₃ : ℝ) (r : Fin 3) :
    reactionOrder (wilhelmBimolecularNetwork i j k νi νj νk νz νRest k₁ k₂ k₃) r ≤ 2 := by
  fin_cases r <;>
    simp [reactionOrder_def, wilhelmBimolecularNetwork, Fintype.sum_option, sum_add_distrib]
/-- Exact reaction rate equations of `wilhelmBimolecularNetwork` for general `i, j, k`. -/
theorem massActionDrift_wilhelmBimolecularNetwork [Fintype σ] [DecidableEq σ]
    (i j k : σ) (νi νj νk νz : ℕ) (νRest : σ → ℕ) (k₁ k₂ k₃ : ℝ) (x : σ → ℝ) (z : ℝ) :
    let N := wilhelmBimolecularNetwork i j k νi νj νk νz νRest k₁ k₂ k₃
    N.massActionDrift (wilhelmState x z) none =
      -k₂ * z + (((νz : ℝ) - 1) * k₃ * x k * z + k₁ * x i * x j) ∧
    ∀ s : σ, N.massActionDrift (wilhelmState x z) (some s) =
      (if s = i then k₂ * z + (νi : ℝ) * k₃ * x k * z - k₁ * x i * x j else 0) +
      (if s = j then k₂ * z + (νj : ℝ) * k₃ * x k * z - k₁ * x i * x j else 0) +
      (if s = k then ((νk : ℝ) - 1) * k₃ * x k * z else 0) +
      (if s ≠ i ∧ s ≠ j ∧ s ≠ k then (νRest s : ℝ) * k₃ * x k * z else 0) := by
  dsimp only; have hp (a : σ) : (∏ s : σ, x s ^ (if s = a then 1 else 0)) = x a := by
    rw [prod_eq_single a] <;> [simp; (intro s _ hsa; simp [hsa]); simp]
  let N := wilhelmBimolecularNetwork i j k νi νj νk νz νRest k₁ k₂ k₃
  have hf0 : N.massActionFlux (wilhelmState x z) 0 = k₁ * (x i * x j) := by
    simp only [massActionFlux_def, complexMonomial_def, wilhelmBimolecularNetwork,
      Fintype.prod_option, wilhelmState, pow_zero, one_mul, pow_add, prod_mul_distrib, N]
    rw [hp i, hp j]
  have hf1 : N.massActionFlux (wilhelmState x z) 1 = k₂ * z := by
    simp [massActionFlux_def, complexMonomial_def, wilhelmBimolecularNetwork, Fintype.prod_option,
      N]
  have hf2 : N.massActionFlux (wilhelmState x z) 2 = k₃ * (x k * z) := by
    simp only [massActionFlux_def, complexMonomial_def, wilhelmBimolecularNetwork,
      Fintype.prod_option, wilhelmState, pow_one, N]; rw [hp k, mul_comm z]
  refine ⟨?_, fun s ↦ ?_⟩ <;> rw [massActionDrift_apply, Fin.sum_univ_three, hf0, hf1, hf2]
  · simp [wilhelmBimolecularNetwork]; ring
  · simp only [stoichiometricMatrixRing_apply, wilhelmBimolecularNetwork, Nat.cast_add]
    split_ifs <;> ring
/-- Singularly perturbed shadow-coordinate equations (`σ₁ = x_i + z`, `σ₂ = x_j + z`, `ε = 1 / k₂`)
when `i, j, k` are pairwise distinct. -/
theorem wilhelmShadowCoord_drift [Fintype σ] [DecidableEq σ] {i j k : σ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (νi νj νk νz : ℕ) (νRest : σ → ℕ)
    (k₁ : ℝ) {k₂ : ℝ} (hk₂ : k₂ ≠ 0) (k₃ : ℝ) (x : σ → ℝ) (z : ℝ) :
    let d := (wilhelmBimolecularNetwork i j k νi νj νk νz νRest k₁ k₂ k₃).massActionDrift
      (wilhelmState x z); let ε := 1 / k₂
    d (some i) + d none = ((νi : ℝ) + (νz : ℝ) - 1) * k₃ * x k * z ∧
    d (some j) + d none = ((νj : ℝ) + (νz : ℝ) - 1) * k₃ * x k * z ∧
    ε * d none = ε * k₁ * ((x i + z) - z) * ((x j + z) - z) - z +
      ε * ((νz : ℝ) - 1) * k₃ * x k * z ∧ d (some k) = ((νk : ℝ) - 1) * k₃ * x k * z ∧
    ∀ ℓ : σ, ℓ ≠ i → ℓ ≠ j → ℓ ≠ k → d (some ℓ) = (νRest ℓ : ℝ) * k₃ * x k * z := by
  obtain ⟨hz_eq, hs_eq⟩ := massActionDrift_wilhelmBimolecularNetwork
    i j k νi νj νk νz νRest k₁ k₂ k₃ x z
  dsimp only; refine ⟨?_, ?_, ?_, ?_, fun ℓ hℓi hℓj hℓk ↦ ?_⟩ <;> [
    (rw [hs_eq i, hz_eq]; simp [hij, hik]; ring);
    (rw [hs_eq j, hz_eq]; simp [Ne.symm hij, hjk]; ring); (rw [hz_eq]; field_simp [hk₂]; ring);
    (rw [hs_eq k]; simp [Ne.symm hik, Ne.symm hjk]); (rw [hs_eq ℓ]; simp [hℓi, hℓj, hℓk])]
/-- Fast-equation asymptotic residual for `z(ε) = A + ε B` in the shadow fast equation. -/
def wilhelmFastResidual (k₁ k₃ : ℝ) (νz : ℕ) (σ₁ σ₂ xk A B A' B' ε : ℝ) : ℝ :=
  ε * (A' + ε * B') - (ε * k₁ * (σ₁ - (A + ε * B)) * (σ₂ - (A + ε * B)) - (A + ε * B) +
    ε * ((νz : ℝ) - 1) * k₃ * xk * (A + ε * B))
/-- Order `O(ε⁰)` matching of `wilhelmFastResidual` uniquely gives `A = 0`. -/
theorem wilhelmFastResidual_order_zero (k₁ k₃ : ℝ) (νz : ℕ) (σ₁ σ₂ xk A B A' B' : ℝ) :
    wilhelmFastResidual k₁ k₃ νz σ₁ σ₂ xk A B A' B' 0 = 0 ↔ A = 0 := by simp [wilhelmFastResidual]
/-- Order `O(ε¹)` matching of `wilhelmFastResidual` at `A = 0`, `A' = 0` gives `B = k₁ σ₁ σ₂`. -/
theorem wilhelmFastResidual_order_one (k₁ k₃ : ℝ) (νz : ℕ) (σ₁ σ₂ xk B B' : ℝ) :
    (∀ ε : ℝ, wilhelmFastResidual k₁ k₃ νz σ₁ σ₂ xk 0 B 0 B' ε = -(k₁ * σ₁ * σ₂ - B) * ε +
      (B' - k₁ * (-(σ₁ + σ₂) * B) - ((νz : ℝ) - 1) * k₃ * xk * B) * ε ^ 2 - k₁ * B ^ 2 * ε ^ 3) ∧
    (k₁ * σ₁ * σ₂ - B = 0 ↔ B = k₁ * σ₁ * σ₂) := by
  exact ⟨fun _ ↦ by dsimp only [wilhelmFastResidual]; ring, sub_eq_zero.trans eq_comm⟩
/-- Quasi-steady-state solution `z = (k₁ / k₂) σ₁ σ₂` (`k₂ ≠ 0`) and reduced slow drifts. -/
theorem wilhelmQssaReducedDrift (νi νj νk νz νℓ : ℕ) (k₁ : ℝ) {k₂ : ℝ} (hk₂ : k₂ ≠ 0)
    (k₃ σ₁ σ₂ xk : ℝ) : let q := (k₁ / k₂) * σ₁ * σ₂; let r := (k₁ * k₃ / k₂) * xk * σ₁ * σ₂
    (∀ z : ℝ, k₂ * z = k₁ * σ₁ * σ₂ ↔ z = q) ∧
    ((νi : ℝ) + (νz : ℝ) - 1) * k₃ * xk * q = ((νi : ℝ) + (νz : ℝ) - 1) * r ∧
    ((νj : ℝ) + (νz : ℝ) - 1) * k₃ * xk * q = ((νj : ℝ) + (νz : ℝ) - 1) * r ∧
    ((νk : ℝ) - 1) * k₃ * xk * q = ((νk : ℝ) - 1) * r ∧ (νℓ : ℝ) * k₃ * xk * q = (νℓ : ℝ) * r := by
  dsimp only; have hc : k₂ * ((k₁ / k₂) * σ₁ * σ₂) = k₁ * σ₁ * σ₂ := by
    rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ k₁ hk₂]
  exact ⟨fun z ↦ ⟨fun h ↦ mul_left_cancel₀ hk₂ (h.trans hc.symm), fun h ↦ h ▸ hc⟩,
    by ring, by ring, by ring, by ring⟩
/-- Ten-species trimolecular reaction network `X₁ + 2 X₂ →[k] 3 X₂ + ∑_{ℓ=3}^{10} ν_ℓ X_ℓ`. -/
def exampleB31Trimolecular (ν : Fin 8 → ℕ) (k : ℝ) :
    MassActionNetwork (Fin 10) (Fin 2) (Fin 1) ℝ where
  complexMatrix s u := if u = 0 then if s.1 = 0 then 1 else if s.1 = 1 then 2 else 0
    else if s.1 = 0 then 0 else if s.1 = 1 then 3 else ν ⟨s.1 - 2, by omega⟩
  sourceComplex _ := 0; targetComplex _ := 1; rate _ := k
/-- Reaction order (`= 3`) and RREs of `exampleB31Trimolecular`. -/
theorem massActionDrift_exampleB31Trimolecular (ν : Fin 8 → ℕ) (k : ℝ) (x : Fin 10 → ℝ) :
    let N := exampleB31Trimolecular ν k
    reactionOrder N 0 = 3 ∧ N.massActionDrift x 0 = -k * x 0 * x 1 ^ 2 ∧
    N.massActionDrift x 1 = k * x 0 * x 1 ^ 2 ∧
    ∀ ℓ : Fin 8, N.massActionDrift x ⟨ℓ.1 + 2, by omega⟩ = (ν ℓ : ℝ) * k * x 0 * x 1 ^ 2 := by
  dsimp only; let N := exampleB31Trimolecular ν k; have hord : reactionOrder N 0 = 3 := by
    rw [reactionOrder_def, Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [N, exampleB31Trimolecular]
  have hf : N.massActionFlux x 0 = k * (x 0 * x 1 ^ 2) := by
    rw [massActionFlux_def, complexMonomial_def, (by rfl : N.sourceComplex 0 = 0),
      Fin.prod_univ_succ, Fin.prod_univ_succ]
    rw [prod_eq_one fun i _ ↦ by simp [N, exampleB31Trimolecular]]; simp [N, exampleB31Trimolecular]
  refine ⟨hord, ?_, ?_, fun ℓ ↦ ?_⟩ <;> rw [massActionDrift_apply, Fin.sum_univ_one, hf] <;> [
    (simp [exampleB31Trimolecular]; ring); (simp [exampleB31Trimolecular]; ring);
    (simp only [stoichiometricMatrixRing_apply, exampleB31Trimolecular, ↓reduceIte, one_ne_zero]
     split_ifs <;> first | contradiction | omega | (simp; ring))]
/-- Three-reaction bimolecular network `2 X₂ ⇌ Z`, `X₁ + Z → X₂ + ∑_{ℓ=3}^{10} ν_ℓ X_ℓ + Z`. -/
def exampleB31Bimolecular (ν : Fin 8 → ℕ) (k₁ k₂ k₃ : ℝ) :
    MassActionNetwork (Option (Fin 10)) (Fin 4) (Fin 3) ℝ := wilhelmBimolecularNetwork 1 1 0 0 1 0 1
    (fun s ↦ if h : 2 ≤ s.1 then ν ⟨s.1 - 2, by omega⟩ else 0) k₁ k₂ k₃
/-- `exampleB31Bimolecular` is purely bimolecular, loopless, has distinct complexes, and under
`k = k₁ * k₃ / k₂` its QSSA shadow drift matches `exampleB31Trimolecular` on all 10 species. -/
theorem exampleB31_qssa_matches_trimolecular (ν : Fin 8 → ℕ) {k k₁ k₂ k₃ : ℝ}
    (hk₂ : k₂ ≠ 0) (hrate : k = k₁ * k₃ / k₂) (x : Fin 10 → ℝ) :
    let B := exampleB31Bimolecular ν k₁ k₂ k₃
    let d := B.massActionDrift (wilhelmState x ((k₁ / k₂) * x 1 * x 1))
    (∀ r : Fin 3, reactionOrder B r ≤ 2) ∧ B.IsLoopless ∧ B.HasDistinctComplexes ∧
    (∀ s : Fin 10, (if s = 1 then d (some 1) + 2 * d none else d (some s)) =
      (exampleB31Trimolecular ν k).massActionDrift x s) ∧ (0 ≤ k → 0 < k₂ →
      1 * (k * k₂) / k₂ = k ∧ Real.sqrt (k * k₂) * Real.sqrt (k * k₂) / k₂ = k) := by
  dsimp only; refine ⟨reactionOrder_wilhelmBimolecularNetwork_le_two _ _ _ _ _ _ _ _ _ _ _,
    ?_, ?_, fun s ↦ ?_, fun hk0 hk₂pos ↦ ⟨by field_simp [hk₂], ?_⟩⟩
  · intro r; fin_cases r <;> simp only [exampleB31Bimolecular, wilhelmBimolecularNetwork] <;> decide
  · intro u v huv; have hn := congrFun huv none; have h0 := congrFun huv (some 0)
    have h1 := congrFun huv (some 1)
    fin_cases u <;> fin_cases v <;> simp_all [exampleB31Bimolecular, wilhelmBimolecularNetwork]
  · obtain ⟨_, h0_tri, h1_tri, hℓ_tri⟩ := massActionDrift_exampleB31Trimolecular ν k x
    obtain ⟨hz_bim, hs_bim⟩ := massActionDrift_wilhelmBimolecularNetwork (1 : Fin 10) 1 0 0 1 0 1
      (fun m : Fin 10 ↦ if h : 2 ≤ m.1 then ν ⟨m.1 - 2, by omega⟩ else 0)
      k₁ k₂ k₃ x ((k₁ / k₂) * x 1 * x 1)
    dsimp only [exampleB31Bimolecular]; by_cases hs0 : s = 0
    · subst hs0; rw [ite_eq_right (by decide : (0 : Fin 10) ≠ 1), hs_bim 0, h0_tri, hrate]
      simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte, ne_eq, not_true_eq_false,
        and_false]; field_simp [hk₂]; ring
    · by_cases hs1 : s = 1
      · subst hs1; rw [ite_eq_left rfl, hs_bim 1, hz_bim, h1_tri, hrate]
        simp only [↓reduceIte, (by decide : (1 : Fin 10) ≠ 0), ne_eq, not_true_eq_false,
          false_and]; field_simp [hk₂]; ring
      · have hs2 : 2 ≤ s.1 := by have := mt Fin.ext hs0; have := mt Fin.ext hs1; omega
        let ℓ : Fin 8 := ⟨s.1 - 2, by omega⟩
        have hrhs : (exampleB31Trimolecular ν k).massActionDrift x s =
            (ν ℓ : ℝ) * k * x 0 * x 1 ^ 2 :=
          (Fin.ext (by dsimp [ℓ]; omega) : s = ⟨ℓ.1 + 2, by omega⟩) ▸ hℓ_tri ℓ
        rw [ite_eq_right hs1, hs_bim s, hrhs, hrate]
        simp only [hs1, hs0, ↓reduceIte, ne_eq, not_false_eq_true, and_self, hs2, ↓reduceDIte]
        change 0 + 0 + 0 + (ν ℓ : ℝ) * k₃ * x 0 * ((k₁ / k₂) * x 1 * x 1) = _
        field_simp [hk₂]; ring
  · rw [Real.mul_self_sqrt (mul_nonneg hk0 hk₂pos.le)]; field_simp [hk₂]
end WilhelmQssa
end Papers.arxiv_2301_09987
