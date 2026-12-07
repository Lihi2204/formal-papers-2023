module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Frahm, Sascha Gehrmann, Rafael I.
   Nepomechie, Ana L. Retore, "The $D^{(2)}_{3}$ spin chain and its finite-size spectrum",
   arXiv:2307.11511 (v2), https://arxiv.org/abs/2307.11511v2, DOI:
   https://doi.org/10.1007/JHEP11(2023)095. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11511.BetheAnsatz
public import Papers.arxiv_2307_11511.Hamiltonian
public import Papers.arxiv_2307_11511.RootDensity

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Bethe Asymptotics, Twist Uniqueness, and Bethe Energy Formula

Formalizes the large-`u` asymptotics of Bethe factors and transfer-matrix eigenvalues,
Vandermonde uniqueness of twist coefficients (`(1262)`), regularity at `u = 0` (`(464)`–`(473)`),
the Bethe energy formula `\eqref{Energy}` (for `2 ≤ L`, with the physical `L = 1` pseudo-vacuum
counterexample bridge), and the $Z_2$ type-2 root-shift eigenvector relation
`\eqref{shiftconjecture}` of `arXiv:2307.11511v2` under standard Lean axioms.

## Source correspondence

* `Paper.tex` (`arXiv:2307.11511v2`, Section 2.3
  `\eqref{shiftconjecture}`, Section 2.4 `(473)`–`\eqref{Energy}`, and Appendix B
  `\eqref{TQ}`–`(1262)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_11511

open Complex Filter Matrix
open scoped BigOperators Topology

private theorem sinh_neg_div_neg {a b x y : ℂ} (ha : a = -x) (hb : b = -y) :
    sinh a / sinh b = sinh x / sinh y := by
  subst ha hb; rw [Complex.sinh_neg, Complex.sinh_neg, neg_div_neg_eq]

/-! ### Large-u asymptotics and uniqueness of twist coefficients (Appendix B) -/

private theorem tendsto_exp_sub_two_mul_re (c : ℂ) :
    Tendsto (fun u : ℂ ↦ exp (c - 2 * u)) (comap Complex.re atTop) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (-2 : ℝ) * x) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
  have h0 : Tendsto (fun u : ℂ ↦ exp (-2 * u)) (comap Complex.re atTop) (𝓝 0) :=
    Complex.tendsto_exp_nhds_zero_iff.mpr
      ((h1.comp (tendsto_comap (f := Complex.re))).congr fun u ↦ by simp [Complex.mul_re])
  exact (((tendsto_const_nhds (x := exp c)).mul h0).congr fun u ↦ by
    rw [← Complex.exp_add]; congr 1; ring).trans_eq (congrArg 𝓝 (mul_zero _))

private theorem two_exp_neg_mul_sinh (c u : ℂ) :
    2 * exp (-u) * sinh (u - c) = exp (-c) - exp (c - 2 * u) := by
  simp only [Complex.sinh]
  have ha : exp (-u) * exp (u - c) = exp (-c) := by rw [← Complex.exp_add]; congr 1; ring
  have hb : exp (-u) * exp (-(u - c)) = exp (c - 2 * u) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination ha - hb

private theorem tendsto_sinh_div_sinh_re_atTop (c₁ c₂ : ℂ) :
    Tendsto (fun u : ℂ ↦ sinh (u - c₁) / sinh (u - c₂))
      (comap Complex.re atTop) (𝓝 (exp (c₂ - c₁))) := by
  have heq (u : ℂ) : sinh (u - c₁) / sinh (u - c₂) =
      (exp (-c₁) - exp (c₁ - 2 * u)) / (exp (-c₂) - exp (c₂ - 2 * u)) := by
    rw [← two_exp_neg_mul_sinh c₁ u, ← two_exp_neg_mul_sinh c₂ u]
    exact (mul_div_mul_left _ _ (mul_ne_zero two_ne_zero (Complex.exp_ne_zero (-u)))).symm
  have h1 := (tendsto_const_nhds (x := exp (-c₁))).sub (tendsto_exp_sub_two_mul_re c₁)
  have h2 := (tendsto_const_nhds (x := exp (-c₂))).sub (tendsto_exp_sub_two_mul_re c₂)
  rw [sub_zero] at h1 h2
  refine ((h1.div h2 (Complex.exp_ne_zero (-c₂))).congr fun u ↦ (heq u).symm).trans_eq
    (congrArg 𝓝 ?_)
  rw [← Complex.exp_sub]; congr 1; ring

private theorem tendsto_sinh_add_const_div_sinh_re_atTop (a c : ℂ) :
    Tendsto (fun u : ℂ ↦ (sinh (u - c) + a) / sinh (u - c)) (comap Complex.re atTop) (𝓝 1) := by
  have heq (u : ℂ) : (sinh (u - c) + a) / sinh (u - c) =
      (exp (-c) - exp (c - 2 * u) + 2 * a * exp (-u)) / (exp (-c) - exp (c - 2 * u)) := by
    rw [← two_exp_neg_mul_sinh c u]
    calc (sinh (u - c) + a) / sinh (u - c)
        = (2 * exp (-u) * (sinh (u - c) + a)) / (2 * exp (-u) * sinh (u - c)) :=
            (mul_div_mul_left _ _ (mul_ne_zero two_ne_zero (Complex.exp_ne_zero (-u)))).symm
      _ = _ := by ring
  have hu : Tendsto (fun u : ℂ ↦ exp (-u)) (comap Complex.re atTop) (𝓝 0) :=
    Complex.tendsto_exp_nhds_zero_iff.mpr
      (tendsto_neg_atBot_iff.mpr (tendsto_comap (f := Complex.re)))
  have h1 := ((tendsto_const_nhds (x := exp (-c))).sub (tendsto_exp_sub_two_mul_re c)).add
    ((tendsto_const_nhds (x := 2 * a)).mul hu)
  have h2 := (tendsto_const_nhds (x := exp (-c))).sub (tendsto_exp_sub_two_mul_re c)
  rw [sub_zero, mul_zero, add_zero] at h1; rw [sub_zero] at h2
  simpa [div_self (Complex.exp_ne_zero (-c))] using
    (h1.div h2 (Complex.exp_ne_zero (-c))).congr fun u ↦ (heq u).symm

private theorem tendsto_prod_sinh_div_const_re_atTop {n : ℕ} (a b : Fin n → ℂ) (d : ℂ)
    (h : ∀ k : Fin n, b k - a k = d) :
    Tendsto (fun u : ℂ ↦ ∏ k : Fin n, sinh (u - a k) / sinh (u - b k))
      (comap Complex.re atTop) (𝓝 (exp ((n : ℂ) * d))) := by
  refine (tendsto_finsetProd (Finset.univ : Finset (Fin n)) fun k _ ↦
    tendsto_sinh_div_sinh_re_atTop (a k) (b k)).trans_eq (congrArg 𝓝 ?_)
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]

/-- Large-`u` limit of $A(u)$ as $\mathrm{Re}(u) \to +\infty$. -/
theorem betheA_tendsto (γ : ℂ) {m₁ : ℕ} (u1 : Fin m₁ → ℂ) :
    Tendsto (betheA γ u1) (comap Complex.re atTop) (𝓝 (exp (2 * (m₁ : ℂ) * I * γ))) :=
  ((tendsto_prod_sinh_div_const_re_atTop (fun j ↦ u1 j - I * γ) (fun j ↦ u1 j + I * γ)
    (2 * I * γ) fun _ ↦ by ring).congr fun u ↦ by
      rw [betheA_apply]; exact Finset.prod_congr rfl fun _ _ ↦ by
        rw [show u - (u1 _ - I * γ) = u - u1 _ + I * γ by ring, sub_sub]).trans_eq
    (congrArg 𝓝 (by ring_nf))

/-- Large-`u` limit of $B_1(u)$ as $\mathrm{Re}(u) \to +\infty$. -/
theorem betheB1_tendsto (γ : ℂ) {m₁ m₂ : ℕ} (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) :
    Tendsto (betheB1 γ u1 u2) (comap Complex.re atTop)
      (𝓝 (exp (-2 * (h2Val m₁ m₂ : ℂ) * I * γ))) := by
  have hp1 := tendsto_prod_sinh_div_const_re_atTop (fun j ↦ u1 j + 3 * I * γ)
    (fun j ↦ u1 j + I * γ) (-(2 * I * γ)) fun _ ↦ by ring
  have hp2 := tendsto_prod_sinh_div_const_re_atTop u2 (fun j ↦ u2 j + 2 * I * γ)
    (2 * I * γ) fun _ ↦ by ring
  refine ((hp1.mul hp2).congr fun u ↦ by
    rw [betheB1_apply]; congr 1 <;> exact Finset.prod_congr rfl fun _ _ ↦ by
      simp only [sub_sub]).trans_eq (congrArg 𝓝 ?_)
  rw [← Complex.exp_add, h2Val_apply]; congr 1; push_cast; ring

/-- Large-`u` limit of $B_2(u)$ as $\mathrm{Re}(u) \to +\infty$. -/
theorem betheB2_tendsto (γ : ℂ) {m₂ : ℕ} (u2 : Fin m₂ → ℂ) :
    Tendsto (betheB2 γ u2) (comap Complex.re atTop) (𝓝 1) := by
  have hp : Tendsto (fun u : ℂ ↦ ∏ j : Fin m₂,
      (sinh (u - (u2 j + 2 * I * γ)) + -sinh (2 * I * γ)) / sinh (u - (u2 j + 2 * I * γ)))
      (comap Complex.re atTop) (𝓝 1) := by
    simpa only [Finset.prod_const, one_pow] using
      tendsto_finsetProd (Finset.univ : Finset (Fin m₂)) fun j _ ↦
        tendsto_sinh_add_const_div_sinh_re_atTop (-sinh (2 * I * γ)) (u2 j + 2 * I * γ)
  exact hp.congr fun u ↦ by
    rw [betheB2_apply]; exact Finset.prod_congr rfl fun _ _ ↦ by
      rw [betheB2_numerator_eq, sub_sub]; simp only [sub_eq_add_neg]

/-- Large-`u` limit of $B_3(u)$ as $\mathrm{Re}(u) \to +\infty$. -/
theorem betheB3_tendsto (γ : ℂ) {m₂ : ℕ} (u2 : Fin m₂ → ℂ) :
    Tendsto (betheB3 γ u2) (comap Complex.re atTop) (𝓝 1) := by
  have hp : Tendsto (fun u : ℂ ↦ ∏ j : Fin m₂,
      (sinh (u - (u2 j + 2 * I * γ)) + sinh (2 * I * γ)) / sinh (u - (u2 j + 2 * I * γ)))
      (comap Complex.re atTop) (𝓝 1) := by
    simpa only [Finset.prod_const, one_pow] using
      tendsto_finsetProd (Finset.univ : Finset (Fin m₂)) fun j _ ↦
        tendsto_sinh_add_const_div_sinh_re_atTop (sinh (2 * I * γ)) (u2 j + 2 * I * γ)
  exact hp.congr fun u ↦ by
    rw [betheB3_apply_sinh]; exact Finset.prod_congr rfl fun _ _ ↦ by rw [sub_sub]

/-- Large-`u` limit of $B_4(u)$ as $\mathrm{Re}(u) \to +\infty$. -/
theorem betheB4_tendsto (γ : ℂ) {m₁ m₂ : ℕ} (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) :
    Tendsto (betheB4 γ u1 u2) (comap Complex.re atTop)
      (𝓝 (exp (2 * (h2Val m₁ m₂ : ℂ) * I * γ))) := by
  have hp1 := tendsto_prod_sinh_div_const_re_atTop (fun j ↦ u1 j + I * γ)
    (fun j ↦ u1 j + 3 * I * γ) (2 * I * γ) fun _ ↦ by ring
  have hp2 := tendsto_prod_sinh_div_const_re_atTop (fun j ↦ u2 j + 4 * I * γ)
    (fun j ↦ u2 j + 2 * I * γ) (-(2 * I * γ)) fun _ ↦ by ring
  refine ((hp1.mul hp2).congr fun u ↦ ?_).trans_eq (congrArg 𝓝 ?_)
  · rw [betheB4_apply]; congr 1 <;> exact Finset.prod_congr rfl fun _ _ ↦
      sinh_neg_div_neg (by ring) (by ring)
  · rw [← Complex.exp_add, h2Val_apply]; congr 1; push_cast; ring

/-- Large-`u` limit of $C(u)$ as $\mathrm{Re}(u) \to +\infty$. -/
theorem betheC_tendsto (γ : ℂ) {m₁ : ℕ} (u1 : Fin m₁ → ℂ) :
    Tendsto (betheC γ u1) (comap Complex.re atTop) (𝓝 (exp (-2 * (m₁ : ℂ) * I * γ))) :=
  ((tendsto_prod_sinh_div_const_re_atTop (fun j ↦ u1 j + 5 * I * γ) (fun j ↦ u1 j + 3 * I * γ)
    (-(2 * I * γ)) fun _ ↦ by ring).congr fun u ↦ by
      rw [betheC_apply]
      exact Finset.prod_congr rfl fun _ _ ↦ sinh_neg_div_neg (by ring) (by ring)).trans_eq
    (congrArg 𝓝 (by ring_nf))

private theorem tendsto_scaled_sinh_pair_re_atTop (γ c₁ c₂ : ℂ) :
    Tendsto (fun u : ℂ ↦ exp (-2 * u + 4 * I * γ) * (4 * sinh (u - c₁) * sinh (u - c₂)))
      (comap Complex.re atTop) (𝓝 (exp (4 * I * γ - c₁ - c₂))) := by
  have hs (c u : ℂ) : 2 * exp (-u) * sinh (u - c) = exp (-c) * (1 - exp (2 * c - 2 * u)) := by
    rw [two_exp_neg_mul_sinh, mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
  have heq (u : ℂ) : exp (-2 * u + 4 * I * γ) * (4 * sinh (u - c₁) * sinh (u - c₂)) =
      exp (4 * I * γ - c₁ - c₂) * (1 - exp (2 * c₁ - 2 * u)) * (1 - exp (2 * c₂ - 2 * u)) := by
    have he : exp (-2 * u + 4 * I * γ) = exp (4 * I * γ) * (exp (-u) * exp (-u)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have h4 : exp (-2 * u + 4 * I * γ) * (4 * sinh (u - c₁) * sinh (u - c₂)) =
        exp (4 * I * γ) * ((2 * exp (-u) * sinh (u - c₁)) * (2 * exp (-u) * sinh (u - c₂))) := by
      rw [he]; ring
    have hce : exp (4 * I * γ) * (exp (-c₁) * exp (-c₂)) = exp (4 * I * γ - c₁ - c₂) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [h4, hs c₁ u, hs c₂ u]
    linear_combination (1 - exp (2 * c₁ - 2 * u)) * (1 - exp (2 * c₂ - 2 * u)) * hce
  have h1 := (tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_exp_sub_two_mul_re (2 * c₁))
  have h2 := (tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_exp_sub_two_mul_re (2 * c₂))
  rw [sub_zero] at h1 h2
  simpa using (((tendsto_const_nhds (x := exp (4 * I * γ - c₁ - c₂))).mul h1).mul h2).congr
    fun u ↦ (heq u).symm

/-- Large-`u` limit of the dressed transfer-matrix eigenvalue ansatz (`\eqref{RHS}`). -/
theorem dressedTransferEigval_scaled_tendsto (γ a b₁ b₂ b₃ b₄ c : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) :
    Tendsto (fun u : ℂ ↦ exp (-2 * (L : ℂ) * u + 4 * (L : ℂ) * I * γ) *
        dressedTransferEigval γ a b₁ b₂ b₃ b₄ c L u1 u2 u) (comap Complex.re atTop)
      (𝓝 (a * exp (-2 * I * γ * (h1Val L m₁ : ℂ)) + b₁ * exp (-2 * I * γ * (h2Val m₁ m₂ : ℂ)) +
        (b₂ + b₃) + b₄ * exp (2 * I * γ * (h2Val m₁ m₂ : ℂ)) +
        c * exp (2 * I * γ * (h1Val L m₁ : ℂ)))) := by
  have hpA : Tendsto (fun u ↦ (exp (-2 * u + 4 * I * γ) *
      (4 * sinh (u - 2 * I * γ) * sinh (u - 4 * I * γ))) ^ L) (comap Complex.re atTop)
      (𝓝 (exp (-2 * (L : ℂ) * I * γ))) :=
    ((tendsto_scaled_sinh_pair_re_atTop γ (2 * I * γ) (4 * I * γ)).pow L).trans_eq
      (congrArg 𝓝 (by rw [← Complex.exp_nat_mul]; congr 1; ring))
  have hpB : Tendsto (fun u ↦ (exp (-2 * u + 4 * I * γ) *
      (4 * sinh (u - 4 * I * γ) * sinh u)) ^ L) (comap Complex.re atTop) (𝓝 1) :=
    (((tendsto_scaled_sinh_pair_re_atTop γ (4 * I * γ) 0).pow L).congr fun u ↦ by
      simp only [sub_zero]).trans_eq (congrArg 𝓝 (by simp))
  have hpC : Tendsto (fun u ↦ (exp (-2 * u + 4 * I * γ) *
      (4 * sinh (u - 2 * I * γ) * sinh u)) ^ L) (comap Complex.re atTop)
      (𝓝 (exp (2 * (L : ℂ) * I * γ))) :=
    (((tendsto_scaled_sinh_pair_re_atTop γ (2 * I * γ) 0).pow L).congr fun u ↦ by
      simp only [sub_zero]).trans_eq (congrArg 𝓝 (by rw [← Complex.exp_nat_mul]; congr 1; ring))
  have hrew (u : ℂ) : exp (-2 * (L : ℂ) * u + 4 * (L : ℂ) * I * γ) *
      dressedTransferEigval γ a b₁ b₂ b₃ b₄ c L u1 u2 u =
      (exp (-2 * u + 4 * I * γ) * (4 * sinh (u - 2 * I * γ) * sinh (u - 4 * I * γ))) ^ L *
          (a * betheA γ u1 u) +
        (exp (-2 * u + 4 * I * γ) * (4 * sinh (u - 4 * I * γ) * sinh u)) ^ L *
          (b₁ * betheB1 γ u1 u2 u + b₂ * betheB2 γ u2 u +
            b₃ * betheB3 γ u2 u + b₄ * betheB4 γ u1 u2 u) +
        (exp (-2 * u + 4 * I * γ) * (4 * sinh (u - 2 * I * γ) * sinh u)) ^ L *
          (c * betheC γ u1 u) := by
    have he : exp (-2 * (L : ℂ) * u + 4 * (L : ℂ) * I * γ) =
        (exp (-2 * u + 4 * I * γ)) ^ L := by rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [he, dressedTransferEigval_apply, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    simp only [mul_pow, mul_assoc]
  have hlim := (((hpA.mul (tendsto_const_nhds.mul (betheA_tendsto γ u1))).add
    (hpB.mul ((((tendsto_const_nhds.mul (betheB1_tendsto γ u1 u2)).add
      (tendsto_const_nhds.mul (betheB2_tendsto γ u2))).add
      (tendsto_const_nhds.mul (betheB3_tendsto γ u2))).add
      (tendsto_const_nhds.mul (betheB4_tendsto γ u1 u2))))).add
    (hpC.mul (tendsto_const_nhds.mul (betheC_tendsto γ u1)))).congr fun u ↦ (hrew u).symm
  refine hlim.trans_eq (congrArg 𝓝 ?_)
  have h1 : exp (-2 * (L : ℂ) * I * γ) * exp (2 * (m₁ : ℂ) * I * γ) =
      exp (-2 * I * γ * (h1Val L m₁ : ℂ)) := by
    rw [← Complex.exp_add, h1Val_apply]; congr 1; push_cast; ring
  have h2 : exp (2 * (L : ℂ) * I * γ) * exp (-2 * (m₁ : ℂ) * I * γ) =
      exp (2 * I * γ * (h1Val L m₁ : ℂ)) := by
    rw [← Complex.exp_add, h1Val_apply]; congr 1; push_cast; ring
  calc _ = a * (exp (-2 * (L : ℂ) * I * γ) * exp (2 * (m₁ : ℂ) * I * γ)) +
          b₁ * exp (-2 * I * γ * (h2Val m₁ m₂ : ℂ)) + (b₂ + b₃) +
          b₄ * exp (2 * I * γ * (h2Val m₁ m₂ : ℂ)) +
          c * (exp (2 * (L : ℂ) * I * γ) * exp (-2 * (m₁ : ℂ) * I * γ)) := by ring_nf
    _ = _ := by rw [h1, h2]

/-- Matching `\eqref{LHS}` from `transferMat_scaled_tendsto` with `\eqref{RHS}` on a simultaneous
eigenvector `v ≠ 0` of `transferMat`, `h1Chain`, and `h2Chain` (`(1236)`–`(1259)`). -/
theorem dressedTransferEigval_asymp_eq_of_eigenvector
    (γ φ₁ φ₂ a b₁ b₂ b₃ b₄ c : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (v : (Fin L → Fin 6) → ℂ) (hv : v ≠ 0)
    (ht : ∀ᶠ u in comap Complex.re atTop, (transferMat γ φ₁ φ₂ L u).mulVec v =
      (dressedTransferEigval γ a b₁ b₂ b₃ b₄ c L u1 u2 u) • v)
    (hh1 : (h1Chain L).mulVec v = (h1Val L m₁ : ℂ) • v)
    (hh2 : (h2Chain L).mulVec v = (h2Val m₁ m₂ : ℂ) • v) :
    2 + exp (I * φ₁) * exp (-2 * I * γ * (h1Val L m₁ : ℂ)) +
        exp (-I * φ₁) * exp (2 * I * γ * (h1Val L m₁ : ℂ)) +
        exp (I * φ₂) * exp (-2 * I * γ * (h2Val m₁ m₂ : ℂ)) +
        exp (-I * φ₂) * exp (2 * I * γ * (h2Val m₁ m₂ : ℂ)) =
      a * exp (-2 * I * γ * (h1Val L m₁ : ℂ)) + b₁ * exp (-2 * I * γ * (h2Val m₁ m₂ : ℂ)) +
        (b₂ + b₃) + b₄ * exp (2 * I * γ * (h2Val m₁ m₂ : ℂ)) +
        c * exp (2 * I * γ * (h1Val L m₁ : ℂ)) := by
  obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hv
  have hexp_diag (M : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ) (w : Fin 6 → ℂ) (ev α : ℂ)
      (hM : M = Matrix.diagonal fun τ ↦ ∑ i : Fin L, w (τ i)) (hh : M *ᵥ v = ev • v) :
      (NormedSpace.exp (α • M) *ᵥ v) σ = exp (α * ev) * v σ := by
    have hdiag : ∑ i : Fin L, w (σ i) = ev := by
      have he := congrFun hh σ; rw [hM, Matrix.mulVec_diagonal] at he; exact mul_right_cancel₀ hσ he
    have hd : α • M = Matrix.diagonal fun τ ↦ α * ∑ i : Fin L, w (τ i) := by
      ext x y; simp only [Matrix.smul_apply, smul_eq_mul, hM, Matrix.diagonal_apply]
      split_ifs <;> simp [Finset.mul_sum]
    rw [hd, Matrix.exp_diagonal, Pi.exp_def, Matrix.mulVec_diagonal, ← Complex.exp_eq_exp_ℂ, hdiag]
  have hexp_h1 (α : ℂ) := hexp_diag (h1Chain L) h1Weight (h1Val L m₁ : ℂ) α
    (h1Chain_eq_diagonal L) hh1
  have hexp_h2 (α : ℂ) := hexp_diag (h2Chain L) h2Weight (h2Val m₁ m₂ : ℂ) α
    (h2Chain_eq_diagonal L) hh2
  have hmul : Tendsto (fun u : ℂ ↦ ((exp (-2 * (L : ℂ) * u + 4 * (L : ℂ) * I * γ) •
        transferMat γ φ₁ φ₂ L u) *ᵥ v) σ) (comap Complex.re atTop)
      (𝓝 (((2 • (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ) +
        exp (I * φ₁) • NormedSpace.exp ((-2 * I * γ) • h1Chain L) +
        exp (-I * φ₁) • NormedSpace.exp ((2 * I * γ) • h1Chain L) +
        exp (I * φ₂) • NormedSpace.exp ((-2 * I * γ) • h2Chain L) +
        exp (-I * φ₂) • NormedSpace.exp ((2 * I * γ) • h2Chain L)) *ᵥ v) σ)) := by
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum Finset.univ fun τ _ ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (transferMat_scaled_tendsto γ φ₁ φ₂ L) σ)) τ).mul
        tendsto_const_nhds
  have hlim_left : Tendsto (fun u : ℂ ↦ (exp (-2 * (L : ℂ) * u + 4 * (L : ℂ) * I * γ) *
        dressedTransferEigval γ a b₁ b₂ b₃ b₄ c L u1 u2 u) * v σ)
      (comap Complex.re atTop) (𝓝 ((2 + exp (I * φ₁) * exp (-2 * I * γ * (h1Val L m₁ : ℂ)) +
        exp (-I * φ₁) * exp (2 * I * γ * (h1Val L m₁ : ℂ)) +
        exp (I * φ₂) * exp (-2 * I * γ * (h2Val m₁ m₂ : ℂ)) +
        exp (-I * φ₂) * exp (2 * I * γ * (h2Val m₁ m₂ : ℂ))) * v σ)) := by
    refine (hmul.congr' ?_).trans_eq (congrArg 𝓝 ?_)
    · filter_upwards [ht] with u hu
      rw [Matrix.smul_mulVec, hu, smul_smul]; rfl
    · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, two_smul, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hexp_h1, hexp_h2]; ring
  have hlim_right := (dressedTransferEigval_scaled_tendsto γ a b₁ b₂ b₃ b₄ c L u1 u2).mul
    (tendsto_const_nhds (x := v σ))
  have : NeBot (comap Complex.re atTop) :=
    Filter.comap_neBot fun {s} hs ↦ let ⟨r, hr⟩ := Filter.eventually_atTop.mp hs
      ⟨(r : ℂ), hr r le_rfl⟩
  exact mul_right_cancel₀ hσ (tendsto_nhds_unique hlim_left hlim_right)

/-- Uniqueness of twist parameters on any open real interval `(r, s)` when `0 < h₂ < h₁`. -/
theorem dressedTransferEigval_twist_coeffs_unique_on
    (φ₁ φ₂ a b₁ b₂ b₃ b₄ c : ℂ) (L m₁ m₂ : ℕ)
    (h2pos : 0 < h2Val m₁ m₂) (h2lt1 : h2Val m₁ m₂ < h1Val L m₁)
    {r s : ℝ} (hrs : r < s)
    (heq : ∀ γ ∈ Set.Ioo r s,
      2 + exp (I * φ₁) * exp (-2 * I * (γ : ℂ) * (h1Val L m₁ : ℂ)) +
          exp (-I * φ₁) * exp (2 * I * (γ : ℂ) * (h1Val L m₁ : ℂ)) +
          exp (I * φ₂) * exp (-2 * I * (γ : ℂ) * (h2Val m₁ m₂ : ℂ)) +
          exp (-I * φ₂) * exp (2 * I * (γ : ℂ) * (h2Val m₁ m₂ : ℂ)) =
        a * exp (-2 * I * (γ : ℂ) * (h1Val L m₁ : ℂ)) +
          b₁ * exp (-2 * I * (γ : ℂ) * (h2Val m₁ m₂ : ℂ)) + (b₂ + b₃) +
          b₄ * exp (2 * I * (γ : ℂ) * (h2Val m₁ m₂ : ℂ)) +
          c * exp (2 * I * (γ : ℂ) * (h1Val L m₁ : ℂ))) :
    a = exp (I * φ₁) ∧ b₁ = exp (I * φ₂) ∧ b₂ + b₃ = 2 ∧ b₄ = exp (-I * φ₂) ∧
      c = exp (-I * φ₁) := by
  let k₁ := h1Val L m₁; let k₂ := h2Val m₁ m₂
  have hk1pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast lt_trans h2pos h2lt1
  let t : ℝ := min ((s - r) / 6) (Real.pi / (2 * (k₁ : ℝ) + 1))
  have htpos : 0 < t := lt_min (by linarith) (div_pos Real.pi_pos (by linarith))
  let e : Fin 5 → ℤ := ![-k₁, -k₂, 0, k₂, k₁]
  let θ : Fin 5 → ℝ := fun j ↦ 2 * ((e j + k₁ : ℤ) : ℝ) * t
  let w : Fin 5 → ℂ := fun j ↦ exp (I * (θ j : ℂ))
  have hθ_range (j : Fin 5) : 0 ≤ θ j ∧ θ j < 2 * Real.pi := by
    have hbd : 0 ≤ e j + k₁ ∧ e j + k₁ ≤ 2 * k₁ := by
      fin_cases j <;> dsimp [e, k₁, k₂] <;> omega
    have h4k : 4 * (k₁ : ℝ) / (2 * (k₁ : ℝ) + 1) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    refine ⟨mul_nonneg (mul_nonneg (by norm_num) (by exact_mod_cast hbd.1)) htpos.le, ?_⟩
    calc θ j ≤ 2 * (2 * (k₁ : ℝ)) * (Real.pi / (2 * (k₁ : ℝ) + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hbd.2) (by norm_num))
            (min_le_right _ _) htpos.le (mul_nonneg (by norm_num) (by linarith))
      _ = (4 * (k₁ : ℝ) / (2 * (k₁ : ℝ) + 1)) * Real.pi := by ring
      _ < 2 * Real.pi := mul_lt_mul_of_pos_right h4k Real.pi_pos
  have he_inj : Function.Injective e := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [e, k₁, k₂, Fin.ext_iff] <;> omega
  have hw_inj : Function.Injective w := fun i j hij ↦ by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hij
    have him := congrArg Complex.im hn
    have hre_pi : (↑n * (2 * (Real.pi : ℂ) * I)).im = (n : ℝ) * (2 * Real.pi) := by
      rw [show (↑n : ℂ) * (2 * (Real.pi : ℂ) * I) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I by
        push_cast; ring, Complex.mul_I_im, Complex.ofReal_re]
    simp only [Complex.add_im, Complex.I_mul_im, Complex.ofReal_re, hre_pi] at him
    have hi := hθ_range i; have hj := hθ_range j
    have hn0 : n = 0 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        nlinarith [Real.pi_pos]
      · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
        nlinarith [Real.pi_pos]
    subst hn0; simp only [Int.cast_zero, zero_mul, add_zero] at him
    have hreal : ((e i + k₁ : ℤ) : ℝ) = ((e j + k₁ : ℤ) : ℝ) :=
      mul_right_cancel₀ (mul_ne_zero two_ne_zero htpos.ne') (by simpa [θ, mul_assoc] using him)
    exact he_inj (add_right_cancel (by exact_mod_cast hreal : e i + k₁ = e j + k₁))
  let coeff : Fin 5 → ℂ := ![exp (I * φ₁) - a, exp (I * φ₂) - b₁, 2 - (b₂ + b₃),
    exp (-I * φ₂) - b₄, exp (-I * φ₁) - c]
  let d : Fin 5 → ℂ := fun j ↦ coeff j * exp (2 * I * ((e j + k₁ : ℤ) : ℂ) * ((r + t : ℝ) : ℂ))
  have hmulVec : (Matrix.vandermonde w)ᵀ *ᵥ d = 0 := by
    ext m; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    let γm : ℝ := r + ((m : ℝ) + 1) * t
    have hm1 : (m : ℝ) + 1 ≤ 5 := by exact_mod_cast show m.val + 1 ≤ 5 from m.isLt
    have ht_le : t ≤ (s - r) / 6 := min_le_left _ _
    have hmul := congrArg (· * exp (2 * I * (γm : ℂ) * (h1Val L m₁ : ℂ)))
      (sub_eq_zero.mpr (heq γm ⟨by dsimp [γm]; nlinarith, by dsimp [γm]; nlinarith⟩))
    rw [zero_mul] at hmul
    have hexp_m (j : Fin 5) : d j * (w j) ^ (m : ℕ) =
        coeff j * exp (2 * I * (γm : ℂ) * (e j : ℂ)) * exp (2 * I * (γm : ℂ) * (k₁ : ℂ)) := by
      dsimp [d, w, θ, γm]; rw [← Complex.exp_nat_mul, mul_assoc (coeff j), ← Complex.exp_add,
        mul_assoc (coeff j), ← Complex.exp_add]; congr 2; push_cast; ring
    have hneg1 : -(2 * I * (γm : ℂ) * (h1Val L m₁ : ℂ)) =
        -2 * I * (γm : ℂ) * (h1Val L m₁ : ℂ) := by ring
    have hneg2 : -(2 * I * (γm : ℂ) * (h2Val m₁ m₂ : ℂ)) =
        -2 * I * (γm : ℂ) * (h2Val m₁ m₂ : ℂ) := by ring
    rw [show ∑ x : Fin 5, (w x) ^ (m : ℕ) * d x = ∑ j : Fin 5, d j * (w j) ^ (m : ℕ) from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    simp_rw [hexp_m]; rw [Fin.sum_univ_five]; dsimp [coeff, e, k₁, k₂]; push_cast
    rw [mul_neg, mul_neg, hneg1, hneg2]
    simp only [mul_zero, Complex.exp_zero, mul_one]
    linear_combination hmul
  have hdet : IsUnit ((Matrix.vandermonde w)ᵀ).det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hw_inj
  have hd0 : d = 0 := by
    calc d = (((Matrix.vandermonde w)ᵀ)⁻¹ * (Matrix.vandermonde w)ᵀ) *ᵥ d := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = ((Matrix.vandermonde w)ᵀ)⁻¹ *ᵥ ((Matrix.vandermonde w)ᵀ *ᵥ d) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmulVec, Matrix.mulVec_zero]
  have hc0 (j : Fin 5) : coeff j = 0 :=
    mul_right_cancel₀ (Complex.exp_ne_zero _) ((congrFun hd0 j).trans (zero_mul _).symm)
  exact ⟨(sub_eq_zero.mp (hc0 0)).symm, (sub_eq_zero.mp (hc0 1)).symm,
    (sub_eq_zero.mp (hc0 2)).symm, (sub_eq_zero.mp (hc0 3)).symm, (sub_eq_zero.mp (hc0 4)).symm⟩

/-- Uniqueness of twist parameters (`(1262)`) from the large-`u` asymptotic identity over ℝ. -/
theorem dressedTransferEigval_twist_coeffs_unique
    (φ₁ φ₂ a b₁ b₂ b₃ b₄ c : ℂ) (L m₁ m₂ : ℕ)
    (h2pos : 0 < h2Val m₁ m₂) (h2lt1 : h2Val m₁ m₂ < h1Val L m₁)
    (heq : ∀ γ : ℝ,
      2 + exp (I * φ₁) * exp (-2 * I * (γ : ℂ) * (h1Val L m₁ : ℂ)) +
          exp (-I * φ₁) * exp (2 * I * (γ : ℂ) * (h1Val L m₁ : ℂ)) +
          exp (I * φ₂) * exp (-2 * I * (γ : ℂ) * (h2Val m₁ m₂ : ℂ)) +
          exp (-I * φ₂) * exp (2 * I * (γ : ℂ) * (h2Val m₁ m₂ : ℂ)) =
        a * exp (-2 * I * (γ : ℂ) * (h1Val L m₁ : ℂ)) +
          b₁ * exp (-2 * I * (γ : ℂ) * (h2Val m₁ m₂ : ℂ)) + (b₂ + b₃) +
          b₄ * exp (2 * I * (γ : ℂ) * (h2Val m₁ m₂ : ℂ)) +
          c * exp (2 * I * (γ : ℂ) * (h1Val L m₁ : ℂ))) :
    a = exp (I * φ₁) ∧ b₁ = exp (I * φ₂) ∧ b₂ + b₃ = 2 ∧ b₄ = exp (-I * φ₂) ∧
      c = exp (-I * φ₁) :=
  dressedTransferEigval_twist_coeffs_unique_on φ₁ φ₂ a b₁ b₂ b₃ b₄ c L m₁ m₂ h2pos h2lt1
    zero_lt_one (fun γ _ ↦ heq γ)

/-- When `b₂ = b₃`, uniqueness forces `b₂ = 1` and `b₃ = 1` (`(1262)`). -/
theorem dressedTransferEigval_twist_coeffs_unique_symm
    (φ₁ φ₂ a b₁ b₂ b₃ b₄ c : ℂ) (L m₁ m₂ : ℕ)
    (h2pos : 0 < h2Val m₁ m₂) (h2lt1 : h2Val m₁ m₂ < h1Val L m₁) (hb23 : b₂ = b₃)
    (heq : ∀ γ : ℝ,
      2 + exp (I * φ₁) * exp (-2 * I * (γ : ℂ) * (h1Val L m₁ : ℂ)) +
          exp (-I * φ₁) * exp (2 * I * (γ : ℂ) * (h1Val L m₁ : ℂ)) +
          exp (I * φ₂) * exp (-2 * I * (γ : ℂ) * (h2Val m₁ m₂ : ℂ)) +
          exp (-I * φ₂) * exp (2 * I * (γ : ℂ) * (h2Val m₁ m₂ : ℂ)) =
        a * exp (-2 * I * (γ : ℂ) * (h1Val L m₁ : ℂ)) +
          b₁ * exp (-2 * I * (γ : ℂ) * (h2Val m₁ m₂ : ℂ)) + (b₂ + b₃) +
          b₄ * exp (2 * I * (γ : ℂ) * (h2Val m₁ m₂ : ℂ)) +
          c * exp (2 * I * (γ : ℂ) * (h1Val L m₁ : ℂ))) : b₂ = 1 ∧ b₃ = 1 := by
  have h := (dressedTransferEigval_twist_coeffs_unique φ₁ φ₂ a b₁ b₂ b₃ b₄ c L m₁ m₂
    h2pos h2lt1 heq).2.2.1
  subst hb23; have h1 : b₂ = 1 := by linear_combination h / 2
  exact ⟨h1, h1⟩

/-! ### Regularity at u = 0 and Bethe energy formula -/

/-- Regular-point evaluation `Λ(0) = ξ(γ, 0)^L * e^{iP}` (`(464)`, `(473)`). -/
theorem transferEigval_zero (γ φ₁ φ₂ : ℂ) (L : ℕ) (hL : 1 ≤ L) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) :
    transferEigval γ φ₁ φ₂ L u1 u2 0 = (xi γ 0) ^ L * shiftEigval γ φ₁ u1 := by
  have hL0 : L ≠ 0 := by omega
  have hxi : 4 * sinh (0 - 2 * I * γ) * sinh (0 - 4 * I * γ) = xi γ 0 := by
    rw [xi_def, zero_sub, zero_sub, zero_add, zero_add, Complex.sinh_neg, Complex.sinh_neg]; ring
  have hA : betheA γ u1 0 = ∏ k : Fin m₁, sinh (u1 k - I * γ) / sinh (u1 k + I * γ) := by
    rw [betheA_apply]; exact Finset.prod_congr rfl fun _ _ ↦ sinh_neg_div_neg (by ring) (by ring)
  rw [transferEigval_apply, hxi, hA, shiftEigval_apply]
  simp only [Complex.sinh_zero, mul_zero, zero_pow hL0, zero_mul, add_zero, mul_assoc]

private theorem hasDerivAt_sinh_sub_const (c x : ℂ) :
    HasDerivAt (fun u : ℂ ↦ sinh (u - c)) (cosh (x - c)) x := by
  have h := (Complex.hasDerivAt_sinh (x - c)).comp x ((hasDerivAt_id x).sub_const c)
  rwa [mul_one] at h

private theorem diffAt_prod_sinh_sub {n : ℕ} (a b : Fin n → ℂ) (hb : ∀ k, sinh (0 - b k) ≠ 0) :
    DifferentiableAt ℂ (fun u : ℂ ↦ ∏ k : Fin n, sinh (u - a k) / sinh (u - b k)) 0 :=
  DifferentiableAt.fun_finsetProd fun k _ ↦
    (hasDerivAt_sinh_sub_const (a k) 0).differentiableAt.fun_div
      (hasDerivAt_sinh_sub_const (b k) 0).differentiableAt (hb k)

private theorem differentiableAt_betheB1_C (γ φ₂ : ℂ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (hs1 : ∀ k : Fin m₁, sinh (u1 k + I * γ) ≠ 0)
    (hs3 : ∀ k : Fin m₁, sinh (u1 k + 3 * I * γ) ≠ 0)
    (hs2 : ∀ k : Fin m₂, sinh (u2 k + 2 * I * γ) ≠ 0) :
    DifferentiableAt ℂ (fun u ↦ exp (I * φ₂) * betheB1 γ u1 u2 u + betheB2 γ u2 u +
        betheB3 γ u2 u + exp (-I * φ₂) * betheB4 γ u1 u2 u) 0 ∧
      DifferentiableAt ℂ (betheC γ u1) 0 := by
  have hd1 (k : Fin m₁) : sinh (0 - (u1 k + I * γ)) ≠ 0 := by
    rw [zero_sub, Complex.sinh_neg, neg_ne_zero]; exact hs1 k
  have hd2 (k : Fin m₂) : sinh (0 - (u2 k + 2 * I * γ)) ≠ 0 := by
    rw [zero_sub, Complex.sinh_neg, neg_ne_zero]; exact hs2 k
  have hd3 (k : Fin m₁) : sinh (0 - (u1 k + 3 * I * γ)) ≠ 0 := by
    rw [zero_sub, Complex.sinh_neg, neg_ne_zero]; exact hs3 k
  have hB1 : DifferentiableAt ℂ (betheB1 γ u1 u2) 0 := by
    rw [show betheB1 γ u1 u2 = fun u ↦ (∏ k : Fin m₁, sinh (u - (u1 k + 3 * I * γ)) /
        sinh (u - (u1 k + I * γ))) * ∏ k : Fin m₂, sinh (u - u2 k) /
          sinh (u - (u2 k + 2 * I * γ)) from
      funext fun u ↦ by rw [betheB1_apply]; simp_rw [sub_sub]]
    exact (diffAt_prod_sinh_sub _ _ hd1).fun_mul (diffAt_prod_sinh_sub _ _ hd2)
  have hB2 : DifferentiableAt ℂ (betheB2 γ u2) 0 := by
    rw [show betheB2 γ u2 = fun u ↦ ∏ k : Fin m₂,
        (sinh (u - (u2 k + 2 * I * γ)) - sinh (2 * I * γ)) / sinh (u - (u2 k + 2 * I * γ)) from
      funext fun u ↦ by rw [betheB2_apply]; simp_rw [betheB2_numerator_eq, sub_sub]]
    exact DifferentiableAt.fun_finsetProd fun k _ ↦
      ((hasDerivAt_sinh_sub_const (u2 k + 2 * I * γ) 0).differentiableAt.fun_sub
        (differentiableAt_const (sinh (2 * I * γ)))).fun_div
        (hasDerivAt_sinh_sub_const (u2 k + 2 * I * γ) 0).differentiableAt (hd2 k)
  have hB3 : DifferentiableAt ℂ (betheB3 γ u2) 0 := by
    rw [show betheB3 γ u2 = fun u ↦ ∏ k : Fin m₂,
        (sinh (u - (u2 k + 2 * I * γ)) + sinh (2 * I * γ)) / sinh (u - (u2 k + 2 * I * γ)) from
      funext fun u ↦ by rw [betheB3_apply_sinh]; simp_rw [sub_sub]]
    exact DifferentiableAt.fun_finsetProd fun k _ ↦
      ((hasDerivAt_sinh_sub_const (u2 k + 2 * I * γ) 0).differentiableAt.fun_add
        (differentiableAt_const (sinh (2 * I * γ)))).fun_div
        (hasDerivAt_sinh_sub_const (u2 k + 2 * I * γ) 0).differentiableAt (hd2 k)
  have hB4 : DifferentiableAt ℂ (betheB4 γ u1 u2) 0 := by
    rw [show betheB4 γ u1 u2 = fun u ↦
        (∏ j : Fin m₁, sinh (u - (u1 j + I * γ)) / sinh (u - (u1 j + 3 * I * γ))) *
          ∏ j : Fin m₂, sinh (u - (u2 j + 4 * I * γ)) / sinh (u - (u2 j + 2 * I * γ)) from
      funext fun u ↦ by
        rw [betheB4_apply]; congr 1 <;> exact Finset.prod_congr rfl fun _ _ ↦
          sinh_neg_div_neg (by ring) (by ring)]
    exact (diffAt_prod_sinh_sub _ _ hd3).fun_mul (diffAt_prod_sinh_sub _ _ hd2)
  have hC : DifferentiableAt ℂ (betheC γ u1) 0 := by
    rw [show betheC γ u1 = fun u ↦
        ∏ j : Fin m₁, sinh (u - (u1 j + 5 * I * γ)) / sinh (u - (u1 j + 3 * I * γ)) from
      funext fun u ↦ by
        rw [betheC_apply]; exact Finset.prod_congr rfl fun _ _ ↦
          sinh_neg_div_neg (by ring) (by ring)]
    exact diffAt_prod_sinh_sub _ _ hd3
  exact ⟨(((hB1.const_mul _).fun_add hB2).fun_add hB3).fun_add (hB4.const_mul _), hC⟩

/-- Bethe energy formula `\eqref{Energy}` for `2 ≤ L`. -/
theorem transferEigval_energy_of_two_le (γ φ₁ φ₂ : ℂ) (L : ℕ) (hL : 2 ≤ L) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (hxi : xi γ 0 ≠ 0)
    (hs1 : ∀ k : Fin m₁, sinh (u1 k + I * γ) ≠ 0)
    (hs1m : ∀ k : Fin m₁, sinh (u1 k - I * γ) ≠ 0)
    (hs3 : ∀ k : Fin m₁, sinh (u1 k + 3 * I * γ) ≠ 0)
    (hs2 : ∀ k : Fin m₂, sinh (u2 k + 2 * I * γ) ≠ 0) :
    sinh (2 * I * γ) * (deriv (transferEigval γ φ₁ φ₂ L u1 u2) 0 /
        transferEigval γ φ₁ φ₂ L u1 u2 0) +
      (L : ℂ) * sinh (2 * I * γ) *
        (cosh (2 * I * γ) / sinh (2 * I * γ) + cosh (4 * I * γ) / sinh (4 * I * γ)) =
      ∑ k : Fin m₁, eps0 γ (u1 k) := by
  have h2g : sinh (2 * I * γ) ≠ 0 := fun h0 ↦
    hxi (by rw [xi_def, zero_add, zero_add, h0, mul_zero, zero_mul])
  have h4g : sinh (4 * I * γ) ≠ 0 := fun h0 ↦
    hxi (by rw [xi_def, zero_add, zero_add, h0, mul_zero])
  have hpA0 : 4 * sinh (0 - 2 * I * γ) * sinh (0 - 4 * I * γ) = xi γ 0 := by
    rw [xi_def, zero_sub, zero_sub, zero_add, zero_add, Complex.sinh_neg, Complex.sinh_neg]; ring
  have hpAL : HasDerivAt (fun u : ℂ ↦ (4 * sinh (u - 2 * I * γ) * sinh (u - 4 * I * γ)) ^ L)
      ((L : ℂ) * (xi γ 0) ^ (L - 1) * (-4 * (cosh (2 * I * γ) * sinh (4 * I * γ) +
        sinh (2 * I * γ) * cosh (4 * I * γ)))) 0 := by
    have hpA' : HasDerivAt (fun u : ℂ ↦ 4 * sinh (u - 2 * I * γ) * sinh (u - 4 * I * γ))
        (-4 * (cosh (2 * I * γ) * sinh (4 * I * γ) + sinh (2 * I * γ) * cosh (4 * I * γ))) 0 := by
      refine (((hasDerivAt_sinh_sub_const (2 * I * γ) 0).const_mul 4).fun_mul
        (hasDerivAt_sinh_sub_const (4 * I * γ) 0)).congr_deriv ?_
      simp only [zero_sub, Complex.cosh_neg, Complex.sinh_neg]; ring
    have hp := hpA'.fun_pow L; rwa [hpA0] at hp
  have hf (k : Fin m₁) : HasDerivAt (fun u : ℂ ↦ sinh (u - u1 k + I * γ) /
      sinh (u - u1 k - I * γ)) (-sinh (2 * I * γ) / (sinh (u1 k + I * γ)) ^ 2) 0 := by
    have hne : sinh (0 - (u1 k + I * γ)) ≠ 0 := by
      rw [zero_sub, Complex.sinh_neg, neg_ne_zero]; exact hs1 k
    have hd0 : HasDerivAt (fun u ↦ sinh (u - (u1 k - I * γ)) / sinh (u - (u1 k + I * γ)))
        (-sinh (2 * I * γ) / (sinh (u1 k + I * γ)) ^ 2) 0 :=
      ((hasDerivAt_sinh_sub_const (u1 k - I * γ) 0).fun_div
        (hasDerivAt_sinh_sub_const (u1 k + I * γ) 0) hne).congr_deriv (by
        have hss := Complex.sinh_sub (-(u1 k + I * γ)) (-(u1 k - I * γ))
        rw [show -(u1 k + I * γ) - -(u1 k - I * γ) = -(2 * I * γ) by ring, Complex.sinh_neg] at hss
        rw [zero_sub, zero_sub, Complex.sinh_neg, neg_sq]
        have hnum : cosh (-(u1 k - I * γ)) * -sinh (u1 k + I * γ) -
            sinh (-(u1 k - I * γ)) * cosh (-(u1 k + I * γ)) = -sinh (2 * I * γ) := by
          rw [← Complex.sinh_neg (u1 k + I * γ)]; linear_combination -hss
        rw [hnum])
    exact hd0.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      dsimp only; rw [show u - u1 k + I * γ = u - (u1 k - I * γ) by ring,
        show u - u1 k - I * γ = u - (u1 k + I * γ) by ring])
  have hA0 (k : Fin m₁) : sinh (0 - u1 k + I * γ) / sinh (0 - u1 k - I * γ) =
      sinh (u1 k - I * γ) / sinh (u1 k + I * γ) := sinh_neg_div_neg (by ring) (by ring)
  have hAd : HasDerivAt (betheA γ u1) (∑ k : Fin m₁, (∏ j ∈ Finset.univ.erase k,
      sinh (u1 j - I * γ) / sinh (u1 j + I * γ)) *
        (-sinh (2 * I * γ) / (sinh (u1 k + I * γ)) ^ 2)) 0 := by
    rw [betheA_def]
    refine (HasDerivAt.fun_finsetProd fun k _ ↦ hf k).congr_deriv
      (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [smul_eq_mul]; congr 1; exact Finset.prod_congr rfl fun j _ ↦ hA0 j
  have hpzero (c : ℂ) : HasDerivAt (fun u : ℂ ↦ (4 * sinh (u - c) * sinh u) ^ L) 0 0 := by
    have hL1 : L - 1 ≠ 0 := by omega
    simpa [Complex.sinh_zero, mul_zero, zero_pow hL1] using
      (((hasDerivAt_sinh_sub_const c 0).const_mul 4).fun_mul (Complex.hasDerivAt_sinh 0)).fun_pow L
  obtain ⟨hBdiff, hCdiff⟩ := differentiableAt_betheB1_C γ φ₂ u1 u2 hs1 hs3 hs2
  have hBzero : HasDerivAt (fun u : ℂ ↦ (4 * sinh (u - 4 * I * γ) * sinh u) ^ L *
      (exp (I * φ₂) * betheB1 γ u1 u2 u + betheB2 γ u2 u + betheB3 γ u2 u +
        exp (-I * φ₂) * betheB4 γ u1 u2 u)) 0 0 := by
    simpa [Complex.sinh_zero, mul_zero, zero_pow (by omega : L ≠ 0)] using
      (hpzero (4 * I * γ)).fun_mul hBdiff.hasDerivAt
  have hCzero : HasDerivAt (fun u : ℂ ↦ (4 * sinh (u - 2 * I * γ) * sinh u) ^ L *
      (exp (-I * φ₁) * betheC γ u1 u)) 0 0 := by
    simpa [Complex.sinh_zero, mul_zero, zero_pow (by omega : L ≠ 0)] using
      (hpzero (2 * I * γ)).fun_mul (hCdiff.const_mul (exp (-I * φ₁))).hasDerivAt
  have hT : HasDerivAt (transferEigval γ φ₁ φ₂ L u1 u2)
      (((L : ℂ) * (xi γ 0) ^ (L - 1) * (-4 * (cosh (2 * I * γ) * sinh (4 * I * γ) +
          sinh (2 * I * γ) * cosh (4 * I * γ)))) * (exp (I * φ₁) * betheA γ u1 0) +
        (xi γ 0) ^ L * (exp (I * φ₁) * ∑ k : Fin m₁, (∏ j ∈ Finset.univ.erase k,
          sinh (u1 j - I * γ) / sinh (u1 j + I * γ)) *
          (-sinh (2 * I * γ) / (sinh (u1 k + I * γ)) ^ 2))) 0 := by
    rw [funext fun u ↦ transferEigval_apply γ φ₁ φ₂ L u1 u2 u]
    refine (((hpAL.fun_mul (hAd.const_mul (exp (I * φ₁)))).fun_add hBzero).fun_add
      hCzero).congr_deriv ?_
    rw [hpA0, add_zero, add_zero]
  rw [hT.deriv, transferEigval_zero γ φ₁ φ₂ L (by omega) u1 u2, shiftEigval_apply]
  have hA_eq : betheA γ u1 0 = ∏ k : Fin m₁, sinh (u1 k - I * γ) / sinh (u1 k + I * γ) := by
    rw [betheA_apply]; exact Finset.prod_congr rfl fun k _ ↦ hA0 k
  have hsum_eps (k : Fin m₁) : sinh (2 * I * γ) * (((∏ j ∈ Finset.univ.erase k,
      sinh (u1 j - I * γ) / sinh (u1 j + I * γ)) *
        (-sinh (2 * I * γ) / (sinh (u1 k + I * γ)) ^ 2)) /
      (∏ j : Fin m₁, sinh (u1 j - I * γ) / sinh (u1 j + I * γ))) = eps0 γ (u1 k) := by
    have hsplit := (Finset.mul_prod_erase Finset.univ
      (fun j ↦ sinh (u1 j - I * γ) / sinh (u1 j + I * γ)) (Finset.mem_univ k)).symm
    have hprod_ne : (∏ j ∈ Finset.univ.erase k, sinh (u1 j - I * γ) / sinh (u1 j + I * γ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ div_ne_zero (hs1m j) (hs1 j)
    have hcosh2 : cosh (2 * u1 k) - cosh (2 * I * γ) =
        2 * sinh (u1 k + I * γ) * sinh (u1 k - I * γ) := by
      have ha := Complex.cosh_add (u1 k + I * γ) (u1 k - I * γ)
      have hb := Complex.cosh_sub (u1 k + I * γ) (u1 k - I * γ)
      rw [show 2 * u1 k = (u1 k + I * γ) + (u1 k - I * γ) by ring,
        show 2 * I * γ = (u1 k + I * γ) - (u1 k - I * γ) by ring]
      linear_combination ha - hb
    rw [hsplit, eps0_apply, hcosh2]; field_simp [hs1 k, hs1m k, hprod_ne]
  rw [hA_eq]
  have hLpow : (xi γ 0) ^ L = (xi γ 0) * (xi γ 0) ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
  have hprod_ne : (∏ k : Fin m₁, sinh (u1 k - I * γ) / sinh (u1 k + I * γ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ div_ne_zero (hs1m k) (hs1 k)
  have hxi' : xi γ 0 = 4 * sinh (2 * I * γ) * sinh (4 * I * γ) := by rw [xi_def, zero_add, zero_add]
  have hxi_ne : (xi γ 0) ^ (L - 1) ≠ 0 := pow_ne_zero _ hxi
  have hrat : (L : ℂ) * (xi γ 0) ^ (L - 1) * (-4 * (cosh (2 * I * γ) * sinh (4 * I * γ) +
      sinh (2 * I * γ) * cosh (4 * I * γ))) * (exp (I * φ₁) * ∏ k : Fin m₁,
      sinh (u1 k - I * γ) / sinh (u1 k + I * γ)) / ((xi γ 0) ^ L * (exp (I * φ₁) *
      ∏ k : Fin m₁, sinh (u1 k - I * γ) / sinh (u1 k + I * γ))) = (L : ℂ) * (-4 *
      (cosh (2 * I * γ) * sinh (4 * I * γ) + sinh (2 * I * γ) * cosh (4 * I * γ))) / xi γ 0 := by
    rw [hLpow]; field_simp [hxi, hxi_ne, Complex.exp_ne_zero (I * φ₁), hprod_ne]
  have hcoth : sinh (2 * I * γ) * ((L : ℂ) * (-4 * (cosh (2 * I * γ) * sinh (4 * I * γ) +
      sinh (2 * I * γ) * cosh (4 * I * γ))) / xi γ 0) + (L : ℂ) * sinh (2 * I * γ) *
      (cosh (2 * I * γ) / sinh (2 * I * γ) + cosh (4 * I * γ) / sinh (4 * I * γ)) = 0 := by
    have h4g' : sinh (I * γ * 4) ≠ 0 := by rwa [show I * γ * 4 = 4 * I * γ by ring]
    rw [hxi']; field_simp [h2g, h4g, h4g']; ring
  have hrest : sinh (2 * I * γ) * ((xi γ 0) ^ L * (exp (I * φ₁) * ∑ k : Fin m₁,
      (∏ j ∈ Finset.univ.erase k, sinh (u1 j - I * γ) / sinh (u1 j + I * γ)) *
        (-sinh (2 * I * γ) / sinh (u1 k + I * γ) ^ 2)) / ((xi γ 0) ^ L * (exp (I * φ₁) *
      ∏ k : Fin m₁, sinh (u1 k - I * γ) / sinh (u1 k + I * γ)))) = ∑ k : Fin m₁, eps0 γ (u1 k) := by
    have hxiL : (xi γ 0) ^ L ≠ 0 := pow_ne_zero L hxi
    calc _ = ∑ k : Fin m₁, sinh (2 * I * γ) * (((∏ j ∈ Finset.univ.erase k,
            sinh (u1 j - I * γ) / sinh (u1 j + I * γ)) *
            (-sinh (2 * I * γ) / sinh (u1 k + I * γ) ^ 2)) /
            ∏ j : Fin m₁, sinh (u1 j - I * γ) / sinh (u1 j + I * γ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hxiL, Complex.exp_ne_zero (I * φ₁)]
      _ = ∑ k : Fin m₁, eps0 γ (u1 k) := Finset.sum_congr rfl fun k _ ↦ hsum_eps k
  rw [add_div, mul_add, hrat, ← hrest, add_right_comm]; linear_combination hcoth

/-- Explicit counterexample showing `\eqref{Energy}` fails at `L = 1`. -/
theorem transferEigval_energy_L1_counterexample :
    let γ : ℂ := Real.pi / 6
    let u1 : Fin 0 → ℂ := Fin.elim0
    let u2 : Fin 0 → ℂ := Fin.elim0
    sinh (2 * I * γ) * (deriv (transferEigval γ 0 0 1 u1 u2) 0 /
        transferEigval γ 0 0 1 u1 u2 0) +
      (1 : ℂ) * sinh (2 * I * γ) *
        (cosh (2 * I * γ) / sinh (2 * I * γ) + cosh (4 * I * γ) / sinh (4 * I * γ)) = (-5 : ℂ) ∧
    (-5 : ℂ) ≠ ∑ k : Fin 0, eps0 γ (u1 k) := by
  intro γ u1 u2
  have hrew : transferEigval γ 0 0 1 u1 u2 = fun u : ℂ ↦
      4 * sinh (u - 2 * I * γ) * sinh (u - 4 * I * γ) +
        16 * sinh (u - 4 * I * γ) * sinh u + 4 * sinh (u - 2 * I * γ) * sinh u := by
    ext u; simp only [transferEigval_zero_twists, betheA_apply, betheB1_apply, betheB2_apply,
      betheB3_apply, betheB4_apply, betheC_apply, Finset.univ_eq_empty, Finset.prod_empty,
      pow_one]; ring
  have hd : HasDerivAt (transferEigval γ 0 0 1 u1 u2)
      (-4 * (cosh (2 * I * γ) * sinh (4 * I * γ) + sinh (2 * I * γ) * cosh (4 * I * γ)) -
        16 * sinh (4 * I * γ) - 4 * sinh (2 * I * γ)) 0 := by
    rw [hrew]
    have h1 := ((hasDerivAt_sinh_sub_const (2 * I * γ) 0).const_mul 4).fun_mul
      (hasDerivAt_sinh_sub_const (4 * I * γ) 0)
    have h2 := ((hasDerivAt_sinh_sub_const (4 * I * γ) 0).const_mul 16).fun_mul
      (Complex.hasDerivAt_sinh 0)
    have h3 := ((hasDerivAt_sinh_sub_const (2 * I * γ) 0).const_mul 4).fun_mul
      (Complex.hasDerivAt_sinh 0)
    refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
    simp only [zero_sub, Complex.sinh_zero, Complex.cosh_zero, Complex.cosh_neg,
      Complex.sinh_neg]; ring
  have hs2 : sinh (2 * I * γ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
    rw [show 2 * I * γ = ((Real.pi / 3 : ℝ) : ℂ) * I by dsimp [γ]; push_cast; ring,
      Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_three]
  have hs4 : sinh (4 * I * γ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
    rw [show 4 * I * γ = ((2 * Real.pi / 3 : ℝ) : ℂ) * I by dsimp [γ]; push_cast; ring,
      Complex.sinh_mul_I, ← Complex.ofReal_sin,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hs_ne : sinh (2 * I * γ) ≠ 0 := by
    rw [hs2]; refine mul_ne_zero ?_ Complex.I_ne_zero
    exact_mod_cast (div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos).ne'
  have hval0 : transferEigval γ 0 0 1 u1 u2 0 = 4 * sinh (2 * I * γ) * sinh (4 * I * γ) := by
    rw [hrew]; simp only [zero_sub, Complex.sinh_zero, Complex.sinh_neg]; ring
  rw [hd.deriv, hval0, ← hs2.trans hs4.symm]
  refine ⟨?_, by simp⟩; field_simp [hs_ne]; ring

/-! ### Physical spin-chain bridges (`\eqref{Energy}`, `\eqref{shiftconjecture}`, `L = 1` vacuum) -/

/-- Direct spin-chain energy theorem combining `hamMat_mulVec_of_transferMat_eigenvec` and
`transferEigval_energy_of_two_le` (`\eqref{eq:Hamil}`, `\eqref{Energy}`): any simultaneous
eigenvector `v` of `transferMat γ φ₁ φ₂ L u` on a neighborhood of `u = 0` with eigenvalue
`transferEigval γ φ₁ φ₂ L u1 u2 u` has exact Hamiltonian eigenvalue `∑ k, eps0 γ (u1 k)` whenever
`2 ≤ L`, `xi γ 0 ≠ 0`, and `u = 0` avoids the Bethe-factor poles. -/
theorem hamMat_mulVec_of_transferEigval (γ φ₁ φ₂ : ℂ) {L : ℕ} (hL : 2 ≤ L)
    (hxi : xi γ 0 ≠ 0) {m₁ m₂ : ℕ} (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ)
    (hs1 : ∀ k : Fin m₁, sinh (u1 k + I * γ) ≠ 0)
    (hs1m : ∀ k : Fin m₁, sinh (u1 k - I * γ) ≠ 0)
    (hs3 : ∀ k : Fin m₁, sinh (u1 k + 3 * I * γ) ≠ 0)
    (hs2 : ∀ k : Fin m₂, sinh (u2 k + 2 * I * γ) ≠ 0) (v : (Fin L → Fin 6) → ℂ)
    (heig : ∀ᶠ u in 𝓝 (0 : ℂ),
      transferMat γ φ₁ φ₂ L u *ᵥ v = transferEigval γ φ₁ φ₂ L u1 u2 u • v) :
    hamMat γ φ₁ φ₂ L *ᵥ v = (∑ k : Fin m₁, eps0 γ (u1 k)) • v := by
  have hA_fun : betheA γ u1 = fun u ↦ ∏ k : Fin m₁,
      sinh (u - (u1 k - I * γ)) / sinh (u - (u1 k + I * γ)) := by
    ext u; rw [betheA_apply]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [show u - (u1 k - I * γ) = u - u1 k + I * γ by ring, sub_sub]
  have hA : DifferentiableAt ℂ (betheA γ u1) 0 := by
    rw [hA_fun]
    exact diffAt_prod_sinh_sub _ _ fun k ↦ by
      rw [zero_sub, Complex.sinh_neg, neg_ne_zero]; exact hs1 k
  obtain ⟨hB, hC⟩ := differentiableAt_betheB1_C γ φ₂ u1 u2 hs1 hs3 hs2
  have hp (c₁ c₂ : ℂ) : DifferentiableAt ℂ (fun u : ℂ ↦
      (4 * sinh (u - c₁) * sinh (u - c₂)) ^ L) 0 :=
    (((hasDerivAt_sinh_sub_const c₁ 0).differentiableAt.const_mul 4).fun_mul
      (hasDerivAt_sinh_sub_const c₂ 0).differentiableAt).pow L
  have hT_fun : transferEigval γ φ₁ φ₂ L u1 u2 = fun u ↦
      (4 * sinh (u - 2 * I * γ) * sinh (u - 4 * I * γ)) ^ L * (exp (I * φ₁) * betheA γ u1 u) +
      (4 * sinh (u - 4 * I * γ) * sinh u) ^ L *
        (exp (I * φ₂) * betheB1 γ u1 u2 u + betheB2 γ u2 u + betheB3 γ u2 u +
          exp (-I * φ₂) * betheB4 γ u1 u2 u) +
      (4 * sinh (u - 2 * I * γ) * sinh u) ^ L * (exp (-I * φ₁) * betheC γ u1 u) :=
    funext (transferEigval_apply γ φ₁ φ₂ L u1 u2)
  have hdiff : DifferentiableAt ℂ (transferEigval γ φ₁ φ₂ L u1 u2) 0 := by
    rw [hT_fun]
    refine (((hp _ _).fun_mul (hA.const_mul _)).fun_add ((hp (4 * I * γ) 0).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp only [sub_zero]) |>.fun_mul hB)).fun_add
      (((hp (2 * I * γ) 0).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by simp only [sub_zero])).fun_mul (hC.const_mul _))
  have hΛ0 : transferEigval γ φ₁ φ₂ L u1 u2 0 ≠ 0 := by
    rw [transferEigval_zero γ φ₁ φ₂ L (by omega) u1 u2, shiftEigval_apply]
    exact mul_ne_zero (pow_ne_zero L hxi) (mul_ne_zero (Complex.exp_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ div_ne_zero (hs1m k) (hs1 k)))
  have hham := hamMat_mulVec_of_transferMat_eigenvec γ φ₁ φ₂ (by omega) hxi
    (transferEigval γ φ₁ φ₂ L u1 u2) v hdiff hΛ0 heig
  have hene := transferEigval_energy_of_two_le γ φ₁ φ₂ L hL u1 u2 hxi hs1 hs1m hs3 hs2
  exact hham.trans (congrArg (· • v) hene)

/-- Action of the $Z_2$ symmetry `U^{\otimes L}` on a simultaneous eigenvector `v ≠ 0` of
`h1Chain L`, `h2Chain L`, and `transferMat γ φ₁ φ₂ L u` with eigenvalue
`transferEigval γ φ₁ φ₂ L u1 u2 u` away from the apparent Bethe poles
(`\eqref{shiftconjecture}`): `U^{\otimes L} v` remains nonzero in the same `(h₁, h₂)` sector and
shares the shifted eigenvalue `transferEigval γ φ₁ φ₂ L u1 (fun j ↦ u2 j + Real.pi * I) u` away
from the shifted poles (with invariant BAE). -/
theorem transferMat_z2_eigenvector_shift_all_u2 (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (v : (Fin L → Fin 6) → ℂ) (hv : v ≠ 0)
    (hh1 : h1Chain L *ᵥ v = (h1Val L m₁ : ℂ) • v)
    (hh2 : h2Chain L *ᵥ v = (h2Val m₁ m₂ : ℂ) • v)
    (ht : ∀ u : ℂ,
      (∀ j : Fin m₁, sinh (u - u1 j - I * γ) ≠ 0 ∧ sinh (u - u1 j - 3 * I * γ) ≠ 0) →
      (∀ j : Fin m₂, sinh (u - u2 j - 2 * I * γ) ≠ 0) →
      transferMat γ φ₁ φ₂ L u *ᵥ v = transferEigval γ φ₁ φ₂ L u1 u2 u • v) :
    let v' := tensorPow L uMat *ᵥ v;
    v' ≠ 0 ∧ h1Chain L *ᵥ v' = (h1Val L m₁ : ℂ) • v' ∧
      h2Chain L *ᵥ v' = (h2Val m₁ m₂ : ℂ) • v' ∧
      (∀ u : ℂ,
        (∀ j : Fin m₁, sinh (u - u1 j - I * γ) ≠ 0 ∧ sinh (u - u1 j - 3 * I * γ) ≠ 0) →
        (∀ j : Fin m₂, sinh (u - (u2 j + Real.pi * I) - 2 * I * γ) ≠ 0) →
        transferMat γ φ₁ φ₂ L u *ᵥ v' =
          transferEigval γ φ₁ φ₂ L u1 (fun j ↦ u2 j + Real.pi * I) u • v') ∧
      (SatisfiesTwistedBAE γ φ₁ φ₂ L u1 (fun j ↦ u2 j + Real.pi * I) ↔
        SatisfiesTwistedBAE γ φ₁ φ₂ L u1 u2) := by
  intro v'
  have hU2 : tensorPow L uMat * tensorPow L uMat = 1 := by
    rw [← tensorPow_mul, uMat_sq, tensorPow_one]
  have hv' : v' ≠ 0 := fun h0 ↦ hv <| by
    rw [← Matrix.one_mulVec v, ← hU2, ← Matrix.mulVec_mulVec]
    change tensorPow L uMat *ᵥ v' = 0; rw [h0, Matrix.mulVec_zero]
  have hcomm_t (u : ℂ) : transferMat γ φ₁ φ₂ L u * tensorPow L uMat =
      tensorPow L uMat * transferMat γ φ₁ φ₂ L u := by
    have hz := transferMat_z2 γ φ₁ φ₂ L u
    calc transferMat γ φ₁ φ₂ L u * tensorPow L uMat
        = tensorPow L uMat * tensorPow L uMat *
            (transferMat γ φ₁ φ₂ L u * tensorPow L uMat) := by rw [hU2, Matrix.one_mul]
      _ = tensorPow L uMat *
            (tensorPow L uMat * transferMat γ φ₁ φ₂ L u * tensorPow L uMat) := by
          simp only [Matrix.mul_assoc]
      _ = tensorPow L uMat * transferMat γ φ₁ φ₂ L u := by rw [hz]
  refine ⟨hv', ?_, ?_, fun u hu1 hu2 ↦ ?_, satisfiesTwistedBAE_shift_all_u2 γ φ₁ φ₂ L u1 u2⟩
  · change h1Chain L *ᵥ (tensorPow L uMat *ᵥ v) = _
    rw [Matrix.mulVec_mulVec, ← (uMat_chain_commute_h1 L).eq, ← Matrix.mulVec_mulVec, hh1,
      Matrix.mulVec_smul]
  · change h2Chain L *ᵥ (tensorPow L uMat *ᵥ v) = _
    rw [Matrix.mulVec_mulVec, ← (uMat_chain_commute_h2 L).eq, ← Matrix.mulVec_mulVec, hh2,
      Matrix.mulVec_smul]
  · have hu2' (j : Fin m₂) : sinh (u - u2 j - 2 * I * γ) ≠ 0 := by
      have hpi := Complex.sinh_add_pi_mul_I (u - (u2 j + Real.pi * I) - 2 * I * γ)
      rw [show u - (u2 j + Real.pi * I) - 2 * I * γ + Real.pi * I = u - u2 j - 2 * I * γ by
        ring] at hpi
      rw [hpi]; exact neg_ne_zero.mpr (hu2 j)
    change transferMat γ φ₁ φ₂ L u *ᵥ (tensorPow L uMat *ᵥ v) = _
    rw [Matrix.mulVec_mulVec, hcomm_t u, ← Matrix.mulVec_mulVec, ht u hu1 hu2', Matrix.mulVec_smul,
      transferEigval_shift_all_u2]

/-- Physical `L = 1` spin-chain bridge for the `\eqref{Energy}` erratum: at `γ = π / 6`, the
length-1 pseudo-vacuum `v₀ = e₀ ≠ 0` is a simultaneous eigenvector of `h1Chain 1`, `h2Chain 1`,
`transferMat γ 0 0 1 u` (matching `transferEigval γ 0 0 1 Fin.elim0 Fin.elim0 u`, which satisfies
`SatisfiesTwistedBAE`), and `hamMat γ 0 0 1` with exact energy `-5 ≠ ∑ k : Fin 0, eps0 γ _`. -/
theorem L1_vacuum_counterexample_bridge :
    let γ : ℂ := Real.pi / 6
    let v₀ : (Fin 1 → Fin 6) → ℂ := Pi.single (fun _ : Fin 1 ↦ (0 : Fin 6)) (1 : ℂ)
    let u1 : Fin 0 → ℂ := Fin.elim0
    let u2 : Fin 0 → ℂ := Fin.elim0
    v₀ ≠ 0 ∧
      h1Chain 1 *ᵥ v₀ = (h1Val 1 0 : ℂ) • v₀ ∧
      h2Chain 1 *ᵥ v₀ = (h2Val 0 0 : ℂ) • v₀ ∧
      SatisfiesTwistedBAE γ 0 0 1 u1 u2 ∧
      (∀ u : ℂ, transferMat γ 0 0 1 u *ᵥ v₀ = transferEigval γ 0 0 1 u1 u2 u • v₀) ∧
      hamMat γ 0 0 1 *ᵥ v₀ = (-5 : ℂ) • v₀ ∧
      (-5 : ℂ) ≠ ∑ k : Fin 0, eps0 γ (u1 k) := by
  intro γ v₀ u1 u2
  have hL1 := transferMat_L1_vacuum_eigenvector γ
  refine ⟨(hL1 0).1, ?_, ?_,
    (SatisfiesTwistedBAE_iff _ _ _ _ _ _).mpr ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩,
    fun u ↦ ?_, hamMat_L1_vacuum_eigenvalue, by simp⟩
  · rw [show (h1Val 1 0 : ℂ) = 1 by rw [h1Val_apply]; norm_num]; exact (hL1 0).2.1
  · rw [show (h2Val 0 0 : ℂ) = 0 by rw [h2Val_apply]; norm_num]; exact (hL1 0).2.2.1
  · refine (hL1 u).2.2.2.trans (congrArg (· • v₀) ?_)
    simp only [transferEigval_zero_twists, betheA_apply, betheB1_apply, betheB2_apply,
      betheB3_apply, betheB4_apply, betheC_apply, Finset.univ_eq_empty, Finset.prod_empty,
      pow_one]
    ring

end Papers.arxiv_2307_11511
