module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Polychrou, "Functional separation
   solutions of the Sinh-Gordon type equations", arXiv:2310.06503 (v4),
   https://arxiv.org/abs/2310.06503, DOI: https://doi.org/10.4153/S0008439525100799. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2310_06503.Defs
public import TauCeti.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Papers.arxiv_2310_06503.FuncSepBase
import Papers.arxiv_2310_06503.QFormsSufficiencyBase

/-!
# Riccati ODE Pair and Sufficiency for Cases 5–6 of Proposition `\label{Q forms}`

Unified third-order Riccati ODE pair (`exists_riccati_ode_pair`), tangent/hyperbolic-tangent
quotient conservation lemmas, and local smooth non-degenerate functionally separated solutions for
Cases 5 (repaired) and 6 of Proposition `\label{Q forms}` in Polychrou (`arXiv:2310.06503v4`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2310_06503.exists_riccati_ode_pair`: coupled third-order ODE pair satisfying
  the Riccati quotient differential compatibility relations.
* `Papers.arxiv_2310_06503.tanh_quot_of_riccati`: recovery of `P = Q * tanh(A + B)` from the
  Riccati quotient derivatives.
* `Papers.arxiv_2310_06503.qforms_case5_exists_factors`,
  `Papers.arxiv_2310_06503.qforms_case5_sufficient`: sufficiency and `C^2` factor existence
  for repaired Case 5.
* `Papers.arxiv_2310_06503.qforms_case6_exists_factors`,
  `Papers.arxiv_2310_06503.qforms_case6_exists`,
  `Papers.arxiv_2310_06503.qforms_case6_sufficient`: sufficiency and `C^2` factor existence
  for Case 6.
-/

public section

namespace Papers.arxiv_2310_06503

open Filter PlanarPDE Set
open scoped ContDiff Topology

/-! ### 1. Unified Third-Order Riccati ODE Pair -/

private lemma contAt_fst0 {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    ContinuousAt (fun p : ℝ × ℝ ↦ f p.1) (0, 0) :=
  ContinuousAt.comp (g := f) (f := Prod.fst) (x := ((0 : ℝ), (0 : ℝ))) hf continuousAt_fst

private lemma contAt_snd0 {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    ContinuousAt (fun p : ℝ × ℝ ↦ f p.2) (0, 0) :=
  ContinuousAt.comp (g := f) (f := Prod.snd) (x := ((0 : ℝ), (0 : ℝ))) hf continuousAt_snd

/-- Pick a nonzero initial slope `a₁` with `c - a₁ ^ 2 ≠ 0`. -/
theorem exists_choice_a1_ne_zero (c : ℝ) : ∃ a₁ : ℝ, a₁ ≠ 0 ∧ c - a₁ ^ 2 ≠ 0 := by
  by_cases h : c - (2 : ℝ) ^ 2 = 0
  · exact ⟨3, by norm_num, by linarith⟩
  · exact ⟨2, by norm_num, h⟩

private lemma riccati_alg_x {σ τ a b d p a1 : ℝ} (hσ2 : σ ^ 2 = 1)
    (hΦ : d ^ 2 - τ * (a ^ 2 - b ^ 2) - p * d = 0) :
    p * a1 * d - (a - σ * b) * (-2 * τ * a1 * a) = a1 * (d ^ 2 + τ * (a - σ * b) ^ 2) := by
  have h1 : p * a1 * d - (a - σ * b) * (-2 * τ * a1 * a) - a1 * (d ^ 2 + τ * (a - σ * b) ^ 2) =
      -a1 * (d ^ 2 - τ * (a ^ 2 - b ^ 2) - p * d) := by
    calc p * a1 * d - (a - σ * b) * (-2 * τ * a1 * a) - a1 * (d ^ 2 + τ * (a - σ * b) ^ 2)
        = -a1 * (d ^ 2 - τ * (a ^ 2 - b ^ 2) - p * d + (σ ^ 2 - 1) * τ * b ^ 2) := by ring
      _ = -a1 * (d ^ 2 - τ * (a ^ 2 - b ^ 2) - p * d) := by rw [hσ2]; ring
  linear_combination h1 - a1 * hΦ

private lemma riccati_alg_y {σ τ a b d p q b1 : ℝ} (hσ2 : σ ^ 2 = 1)
    (hΦ : d ^ 2 - τ * (a ^ 2 - b ^ 2) - p * d = 0) (hrel : p - σ * q = 2 * d) :
    -σ * q * b1 * d - (a - σ * b) * (2 * τ * σ * b1 * b) = b1 * (d ^ 2 + τ * (a - σ * b) ^ 2) := by
  have h1 : -σ * q * b1 * d - (a - σ * b) * (2 * τ * σ * b1 * b) -
      b1 * (d ^ 2 + τ * (a - σ * b) ^ 2) =
      b1 * ((d ^ 2 - τ * (a ^ 2 - b ^ 2) - p * d) + (p - σ * q - 2 * d) * d) := by
    calc -σ * q * b1 * d - (a - σ * b) * (2 * τ * σ * b1 * b) -
          b1 * (d ^ 2 + τ * (a - σ * b) ^ 2)
        = b1 * ((d ^ 2 - τ * (a ^ 2 - b ^ 2) - p * d) + (p - σ * q - 2 * d) * d +
            (σ ^ 2 - 1) * τ * b ^ 2) := by ring
      _ = b1 * ((d ^ 2 - τ * (a ^ 2 - b ^ 2) - p * d) + (p - σ * q - 2 * d) * d) := by
          rw [hσ2]; ring
  linear_combination h1 + b1 * hΦ + b1 * d * hrel

private lemma hasDerivAt_riccati_phi_x {d a p : ℝ → ℝ} {t τ a1 c : ℝ}
    (hd : HasDerivAt d (-2 * τ * a1 * a t) t) (ha : HasDerivAt a (p t * a1) t)
    (hp : HasDerivAt p (-4 * τ * a1 * a t) t) :
    HasDerivAt (fun s ↦ d s ^ 2 - τ * (a s ^ 2 - c) - p s * d s) 0 t :=
  ((((hd.pow 2).sub (((ha.pow 2).sub_const c).const_mul τ)).sub (hp.mul hd))).congr_deriv (by ring)

private lemma hasDerivAt_riccati_phi_y {d b q : ℝ → ℝ} {t τ σ b1 c : ℝ}
    (hd : HasDerivAt d (2 * τ * σ * b1 * b t) t) (hb : HasDerivAt b (σ * q t * b1) t)
    (hq : HasDerivAt q (-4 * τ * σ * b1 * b t) t) :
    HasDerivAt (fun s ↦ -(d s ^ 2) - τ * (c - b s ^ 2) - q s * d s) 0 t :=
  ((((hd.pow 2).neg.sub (((hb.pow 2).const_sub c).const_mul τ)).sub (hq.mul hd))).congr_deriv
    (by ring)

private lemma contDiff_riccati_rhs (c₀ c₁ c₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ (c₀ + c₁ * p.2.1 ^ 2 + c₂ * p.1) * p.2.1) :=
  ((contDiff_const.add (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).pow 2))).add
    (contDiff_const.mul contDiff_fst)).mul (contDiff_fst.comp contDiff_snd)

/-- Coupled local smooth third-order ODE pair `(A, B)` satisfying the Riccati quotient differential
identities for `N / D` used in Cases 5, 6, and 8. -/
theorem exists_riccati_ode_pair {σ τ : ℝ} (hσ2 : σ ^ 2 = 1) (hτ2 : τ ^ 2 = 1)
    (α β a₀ b₀ a₁ a₂ K : ℝ)
    (hΦ0 : (α + β * (a₀ + b₀) - τ * (a₁ ^ 2 - σ)) ^ 2 - τ * (a₂ - τ * β / 2) ^ 2 -
      (K - 2 * τ * a₁ ^ 2 + 2 * β * a₀) * (α + β * (a₀ + b₀) - τ * (a₁ ^ 2 - σ)) = 0) :
    ∃ ε > (0 : ℝ), ∃ A B : ℝ → ℝ,
      ContDiffOn ℝ 2 A (Ioo (-ε) ε) ∧ ContDiffOn ℝ 2 B (Ioo (-ε) ε) ∧
      A 0 = a₀ ∧ deriv A 0 = a₁ ∧ iteratedDeriv 2 A 0 = a₂ ∧
      B 0 = b₀ ∧ deriv B 0 = 1 ∧ iteratedDeriv 2 B 0 = -(σ * τ * β / 2) ∧
      ContinuousAt A 0 ∧ ContinuousAt B 0 ∧ ContinuousAt (deriv A) 0 ∧ ContinuousAt (deriv B) 0 ∧
      ContinuousAt (iteratedDeriv 2 A) 0 ∧ ContinuousAt (iteratedDeriv 2 B) 0 ∧
      let D : ℝ → ℝ → ℝ := fun x y ↦ α + β * (A x + B y) - τ * (deriv A x ^ 2 - σ * deriv B y ^ 2)
      let N : ℝ → ℝ → ℝ := fun x y ↦ iteratedDeriv 2 A x - σ * iteratedDeriv 2 B y - τ * β
      ∀ x ∈ Ioo (-ε) ε, ∀ y ∈ Ioo (-ε) ε,
        HasDerivAt A (deriv A x) x ∧ HasDerivAt B (deriv B y) y ∧
        (∃ nₓ dₓ : ℝ, HasDerivAt (fun t ↦ N t y) nₓ x ∧ HasDerivAt (fun t ↦ D t y) dₓ x ∧
          nₓ * D x y - N x y * dₓ = deriv A x * (D x y ^ 2 + τ * N x y ^ 2)) ∧
        (∃ nᵧ dᵧ : ℝ, HasDerivAt (fun t ↦ N x t) nᵧ y ∧ HasDerivAt (fun t ↦ D x t) dᵧ y ∧
          nᵧ * D x y - N x y * dᵧ = deriv B y * (D x y ^ 2 + τ * N x y ^ 2)) := by
  obtain ⟨ε₁, hε₁, A, hA_cd, hA_c, hA'_c, hA''_c, hA0, hA'0, hA''0, hA_ode⟩ :=
    exists_smooth_ode3 (contDiff_riccati_rhs K (-2 * τ) (2 * β)) a₀ a₁ a₂
  obtain ⟨ε₂, hε₂, B, hB_cd, hB_c, hB'_c, hB''_c, hB0, hB'0, hB''0, hB_ode⟩ :=
    exists_smooth_ode3 (contDiff_riccati_rhs (σ * (K - 2 * α)) (-2 * τ) (-2 * σ * β))
      b₀ 1 (-(σ * τ * β / 2))
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hsub₁ : Ioo (-ε) ε ⊆ Ioo (-ε₁) ε₁ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hsub₂ : Ioo (-ε) ε ⊆ Ioo (-ε₂) ε₂ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  let PA : ℝ → ℝ := fun x ↦ K - 2 * τ * deriv A x ^ 2 + 2 * β * A x
  let QB : ℝ → ℝ := fun y ↦ K - 2 * τ * σ * deriv B y ^ 2 - 2 * β * B y - 2 * α
  let D : ℝ → ℝ → ℝ := fun x y ↦ α + β * (A x + B y) - τ * (deriv A x ^ 2 - σ * deriv B y ^ 2)
  let N : ℝ → ℝ → ℝ := fun x y ↦ iteratedDeriv 2 A x - σ * iteratedDeriv 2 B y - τ * β
  let Φ : ℝ → ℝ → ℝ := fun x y ↦
    D x y ^ 2 - τ * ((iteratedDeriv 2 A x - τ * β / 2) ^ 2 -
      (iteratedDeriv 2 B y + σ * τ * β / 2) ^ 2) - PA x * D x y
  have hP_rel : ∀ x y, PA x - QB y = 2 * D x y := fun x y ↦ by dsimp only [PA, QB, D]; ring
  have hdD_x : ∀ x ∈ Ioo (-ε) ε, ∀ y : ℝ,
      HasDerivAt (fun t ↦ D t y) (-2 * τ * deriv A x * (iteratedDeriv 2 A x - τ * β / 2)) x := by
    intro x hx y; obtain ⟨hdA, hdA', _⟩ := hA_ode x (hsub₁ hx)
    refine (((((hdA.add_const (B y)).const_mul β).const_add α).sub
      (((hdA'.pow 2).sub_const (σ * deriv B y ^ 2)).const_mul τ))).congr_deriv ?_
    linear_combination -deriv A x * β * hτ2
  have hdD_y : ∀ x : ℝ, ∀ y ∈ Ioo (-ε) ε,
      HasDerivAt (fun t ↦ D x t)
        (2 * τ * σ * deriv B y * (iteratedDeriv 2 B y + σ * τ * β / 2)) y := by
    intro x y hy; obtain ⟨hdB, hdB', _⟩ := hB_ode y (hsub₂ hy)
    refine (((((hdB.const_add (A x)).const_mul β).const_add α).sub
      ((((hdB'.pow 2).const_mul σ).const_sub (deriv A x ^ 2)).const_mul τ))).congr_deriv ?_
    linear_combination -deriv B y * β * (σ ^ 2 * hτ2 + hσ2)
  have hΦ_zero : ∀ x ∈ Ioo (-ε) ε, ∀ y ∈ Ioo (-ε) ε, Φ x y = 0 := by
    refine eq_zero_of_hasDerivAt_zero_prod hε ?_ ?_ ?_
    · dsimp only [Φ, D, PA]; rw [hA0, hB0, hA'0, hB'0, hA''0, hB''0]
      linear_combination hΦ0
    · intro x hx y _; obtain ⟨hdA, hdA', hdA''⟩ := hA_ode x (hsub₁ hx)
      have hdPA : HasDerivAt PA (-4 * τ * deriv A x * (iteratedDeriv 2 A x - τ * β / 2)) x :=
        ((((hasDerivAt_const x K).sub ((hdA'.pow 2).const_mul (2 * τ))).add
          (hdA.const_mul (2 * β)))).congr_deriv (by linear_combination -2 * deriv A x * β * hτ2)
      exact hasDerivAt_riccati_phi_x (hdD_x x hx y)
        ((hdA''.sub_const (τ * β / 2)).congr_deriv (by dsimp only [PA]; ring)) hdPA
    · intro x _ y hy; obtain ⟨hdB, hdB', hdB''⟩ := hB_ode y (hsub₂ hy)
      have hΦ_alt : (fun t ↦ Φ x t) = fun t ↦
          -(D x t ^ 2) - τ * ((iteratedDeriv 2 A x - τ * β / 2) ^ 2 -
            (iteratedDeriv 2 B t + σ * τ * β / 2) ^ 2) - QB t * D x t := by
        ext t; dsimp only [Φ]; linear_combination -(hP_rel x t) * D x t
      rw [hΦ_alt]
      have hdQB : HasDerivAt QB (-4 * τ * σ * deriv B y * (iteratedDeriv 2 B y +
        σ * τ * β / 2)) y :=
        (((((hasDerivAt_const y K).sub ((hdB'.pow 2).const_mul (2 * τ * σ))).sub
          (hdB.const_mul (2 * β))).sub_const (2 * α))).congr_deriv
            (by linear_combination 2 * deriv B y * β * (σ ^ 2 * hτ2 + hσ2))
      have hdB''_q : HasDerivAt (fun t ↦ iteratedDeriv 2 B t + σ * τ * β / 2)
          (σ * QB y * deriv B y) y :=
        (hdB''.add_const (σ * τ * β / 2)).congr_deriv (by
          dsimp only [QB]; linear_combination 2 * τ * deriv B y ^ 3 * hσ2)
      exact hasDerivAt_riccati_phi_y (hdD_y x y hy) hdB''_q hdQB
  refine ⟨ε, hε, A, B, hA_cd.mono hsub₁, hB_cd.mono hsub₂,
    hA0, hA'0, hA''0, hB0, hB'0, hB''0, hA_c, hB_c, hA'_c, hB'_c, hA''_c, hB''_c,
    fun x hx y hy ↦ ?_⟩
  obtain ⟨hdA, _, hdA''⟩ := hA_ode x (hsub₁ hx)
  obtain ⟨hdB, _, hdB''⟩ := hB_ode y (hsub₂ hy)
  have hN_split : iteratedDeriv 2 A x - σ * iteratedDeriv 2 B y - τ * β =
      (iteratedDeriv 2 A x - τ * β / 2) - σ * (iteratedDeriv 2 B y + σ * τ * β / 2) := by
    linear_combination (τ * β / 2) * hσ2
  refine ⟨hdA, hdB,
    ⟨PA x * deriv A x, -2 * τ * deriv A x * (iteratedDeriv 2 A x - τ * β / 2),
      ((hdA''.sub_const (σ * iteratedDeriv 2 B y)).sub_const (τ * β)).congr_deriv
        (by dsimp only [PA]; ring),
      hdD_x x hx y, by
        dsimp only
        rw [hN_split]
        exact riccati_alg_x hσ2 (hΦ_zero x hx y hy)⟩,
    ⟨-QB y * deriv B y, 2 * τ * σ * deriv B y * (iteratedDeriv 2 B y + σ * τ * β / 2),
      (((hdB''.const_mul σ).const_sub (iteratedDeriv 2 A x)).sub_const (τ * β)).congr_deriv
        (by dsimp only [QB]; linear_combination (-K + 2 * α + 2 * β * B y) * deriv B y * hσ2),
      hdD_y x y hy, by
        dsimp only
        rw [hN_split]
        have hrel' : PA x - σ * (σ * QB y) = 2 * D x y := by
          linear_combination hP_rel x y - QB y * hσ2
        have hy_alg := riccati_alg_y (q := σ * QB y) (b1 := deriv B y) hσ2
          (hΦ_zero x hx y hy) hrel'
        linear_combination hy_alg + QB y * deriv B y * D x y * hσ2⟩⟩

private lemma hasDerivAt_arctan_div_sub_zero {p q h : ℝ → ℝ} {t p' q' h' : ℝ}
    (hQ : q t ≠ 0) (hdP : HasDerivAt p p' t) (hdQ : HasDerivAt q q' t) (hdH : HasDerivAt h h' t)
    (heq : p' * q t - p t * q' = h' * (q t ^ 2 + p t ^ 2)) :
    HasDerivAt (fun s ↦ Real.arctan (p s / q s) - h s) 0 t := by
  have hpos : q t ^ 2 + p t ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hQ) (sq_nonneg _)).ne'
  refine (((Real.hasDerivAt_arctan (p t / q t)).comp t (hdP.div hdQ hQ)).sub hdH).congr_deriv ?_
  rw [div_pow, one_add_div (pow_ne_zero 2 hQ)]; field_simp [hQ, hpos]; linear_combination heq

private lemma hasDerivAt_artanh_div_sub_zero {p q h : ℝ → ℝ} {t p' q' h' : ℝ}
    (hQ : q t ≠ 0) (hR : p t / q t ∈ Ioo (-1 : ℝ) 1)
    (hdP : HasDerivAt p p' t) (hdQ : HasDerivAt q q' t) (hdH : HasDerivAt h h' t)
    (heq : p' * q t - p t * q' = h' * (q t ^ 2 - p t ^ 2)) :
    HasDerivAt (fun s ↦ Real.artanh (p s / q s) - h s) 0 t := by
  have hpos : q t ^ 2 - p t ^ 2 ≠ 0 := by
    have h1 : 0 < 1 - (p t / q t) ^ 2 := by nlinarith [hR.1, hR.2]
    have h2 : (1 - (p t / q t) ^ 2) * q t ^ 2 = q t ^ 2 - p t ^ 2 := by field_simp [hQ]
    rw [← h2]; exact (mul_pos h1 (sq_pos_of_ne_zero hQ)).ne'
  refine (((Real.hasDerivAt_artanh hR).comp t (hdP.div hdQ hQ)).sub hdH).congr_deriv ?_
  field_simp [hQ, hpos]; linear_combination heq

private lemma tan_quot_of_riccati {r : ℝ} (hr : 0 < r) {P Q : ℝ → ℝ → ℝ} {A B : ℝ → ℝ}
    (h0 : P 0 0 = 0) (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hQne : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, Q x y ≠ 0)
    (hdx : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r,
      HasDerivAt A (deriv A x) x ∧ ∃ pₓ qₓ : ℝ,
        HasDerivAt (fun t ↦ P t y) pₓ x ∧ HasDerivAt (fun t ↦ Q t y) qₓ x ∧
        pₓ * Q x y - P x y * qₓ = deriv A x * (Q x y ^ 2 + P x y ^ 2))
    (hdy : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r,
      HasDerivAt B (deriv B y) y ∧ ∃ pᵧ qᵧ : ℝ,
        HasDerivAt (fun t ↦ P x t) pᵧ y ∧ HasDerivAt (fun t ↦ Q x t) qᵧ y ∧
        pᵧ * Q x y - P x y * qᵧ = deriv B y * (Q x y ^ 2 + P x y ^ 2)) :
    ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, P x y = Q x y * Real.tan (A x + B y) := by
  have hH : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, Real.arctan (P x y / Q x y) - (A x + B y) = 0 := by
    refine eq_zero_of_hasDerivAt_zero_prod hr
      (by rw [h0, zero_div, Real.arctan_zero, hA0, hB0]; ring)
      (fun x hx y hy ↦ by
        obtain ⟨hdA, pₓ, qₓ, hdP, hdQ, heq⟩ := hdx x hx y hy
        exact hasDerivAt_arctan_div_sub_zero (hQne x hx y hy) hdP hdQ (hdA.add_const (B y)) heq)
      (fun x hx y hy ↦ by
        obtain ⟨hdB, pᵧ, qᵧ, hdP, hdQ, heq⟩ := hdy x hx y hy
        exact hasDerivAt_arctan_div_sub_zero (hQne x hx y hy) hdP hdQ (hdB.const_add (A x)) heq)
  intro x hx y hy
  rw [← show Real.arctan (P x y / Q x y) = A x + B y by linarith [hH x hx y hy],
    Real.tan_arctan, mul_div_cancel₀ _ (hQne x hx y hy)]

/-- Integrate the hyperbolic Riccati quotient differential equations on `(-r, r) × (-r, r)` to
`P(x, y) = Q(x, y) * tanh(A(x) + B(y))`. -/
theorem tanh_quot_of_riccati {r : ℝ} (hr : 0 < r) {P Q : ℝ → ℝ → ℝ} {A B : ℝ → ℝ}
    (h0 : P 0 0 / Q 0 0 = Real.tanh (A 0 + B 0))
    (hQne : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, Q x y ≠ 0)
    (hmem : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, P x y / Q x y ∈ Ioo (-1 : ℝ) 1)
    (hdx : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r,
      HasDerivAt A (deriv A x) x ∧ ∃ pₓ qₓ : ℝ,
        HasDerivAt (fun t ↦ P t y) pₓ x ∧ HasDerivAt (fun t ↦ Q t y) qₓ x ∧
        pₓ * Q x y - P x y * qₓ = deriv A x * (Q x y ^ 2 - P x y ^ 2))
    (hdy : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r,
      HasDerivAt B (deriv B y) y ∧ ∃ pᵧ qᵧ : ℝ,
        HasDerivAt (fun t ↦ P x t) pᵧ y ∧ HasDerivAt (fun t ↦ Q x t) qᵧ y ∧
        pᵧ * Q x y - P x y * qᵧ = deriv B y * (Q x y ^ 2 - P x y ^ 2)) :
    ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, P x y = Q x y * Real.tanh (A x + B y) := by
  have hH : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, Real.artanh (P x y / Q x y) - (A x + B y) = 0 := by
    refine eq_zero_of_hasDerivAt_zero_prod hr (by rw [h0, Real.artanh_tanh]; ring)
      (fun x hx y hy ↦ by
        obtain ⟨hdA, pₓ, qₓ, hdP, hdQ, heq⟩ := hdx x hx y hy
        exact hasDerivAt_artanh_div_sub_zero (hQne x hx y hy) (hmem x hx y hy)
          hdP hdQ (hdA.add_const (B y)) heq)
      (fun x hx y hy ↦ by
        obtain ⟨hdB, pᵧ, qᵧ, hdP, hdQ, heq⟩ := hdy x hx y hy
        exact hasDerivAt_artanh_div_sub_zero (hQne x hx y hy) (hmem x hx y hy)
          hdP hdQ (hdB.const_add (A x)) heq)
  intro x hx y hy
  have heq : Real.artanh (P x y / Q x y) = A x + B y := by linarith [hH x hx y hy]
  rw [← heq, Real.tanh_artanh (hmem x hx y hy), mul_div_cancel₀ _ (hQne x hx y hy)]

/-- Continuity at `(0, 0)` of the Riccati denominator `D(x, y)`. -/
theorem contAt_riccati_D {α β τ σ : ℝ} {A B : ℝ → ℝ}
    (hA : ContinuousAt A 0) (hB : ContinuousAt B 0)
    (hA' : ContinuousAt (deriv A) 0) (hB' : ContinuousAt (deriv B) 0) :
    ContinuousAt
      (fun p : ℝ × ℝ ↦ α + β * (A p.1 + B p.2) - τ * (deriv A p.1 ^ 2 - σ * deriv B p.2 ^ 2))
      (0, 0) :=
  (continuousAt_const.add (continuousAt_const.mul
    ((contAt_fst0 hA).add (contAt_snd0 hB)))).sub
    (continuousAt_const.mul (((contAt_fst0 hA').pow 2).sub
      (continuousAt_const.mul ((contAt_snd0 hB').pow 2))))

/-- Continuity at `(0, 0)` of the Riccati numerator `N(x, y)`. -/
theorem contAt_riccati_N {σ τ β : ℝ} {A B : ℝ → ℝ}
    (hA'' : ContinuousAt (iteratedDeriv 2 A) 0) (hB'' : ContinuousAt (iteratedDeriv 2 B) 0) :
    ContinuousAt
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 A p.1 - σ * iteratedDeriv 2 B p.2 - τ * β) (0, 0) :=
  ((contAt_fst0 hA'').sub (continuousAt_const.mul (contAt_snd0 hB''))).sub continuousAt_const

private lemma case5_pde_alg {σ c₁ c₂ u cu tu a1 b1 a2 b2 : ℝ} (hcos : cu ≠ 0)
    (hrel : a2 - σ * b2 - 1 * (2 * c₂) =
      (2 * c₁ + 2 * c₂ * u - 1 * (a1 ^ 2 - σ * b1 ^ 2)) * tu) :
    tu / cu * (a1 ^ 2 - σ * b1 ^ 2) + cu⁻¹ * (a2 - σ * b2) =
      c₁ * (2 * tu * cu⁻¹) + c₂ * (2 * cu⁻¹ + 2 * tu * cu⁻¹ * u) := by
  field_simp [hcos]; linear_combination hrel

private lemma case6_pde_alg {σ c₁ c₂ u chu thu a1 b1 a2 b2 : ℝ} (hch : chu ≠ 0)
    (hrel : a2 - σ * b2 - -1 * (c₂ / 2) =
      (2 * c₁ + c₂ / 2 * u - -1 * (a1 ^ 2 - σ * b1 ^ 2)) * thu) :
    -thu / chu * (a1 ^ 2 - σ * b1 ^ 2) + chu⁻¹ * (a2 - σ * b2) =
      c₁ * (2 * thu * chu⁻¹) + c₂ / 4 * (2 * thu * chu⁻¹ * u - 2 * chu⁻¹) := by
  field_simp [hch]; linear_combination 4 * hrel

/-! ### 2. Sufficiency for Cases 5 and 6 -/

private lemma hasDerivAt_arsinh_tan {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun t ↦ Real.arsinh (Real.tan t)) (Real.cos u)⁻¹ u := by
  have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hu
  have h1 : 1 + Real.tan u ^ 2 = (Real.cos u ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos.ne'),
      Real.cos_sq_add_sin_sq, one_div]
  exact ((Real.hasDerivAt_arsinh (Real.tan u)).comp u (Real.hasDerivAt_tan hcos.ne')).congr_deriv
    (by rw [h1, Real.sqrt_inv, Real.sqrt_sq hcos.le]; field_simp [hcos.ne'])

private lemma hasDerivAt_inv_cos {u : ℝ} (hu : Real.cos u ≠ 0) :
    HasDerivAt (fun t ↦ (Real.cos t)⁻¹) (Real.tan u / Real.cos u) u :=
  ((Real.hasDerivAt_cos u).inv hu).congr_deriv (by rw [Real.tan_eq_sin_div_cos]; field_simp [hu])

private lemma cosh_arsinh_tan {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cosh (Real.arsinh (Real.tan u)) = (Real.cos u)⁻¹ := by
  have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hu
  rw [Real.cosh_arsinh, show 1 + Real.tan u ^ 2 = (Real.cos u ^ 2)⁻¹ by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos.ne'),
        Real.cos_sq_add_sin_sq, one_div], Real.sqrt_inv, Real.sqrt_sq hcos.le]

/-- Explicit `arctan (sinh w)` local non-degenerate solution data with `C^2` factors `(A, B)`
for Case 5 (repaired) on a symmetric open square `Ioo (-r) r ×ˢ Ioo (-r) r` with
`U = Set.univ`. -/
theorem qforms_case5_exists_factors {δ : ℂ} (hδ : IsUnitImag δ) (c₁ c₂ : ℝ) :
    ∃ r > (0 : ℝ), ∃ A B : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 A (Ioo (-r) r) ∧ ContDiffOn ℝ 2 B (Ioo (-r) r) ∧
      IsNonlinearWaveSol (Ioo (-r) r ×ˢ Ioo (-r) r) δ
        (fun u ↦ c₁ * Real.sinh (2 * u) +
          c₂ * (2 * Real.cosh u + Real.sinh (2 * u) * Real.arctan (Real.sinh u))) w ∧
      IsFuncSepAdditive (Ioo (-r) r ×ˢ Ioo (-r) r) Set.univ
        (fun t ↦ Real.arctan (Real.sinh t)) A B w ∧
      IsFuncSepCompatible (Ioo (-r) r ×ˢ Ioo (-r) r)
        (funcSepProfile (fun t ↦ Real.arctan (Real.sinh t))) w ∧
      ∀ p ∈ Ioo (-r) r ×ˢ Ioo (-r) r, partialFst w p * partialSnd w p ≠ 0 := by
  set σ : ℝ := unitImagSign δ
  have hσ2 : σ ^ 2 = 1 := hδ.unitImagSign_sq
  obtain ⟨a₁, ha₁_ne, hD0_ne⟩ := exists_choice_a1_ne_zero (2 * c₁ + σ)
  let D₀ : ℝ := 2 * c₁ - (a₁ ^ 2 - σ)
  have hD0 : D₀ ≠ 0 := by intro h; exact hD0_ne (by dsimp only [D₀] at h; linarith)
  obtain ⟨ε, hε, A, B, hA2, hB2, hA0, hA'0, hA''0, hB0, hB'0, hB''0,
      hA_c, hB_c, hA'_c, hB'_c, _, _, hric⟩ :=
    exists_riccati_ode_pair hσ2 (by norm_num : (1 : ℝ) ^ 2 = 1) (2 * c₁) (2 * c₂) 0 0 a₁ c₂
      (D₀ + 2 * a₁ ^ 2) (by dsimp only [D₀]; ring)
  let D : ℝ → ℝ → ℝ := fun x y ↦
    2 * c₁ + 2 * c₂ * (A x + B y) - 1 * (deriv A x ^ 2 - σ * deriv B y ^ 2)
  let N : ℝ → ℝ → ℝ := fun x y ↦ iteratedDeriv 2 A x - σ * iteratedDeriv 2 B y - 1 * (2 * c₂)
  have hD_c : ContinuousAt (fun p : ℝ × ℝ ↦ D p.1 p.2) (0, 0) :=
    contAt_riccati_D hA_c hB_c hA'_c hB'_c
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      D p.1 p.2 ≠ 0 ∧ A p.1 + B p.2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      deriv A p.1 ≠ 0 ∧ deriv B p.2 ≠ 0 :=
    (hD_c.eventually_ne (by
        rw [show D 0 0 = D₀ by dsimp only [D, D₀]; rw [hA0, hB0, hA'0, hB'0]; ring]; exact hD0)).and
      ((((contAt_fst0 hA_c).add (contAt_snd0 hB_c)).eventually
        (isOpen_Ioo.mem_nhds (by
          change A 0 + B 0 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
          rw [hA0, hB0, add_zero]; exact ⟨by linarith [Real.pi_pos], half_pos Real.pi_pos⟩))).and
        (((contAt_fst0 hA'_c).eventually_ne (by rw [hA'0]; exact ha₁_ne)).and
          ((contAt_snd0 hB'_c).eventually_ne (by rw [hB'0]; norm_num))))
  obtain ⟨r, hr, hrε, hrP⟩ := exists_pos_le_of_eventually_nhds_zero_prod hε hev
  have hsubr : Ioo (-r) r ⊆ Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hrε) hrε
  have hN0 : N 0 0 = 0 := by
    dsimp only [N]; rw [hA''0, hB''0]
    calc c₂ - σ * -(σ * 1 * (2 * c₂) / 2) - 1 * (2 * c₂) = (σ ^ 2 - 1) * c₂ := by ring
      _ = 0 := by rw [hσ2]; ring
  have hND : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, N x y = D x y * Real.tan (A x + B y) :=
    tan_quot_of_riccati hr hN0 hA0 hB0 (fun x hx y hy ↦ (hrP (x, y) ⟨hx, hy⟩).1)
      (fun x hx y hy ↦ by
        obtain ⟨hdA, _, ⟨nₓ, dₓ, hdN, hdD, heq⟩, _⟩ := hric x (hsubr hx) y (hsubr hy)
        exact ⟨hdA, nₓ, dₓ, hdN, hdD, by linear_combination heq⟩)
      (fun x hx y hy ↦ by
        obtain ⟨_, hdB, _, ⟨nᵧ, dᵧ, hdN, hdD, heq⟩⟩ := hric x (hsubr hx) y (hsubr hy)
        exact ⟨hdB, nᵧ, dᵧ, hdN, hdD, by linear_combination heq⟩)
  let V := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let f : ℝ → ℝ := fun w ↦ Real.arctan (Real.sinh w)
  let g : ℝ → ℝ := fun u ↦ Real.arsinh (Real.tan u)
  have hg_props := contDiffOn_two_of_hasDerivAt (V := V) isOpen_Ioo
    (g := g) (g₁ := fun u ↦ (Real.cos u)⁻¹) (g₂ := fun u ↦ Real.tan u / Real.cos u)
    (fun _ hu ↦ hasDerivAt_arsinh_tan hu)
    (fun _ hu ↦ hasDerivAt_inv_cos (Real.cos_pos_of_mem_Ioo hu).ne')
    ((Real.continuousOn_tan.mono (fun _ hu ↦ (Real.cos_pos_of_mem_Ioo hu).ne')).div
      Real.continuous_cos.continuousOn (fun _ hu ↦ (Real.cos_pos_of_mem_Ioo hu).ne'))
  have hpack := isFuncSep_comp_add_explicit (I := Ioo (-r) r) (J := Ioo (-r) r)
    (U := Set.univ) (V := V) (δ := δ)
    (Q := fun u ↦ c₁ * Real.sinh (2 * u) +
      c₂ * (2 * Real.cosh u + Real.sinh (2 * u) * Real.arctan (Real.sinh u)))
    (f := f) (g := g) (A := A) (B := B)
    isOpen_Ioo isOpen_Ioo isOpen_univ isOpen_Ioo
    (Real.contDiff_arctan.comp Real.contDiff_sinh).contDiffOn
    (fun u _ ↦ by
      have hd : HasDerivAt f (1 / Real.cosh u) u :=
        ((Real.hasDerivAt_arctan (Real.sinh u)).comp u (Real.hasDerivAt_sinh u)).congr_deriv (by
          rw [show 1 + Real.sinh u ^ 2 = Real.cosh u ^ 2 by
            linear_combination -Real.cosh_sq_sub_sinh_sq u]; field_simp [(Real.cosh_pos u).ne'])
      rw [hd.deriv]; positivity)
    (fun _ _ _ _ huv ↦ Real.sinh_injective (Real.arctan_injective huv))
    hg_props.1 (mapsTo_univ _ _)
    (fun u hu ↦ by dsimp only [f, g]; rw [Real.sinh_arsinh, Real.arctan_tan hu.1 hu.2])
    (hA2.mono hsubr) (hB2.mono hsubr) (fun p hp ↦ (hrP p hp).2.1)
    (fun p hp ↦ by
      rw [hg_props.2.1 _ (hrP p hp).2.1]
      exact ⟨inv_ne_zero (Real.cos_pos_of_mem_Ioo (hrP p hp).2.1).ne',
        (hrP p hp).2.2.1, (hrP p hp).2.2.2⟩)
    (fun p hp ↦ by
      set u := A p.1 + B p.2
      have hu : u ∈ V := (hrP p hp).2.1
      have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo hu
      rw [hg_props.2.1 u hu, hg_props.2.2 u hu, Real.sinh_two_mul, Real.sinh_arsinh,
        cosh_arsinh_tan hu, Real.arctan_tan hu.1 hu.2]
      have hrel := hND p.1 hp.1 p.2 hp.2; dsimp only [N, D] at hrel
      exact case5_pde_alg (σ := σ) hcos.ne' hrel)
  exact ⟨r, hr, A, B, _, hA2.mono hsubr, hB2.mono hsubr, hpack.1, hpack.2.1, hpack.2.2.1,
    hpack.2.2.2⟩

/-- Sufficiency for Case 5 (repaired) of Proposition `\label{Q forms}`:
`Q(w) = c₁ sinh(2 w) + c₂ (2 cosh w + sinh(2 w) arctan(sinh w))` admits a local non-degenerate
functionally separated solution for every `δ ∈ {1, i}` and `c₁, c₂ ∈ ℝ`. -/
theorem qforms_case5_sufficient {δ : ℂ} (hδ : IsUnitImag δ) (c₁ c₂ : ℝ) :
    ∃ I J U : Set ℝ, ∃ f A B F : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      IsOpen I ∧ I.Nonempty ∧ IsOpen J ∧ J.Nonempty ∧ IsOpen U ∧
      IsNonlinearWaveSol (I ×ˢ J) δ
        (fun u ↦ c₁ * Real.sinh (2 * u) +
          c₂ * (2 * Real.cosh u + Real.sinh (2 * u) * Real.arctan (Real.sinh u))) w ∧
      IsFuncSepAdditive (I ×ˢ J) U f A B w ∧ IsFuncSepCompatible (I ×ˢ J) F w ∧
      ∀ p ∈ I ×ˢ J, partialFst w p * partialSnd w p ≠ 0 := by
  obtain ⟨r, hr, A, B, w, _, _, hsol, hadd, hcomp, hnondeg⟩ :=
    qforms_case5_exists_factors hδ c₁ c₂
  exact ⟨Ioo (-r) r, Ioo (-r) r, Set.univ, fun t ↦ Real.arctan (Real.sinh t), A, B,
    funcSepProfile (fun t ↦ Real.arctan (Real.sinh t)), w,
    isOpen_Ioo, ⟨0, neg_lt_zero.mpr hr, hr⟩, isOpen_Ioo, ⟨0, neg_lt_zero.mpr hr, hr⟩,
    isOpen_univ, hsol, hadd, hcomp, hnondeg⟩

/-- Strictly inside `(-1, 1)`, `Real.tanh u` belongs to `Ioo (-1) 1` for every `u : ℝ`. -/
theorem tanh_mem_Ioo (u : ℝ) : Real.tanh u ∈ Ioo (-1 : ℝ) 1 := by
  have h1 : 1 - Real.tanh u ^ 2 = (Real.cosh u ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 (Real.cosh_pos u).ne'),
      Real.cosh_sq_sub_sinh_sq, one_div]
  have hpos : 0 < 1 - Real.tanh u ^ 2 := by rw [h1]; positivity
  exact ⟨by nlinarith, by nlinarith⟩

private lemma hasDerivAt_arcsin_tanh (u : ℝ) :
    HasDerivAt (fun t ↦ Real.arcsin (Real.tanh t)) (Real.cosh u)⁻¹ u := by
  have hch : 0 < Real.cosh u := Real.cosh_pos u
  have ht := tanh_mem_Ioo u
  have h1 : 1 - Real.tanh u ^ 2 = (Real.cosh u ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 hch.ne'),
      Real.cosh_sq_sub_sinh_sq, one_div]
  exact ((Real.hasDerivAt_arcsin (ne_of_gt ht.1) (ne_of_lt ht.2)).comp u
    (Real.hasDerivAt_tanh u)).congr_deriv
    (by rw [h1, Real.sqrt_inv, Real.sqrt_sq hch.le]; field_simp [hch.ne'])

private lemma hasDerivAt_inv_cosh (u : ℝ) :
    HasDerivAt (fun t ↦ (Real.cosh t)⁻¹) (-Real.tanh u / Real.cosh u) u :=
  ((Real.hasDerivAt_cosh u).inv (Real.cosh_pos u).ne').congr_deriv
    (by rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos u).ne'])

private lemma cos_arcsin_tanh (u : ℝ) : Real.cos (Real.arcsin (Real.tanh u)) = (Real.cosh u)⁻¹ := by
  have hch : 0 < Real.cosh u := Real.cosh_pos u
  rw [Real.cos_arcsin, show 1 - Real.tanh u ^ 2 = (Real.cosh u ^ 2)⁻¹ by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 hch.ne'),
        Real.cosh_sq_sub_sinh_sq, one_div], Real.sqrt_inv, Real.sqrt_sq hch.le]

/-- Explicit `artanh (sin w)` local non-degenerate solution data with `C^2` factors `(A, B)`
for Case 6 on a symmetric open square `Ioo (-r) r ×ˢ Ioo (-r) r` with
`U = Ioo (-(π / 2)) (π / 2)`. -/
theorem qforms_case6_exists_factors {δ : ℂ} (hδ : IsUnitImag δ) (c₁ c₂ : ℝ) :
    ∃ r > (0 : ℝ), ∃ A B : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 A (Ioo (-r) r) ∧ ContDiffOn ℝ 2 B (Ioo (-r) r) ∧
      IsNonlinearWaveSol (Ioo (-r) r ×ˢ Ioo (-r) r) δ
        (fun u ↦ c₁ * Real.sin (2 * u) +
          (c₂ / 4) * (Real.sin (2 * u) * Real.artanh (Real.sin u) - 2 * Real.cos u)) w ∧
      IsFuncSepAdditive (Ioo (-r) r ×ˢ Ioo (-r) r) (Ioo (-(Real.pi / 2)) (Real.pi / 2))
        (fun t ↦ Real.artanh (Real.sin t)) A B w ∧
      IsFuncSepCompatible (Ioo (-r) r ×ˢ Ioo (-r) r)
        (funcSepProfile (fun t ↦ Real.artanh (Real.sin t))) w ∧
      ∀ p ∈ Ioo (-r) r ×ˢ Ioo (-r) r, partialFst w p * partialSnd w p ≠ 0 := by
  set σ : ℝ := unitImagSign δ
  have hσ2 : σ ^ 2 = 1 := hδ.unitImagSign_sq
  obtain ⟨a₁, ha₁_ne, hD0_ne⟩ := exists_choice_a1_ne_zero (σ - 2 * c₁)
  let D₀ : ℝ := 2 * c₁ + (a₁ ^ 2 - σ)
  have hD0 : D₀ ≠ 0 := by intro h; exact hD0_ne (by dsimp only [D₀] at h; linarith)
  obtain ⟨ε, hε, A, B, hA2, hB2, hA0, hA'0, hA''0, hB0, hB'0, hB''0,
      hA_c, hB_c, hA'_c, hB'_c, hA''_c, hB''_c, hric⟩ :=
    exists_riccati_ode_pair hσ2 (by norm_num : (-1 : ℝ) ^ 2 = 1) (2 * c₁) (c₂ / 2) 0 0 a₁
      (-(c₂ / 4)) (D₀ - 2 * a₁ ^ 2) (by dsimp only [D₀]; ring)
  let D : ℝ → ℝ → ℝ := fun x y ↦
    2 * c₁ + (c₂ / 2) * (A x + B y) - (-1) * (deriv A x ^ 2 - σ * deriv B y ^ 2)
  let N : ℝ → ℝ → ℝ := fun x y ↦ iteratedDeriv 2 A x - σ * iteratedDeriv 2 B y - (-1) * (c₂ / 2)
  have hD_c : ContinuousAt (fun p : ℝ × ℝ ↦ D p.1 p.2) (0, 0) :=
    contAt_riccati_D hA_c hB_c hA'_c hB'_c
  have hN_c : ContinuousAt (fun p : ℝ × ℝ ↦ N p.1 p.2) (0, 0) :=
    contAt_riccati_N hA''_c hB''_c
  have hD0_eq : D 0 0 = D₀ := by dsimp only [D, D₀]; rw [hA0, hB0, hA'0, hB'0]; ring
  have hN0_eq : N 0 0 = 0 := by
    dsimp only [N]; rw [hA''0, hB''0]
    calc -(c₂ / 4) - σ * -(σ * -1 * (c₂ / 2) / 2) - -1 * (c₂ / 2)
        = (1 - σ ^ 2) * (c₂ / 4) := by ring
      _ = 0 := by rw [hσ2]; ring
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      D p.1 p.2 ≠ 0 ∧ N p.1 p.2 / D p.1 p.2 ∈ Ioo (-1 : ℝ) 1 ∧
      deriv A p.1 ≠ 0 ∧ deriv B p.2 ≠ 0 :=
    (hD_c.eventually_ne (by rw [hD0_eq]; exact hD0)).and
      (((hN_c.div hD_c (by rw [hD0_eq]; exact hD0)).eventually
        (isOpen_Ioo.mem_nhds (by
          change N 0 0 / D 0 0 ∈ Ioo (-1 : ℝ) 1; rw [hN0_eq, zero_div]; norm_num))).and
        (((contAt_fst0 hA'_c).eventually_ne (by rw [hA'0]; exact ha₁_ne)).and
          ((contAt_snd0 hB'_c).eventually_ne (by rw [hB'0]; norm_num))))
  obtain ⟨r, hr, hrε, hrP⟩ := exists_pos_le_of_eventually_nhds_zero_prod hε hev
  have hsubr : Ioo (-r) r ⊆ Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hrε) hrε
  have hND : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, N x y = D x y * Real.tanh (A x + B y) :=
    tanh_quot_of_riccati hr (by rw [hN0_eq, zero_div, hA0, hB0, add_zero, Real.tanh_zero])
      (fun x hx y hy ↦ (hrP (x, y) ⟨hx, hy⟩).1) (fun x hx y hy ↦ (hrP (x, y) ⟨hx, hy⟩).2.1)
      (fun x hx y hy ↦ by
        obtain ⟨hdA, _, ⟨nₓ, dₓ, hdN, hdD, heq⟩, _⟩ := hric x (hsubr hx) y (hsubr hy)
        exact ⟨hdA, nₓ, dₓ, hdN, hdD, by linear_combination heq⟩)
      (fun x hx y hy ↦ by
        obtain ⟨_, hdB, _, ⟨nᵧ, dᵧ, hdN, hdD, heq⟩⟩ := hric x (hsubr hx) y (hsubr hy)
        exact ⟨hdB, nᵧ, dᵧ, hdN, hdD, by linear_combination heq⟩)
  let U := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let f : ℝ → ℝ := fun w ↦ Real.artanh (Real.sin w)
  let g : ℝ → ℝ := fun u ↦ Real.arcsin (Real.tanh u)
  have hsin_mem : ∀ w ∈ U, Real.sin w ∈ Ioo (-1 : ℝ) 1 := fun w hw ↦ by
    have hcos := Real.cos_pos_of_mem_Ioo hw; have := Real.sin_sq_add_cos_sq w
    exact ⟨by nlinarith [sq_pos_of_pos hcos], by nlinarith [sq_pos_of_pos hcos]⟩
  have hf_props := contDiffOn_two_of_hasDerivAt (V := U) isOpen_Ioo
    (g := f) (g₁ := fun w ↦ (Real.cos w)⁻¹) (g₂ := fun w ↦ Real.tan w / Real.cos w)
    (fun w hw ↦
      ((Real.hasDerivAt_artanh (hsin_mem w hw)).comp w (Real.hasDerivAt_sin w)).congr_deriv
      (by rw [show 1 - Real.sin w ^ 2 = Real.cos w ^ 2 by
            linear_combination -Real.sin_sq_add_cos_sq w]
          field_simp [(Real.cos_pos_of_mem_Ioo hw).ne']))
    (fun _ hw ↦ hasDerivAt_inv_cos (Real.cos_pos_of_mem_Ioo hw).ne')
    ((Real.continuousOn_tan.mono (fun _ hw ↦ (Real.cos_pos_of_mem_Ioo hw).ne')).div
      Real.continuous_cos.continuousOn (fun _ hw ↦ (Real.cos_pos_of_mem_Ioo hw).ne'))
  have hg_props := contDiffOn_two_of_hasDerivAt (V := Set.univ) isOpen_univ
    (g := g) (g₁ := fun u ↦ (Real.cosh u)⁻¹) (g₂ := fun u ↦ -Real.tanh u / Real.cosh u)
    (fun u _ ↦ hasDerivAt_arcsin_tanh u) (fun u _ ↦ hasDerivAt_inv_cosh u)
    (((Real.contDiff_tanh (n := (∞ : ℕ∞ω))).continuous.neg.div Real.continuous_cosh
      (fun u ↦ (Real.cosh_pos u).ne')).continuousOn)
  have hpack := isFuncSep_comp_add_explicit (I := Ioo (-r) r) (J := Ioo (-r) r)
    (U := U) (V := Set.univ) (δ := δ)
    (Q := fun u ↦ c₁ * Real.sin (2 * u) +
      (c₂ / 4) * (Real.sin (2 * u) * Real.artanh (Real.sin u) - 2 * Real.cos u))
    (f := f) (g := g) (A := A) (B := B)
    isOpen_Ioo isOpen_Ioo isOpen_Ioo isOpen_univ hf_props.1
    (fun u hu ↦ by rw [hf_props.2.1 u hu]; exact inv_ne_zero (Real.cos_pos_of_mem_Ioo hu).ne')
    (fun u hu v hv huv ↦ by
      have h1 := congrArg Real.tanh huv
      rw [Real.tanh_artanh (hsin_mem u hu), Real.tanh_artanh (hsin_mem v hv)] at h1
      exact Real.injOn_sin ⟨le_of_lt hu.1, le_of_lt hu.2⟩ ⟨le_of_lt hv.1, le_of_lt hv.2⟩ h1)
    hg_props.1
    (fun u _ ↦ ⟨Real.neg_pi_div_two_lt_arcsin.mpr (tanh_mem_Ioo u).1,
      Real.arcsin_lt_pi_div_two.mpr (tanh_mem_Ioo u).2⟩)
    (fun u _ ↦ by
      dsimp only [f, g]
      rw [Real.sin_arcsin (tanh_mem_Ioo u).1.le (tanh_mem_Ioo u).2.le, Real.artanh_tanh])
    (hA2.mono hsubr) (hB2.mono hsubr) (fun _ _ ↦ Set.mem_univ _)
    (fun p hp ↦ by
      rw [hg_props.2.1 _ (Set.mem_univ _)]
      exact ⟨inv_ne_zero (Real.cosh_pos _).ne', (hrP p hp).2.2.1, (hrP p hp).2.2.2⟩)
    (fun p hp ↦ by
      set u := A p.1 + B p.2
      have hch : 0 < Real.cosh u := Real.cosh_pos u
      rw [hg_props.2.1 u (Set.mem_univ _), hg_props.2.2 u (Set.mem_univ _), Real.sin_two_mul,
        Real.sin_arcsin (tanh_mem_Ioo u).1.le (tanh_mem_Ioo u).2.le, cos_arcsin_tanh u,
        Real.artanh_tanh]
      have hrel := hND p.1 hp.1 p.2 hp.2; dsimp only [N, D] at hrel
      exact case6_pde_alg (σ := σ) hch.ne' hrel)
  exact ⟨r, hr, A, B, _, hA2.mono hsubr, hB2.mono hsubr, hpack.1, hpack.2.1, hpack.2.2.1,
    hpack.2.2.2⟩

/-- Explicit `artanh (sin w)` local non-degenerate solution data for Case 6 on a symmetric open
square `Ioo (-r) r ×ˢ Ioo (-r) r` with `U = Ioo (-(π / 2)) (π / 2)` (reused by Case 7). -/
theorem qforms_case6_exists {δ : ℂ} (hδ : IsUnitImag δ) (c₁ c₂ : ℝ) :
    ∃ r > (0 : ℝ), ∃ A B : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      IsNonlinearWaveSol (Ioo (-r) r ×ˢ Ioo (-r) r) δ
        (fun u ↦ c₁ * Real.sin (2 * u) +
          (c₂ / 4) * (Real.sin (2 * u) * Real.artanh (Real.sin u) - 2 * Real.cos u)) w ∧
      IsFuncSepAdditive (Ioo (-r) r ×ˢ Ioo (-r) r) (Ioo (-(Real.pi / 2)) (Real.pi / 2))
        (fun t ↦ Real.artanh (Real.sin t)) A B w ∧
      IsFuncSepCompatible (Ioo (-r) r ×ˢ Ioo (-r) r)
        (funcSepProfile (fun t ↦ Real.artanh (Real.sin t))) w ∧
      ∀ p ∈ Ioo (-r) r ×ˢ Ioo (-r) r, partialFst w p * partialSnd w p ≠ 0 := by
  obtain ⟨r, hr, A, B, w, _, _, hsol, hadd, hcomp, hnondeg⟩ :=
    qforms_case6_exists_factors hδ c₁ c₂
  exact ⟨r, hr, A, B, w, hsol, hadd, hcomp, hnondeg⟩

/-- Sufficiency for Case 6 of Proposition `\label{Q forms}`:
`Q(w) = c₁ sin(2 w) + (c₂ / 4) (sin(2 w) artanh(sin w) - 2 cos w)` admits a local non-degenerate
functionally separated solution for every `δ ∈ {1, i}` and `c₁, c₂ ∈ ℝ`. -/
theorem qforms_case6_sufficient {δ : ℂ} (hδ : IsUnitImag δ) (c₁ c₂ : ℝ) :
    ∃ I J U : Set ℝ, ∃ f A B F : ℝ → ℝ, ∃ w : ℝ × ℝ → ℝ,
      IsOpen I ∧ I.Nonempty ∧ IsOpen J ∧ J.Nonempty ∧ IsOpen U ∧
      IsNonlinearWaveSol (I ×ˢ J) δ
        (fun u ↦ c₁ * Real.sin (2 * u) +
          (c₂ / 4) * (Real.sin (2 * u) * Real.artanh (Real.sin u) - 2 * Real.cos u)) w ∧
      IsFuncSepAdditive (I ×ˢ J) U f A B w ∧ IsFuncSepCompatible (I ×ˢ J) F w ∧
      ∀ p ∈ I ×ˢ J, partialFst w p * partialSnd w p ≠ 0 := by
  obtain ⟨r, hr, A, B, w, hsol, hadd, hcomp, hnondeg⟩ := qforms_case6_exists hδ c₁ c₂
  exact ⟨Ioo (-r) r, Ioo (-r) r, Ioo (-(Real.pi / 2)) (Real.pi / 2),
    fun t ↦ Real.artanh (Real.sin t), A, B, funcSepProfile (fun t ↦ Real.artanh (Real.sin t)), w,
    isOpen_Ioo, ⟨0, neg_lt_zero.mpr hr, hr⟩, isOpen_Ioo, ⟨0, neg_lt_zero.mpr hr, hr⟩, isOpen_Ioo,
    hsol, hadd, hcomp, hnondeg⟩

end Papers.arxiv_2310_06503
