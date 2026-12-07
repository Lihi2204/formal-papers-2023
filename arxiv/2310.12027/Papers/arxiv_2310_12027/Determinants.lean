module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. Dowker, "A note on the functional
   determinant of higher-derivative scalar fields on sphere products", arXiv:2310.12027 (v2),
   https://arxiv.org/abs/2310.12027. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.BarnesZeta.SpecialValues
public import Papers.arxiv_2310_12027.SphereSpectrum

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Functional Determinants of GJMS Operators on Sphere Products

Spectral zeta functions and functional determinants of GJMS operators `P_{2k}` on mixed-signature
sphere products `S^q × S^p` via hemisphere boundary splittings and multidimensional Barnes zeta
functions, formalizing Sections 3–5 and the Abstract of J. S. Dowker,
*"A note on the functional determinant of higher-derivative scalar fields on sphere products"*
(`arXiv:2310.12027v2`, `main.tex`, lines 2345–2515). All results
are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_12027

open Complex PaperLib
open scoped BigOperators Topology

noncomputable section

/-! ### 1. Hemisphere Shifts, Multi-Index Spectra, and Barnes Zeta Reversal -/

/-- Harmonic degree offset by boundary condition: `k` for `.N`, `k + 1` for `.D`. -/
def hemisphereDeg (bc : HemisphereBC) (k : ℕ) : ℕ := if bc = .N then k else k + 1
/-- Definitional formula for `hemisphereDeg`. -/
theorem hemisphereDeg_def (bc : HemisphereBC) (k : ℕ) :
    hemisphereDeg bc k = if bc = .N then k else k + 1 := by rw [hemisphereDeg]
/-- Harmonic degree offset for Neumann boundary condition `.N`. -/
@[simp] theorem hemisphereDeg_N (k : ℕ) : hemisphereDeg .N k = k := by simp [hemisphereDeg_def]
/-- Harmonic degree offset for Dirichlet boundary condition `.D`. -/
@[simp] theorem hemisphereDeg_D (k : ℕ) : hemisphereDeg .D k = k + 1 := by rw [hemisphereDeg]; rfl

/-- Dimension of `hemisphereHarmonicSubmodule q (hemisphereDeg bc k) bc` is `q.multichoose k`. -/
theorem finrank_hemisphereHarmonicSubmodule_hemisphereDeg (q k : ℕ) (bc : HemisphereBC) :
    Module.finrank ℝ (hemisphereHarmonicSubmodule q (hemisphereDeg bc k) bc) =
      q.multichoose k := by
  cases bc <;> [exact finrank_hemisphereHarmonicSubmodule_N q k;
    exact finrank_hemisphereHarmonicSubmodule_D_succ q k]
/-- Multi-index count for `hemisphereHarmonicSubmodule q (hemisphereDeg bc k) bc`. -/
theorem finrank_hemisphereHarmonicSubmodule_hemisphereDeg_eq_card_multiIndex (q k : ℕ)
    (bc : HemisphereBC) :
    Module.finrank ℝ (hemisphereHarmonicSubmodule q (hemisphereDeg bc k) bc) =
      Nat.card {m : Fin q → ℕ // ∑ i : Fin q, m i = k} := by
  cases bc <;> [exact finrank_hemisphereHarmonicSubmodule_N_eq_card_multiIndex q k;
    exact finrank_hemisphereHarmonicSubmodule_D_succ_eq_card_multiIndex q k]
/-- On `S⁰`, both boundary conditions have `1` mode at `k = 0` and `0` modes for `k ≥ 1`. -/
theorem finrank_hemisphereHarmonicSubmodule_S0_hemisphereDeg (k : ℕ) (bc : HemisphereBC) :
    Module.finrank ℝ (hemisphereHarmonicSubmodule 0 (hemisphereDeg bc k) bc) =
      if k = 0 then 1 else 0 := by
  cases k with
  | zero =>
    cases bc <;> [rw [hemisphereDeg_N, finrank_S0_N_zero]; rw [hemisphereDeg_D, finrank_S0_D_one]]
    <;> rfl
  | succ k => cases bc with
    | N => rw [hemisphereDeg_N, finrank_hemisphereHarmonicSubmodule_N,
        Nat.multichoose_zero_succ]; rfl
    | D => rw [hemisphereDeg_D, finrank_S0_higher_zero (by omega : 2 ≤ k + 2)]; rfl

/-- Linear shift `a₁ = a_B^{bc₁} + a_C^{bc₂}` for `B₁ = B + C` on `S^q × S^p`. -/
def productShift₁ (q p : ℕ) (bc₁ bc₂ : HemisphereBC) : ℝ :=
  conformalShift q bc₁ + conformalShift p bc₂
/-- Definitional formula for `productShift₁`. -/
theorem productShift₁_def (q p : ℕ) (bc₁ bc₂ : HemisphereBC) : productShift₁ q p bc₁ bc₂ =
    conformalShift q bc₁ + conformalShift p bc₂ := by rw [productShift₁]
/-- `(N, N)` shift `a₁ = (q + p) / 2 - 1`. -/
@[simp] theorem productShift₁_N_N (q p : ℕ) : productShift₁ q p .N .N =
    ((q : ℝ) + (p : ℝ)) / 2 - 1 := by simp [productShift₁_def]; ring
/-- `(D, N)` shift `a₁ = (q + p) / 2`. -/
@[simp] theorem productShift₁_D_N (q p : ℕ) : productShift₁ q p .D .N =
    ((q : ℝ) + (p : ℝ)) / 2 := by simp [productShift₁_def]; ring
/-- `(N, D)` shift `a₁ = (q + p) / 2`. -/
@[simp] theorem productShift₁_N_D (q p : ℕ) : productShift₁ q p .N .D =
    ((q : ℝ) + (p : ℝ)) / 2 := by simp [productShift₁_def]; ring
/-- `(D, D)` shift `a₁ = (q + p) / 2 + 1`. -/
@[simp] theorem productShift₁_D_D (q p : ℕ) : productShift₁ q p .D .D =
    ((q : ℝ) + (p : ℝ)) / 2 + 1 := by simp [productShift₁_def]; ring
/-- Linear shift `a₂ = a_B^{bc₁} - a_C^{bc₂}` for `B₂ = B - C` on `S^q × S^p`. -/
def productShift₂ (q p : ℕ) (bc₁ bc₂ : HemisphereBC) : ℝ :=
  conformalShift q bc₁ - conformalShift p bc₂
/-- Definitional formula for `productShift₂`. -/
theorem productShift₂_def (q p : ℕ) (bc₁ bc₂ : HemisphereBC) : productShift₂ q p bc₁ bc₂ =
    conformalShift q bc₁ - conformalShift p bc₂ := by rw [productShift₂]
/-- `(N, N)` shift `a₂ = (q - p) / 2`. -/
@[simp] theorem productShift₂_N_N (q p : ℕ) : productShift₂ q p .N .N =
    ((q : ℝ) - (p : ℝ)) / 2 := by simp [productShift₂_def]; ring
/-- `(D, N)` shift `a₂ = (q - p) / 2 + 1`. -/
@[simp] theorem productShift₂_D_N (q p : ℕ) : productShift₂ q p .D .N =
    ((q : ℝ) - (p : ℝ)) / 2 + 1 := by simp [productShift₂_def]; ring
/-- `(N, D)` shift `a₂ = (q - p) / 2 - 1`. -/
@[simp] theorem productShift₂_N_D (q p : ℕ) : productShift₂ q p .N .D =
    ((q : ℝ) - (p : ℝ)) / 2 - 1 := by simp [productShift₂_def]; ring
/-- `(D, D)` shift `a₂ = (q - p) / 2`. -/
@[simp] theorem productShift₂_D_D (q p : ℕ) : productShift₂ q p .D .D =
    ((q : ℝ) - (p : ℝ)) / 2 := by simp [productShift₂_def]; ring
/-- Reversed shift `a₃ = a₂ + p = a_B^{bc₁} + a_C^{bc₂.dual}` for `B₂ = B - C`. -/
def productShift₃ (q p : ℕ) (bc₁ bc₂ : HemisphereBC) : ℝ :=
  productShift₂ q p bc₁ bc₂ + (p : ℝ)
/-- Definitional formula for `productShift₃`. -/
theorem productShift₃_def (q p : ℕ) (bc₁ bc₂ : HemisphereBC) :
    productShift₃ q p bc₁ bc₂ = productShift₂ q p bc₁ bc₂ + (p : ℝ) := by rw [productShift₃]
/-- Reversed shift written via dual boundary condition: `a_B^{bc₁} + a_C^{bc₂.dual}`. -/
theorem productShift₃_eq_add_dual (q p : ℕ) (bc₁ bc₂ : HemisphereBC) :
    productShift₃ q p bc₁ bc₂ = conformalShift q bc₁ + conformalShift p bc₂.dual := by
  rw [productShift₃_def, productShift₂_def, ← sub_conformalShift_dual]; ring
/-- `(N, N)` reversed shift `a₃ = (q + p) / 2`. -/
@[simp] theorem productShift₃_N_N (q p : ℕ) : productShift₃ q p .N .N =
    ((q : ℝ) + (p : ℝ)) / 2 := by simp [productShift₃_def]; ring
/-- `(D, N)` reversed shift `a₃ = (q + p) / 2 + 1`. -/
@[simp] theorem productShift₃_D_N (q p : ℕ) : productShift₃ q p .D .N =
    ((q : ℝ) + (p : ℝ)) / 2 + 1 := by simp [productShift₃_def]; ring
/-- `(N, D)` reversed shift `a₃ = (q + p) / 2 - 1`. -/
@[simp] theorem productShift₃_N_D (q p : ℕ) : productShift₃ q p .N .D =
    ((q : ℝ) + (p : ℝ)) / 2 - 1 := by simp [productShift₃_def]; ring
/-- `(D, D)` reversed shift `a₃ = (q + p) / 2`. -/
@[simp] theorem productShift₃_D_D (q p : ℕ) : productShift₃ q p .D .D =
    ((q : ℝ) + (p : ℝ)) / 2 := by simp [productShift₃_def]; ring

private theorem conformalHalfOpEigenvalue_hemisphereDeg {q k : ℕ} (bc : HemisphereBC)
    {m : Fin q → ℕ} (hm : ∑ i : Fin q, m i = k) :
    conformalHalfOpEigenvalue q (hemisphereDeg bc k) =
      conformalShift q bc + ∑ i : Fin q, (m i : ℝ) := by
  cases bc <;> [exact conformalHalfOpEigenvalue_eq_conformalShift_N_add_sum hm;
    exact conformalHalfOpEigenvalue_succ_eq_conformalShift_D_add_sum hm]
/-- Multi-index eigenvalue match for `B₁ = B + C` on product hemisphere modes. -/
theorem conformalHalfOpEigenvalue_add_eq_productShift₁ {q p k₁ k₂ : ℕ}
    (bc₁ bc₂ : HemisphereBC) {m : Fin q → ℕ} {n : Fin p → ℕ}
    (hm : ∑ i : Fin q, m i = k₁) (hn : ∑ j : Fin p, n j = k₂) :
    conformalHalfOpEigenvalue q (hemisphereDeg bc₁ k₁) +
        conformalHalfOpEigenvalue p (hemisphereDeg bc₂ k₂) =
      productShift₁ q p bc₁ bc₂ + ∑ i : Fin q, (m i : ℝ) + ∑ j : Fin p, (n j : ℝ) := by
  rw [conformalHalfOpEigenvalue_hemisphereDeg bc₁ hm,
    conformalHalfOpEigenvalue_hemisphereDeg bc₂ hn, productShift₁_def]; ring
/-- Multi-index eigenvalue match for `B₂ = B - C` on product hemisphere modes. -/
theorem conformalHalfOpEigenvalue_sub_eq_productShift₂ {q p k₁ k₂ : ℕ}
    (bc₁ bc₂ : HemisphereBC) {m : Fin q → ℕ} {n : Fin p → ℕ}
    (hm : ∑ i : Fin q, m i = k₁) (hn : ∑ j : Fin p, n j = k₂) :
    conformalHalfOpEigenvalue q (hemisphereDeg bc₁ k₁) -
        conformalHalfOpEigenvalue p (hemisphereDeg bc₂ k₂) =
      productShift₂ q p bc₁ bc₂ + ∑ i : Fin q, (m i : ℝ) - ∑ j : Fin p, (n j : ℝ) := by
  rw [conformalHalfOpEigenvalue_hemisphereDeg bc₁ hm,
    conformalHalfOpEigenvalue_hemisphereDeg bc₂ hn, productShift₂_def]; ring

private theorem hasSum_barnesZeta_ones_prod (q p : ℕ) {a s : ℂ} (ha : 0 < a.re)
    (hsre : ((q + p : ℕ) : ℝ) < s.re) (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    HasSum (fun mn : (Fin q → ℕ) × (Fin p → ℕ) ↦
        (a + ∑ i : Fin q, (mn.1 i : ℂ) + ∑ j : Fin p, (mn.2 j : ℂ)) ^ (-s))
      (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ)) a s) := by
  let e : (Fin (q + p) → ℕ) ≃ (Fin q → ℕ) × (Fin p → ℕ) :=
    { toFun := fun u ↦ (fun i ↦ u (finSumFinEquiv (.inl i)), fun j ↦ u (finSumFinEquiv (.inr j)))
      invFun := fun mn x ↦ Sum.elim mn.1 mn.2 (finSumFinEquiv.symm x)
      left_inv := fun _ ↦ funext fun x ↦ by
        obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective x <;> simp
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp) }
  have h1 := BarnesZeta.hasSum_barnesZeta_of_pos (ω := fun _ : Fin (q + p) ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) ha (by simpa using hsre) hs
  refine ((Equiv.hasSum_iff e.symm).mpr h1).congr_fun fun mn ↦ ?_
  simp [e, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, add_assoc, Complex.ofReal_one]
/-- Convergent Dirichlet series for `barnesZeta` at `productShift₁ + σ` (`Re(s) > q + p`). -/
theorem barnesZeta_productShift₁_add_eq_tsum_prod (q p : ℕ) (bc₁ bc₂ : HemisphereBC)
    {σ : ℝ} (ha : 0 < productShift₁ q p bc₁ bc₂ + σ) {s : ℂ}
    (hsre : ((q + p : ℕ) : ℝ) < s.re) (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
        (((productShift₁ q p bc₁ bc₂ + σ : ℝ) : ℂ)) s =
      ∑' mn : (Fin q → ℕ) × (Fin p → ℕ), (((productShift₁ q p bc₁ bc₂ + σ : ℝ) : ℂ) +
        ∑ i : Fin q, (mn.1 i : ℂ) + ∑ j : Fin p, (mn.2 j : ℂ)) ^ (-s) :=
  (hasSum_barnesZeta_ones_prod q p (by simpa using ha) hsre hs).tsum_eq.symm
/-- Convergent Dirichlet series for `barnesZeta` at `productShift₁` (`Re(s) > q + p`). -/
theorem barnesZeta_productShift₁_eq_tsum_prod (q p : ℕ) (bc₁ bc₂ : HemisphereBC)
    (ha : 0 < productShift₁ q p bc₁ bc₂) {s : ℂ} (hsre : ((q + p : ℕ) : ℝ) < s.re)
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
        ((productShift₁ q p bc₁ bc₂ : ℝ) : ℂ) s =
      ∑' mn : (Fin q → ℕ) × (Fin p → ℕ), (((productShift₁ q p bc₁ bc₂ : ℝ) : ℂ) +
        ∑ i : Fin q, (mn.1 i : ℂ) + ∑ j : Fin p, (mn.2 j : ℂ)) ^ (-s) := by
  simpa using barnesZeta_productShift₁_add_eq_tsum_prod q p bc₁ bc₂ (σ := 0)
    (by simpa using ha) hsre hs

/-- Harmonic-multiplicity Dirichlet series equating `barnesZeta (1_{q+p}) (productShift₁ + σ) s`
to the degree-summed `hemisphereHarmonicSubmodule` finrank expansion (`Re(s) > q + p`). -/
theorem barnesZeta_productShift₁_eq_tsum_harmonicFinrank (q p : ℕ) (bc₁ bc₂ : HemisphereBC)
    {σ : ℝ} (ha : 0 < productShift₁ q p bc₁ bc₂ + σ) {s : ℂ}
    (hsre : ((q + p : ℕ) : ℝ) < s.re) (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
        (((productShift₁ q p bc₁ bc₂ + σ : ℝ) : ℂ)) s =
      ∑' k : ℕ × ℕ,
        ((Module.finrank ℝ (hemisphereHarmonicSubmodule q (hemisphereDeg bc₁ k.1) bc₁) *
          Module.finrank ℝ (hemisphereHarmonicSubmodule p (hemisphereDeg bc₂ k.2) bc₂) : ℕ) : ℂ) *
          (((conformalHalfOpEigenvalue q (hemisphereDeg bc₁ k.1) +
            conformalHalfOpEigenvalue p (hemisphereDeg bc₂ k.2) + σ : ℝ) : ℂ)) ^ (-s) := by
  let F (n k : ℕ) := (Finset.univ : Finset (Fin n)).finsuppAntidiag k
  let mk (n : ℕ) (u : Fin n → ℕ) : F n (∑ i, u i) := ⟨Finsupp.equivFunOnFinite.symm u,
    Finset.mem_finsuppAntidiag.mpr ⟨by simp, Finset.subset_univ _⟩⟩
  let e : (Σ k : ℕ × ℕ, ↥(F q k.1) × ↥(F p k.2)) ≃ (Fin q → ℕ) × (Fin p → ℕ) :=
    { toFun := fun u ↦ (u.2.1.1, u.2.2.1), invFun := fun mn ↦ ⟨(_, _), (mk q mn.1, mk p mn.2)⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, hf⟩, ⟨_, hg⟩⟩⟩ ↦ by
        obtain rfl := (Finset.mem_finsuppAntidiag.mp hf).1
        obtain rfl := (Finset.mem_finsuppAntidiag.mp hg).1
        exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (by ext; simp [mk]))
          (Subtype.ext (by ext; simp [mk]))))
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext; simp [mk]) (by ext; simp [mk]) }
  have hsig : HasSum (fun u : Σ k : ℕ × ℕ, ↥(F q k.1) × ↥(F p k.2) ↦
      (((productShift₁ q p bc₁ bc₂ + σ : ℝ) : ℂ) + (u.1.1 : ℂ) + (u.1.2 : ℂ)) ^ (-s))
      (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
        (((productShift₁ q p bc₁ bc₂ + σ : ℝ) : ℂ)) s) :=
    ((Equiv.hasSum_iff e).mpr
      (hasSum_barnesZeta_ones_prod q p (by simpa using ha) hsre hs)).congr_fun
      fun ⟨⟨_, _⟩, ⟨⟨_, hf⟩, ⟨_, hg⟩⟩⟩ ↦ by
        simp [e, ← Nat.cast_sum, (Finset.mem_finsuppAntidiag.mp hf).1,
          (Finset.mem_finsuppAntidiag.mp hg).1]
  refine (hsig.sigma fun _ ↦ hasSum_fintype _).congr_fun (fun k ↦ ?_) |>.tsum_eq.symm
  have hsum : conformalHalfOpEigenvalue q (hemisphereDeg bc₁ k.1) +
      conformalHalfOpEigenvalue p (hemisphereDeg bc₂ k.2) =
      productShift₁ q p bc₁ bc₂ + (k.1 : ℝ) + (k.2 : ℝ) := by
    rw [conformalHalfOpEigenvalue_def, conformalHalfOpEigenvalue_def, productShift₁_def]
    cases bc₁ <;> cases bc₂ <;> simp [hemisphereDeg_def] <;> ring
  dsimp only [F] at *; rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_multichoose,
    Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, ← finrank_hemisphereHarmonicSubmodule_hemisphereDeg,
    ← finrank_hemisphereHarmonicSubmodule_hemisphereDeg, nsmul_eq_mul, hsum]
  congr 2; push_cast; ring

/-- Spectral Barnes zeta function `ζ_{B₁ + σ}(s)` for factor `B₁ = B + C + σ` on `S^q × S^p`. -/
def factorB1Zeta (q p : ℕ) (bc₁ bc₂ : HemisphereBC) (σ s : ℂ) : ℂ :=
  BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((productShift₁ q p bc₁ bc₂ : ℂ) + σ) s
/-- Definitional formula for `factorB1Zeta`. -/
theorem factorB1Zeta_def (q p : ℕ) (bc₁ bc₂ : HemisphereBC) (σ s : ℂ) :
    factorB1Zeta q p bc₁ bc₂ σ s = BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
      ((productShift₁ q p bc₁ bc₂ : ℂ) + σ) s := by rw [factorB1Zeta]
/-- Mixed-signature Barnes zeta function `ζ_{B₂ + σ}(s)` for factor `B₂ = B - C + σ`. -/
def factorB2Zeta (q p : ℕ) (bc₁ bc₂ : HemisphereBC) (σ s : ℂ) : ℂ :=
  BarnesZeta.barnesZeta (Sum.elim (fun _ : Fin q ↦ (1 : ℝ)) (-fun _ : Fin p ↦ (1 : ℝ)))
    ((productShift₂ q p bc₁ bc₂ : ℂ) + σ) s
/-- Definitional formula for `factorB2Zeta`. -/
theorem factorB2Zeta_def (q p : ℕ) (bc₁ bc₂ : HemisphereBC) (σ s : ℂ) :
    factorB2Zeta q p bc₁ bc₂ σ s = BarnesZeta.barnesZeta
      (Sum.elim (fun _ : Fin q ↦ (1 : ℝ)) (-fun _ : Fin p ↦ (1 : ℝ)))
      ((productShift₂ q p bc₁ bc₂ : ℂ) + σ) s := by rw [factorB2Zeta]

/-- Reversal/translation identity `ζ_{B₂ + σ}(s) = (-1)^p ζ_{q+p}(s, a₃ + σ | 1_{q+p})`
for `0 < (a₃ + σ).re`. -/
theorem factorB2Zeta_eq_reversal (q p : ℕ) (bc₁ bc₂ : HemisphereBC) {σ : ℂ}
    (ha : 0 < ((productShift₃ q p bc₁ bc₂ : ℂ) + σ).re) (s : ℂ) :
    factorB2Zeta q p bc₁ bc₂ σ s = (-1 : ℂ) ^ p * BarnesZeta.barnesZeta
      (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((productShift₃ q p bc₁ bc₂ : ℂ) + σ) s := by
  have ha' : 0 < (((productShift₂ q p bc₁ bc₂ : ℂ) + σ) + (p : ℂ)).re := by
    rw [productShift₃_def] at ha; push_cast at ha
    simpa [add_assoc, add_comm, add_left_comm] using ha
  rw [factorB2Zeta_def, BarnesZeta.barnesZeta_reversal_ones q p ha', productShift₃_def]
  congr 2; push_cast; ring

/-- Nörlund–Bernoulli check at nonpositive integers `s = -m`: reversing `(-1_p)` cancels
`(-1)^p` against `∏ ω_i = (-1)^p` in the polynomial generating function. -/
theorem factorB2Zeta_neg_nat_norlund_check (q p : ℕ) (bc₁ bc₂ : HemisphereBC) {σ : ℂ}
    (ha : 0 < ((productShift₃ q p bc₁ bc₂ : ℂ) + σ).re) (m : ℕ) :
    factorB2Zeta q p bc₁ bc₂ σ (-(m : ℂ)) =
      (-1 : ℂ) ^ q * (m.factorial : ℂ) / ((q + p + m).factorial : ℂ) *
        (Polynomial.weightedNorlundBernoulli (q + p + m)
          (fun _ : Fin (q + p) ↦ (1 : ℂ))).eval ((productShift₃ q p bc₁ bc₂ : ℂ) + σ) ∧
      factorB2Zeta q p bc₁ bc₂ σ (-(m : ℂ)) =
        (-1 : ℂ) ^ p * BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
          ((productShift₃ q p bc₁ bc₂ : ℂ) + σ) (-(m : ℂ)) := by
  refine ⟨?_, factorB2Zeta_eq_reversal q p bc₁ bc₂ ha (-(m : ℂ))⟩
  have ha_eff : 0 < (BarnesZeta.barnesEffectiveOffset
      (Sum.elim (fun _ : Fin q ↦ (1 : ℝ)) (-fun _ : Fin p ↦ (1 : ℝ)))
      ((productShift₂ q p bc₁ bc₂ : ℂ) + σ)).re := by
    rw [BarnesZeta.barnesEffectiveOffset_sumElim_neg (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)]
    simpa [productShift₃_def, add_assoc, add_comm, add_left_comm] using ha
  have hrev := BarnesZeta.barnesZeta_neg_nat_sumElim_neg
    (fun _ : Fin q ↦ one_ne_zero) (fun _ : Fin p ↦ one_ne_zero) ha_eff m
  rw [factorB2Zeta_def, hrev, Fintype.card_fin, Fintype.card_fin,
    show (productShift₂ q p bc₁ bc₂ : ℂ) + σ + ∑ _ : Fin p, ((1 : ℝ) : ℂ) =
      (productShift₃ q p bc₁ bc₂ : ℂ) + σ by rw [productShift₃_def]; simp; ring,
    Polynomial.eval_weightedNorlundBernoulli, Polynomial.eval_weightedNorlundBernoulli,
    PowerSeries.norlundBernoulliSeries_def, PowerSeries.norlundBernoulliSeries_def]
  simp only [Complex.ofReal_one, Finset.prod_const_one, mul_one]
  congr 4; exact Fintype.prod_equiv finSumFinEquiv _ _ fun x ↦ by cases x <;> simp

/-! ### 2. GJMS Zeta Functions, Functional Determinants, and Analyticity -/

/-- Hemisphere-pair spectral zeta function `ζ_{P_{2k}}^{(bc₁, bc₂)}(s)` on `S^q × S^p`. -/
def gjmsProductHemisphereZeta (q p k : ℕ) (bc₁ bc₂ : HemisphereBC) (s : ℂ) : ℂ :=
  ∑ m : Fin k, (factorB1Zeta q p bc₁ bc₂ (gjmsShift k m) s +
    factorB2Zeta q p bc₁ bc₂ (gjmsShift k m) s)
/-- Definitional formula for `gjmsProductHemisphereZeta`. -/
theorem gjmsProductHemisphereZeta_def (q p k : ℕ) (bc₁ bc₂ : HemisphereBC) (s : ℂ) :
    gjmsProductHemisphereZeta q p k bc₁ bc₂ s = ∑ m : Fin k, (factorB1Zeta q p bc₁ bc₂
      (gjmsShift k m) s + factorB2Zeta q p bc₁ bc₂ (gjmsShift k m) s) := by
  rw [gjmsProductHemisphereZeta]
/-- Full spectral zeta function `ζ_{P_{2k}}(s)` on `S^q × S^p`, summed over all `(bc₁, bc₂)`. -/
def gjmsProductZeta (q p k : ℕ) (s : ℂ) : ℂ :=
  ∑ bc₁ : HemisphereBC, ∑ bc₂ : HemisphereBC, gjmsProductHemisphereZeta q p k bc₁ bc₂ s
/-- Definitional formula for `gjmsProductZeta`. -/
theorem gjmsProductZeta_def (q p k : ℕ) (s : ℂ) : gjmsProductZeta q p k s = ∑ bc₁ : HemisphereBC,
    ∑ bc₂ : HemisphereBC, gjmsProductHemisphereZeta q p k bc₁ bc₂ s := by rw [gjmsProductZeta]
/-- Single-sphere hemisphere spectral zeta function `ζ_{S^d, P_{2k}}^{bc}(s)` with `C = 1/2`. -/
def singleSphereHemisphereZeta (d k : ℕ) (bc : HemisphereBC) (s : ℂ) : ℂ :=
  ∑ m : Fin k, (BarnesZeta.barnesZeta (fun _ : Fin d ↦ (1 : ℝ))
      (((conformalShift d bc + 1 / 2 : ℝ) : ℂ) + gjmsShift k m) s +
    BarnesZeta.barnesZeta (fun _ : Fin d ↦ (1 : ℝ))
      (((conformalShift d bc - 1 / 2 : ℝ) : ℂ) + gjmsShift k m) s)
/-- Definitional formula for `singleSphereHemisphereZeta`. -/
theorem singleSphereHemisphereZeta_def (d k : ℕ) (bc : HemisphereBC) (s : ℂ) :
    singleSphereHemisphereZeta d k bc s = ∑ m : Fin k, (BarnesZeta.barnesZeta
        (fun _ : Fin d ↦ (1 : ℝ)) (((conformalShift d bc + 1 / 2 : ℝ) : ℂ) + gjmsShift k m) s +
      BarnesZeta.barnesZeta (fun _ : Fin d ↦ (1 : ℝ))
        (((conformalShift d bc - 1 / 2 : ℝ) : ℂ) + gjmsShift k m) s) := by
  rw [singleSphereHemisphereZeta]
/-- Single-sphere spectral zeta function `ζ_{S^d, P_{2k}}(s)` on `S^d` without `S⁰` doubling. -/
def singleSphereZeta (d k : ℕ) (s : ℂ) : ℂ :=
  singleSphereHemisphereZeta d k .N s + singleSphereHemisphereZeta d k .D s
/-- Definitional formula for `singleSphereZeta`. -/
theorem singleSphereZeta_def (d k : ℕ) (s : ℂ) : singleSphereZeta d k s =
    singleSphereHemisphereZeta d k .N s + singleSphereHemisphereZeta d k .D s := by
  rw [singleSphereZeta]
/-- Minus log-determinant `-log det P_{2k} = ζ'_{P_{2k}}(0)` on `S^q × S^p`. -/
def productNegLogDet (q p k : ℕ) : ℂ := deriv (gjmsProductZeta q p k) 0
/-- Definitional formula for `productNegLogDet`. -/
theorem productNegLogDet_def (q p k : ℕ) :
    productNegLogDet q p k = deriv (gjmsProductZeta q p k) 0 := by rw [productNegLogDet]
/-- Functional log-determinant `log det P_{2k} = -ζ'_{P_{2k}}(0)` on `S^q × S^p`. -/
def productLogDet (q p k : ℕ) : ℂ := -productNegLogDet q p k
/-- Definitional formula for `productLogDet`. -/
theorem productLogDet_def (q p k : ℕ) :
    productLogDet q p k = -productNegLogDet q p k := by rw [productLogDet]
/-- Minus log-determinant `-log det_{S^d} P_{2k} = ζ'_{S^d, P_{2k}}(0)` on `S^d`. -/
def singleSphereNegLogDet (d k : ℕ) : ℂ := deriv (singleSphereZeta d k) 0
/-- Definitional formula for `singleSphereNegLogDet`. -/
theorem singleSphereNegLogDet_def (d k : ℕ) :
    singleSphereNegLogDet d k = deriv (singleSphereZeta d k) 0 := by rw [singleSphereNegLogDet]
/-- Signature-reversed spectral zeta function for `P_{2k}` on `S^q × S^p`: for `p ≤ q` it equals
`gjmsProductZeta q p k s`, while for `q < p` metric-sign reversal (`g ↦ -g`) rescales the
swapped `S^p × S^q` zeta function by the conformal-anomaly phase factor `exp (c * I * s)`. -/
def signatureReversedProductZeta (c : ℝ) (q p k : ℕ) (s : ℂ) : ℂ :=
  if p ≤ q then gjmsProductZeta q p k s
  else Complex.exp ((c : ℂ) * Complex.I * s) * gjmsProductZeta p q k s
/-- Definitional formula for `signatureReversedProductZeta`. -/
theorem signatureReversedProductZeta_def (c : ℝ) (q p k : ℕ) (s : ℂ) :
    signatureReversedProductZeta c q p k s = if p ≤ q then gjmsProductZeta q p k s
      else Complex.exp ((c : ℂ) * Complex.I * s) * gjmsProductZeta p q k s := by
  rw [signatureReversedProductZeta]
/-- Minus log-determinant `-log det P_{2k} = ∂_s (signatureReversedProductZeta c q p k) 0`
incorporating signature-reversal phase rescaling when `q < p`. -/
def signatureReversedProductNegLogDet (c : ℝ) (q p k : ℕ) : ℂ :=
  deriv (signatureReversedProductZeta c q p k) 0
/-- Definitional formula for `signatureReversedProductNegLogDet`. -/
theorem signatureReversedProductNegLogDet_def (c : ℝ) (q p k : ℕ) :
    signatureReversedProductNegLogDet c q p k =
      deriv (signatureReversedProductZeta c q p k) 0 := by
  rw [signatureReversedProductNegLogDet]
/-- When `p ≤ q`, `signatureReversedProductNegLogDet c q p k` equals `productNegLogDet q p k`. -/
theorem signatureReversedProductNegLogDet_of_le (c : ℝ) {q p k : ℕ} (hpq : p ≤ q) :
    signatureReversedProductNegLogDet c q p k = productNegLogDet q p k := by
  rw [signatureReversedProductNegLogDet_def, productNegLogDet_def,
    show signatureReversedProductZeta c q p k = gjmsProductZeta q p k from funext fun s ↦ by
      simp [signatureReversedProductZeta_def, hpq]]
/-- When `q < p`, `signatureReversedProductNegLogDet c q p k` equals the derivative at `0` of
the phase-rescaled swapped zeta function `s ↦ exp (c * I * s) * gjmsProductZeta p q k s`. -/
theorem signatureReversedProductNegLogDet_of_lt (c : ℝ) {q p k : ℕ} (hqp : q < p) :
    signatureReversedProductNegLogDet c q p k =
      deriv (fun s : ℂ ↦ Complex.exp ((c : ℂ) * Complex.I * s) * gjmsProductZeta p q k s) 0 := by
  rw [signatureReversedProductNegLogDet_def,
    show signatureReversedProductZeta c q p k = fun s ↦
        Complex.exp ((c : ℂ) * Complex.I * s) * gjmsProductZeta p q k s from funext fun s ↦ by
      simp [signatureReversedProductZeta_def, Nat.not_le.mpr hqp]]

private lemma gjmsShift_mem_Icc {k : ℕ} (m : Fin k) :
    -((k : ℝ) - 1) ≤ gjmsShift k m ∧ gjmsShift k m ≤ (k : ℝ) - 1 := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm1 : (m : ℝ) + 1 ≤ k := by exact_mod_cast m.isLt
  rw [gjmsShift_def]; constructor <;> linarith
private lemma gjmsShift_rev {k : ℕ} (m : Fin k) : gjmsShift k (Fin.rev m) = -gjmsShift k m := by
  rw [gjmsShift_def, gjmsShift_def, Fin.val_rev, Nat.cast_sub m.isLt]; push_cast; ring
private lemma shift_bounds_of_two_mul_lt {d k : ℕ} (hdim : 2 * k < d) (m : Fin k) :
    (0 < (d : ℝ) / 2 - 1 + gjmsShift k m ∧ (d : ℝ) / 2 - 1 + gjmsShift k m < d) ∧
      (0 < (d : ℝ) / 2 + gjmsShift k m ∧ (d : ℝ) / 2 + gjmsShift k m < d) ∧
      (0 < (d : ℝ) / 2 + 1 + gjmsShift k m ∧ (d : ℝ) / 2 + 1 + gjmsShift k m < d) := by
  have ⟨h1, h2⟩ := gjmsShift_mem_Icc m; have : 2 * (k : ℝ) < d := by exact_mod_cast hdim
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
private lemma shift_pos_productShift₁ {q p k : ℕ} (hdim : 2 * k < q + p)
    (bc₁ bc₂ : HemisphereBC) (m : Fin k) : 0 < productShift₁ q p bc₁ bc₂ + gjmsShift k m := by
  have h := shift_bounds_of_two_mul_lt hdim m; push_cast at h
  cases bc₁ <;> cases bc₂ <;> simp <;> linarith [h.1.1, h.2.1.1, h.2.2.1]
private lemma shift_pos_productShift₃ {q p k : ℕ} (hdim : 2 * k < q + p)
    (bc₁ bc₂ : HemisphereBC) (m : Fin k) : 0 < productShift₃ q p bc₁ bc₂ + gjmsShift k m := by
  have h := shift_bounds_of_two_mul_lt hdim m; push_cast at h
  cases bc₁ <;> cases bc₂ <;> simp <;> linarith [h.1.1, h.2.1.1, h.2.2.1]
private lemma hs_zero : ∀ n : ℕ, 1 ≤ n → (0 : ℂ) ≠ (n : ℂ) := fun n hn h ↦ by
  cases Nat.cast_eq_zero.mp h.symm; omega
private lemma differentiableAt_unitBarnesZeta {d : ℕ} {a : ℂ} (ha : 0 < a.re) {s : ℂ}
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    DifferentiableAt ℂ (BarnesZeta.barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) a) s :=
  BarnesZeta.differentiableAt_barnesZeta (fun _ ↦ one_ne_zero)
    (by rwa [BarnesZeta.barnesEffectiveOffset_of_nonneg (fun _ ↦ zero_le_one)]) hs
private lemma hasDerivAt_unitZeta0 {d : ℕ} {a : ℂ} (ha : 0 < a.re) :
    HasDerivAt (BarnesZeta.barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) a)
      (deriv (BarnesZeta.barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) a) 0) 0 :=
  (differentiableAt_unitBarnesZeta ha hs_zero).hasDerivAt
private lemma bz_refl_shift {d : ℕ} (hd : Odd d) {a : ℝ} (ha0 : 0 < a) (had : a < d)
    {c₁ c₂ : ℂ} (h1 : (a : ℂ) = c₁) (h2 : (((d : ℝ) - a : ℝ) : ℂ) = c₂) :
    BarnesZeta.barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) c₁ 0 +
      BarnesZeta.barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) c₂ 0 = 0 := by
  subst h1 h2
  have hr := BarnesZeta.barnesZeta_zero_odd_reflection_ones hd (a := (a : ℂ))
    (by simpa using ha0) (by simpa using had)
  push_cast at hr ⊢; rw [hr, add_neg_cancel]
private lemma productShift₂_NN_pos {q p : ℕ} (hpq : p < q) : 0 < productShift₂ q p .N .N := by
  rw [productShift₂_N_N]; have : (p : ℝ) < q := Nat.cast_lt.mpr hpq; linarith

/-- Complex differentiability of `gjmsProductZeta q p k` away from `ℤ_{≥ 1}` (`2 * k < q + p`). -/
theorem differentiableAt_gjmsProductZeta {q p k : ℕ} (hdim : 2 * k < q + p)
    {s : ℂ} (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    DifferentiableAt ℂ (gjmsProductZeta q p k) s := by
  let Z := BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
  rw [show gjmsProductZeta q p k = fun z ↦ ∑ bc₁ : HemisphereBC, ∑ bc₂ : HemisphereBC,
      ∑ m : Fin k, (Z ((productShift₁ q p bc₁ bc₂ : ℂ) + gjmsShift k m) z +
        (-1 : ℂ) ^ p * Z ((productShift₃ q p bc₁ bc₂ : ℂ) + gjmsShift k m) z) by
    ext z; simp only [Z, gjmsProductZeta_def, gjmsProductHemisphereZeta_def, factorB1Zeta_def]
    refine Finset.sum_congr rfl fun bc₁ _ ↦ Finset.sum_congr rfl fun bc₂ _ ↦
      Finset.sum_congr rfl fun m _ ↦ ?_
    rw [factorB2Zeta_eq_reversal q p bc₁ bc₂
      (by simpa using shift_pos_productShift₃ hdim bc₁ bc₂ m)]]
  exact DifferentiableAt.fun_sum fun bc₁ _ ↦ DifferentiableAt.fun_sum fun bc₂ _ ↦
    DifferentiableAt.fun_sum fun m _ ↦ (differentiableAt_unitBarnesZeta
      (by simpa using shift_pos_productShift₁ hdim bc₁ bc₂ m) hs).add
    ((differentiableAt_unitBarnesZeta
      (by simpa using shift_pos_productShift₃ hdim bc₁ bc₂ m) hs).const_mul _)

/-- Complex differentiability of `gjmsProductZeta q p k` at `s = 0` when `2 * k < q + p`. -/
theorem differentiableAt_gjmsProductZeta_zero {q p k : ℕ} (hdim : 2 * k < q + p) :
    DifferentiableAt ℂ (gjmsProductZeta q p k) 0 :=
  differentiableAt_gjmsProductZeta hdim hs_zero

/-- Complex differentiability of `signatureReversedProductZeta c q p k` at `s = 0`
(`2 * k < q + p`). -/
theorem differentiableAt_signatureReversedProductZeta_zero (c : ℝ) {q p k : ℕ}
    (hdim : 2 * k < q + p) : DifferentiableAt ℂ (signatureReversedProductZeta c q p k) 0 := by
  rw [show signatureReversedProductZeta c q p k = fun s ↦
      if p ≤ q then gjmsProductZeta q p k s
      else Complex.exp ((c : ℂ) * Complex.I * s) * gjmsProductZeta p q k s from
    funext (signatureReversedProductZeta_def c q p k)]
  split_ifs
  · exact differentiableAt_gjmsProductZeta_zero hdim
  · exact (((differentiableAt_id.const_mul ((c : ℂ) * Complex.I)).cexp).mul
      (differentiableAt_gjmsProductZeta_zero (by rwa [Nat.add_comm])))

/-- Expanded representation of `singleSphereZeta d k s` in unit-weight Barnes zeta functions. -/
theorem singleSphereZeta_eq_sum (d k : ℕ) (s : ℂ) :
    singleSphereZeta d k s = ∑ m : Fin k,
      (BarnesZeta.barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) ((d : ℂ) / 2 - 1 + gjmsShift k m) s +
        2 * BarnesZeta.barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) ((d : ℂ) / 2 + gjmsShift k m) s +
        BarnesZeta.barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) ((d : ℂ) / 2 + 1 + gjmsShift k m) s) := by
  rw [singleSphereZeta_def, singleSphereHemisphereZeta_def, singleSphereHemisphereZeta_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [conformalShift_N, conformalShift_D, ofReal_add, ofReal_sub, ofReal_div,
    ofReal_natCast, ofReal_one, ofReal_ofNat]
  rw [show ((d : ℂ) - 1) / 2 + 1 / 2 + gjmsShift k m = (d : ℂ) / 2 + gjmsShift k m by ring,
    show ((d : ℂ) - 1) / 2 - 1 / 2 + gjmsShift k m = (d : ℂ) / 2 - 1 + gjmsShift k m by ring,
    show ((d : ℂ) + 1) / 2 + 1 / 2 + gjmsShift k m = (d : ℂ) / 2 + 1 + gjmsShift k m by ring,
    show ((d : ℂ) + 1) / 2 - 1 / 2 + gjmsShift k m = (d : ℂ) / 2 + gjmsShift k m by ring]; ring

/-- Complex differentiability of `singleSphereZeta d k` at `s = 0` when `2 * k < d`. -/
theorem differentiableAt_singleSphereZeta_zero {d k : ℕ} (hdim : 2 * k < d) :
    DifferentiableAt ℂ (singleSphereZeta d k) 0 := by
  let Z := BarnesZeta.barnesZeta (fun _ : Fin d ↦ (1 : ℝ))
  rw [show singleSphereZeta d k = fun s ↦ ∑ m : Fin k, (Z ((d : ℂ) / 2 - 1 + gjmsShift k m) s +
      2 * Z ((d : ℂ) / 2 + gjmsShift k m) s + Z ((d : ℂ) / 2 + 1 + gjmsShift k m) s) from
    funext (singleSphereZeta_eq_sum d k)]
  refine DifferentiableAt.fun_sum fun m _ ↦ ?_
  have hb := shift_bounds_of_two_mul_lt hdim m
  exact ((differentiableAt_unitBarnesZeta (by simpa using hb.1.1) hs_zero).add
    ((differentiableAt_unitBarnesZeta (by simpa using hb.2.1.1) hs_zero).const_mul _)).add
    (differentiableAt_unitBarnesZeta (by simpa using hb.2.2.1) hs_zero)

/-- Factorization `gjmsProductZeta q p k s = (1 + (-1)^p) * singleSphereZeta (q + p) k s`
for `2 * k < q + p`. -/
theorem gjmsProductZeta_eq_mul_singleSphereZeta {q p k : ℕ} (hdim : 2 * k < q + p) (s : ℂ) :
    gjmsProductZeta q p k s = (1 + (-1 : ℂ) ^ p) * singleSphereZeta (q + p) k s := by
  rw [gjmsProductZeta_def, singleSphereZeta_eq_sum]
  simp only [univ_hemisphereBC, Finset.sum_insert, Finset.mem_singleton, reduceCtorEq,
    not_false_eq_true, Finset.sum_singleton, gjmsProductHemisphereZeta_def, factorB1Zeta_def]
  have hr := fun bc₁ bc₂ (m : Fin k) ↦ factorB2Zeta_eq_reversal q p bc₁ bc₂
    (σ := (gjmsShift k m : ℂ)) (by simpa using shift_pos_productShift₃ hdim bc₁ bc₂ m) s
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hr .N .N m, hr .N .D m, hr .D .N m, hr .D .D m]
  simp only [productShift₁_N_N, productShift₁_N_D, productShift₁_D_N, productShift₁_D_D,
    productShift₃_N_N, productShift₃_N_D, productShift₃_D_N, productShift₃_D_D,
    ofReal_sub, ofReal_add, ofReal_div, ofReal_natCast, ofReal_one, ofReal_ofNat]
  rw [show ((q : ℂ) + p) / 2 - 1 + gjmsShift k m = ((q + p : ℕ) : ℂ) / 2 - 1 + gjmsShift k m
      by push_cast; ring,
    show ((q : ℂ) + p) / 2 + gjmsShift k m = ((q + p : ℕ) : ℂ) / 2 + gjmsShift k m
      by push_cast; ring,
    show ((q : ℂ) + p) / 2 + 1 + gjmsShift k m = ((q + p : ℕ) : ℂ) / 2 + 1 + gjmsShift k m
      by push_cast; ring]; ring

/-- Vanishing of the odd-dimensional single-sphere conformal anomaly `ζ_{S^d, P_{2k}}(0) = 0`. -/
theorem singleSphereZeta_zero {d k : ℕ} (hd : Odd d) (hdim : 2 * k < d) :
    singleSphereZeta d k 0 = 0 := by
  rw [singleSphereZeta_eq_sum]
  let Z := BarnesZeta.barnesZeta (fun _ : Fin d ↦ (1 : ℝ))
  let A (m : Fin k) := Z ((d : ℂ) / 2 - 1 + gjmsShift k m) 0
  let B (m : Fin k) := Z ((d : ℂ) / 2 + gjmsShift k m) 0
  let C (m : Fin k) := Z ((d : ℂ) / 2 + 1 + gjmsShift k m) 0
  change ∑ m : Fin k, (A m + 2 * B m + C m) = 0
  rw [show ∑ m : Fin k, (A m + 2 * B m + C m) = ∑ m, (A m + B m) + ∑ m, (B m + C m) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    (Fintype.sum_equiv Fin.revPerm (fun m ↦ B (Fin.rev m) + C (Fin.rev m))
      (fun m ↦ B m + C m) fun _ ↦ rfl).symm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hb := shift_bounds_of_two_mul_lt hdim m
  linear_combination (bz_refl_shift hd hb.1.1 hb.1.2 (by push_cast; ring)
    (by rw [gjmsShift_rev]; push_cast; ring) : A m + C (Fin.rev m) = 0) +
    (bz_refl_shift hd hb.2.1.1 hb.2.1.2 (by push_cast; ring)
      (by rw [gjmsShift_rev]; push_cast; ring) : B m + B (Fin.rev m) = 0)

/-- Vanishing of the odd-dimensional product conformal anomaly `ζ_{P_{2k}}(0) = 0`. -/
theorem gjmsProductZeta_zero {q p k : ℕ} (hd : Odd (q + p)) (hdim : 2 * k < q + p) :
    gjmsProductZeta q p k 0 = 0 := by
  rw [gjmsProductZeta_eq_mul_singleSphereZeta hdim, singleSphereZeta_zero hd hdim, mul_zero]

/-- Factorization `productNegLogDet q p k = (1 + (-1)^p) * singleSphereNegLogDet (q + p) k`
with positive `a₂` and vanishing conformal anomaly (`p < q`, `Odd (q + p)`, `2 * k < q + p`). -/
theorem productNegLogDet_eq_mul_singleSphereNegLogDet {q p k : ℕ} (hpq : p < q)
    (hd : Odd (q + p)) (hdim : 2 * k < q + p) :
    productNegLogDet q p k = (1 + (-1 : ℂ) ^ p) * singleSphereNegLogDet (q + p) k ∧
      0 < productShift₂ q p .N .N ∧ gjmsProductZeta q p k 0 = 0 := by
  refine ⟨?_, productShift₂_NN_pos hpq, gjmsProductZeta_zero hd hdim⟩
  rw [productNegLogDet_def, singleSphereNegLogDet_def,
    show gjmsProductZeta q p k = fun s ↦ (1 + (-1 : ℂ) ^ p) * singleSphereZeta (q + p) k s from
      funext (gjmsProductZeta_eq_mul_singleSphereZeta hdim),
    deriv_const_mul _ (differentiableAt_singleSphereZeta_zero hdim)]

/-- On `S^d × S⁰` (`2 * k < d`), the `(bc, .N)` product hemisphere zeta equals
`singleSphereHemisphereZeta`. -/
theorem gjmsProductHemisphereZeta_p_zero_N {d k : ℕ} (hdim : 2 * k < d) (bc : HemisphereBC)
    (s : ℂ) :
    gjmsProductHemisphereZeta d 0 k bc .N s = singleSphereHemisphereZeta d k bc s := by
  rw [gjmsProductHemisphereZeta_def, singleSphereHemisphereZeta_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [factorB1Zeta_def, factorB2Zeta_eq_reversal d 0 bc .N
      (by simpa using shift_pos_productShift₃ (by simpa using hdim : 2 * k < d + 0) bc .N m),
    pow_zero, one_mul, Nat.add_zero,
    show (productShift₁ d 0 bc .N : ℂ) + gjmsShift k m =
      ((conformalShift d bc - 1 / 2 : ℝ) : ℂ) + gjmsShift k m by
      rw [productShift₁_def, conformalShift_N]; push_cast; ring,
    show (productShift₃ d 0 bc .N : ℂ) + gjmsShift k m =
      ((conformalShift d bc + 1 / 2 : ℝ) : ℂ) + gjmsShift k m by
      rw [productShift₃_eq_add_dual, HemisphereBC.dual_N, conformalShift_D]; push_cast; ring,
    add_comm]

/-- On `S^d × S⁰` (`2 * k < d`), the `(bc, .D)` product hemisphere zeta equals
`singleSphereHemisphereZeta`. -/
theorem gjmsProductHemisphereZeta_p_zero_D {d k : ℕ} (hdim : 2 * k < d) (bc : HemisphereBC)
    (s : ℂ) :
    gjmsProductHemisphereZeta d 0 k bc .D s = singleSphereHemisphereZeta d k bc s := by
  rw [gjmsProductHemisphereZeta_def, singleSphereHemisphereZeta_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [factorB1Zeta_def, factorB2Zeta_eq_reversal d 0 bc .D
      (by simpa using shift_pos_productShift₃ (by simpa using hdim : 2 * k < d + 0) bc .D m),
    pow_zero, one_mul, Nat.add_zero,
    show (productShift₁ d 0 bc .D : ℂ) + gjmsShift k m =
      ((conformalShift d bc + 1 / 2 : ℝ) : ℂ) + gjmsShift k m by
      rw [productShift₁_def, conformalShift_D]; push_cast; ring,
    show (productShift₃ d 0 bc .D : ℂ) + gjmsShift k m =
      ((conformalShift d bc - 1 / 2 : ℝ) : ℂ) + gjmsShift k m by
      rw [productShift₃_eq_add_dual, HemisphereBC.dual_D, conformalShift_N]; push_cast; ring]

/-- Setting `p = 0` (`2 * k < d`) gives twice `singleSphereZeta d k s` due to `S⁰`. -/
theorem gjmsProductZeta_p_zero {d k : ℕ} (hdim : 2 * k < d) (s : ℂ) :
    gjmsProductZeta d 0 k s = 2 * singleSphereZeta d k s := by
  rw [gjmsProductZeta_eq_mul_singleSphereZeta (by simpa using hdim : 2 * k < d + 0),
    pow_zero, Nat.add_zero]; ring
/-- Setting `p = 0` (`Odd d`, `2 * k < d`) doubles `singleSphereNegLogDet d k`. -/
theorem productNegLogDet_p_zero {d k : ℕ} (hd : Odd d) (hdim : 2 * k < d) :
    productNegLogDet d 0 k = 2 * singleSphereNegLogDet d k ∧ gjmsProductZeta d 0 k 0 = 0 := by
  have h := productNegLogDet_eq_mul_singleSphereNegLogDet hd.pos
    (by simpa using hd : Odd (d + 0)) (by simpa using hdim : 2 * k < d + 0)
  rw [pow_zero, Nat.add_zero] at h
  exact ⟨by linear_combination h.1, h.2.2⟩
/-- Single-sphere spectral zeta via `(N, N) + (D, N)` on `S^d × S⁰` (`2 * k < d`, `C = -1/2`). -/
theorem singleSphereZeta_eq_NN_add_DN {d k : ℕ} (hdim : 2 * k < d) (s : ℂ) :
    gjmsProductHemisphereZeta d 0 k .N .N s + gjmsProductHemisphereZeta d 0 k .D .N s =
      singleSphereZeta d k s := by
  rw [gjmsProductHemisphereZeta_p_zero_N hdim, gjmsProductHemisphereZeta_p_zero_N hdim,
    singleSphereZeta_def]
/-- Single-sphere spectral zeta via `(D, D) + (N, D)` on `S^d × S⁰` (`2 * k < d`, `C = +1/2`). -/
theorem singleSphereZeta_eq_DD_add_ND {d k : ℕ} (hdim : 2 * k < d) (s : ℂ) :
    gjmsProductHemisphereZeta d 0 k .D .D s + gjmsProductHemisphereZeta d 0 k .N .D s =
      singleSphereZeta d k s := by
  rw [gjmsProductHemisphereZeta_p_zero_D hdim, gjmsProductHemisphereZeta_p_zero_D hdim,
    singleSphereZeta_def, add_comm]

/-! ### 3. Section 3 (`P₂`, `d = 5`, `d = 3` Hemisphere Anomalies, and Signature Reversal) -/

/-- For `k = 1`, Branson's linear eigenvalue reduces to `(B + C) * (B - C)`. -/
theorem bransonLinearEigenvalue_one (B C : ℝ) :
    bransonLinearEigenvalue 1 B C = (B + C) * (B - C) := by rw [bransonLinearEigenvalue_def]; simp

/-- Bridge between `mixedConformalLaplacian` and `bransonLinearEigenvalue 1` on `S^q × S^p`. -/
theorem mixedConformalLaplacian_prod_eigenfunction_eq_bransonLinearEigenvalue
    {q p ℓ₁ ℓ₂ : ℕ} (hqp : q + p ≠ 1)
    {Y₁ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1, ℝ)}
    (hY₁ : Y₁ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (q + 1)) ℓ₁)
    {Y₂ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1, ℝ)}
    (hY₂ : Y₂ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (p + 1)) ℓ₂)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1) :
    mixedConformalLaplacian q p (fun w ↦ Y₁ w.1 * Y₂ w.2) z =
      bransonLinearEigenvalue 1 (conformalHalfOpEigenvalue q ℓ₁)
        (conformalHalfOpEigenvalue p ℓ₂) * (Y₁ z.1 * Y₂ z.2) := by
  rw [mixedConformalLaplacian_prod_eigenfunction hqp hY₁ hY₂ z, bransonLinearEigenvalue_one]

/-- Swapping `S^q × S^p` to `S^p × S^q` negates `mixedConformalLaplacian` and matches
`bransonLinearEigenvalue_swap` for `k = 1`. -/
theorem mixedConformalLaplacian_swap_prod_eigenfunction {q p ℓ₁ ℓ₂ : ℕ} (hqp : q + p ≠ 1)
    {Y₁ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1, ℝ)}
    (hY₁ : Y₁ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (q + 1)) ℓ₁)
    {Y₂ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1, ℝ)}
    (hY₂ : Y₂ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (p + 1)) ℓ₂)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1) :
    mixedConformalLaplacian p q (fun w ↦ Y₁ w.2 * Y₂ w.1) (z.2, z.1) =
      (-1 : ℝ) ^ 1 * bransonLinearEigenvalue 1 (conformalHalfOpEigenvalue q ℓ₁)
        (conformalHalfOpEigenvalue p ℓ₂) * (Y₁ z.1 * Y₂ z.2) := by
  rw [mixedConformalLaplacian_swap q p (fun w ↦ Y₁ w.1 * Y₂ w.2) z,
    mixedConformalLaplacian_prod_eigenfunction_eq_bransonLinearEigenvalue hqp hY₁ hY₂ z]; ring

/-- Explicit `P₂` (`k = 1`) spectral zeta formula on `S^q × S^p`
(`p < q`, `Odd (q + p)`, `2 < q + p`). -/
theorem p2ProductZeta_eq {q p : ℕ} (hpq : p < q) (hd : Odd (q + p)) (hdim : 2 < q + p)
    (s : ℂ) :
    gjmsProductZeta q p 1 s = (1 + (-1 : ℂ) ^ p) *
        (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2 + 1) s +
          BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2 - 1) s +
          2 * BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2) s) ∧
      0 < productShift₂ q p .N .N ∧ gjmsProductZeta q p 1 0 = 0 := by
  refine ⟨?_, productShift₂_NN_pos hpq, gjmsProductZeta_zero hd (by simpa using hdim)⟩
  rw [gjmsProductZeta_eq_mul_singleSphereZeta (by simpa using hdim), singleSphereZeta_eq_sum,
    Fin.sum_univ_one, show gjmsShift 1 0 = 0 by rw [gjmsShift_def]; norm_num]
  push_cast; simp only [add_zero]; ring

/-- Explicit `-log det P₂` on `S^q × S^p` (`p < q`, `Odd (q + p)`, `2 < q + p`, `Even p`)
matching eq. `(sph)`. -/
theorem p2ProductNegLogDet_of_even_p {q p : ℕ} (hpq : p < q) (hd : Odd (q + p))
    (hdim : 2 < q + p) (hp : Even p) :
    productNegLogDet q p 1 = 2 * singleSphereNegLogDet (q + p) 1 ∧
      productNegLogDet q p 1 = 2 * (deriv (BarnesZeta.barnesZeta
            (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2 + 1)) 0 +
          deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
            ((q + p : ℂ) / 2 - 1)) 0 + 2 * deriv (BarnesZeta.barnesZeta
            (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2)) 0) ∧
      0 < productShift₂ q p .N .N ∧ gjmsProductZeta q p 1 0 = 0 := by
  have hfac := productNegLogDet_eq_mul_singleSphereNegLogDet hpq hd
    (by simpa using hdim : 2 * 1 < q + p)
  refine ⟨by rw [hfac.1, hp.neg_one_pow]; norm_num, ?_, hfac.2.1, hfac.2.2⟩
  let Z := BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
  have hdimR : (2 : ℝ) < q + p := by exact_mod_cast hdim
  rw [productNegLogDet_def, show gjmsProductZeta q p 1 = fun s ↦
      2 * (Z ((q + p : ℂ) / 2 + 1) s + Z ((q + p : ℂ) / 2 - 1) s + 2 * Z ((q + p : ℂ) / 2) s) from
    funext fun s ↦ by
      dsimp only [Z]; rw [(p2ProductZeta_eq hpq hd hdim s).1, hp.neg_one_pow]; norm_num,
    (((hasDerivAt_unitZeta0 (by simp; linarith)).fun_add
      (hasDerivAt_unitZeta0 (by simp; linarith))).fun_add
      ((hasDerivAt_unitZeta0 (by simp; linarith)).const_mul 2)).const_mul 2 |>.deriv]

/-- For `p < q`, `Odd (q + p)`, `2 < q + p`, and `Odd p`, `-log det P₂` on `S^q × S^p` vanishes. -/
theorem p2ProductNegLogDet_of_odd_p {q p : ℕ} (hpq : p < q) (hd : Odd (q + p))
    (hdim : 2 < q + p) (hp : Odd p) :
    productNegLogDet q p 1 = 0 ∧ 0 < productShift₂ q p .N .N ∧ gjmsProductZeta q p 1 0 = 0 := by
  have hfac := productNegLogDet_eq_mul_singleSphereNegLogDet hpq hd
    (by simpa using hdim : 2 * 1 < q + p)
  exact ⟨by rw [hfac.1, hp.neg_one_pow]; norm_num, hfac.2.1, hfac.2.2⟩

/-- For `d = 5`, the `P₂` determinant on `S⁵ × S⁰` equals that on `S³ × S²`. -/
theorem p2_S5_S0_eq_S3_S2 (c : ℝ) :
    productNegLogDet 5 0 1 = productNegLogDet 3 2 1 ∧
      signatureReversedProductNegLogDet c 5 0 1 = signatureReversedProductNegLogDet c 3 2 1 := by
  have h1 : productNegLogDet 5 0 1 = productNegLogDet 3 2 1 := by
    rw [(p2ProductNegLogDet_of_even_p (by decide) (by decide) (by decide) (by decide : Even 0)).1,
      (p2ProductNegLogDet_of_even_p (by decide) (by decide) (by decide) (by decide : Even 2)).1]
  rw [signatureReversedProductNegLogDet_of_le c (by decide : 0 ≤ 5),
    signatureReversedProductNegLogDet_of_le c (by decide : 2 ≤ 3)]
  exact ⟨h1, h1⟩
/-- For `d = 5`, the `P₂` determinant on `S⁴ × S¹` vanishes. -/
theorem p2_S4_S1_eq_zero (c : ℝ) :
    productNegLogDet 4 1 1 = 0 ∧ signatureReversedProductNegLogDet c 4 1 1 = 0 := by
  have h1 : productNegLogDet 4 1 1 = 0 :=
    (p2ProductNegLogDet_of_odd_p (by decide) (by decide) (by decide) odd_one).1
  rw [signatureReversedProductNegLogDet_of_le c (by decide : 1 ≤ 4)]
  exact ⟨h1, h1⟩

private lemma complexHurwitzZeta_one_half {s : ℂ} (hs : s ≠ 1) :
    HurwitzZeta.complexHurwitzZeta s (1 / 2) = ((2 : ℂ) ^ s - 1) * riemannZeta s := by
  have hLHS : AnalyticOnNhd ℂ (fun z : ℂ ↦ HurwitzZeta.complexHurwitzZeta z (1 / 2))
      {(1 : ℂ)}ᶜ :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦
      (HurwitzZeta.differentiableAt_complexHurwitzZeta_of_re_pos (by norm_num)
        hz).differentiableWithinAt)
      isOpen_compl_singleton
  have hRHS : AnalyticOnNhd ℂ (fun z : ℂ ↦ ((2 : ℂ) ^ z - 1) * riemannZeta z) {(1 : ℂ)}ᶜ :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦
      (((differentiableAt_id.const_cpow (Or.inl two_ne_zero)).sub_const 1).mul
        (differentiableAt_riemannZeta hz)).differentiableWithinAt)
      isOpen_compl_singleton
  have hconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have hev : (fun z : ℂ ↦ HurwitzZeta.complexHurwitzZeta z (1 / 2)) =ᶠ[𝓝 (2 : ℂ)]
      fun z : ℂ ↦ ((2 : ℂ) ^ z - 1) * riemannZeta z := by
    filter_upwards [Metric.ball_mem_nhds (2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    have hre : 1 < z.re := by
      have h := abs_lt.mp <| (Complex.abs_re_le_norm (z - 2)).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      rw [sub_re, re_ofNat] at h; linarith
    have hZ : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) ^ (-z)) (riemannZeta z) := by
      rw [← HurwitzZeta.complexHurwitzZeta_one_right z]
      exact HurwitzZeta.hasSum_complexHurwitzZeta_of_one_lt_re hre 1
    have hH : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1 / 2) ^ (-z))
        (HurwitzZeta.complexHurwitzZeta z (1 / 2)) :=
      HurwitzZeta.hasSum_complexHurwitzZeta_of_one_lt_re hre (1 / 2)
    have heven : HasSum (fun k : ℕ ↦ (((2 * k : ℕ) : ℂ) + 1) ^ (-z))
        ((2 : ℂ) ^ (-z) * HurwitzZeta.complexHurwitzZeta z (1 / 2)) := by
      refine (hH.mul_left ((2 : ℂ) ^ (-z))).congr_fun fun k ↦ ?_
      have h1 : (((2 * k : ℕ) : ℂ) + 1) = ((2 : ℝ) : ℂ) * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
      push_cast; rfl
    have hodd : HasSum (fun k : ℕ ↦ (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-z))
        ((2 : ℂ) ^ (-z) * riemannZeta z) := by
      refine (hZ.mul_left ((2 : ℂ) ^ (-z))).congr_fun fun k ↦ ?_
      have h1 : (((2 * k + 1 : ℕ) : ℂ) + 1) = ((2 : ℝ) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
      push_cast; rfl
    have hsum : riemannZeta z =
        (2 : ℂ) ^ (-z) * HurwitzZeta.complexHurwitzZeta z (1 / 2) +
          (2 : ℂ) ^ (-z) * riemannZeta z := by
      have h := (tsum_even_add_odd (f := fun n : ℕ ↦ ((n : ℂ) + 1) ^ (-z))
        heven.summable hodd.summable).symm
      rwa [hZ.tsum_eq, heven.tsum_eq, hodd.tsum_eq] at h
    have h2 : (2 : ℂ) ^ z * (2 : ℂ) ^ (-z) = 1 := by
      rw [← Complex.cpow_add _ _ two_ne_zero, add_neg_cancel, Complex.cpow_zero]
    have hmul := congrArg (fun w : ℂ ↦ (2 : ℂ) ^ z * w) hsum
    rw [mul_add, ← mul_assoc, ← mul_assoc, h2, one_mul, one_mul] at hmul
    linear_combination -hmul
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS hconn (by norm_num) hev hs

private lemma barnesZeta_finThree_eq {a s : ℂ} (ha : 0 < a.re)
    (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    BarnesZeta.barnesZeta (fun _ : Fin 3 ↦ (1 : ℝ)) a s =
      ((1 - a) * (2 - a) / 2) * HurwitzZeta.complexHurwitzZeta s a +
        ((3 - 2 * a) / 2) * HurwitzZeta.complexHurwitzZeta (s - 1) a +
        (1 / 2) * HurwitzZeta.complexHurwitzZeta (s - 2) a := by
  rw [BarnesZeta.barnesZeta_unit_eq_sum_complexHurwitzZeta 2 ha hs]
  have hP : (∏ m ∈ Finset.range 2, (Polynomial.X + Polynomial.C ((m + 1 : ℂ) - a))) =
      Polynomial.C ((1 - a) * (2 - a)) + Polynomial.C (3 - 2 * a) * Polynomial.X +
        Polynomial.X ^ 2 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, map_sub, map_add, map_mul, map_one,
      map_ofNat]
    ring
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero,
    sub_zero, Nat.cast_one, Nat.cast_ofNat, Nat.factorial_two, hP]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_X_pow]
  norm_num

private lemma barnesZeta_finThree_zero_half :
    BarnesZeta.barnesZeta (fun _ : Fin 3 ↦ (1 : ℝ)) (1 / 2) 0 = 1 / 24 := by
  rw [barnesZeta_finThree_eq (by norm_num) hs_zero, zero_sub, zero_sub]
  have h0 : HurwitzZeta.complexHurwitzZeta 0 (1 / 2) = 0 := by
    rw [HurwitzZeta.complexHurwitzZeta_zero_left]; norm_num
  have h1 : HurwitzZeta.complexHurwitzZeta (-1) (1 / 2) = 1 / 24 := by
    rw [show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num, HurwitzZeta.complexHurwitzZeta_neg_nat,
      Polynomial.bernoulli_def]
    simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two]
    norm_num
  have h2 : HurwitzZeta.complexHurwitzZeta (-2) (1 / 2) = 0 := by
    rw [complexHurwitzZeta_one_half (by norm_num),
      show riemannZeta (-2) = 0 by simpa using riemannZeta_neg_two_mul_nat_add_one 0, mul_zero]
  rw [h0, h1, h2]
  norm_num

private lemma barnesZeta_finThree_zero_five_halves :
    BarnesZeta.barnesZeta (fun _ : Fin 3 ↦ (1 : ℝ)) (5 / 2) 0 = -1 / 24 := by
  have hr := BarnesZeta.barnesZeta_zero_odd_reflection_ones (by decide : Odd 3)
    (a := (1 / 2 : ℂ)) (by norm_num) (by norm_num)
  rw [show ((3 : ℕ) : ℂ) - 1 / 2 = 5 / 2 by norm_num, barnesZeta_finThree_zero_half] at hr
  rw [hr]; norm_num

private lemma barnesZeta_finThree_half_combo {s : ℂ} (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    BarnesZeta.barnesZeta (fun _ : Fin 3 ↦ (1 : ℝ)) (1 / 2) s +
      2 * BarnesZeta.barnesZeta (fun _ : Fin 3 ↦ (1 : ℝ)) (3 / 2) s +
      BarnesZeta.barnesZeta (fun _ : Fin 3 ↦ (1 : ℝ)) (5 / 2) s =
    2 * ((2 : ℂ) ^ (s - 2) - 1) * riemannZeta (s - 2) +
      (1 / 2 : ℂ) * ((2 : ℂ) ^ s - 1) * riemannZeta s := by
  have hne1 : ∀ n : ℕ, (n : ℂ) + 1 / 2 ≠ 0 := fun n h ↦ by
    have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne3 : ∀ n : ℕ, (n : ℂ) + 3 / 2 ≠ 0 := fun n h ↦ by
    have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h5_eq : ∀ z : ℂ, HurwitzZeta.complexHurwitzZeta z (5 / 2) =
      HurwitzZeta.complexHurwitzZeta z (1 / 2) - (1 / 2 : ℂ) ^ (-z) - (3 / 2 : ℂ) ^ (-z) := by
    intro z
    rw [show (5 / 2 : ℂ) = 3 / 2 + 1 by norm_num, HurwitzZeta.complexHurwitzZeta_add_one hne3,
      show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, HurwitzZeta.complexHurwitzZeta_add_one hne1]
  have h3_eq : ∀ z : ℂ, HurwitzZeta.complexHurwitzZeta z (3 / 2) =
      HurwitzZeta.complexHurwitzZeta z (1 / 2) - (1 / 2 : ℂ) ^ (-z) := by
    intro z
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, HurwitzZeta.complexHurwitzZeta_add_one hne1]
  have hp1 : ∀ a : ℂ, a ≠ 0 → a ^ (-(s - 1)) = a * a ^ (-s) := fun a ha ↦ by
    rw [show -(s - 1) = (1 : ℂ) + (-s) by ring, Complex.cpow_add _ _ ha, Complex.cpow_one]
  have hp2 : ∀ a : ℂ, a ≠ 0 → a ^ (-(s - 2)) = a ^ 2 * a ^ (-s) := fun a ha ↦ by
    rw [show -(s - 2) = ((2 : ℕ) : ℂ) + (-s) by push_cast; ring, Complex.cpow_add _ _ ha,
      Complex.cpow_natCast]
  have hs0 : s ≠ 1 := by simpa using hs 1 le_rfl
  have hs2 : s - 2 ≠ 1 := fun h ↦ hs 3 (by decide) (by push_cast; linear_combination h)
  rw [barnesZeta_finThree_eq (by norm_num) hs, barnesZeta_finThree_eq (by norm_num) hs,
    barnesZeta_finThree_eq (by norm_num) hs]
  simp only [h5_eq, h3_eq, hp1 (1 / 2) (by norm_num), hp2 (1 / 2) (by norm_num),
    hp1 (3 / 2) (by norm_num), hp2 (3 / 2) (by norm_num)]
  rw [complexHurwitzZeta_one_half hs0, complexHurwitzZeta_one_half hs2]
  ring

private lemma bz3_mid : BarnesZeta.barnesZeta (fun _ : Fin 3 ↦ (1 : ℝ)) (3 / 2) 0 = 0 := by
  simpa using BarnesZeta.barnesZeta_zero_odd_midpoint_ones (by decide : Odd 3)
/-- On `S³ × S⁰`, the `(N, N)` hemisphere conformal anomaly at `s = 0` is `+1 / 24 ≠ 0`. -/
theorem gjmsProductHemisphereZeta_three_zero_N_N :
    gjmsProductHemisphereZeta 3 0 1 .N .N 0 = 1 / 24 := by
  rw [gjmsProductHemisphereZeta_def, Fin.sum_univ_one, gjmsShift_def, factorB1Zeta_def,
    factorB2Zeta_eq_reversal 3 0 .N .N (by simp)]
  simp only [Fin.val_zero, Nat.cast_one, sub_self, neg_zero, CharP.cast_eq_zero, mul_zero,
    add_zero, productShift₁_N_N, productShift₃_N_N, pow_zero, one_mul, Nat.add_zero]
  norm_num [barnesZeta_finThree_zero_half, bz3_mid]
/-- On `S³ × S⁰`, the `(D, D)` hemisphere conformal anomaly at `s = 0` is `-1 / 24 ≠ 0`. -/
theorem gjmsProductHemisphereZeta_three_zero_D_D :
    gjmsProductHemisphereZeta 3 0 1 .D .D 0 = -1 / 24 := by
  rw [gjmsProductHemisphereZeta_def, Fin.sum_univ_one, gjmsShift_def, factorB1Zeta_def,
    factorB2Zeta_eq_reversal 3 0 .D .D (by simp)]
  simp only [Fin.val_zero, Nat.cast_one, sub_self, neg_zero, CharP.cast_eq_zero, mul_zero,
    add_zero, productShift₁_D_D, productShift₃_D_D, pow_zero, one_mul, Nat.add_zero]
  norm_num [barnesZeta_finThree_zero_five_halves, bz3_mid]
/-- On `S³`, `.N` and `.D` hemisphere conformal anomalies at `s = 0` are `±1 / 24`. -/
theorem singleSphereHemisphereZeta_three_one_anomalies :
    singleSphereHemisphereZeta 3 1 .N 0 = 1 / 24 ∧
      singleSphereHemisphereZeta 3 1 .D 0 = -1 / 24 ∧
      singleSphereHemisphereZeta 3 1 .N 0 ≠ 0 ∧
      singleSphereHemisphereZeta 3 1 .D 0 = -singleSphereHemisphereZeta 3 1 .N 0 := by
  rw [← gjmsProductHemisphereZeta_p_zero_N (by decide : 2 * 1 < 3) .N 0,
    ← gjmsProductHemisphereZeta_p_zero_D (by decide : 2 * 1 < 3) .D 0,
    gjmsProductHemisphereZeta_three_zero_N_N, gjmsProductHemisphereZeta_three_zero_D_D]
  norm_num

/-- Swapping `(B, C)` to `(C, B)` multiplies `bransonLinearEigenvalue k B C` by `(-1)^k`. -/
theorem bransonLinearEigenvalue_swap (k : ℕ) (B C : ℝ) :
    bransonLinearEigenvalue k C B = (-1 : ℝ) ^ k * bransonLinearEigenvalue k B C := by
  rw [bransonLinearEigenvalue_eq_prod_gjmsShift, bransonLinearEigenvalue_eq_prod_gjmsShift,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have h2 : ∏ m : Fin k, (C - B + gjmsShift k m) =
      (-1 : ℝ) ^ k * ∏ m : Fin k, (B - C + gjmsShift k m) := by
    rw [(Fintype.prod_equiv Fin.revPerm (fun m ↦ C - B + gjmsShift k (Fin.rev m))
        (fun m ↦ C - B + gjmsShift k m) fun _ ↦ rfl).symm,
      Finset.prod_congr rfl (fun m _ ↦ show C - B + gjmsShift k (Fin.rev m) =
        -(B - C + gjmsShift k m) from by rw [gjmsShift_rev]; ring),
      Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  rw [show ∏ m : Fin k, (C + B + gjmsShift k m) = ∏ m : Fin k, (B + C + gjmsShift k m) from
    Finset.prod_congr rfl fun _ _ ↦ by ring, h2]; ring

/-- Derivative at `0` of a phase-rescaled spectral zeta function `s ↦ exp (c * I * s) * ζ s`. -/
theorem deriv_phase_mul_eq (c : ℂ) {ζ : ℂ → ℂ} (hζ : DifferentiableAt ℂ ζ 0) :
    deriv (fun s : ℂ ↦ Complex.exp (c * Complex.I * s) * ζ s) 0 =
      deriv ζ 0 + c * Complex.I * ζ 0 := by
  have hexp : HasDerivAt (fun s : ℂ ↦ Complex.exp (c * Complex.I * s))
      (Complex.exp (c * Complex.I * 0) * (c * Complex.I)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (c * Complex.I)).cexp
  rw [(hexp.fun_mul hζ.hasDerivAt).deriv]; simp [mul_zero, Complex.exp_zero]; ring
/-- Signature-reversal invariance: for `c ≠ 0`, `deriv (exp (c * I * s) * ζ s) 0 = deriv ζ 0`
holds if and only if the conformal anomaly `ζ 0` vanishes. -/
theorem deriv_phase_mul_eq_iff {c : ℂ} (hc : c ≠ 0) {ζ : ℂ → ℂ}
    (hζ : DifferentiableAt ℂ ζ 0) :
    deriv (fun s : ℂ ↦ Complex.exp (c * Complex.I * s) * ζ s) 0 = deriv ζ 0 ↔ ζ 0 = 0 := by
  rw [deriv_phase_mul_eq c hζ]
  exact ⟨fun h ↦ (mul_eq_zero.mp (by linear_combination h : c * Complex.I * ζ 0 = 0)).resolve_left
    (mul_ne_zero hc Complex.I_ne_zero), fun h0 ↦ by simp [h0]⟩
/-- When a real phase `c ≠ 0` acts on a real, nonzero conformal anomaly `ζ 0 ≠ 0`, the effective
action acquires an imaginary shift `c * (ζ 0).re ≠ 0`. -/
theorem deriv_phase_mul_im_of_real {c : ℝ} (hc : c ≠ 0) {ζ : ℂ → ℂ}
    (hζ : DifferentiableAt ℂ ζ 0) (him : (ζ 0).im = 0) (hne : ζ 0 ≠ 0) :
    (deriv (fun s : ℂ ↦ Complex.exp ((c : ℂ) * Complex.I * s) * ζ s) 0).im =
        (deriv ζ 0).im + c * (ζ 0).re ∧
      (deriv (fun s : ℂ ↦ Complex.exp ((c : ℂ) * Complex.I * s) * ζ s) 0).im ≠
        (deriv ζ 0).im := by
  rw [deriv_phase_mul_eq (c : ℂ) hζ]
  have him_eq : (deriv ζ 0 + (c : ℂ) * Complex.I * ζ 0).im = (deriv ζ 0).im + c * (ζ 0).re := by
    simp [add_im, mul_im, him]
  exact ⟨him_eq, him_eq ▸ ne_of_apply_ne (fun x ↦ x - (deriv ζ 0).im) (by
    simpa [sub_self] using mul_ne_zero hc fun h0 ↦ hne (Complex.ext h0 him))⟩
/-- In odd total dimension `q + p` (`2 * k < q + p`), a phase rescaling `exp (c * I * s)` leaves
`deriv (gjmsProductZeta q p k) 0` invariant by conformal anomaly vanishing. -/
theorem deriv_phase_mul_gjmsProductZeta_eq (c : ℂ) {q p k : ℕ} (hd : Odd (q + p))
    (hdim : 2 * k < q + p) :
    deriv (fun s : ℂ ↦ Complex.exp (c * Complex.I * s) * gjmsProductZeta q p k s) 0 =
      productNegLogDet q p k := by
  rw [productNegLogDet_def, deriv_phase_mul_eq c (differentiableAt_gjmsProductZeta_zero hdim),
    gjmsProductZeta_zero hd hdim, mul_zero, add_zero]

/-! ### 4. Section 4 (`P₄`, `k = 2`, and Equation `(bcs3)`) -/

/-- For `k = 2`, Branson's linear factorization gives the Paneitz operator `P₄`. -/
theorem bransonLinearEigenvalue_two (B C : ℝ) :
    bransonLinearEigenvalue 2 B C = (B + C + 1) * (B - C - 1) * (B + C - 1) * (B - C + 1) := by
  rw [bransonLinearEigenvalue_def]; simp [show ¬ Odd 2 by decide]; ring

private lemma gjmsShift_two_zero : gjmsShift 2 0 = -1 := by rw [gjmsShift_def]; norm_num
private lemma gjmsShift_two_one : gjmsShift 2 1 = 1 := by rw [gjmsShift_def]; norm_num
private lemma p4_hemisphere_hasDerivAt {q p : ℕ} (hdim : 4 < q + p) (bc₁ bc₂ : HemisphereBC) :
    HasDerivAt (gjmsProductHemisphereZeta q p 2 bc₁ bc₂)
      (deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
          ((productShift₁ q p bc₁ bc₂ : ℂ) - 1)) 0 +
        deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
          ((productShift₁ q p bc₁ bc₂ : ℂ) + 1)) 0 + (-1 : ℂ) ^ p *
        (deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
            ((productShift₃ q p bc₁ bc₂ : ℂ) - 1)) 0 +
          deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
            ((productShift₃ q p bc₁ bc₂ : ℂ) + 1)) 0)) 0 := by
  let Z := BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
  let a₁ : ℂ := productShift₁ q p bc₁ bc₂; let a₃ : ℂ := productShift₃ q p bc₁ bc₂
  have p₁ := shift_pos_productShift₁ (by omega : 2 * 2 < q + p) bc₁ bc₂
  have p₃ := shift_pos_productShift₃ (by omega : 2 * 2 < q + p) bc₁ bc₂
  rw [show gjmsProductHemisphereZeta q p 2 bc₁ bc₂ =
      fun s ↦ (Z (a₁ - 1) s + Z (a₁ + 1) s) + (-1 : ℂ) ^ p * (Z (a₃ - 1) s + Z (a₃ + 1) s) by
    ext s; rw [gjmsProductHemisphereZeta_def, Fin.sum_univ_two, factorB1Zeta_def,
      factorB1Zeta_def, factorB2Zeta_eq_reversal q p bc₁ bc₂ (by simpa using p₃ 0),
      factorB2Zeta_eq_reversal q p bc₁ bc₂ (by simpa using p₃ 1),
      gjmsShift_two_zero, gjmsShift_two_one]
    simp only [ofReal_neg, ofReal_one, ← sub_eq_add_neg]; ring]
  exact ((hasDerivAt_unitZeta0 (by simpa [a₁, gjmsShift_two_zero] using p₁ 0)).fun_add
      (hasDerivAt_unitZeta0 (by simpa [a₁, gjmsShift_two_one] using p₁ 1))).fun_add
    (((hasDerivAt_unitZeta0 (by simpa [a₃, gjmsShift_two_zero] using p₃ 0)).fun_add
      (hasDerivAt_unitZeta0 (by simpa [a₃, gjmsShift_two_one] using p₃ 1))).const_mul _)

/-- `(N, N)` contribution to `-log det P₄` in eq. `(bcs3)` (`p < q`, `Odd (q + p)`, `4 < q + p`). -/
theorem p4HemisphereNegLogDet_N_N {q p : ℕ} (hpq : p < q) (hd : Odd (q + p))
    (hdim : 4 < q + p) :
    deriv (gjmsProductHemisphereZeta q p 2 .N .N) 0 =
      deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2 - 2)) 0 +
        deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2)) 0 +
        (-1 : ℂ) ^ p * (deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
            ((q + p : ℂ) / 2 - 1)) 0 + deriv (BarnesZeta.barnesZeta
            (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2 + 1)) 0) ∧
      0 < productShift₂ q p .N .N ∧ gjmsProductZeta q p 2 0 = 0 := by
  refine ⟨?_, productShift₂_NN_pos hpq, gjmsProductZeta_zero hd (by omega)⟩
  rw [(p4_hemisphere_hasDerivAt hdim .N .N).deriv, productShift₁_N_N, productShift₃_N_N]
  simp only [ofReal_sub, ofReal_add, ofReal_div, ofReal_natCast, ofReal_one, ofReal_ofNat,
    sub_sub, sub_add_cancel]; norm_num
/-- `(D, N)` contribution to `-log det P₄` in eq. `(bcs3)` (`p < q`, `Odd (q + p)`, `4 < q + p`). -/
theorem p4HemisphereNegLogDet_D_N {q p : ℕ} (hpq : p < q) (hd : Odd (q + p))
    (hdim : 4 < q + p) :
    deriv (gjmsProductHemisphereZeta q p 2 .D .N) 0 =
      deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2 - 1)) 0 +
        deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2 + 1)) 0 +
        (-1 : ℂ) ^ p * (deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
            ((q + p : ℂ) / 2)) 0 + deriv (BarnesZeta.barnesZeta
            (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2 + 2)) 0) ∧
      0 < productShift₂ q p .N .N ∧ gjmsProductZeta q p 2 0 = 0 := by
  refine ⟨?_, productShift₂_NN_pos hpq, gjmsProductZeta_zero hd (by omega)⟩
  rw [(p4_hemisphere_hasDerivAt hdim .D .N).deriv, productShift₁_D_N, productShift₃_D_N]
  simp only [ofReal_add, ofReal_div, ofReal_natCast, ofReal_one, ofReal_ofNat,
    add_sub_cancel_right, add_assoc]; norm_num
/-- `(N, D)` contribution to `-log det P₄` in eq. `(bcs3)` (`p < q`, `Odd (q + p)`, `4 < q + p`). -/
theorem p4HemisphereNegLogDet_N_D {q p : ℕ} (hpq : p < q) (hd : Odd (q + p))
    (hdim : 4 < q + p) :
    deriv (gjmsProductHemisphereZeta q p 2 .N .D) 0 =
      deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2 - 1)) 0 +
        deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2 + 1)) 0 +
        (-1 : ℂ) ^ p * (deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
            ((q + p : ℂ) / 2 - 2)) 0 + deriv (BarnesZeta.barnesZeta
            (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2)) 0) ∧
      0 < productShift₂ q p .N .N ∧ gjmsProductZeta q p 2 0 = 0 := by
  refine ⟨?_, productShift₂_NN_pos hpq, gjmsProductZeta_zero hd (by omega)⟩
  rw [(p4_hemisphere_hasDerivAt hdim .N .D).deriv, productShift₁_N_D, productShift₃_N_D]
  simp only [ofReal_sub, ofReal_add, ofReal_div, ofReal_natCast, ofReal_one, ofReal_ofNat,
    sub_sub, sub_add_cancel]; norm_num
/-- `(D, D)` contribution to `-log det P₄` in eq. `(bcs3)` (`p < q`, `Odd (q + p)`, `4 < q + p`). -/
theorem p4HemisphereNegLogDet_D_D {q p : ℕ} (hpq : p < q) (hd : Odd (q + p))
    (hdim : 4 < q + p) :
    deriv (gjmsProductHemisphereZeta q p 2 .D .D) 0 =
      deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2)) 0 +
        deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2 + 2)) 0 +
        (-1 : ℂ) ^ p * (deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
            ((q + p : ℂ) / 2 - 1)) 0 + deriv (BarnesZeta.barnesZeta
            (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2 + 1)) 0) ∧
      0 < productShift₂ q p .N .N ∧ gjmsProductZeta q p 2 0 = 0 := by
  refine ⟨?_, productShift₂_NN_pos hpq, gjmsProductZeta_zero hd (by omega)⟩
  rw [(p4_hemisphere_hasDerivAt hdim .D .D).deriv, productShift₁_D_D, productShift₃_D_D]
  simp only [ofReal_add, ofReal_div, ofReal_natCast, ofReal_one, ofReal_ofNat,
    add_sub_cancel_right, add_assoc]; norm_num

/-- For `p < q`, `Odd (q + p)`, `4 < q + p`, and `Even p`, `-log det P₄` equals
`2 * singleSphereNegLogDet (q + p) 2` and admits the expanded `deriv (barnesZeta ...)` sum from
`(bcs3)`. -/
theorem p4ProductNegLogDet_of_even_p {q p : ℕ} (hpq : p < q) (hd : Odd (q + p))
    (hdim : 4 < q + p) (hp : Even p) :
    productNegLogDet q p 2 = 2 * singleSphereNegLogDet (q + p) 2 ∧
      productNegLogDet q p 2 = 2 *
        (deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ)) ((q + p : ℂ) / 2 - 2)) 0 +
          2 * deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
            ((q + p : ℂ) / 2 - 1)) 0 +
          2 * deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
            ((q + p : ℂ) / 2)) 0 +
          2 * deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
            ((q + p : ℂ) / 2 + 1)) 0 +
          deriv (BarnesZeta.barnesZeta (fun _ : Fin (q + p) ↦ (1 : ℝ))
            ((q + p : ℂ) / 2 + 2)) 0) ∧
      0 < productShift₂ q p .N .N ∧ gjmsProductZeta q p 2 0 = 0 := by
  have hfac := productNegLogDet_eq_mul_singleSphereNegLogDet hpq hd (by omega : 2 * 2 < q + p)
  refine ⟨by rw [hfac.1, hp.neg_one_pow]; norm_num, ?_, hfac.2.1, hfac.2.2⟩
  have hderiv : HasDerivAt (gjmsProductZeta q p 2)
      (∑ bc₁ : HemisphereBC, ∑ bc₂ : HemisphereBC,
        deriv (gjmsProductHemisphereZeta q p 2 bc₁ bc₂) 0) 0 := by
    rw [show gjmsProductZeta q p 2 = fun s ↦ ∑ bc₁ : HemisphereBC, ∑ bc₂ : HemisphereBC,
        gjmsProductHemisphereZeta q p 2 bc₁ bc₂ s from funext (gjmsProductZeta_def q p 2)]
    exact HasDerivAt.fun_sum fun bc₁ _ ↦ HasDerivAt.fun_sum fun bc₂ _ ↦
      (p4_hemisphere_hasDerivAt hdim bc₁ bc₂).differentiableAt.hasDerivAt
  rw [productNegLogDet_def, hderiv.deriv, univ_hemisphereBC]
  simp only [Finset.sum_insert, Finset.mem_singleton, reduceCtorEq, not_false_eq_true,
    Finset.sum_singleton, (p4HemisphereNegLogDet_N_N hpq hd hdim).1,
    (p4HemisphereNegLogDet_D_N hpq hd hdim).1, (p4HemisphereNegLogDet_N_D hpq hd hdim).1,
    (p4HemisphereNegLogDet_D_D hpq hd hdim).1, hp.neg_one_pow]; ring
/-- For `p < q`, `Odd (q + p)`, `4 < q + p`, and `Odd p`, `-log det P₄` on `S^q × S^p`
vanishes. -/
theorem p4ProductNegLogDet_of_odd_p {q p : ℕ} (hpq : p < q) (hd : Odd (q + p))
    (hdim : 4 < q + p) (hp : Odd p) :
    productNegLogDet q p 2 = 0 ∧ 0 < productShift₂ q p .N .N ∧ gjmsProductZeta q p 2 0 = 0 := by
  have hfac := productNegLogDet_eq_mul_singleSphereNegLogDet hpq hd (by omega : 2 * 2 < q + p)
  exact ⟨by rw [hfac.1, hp.neg_one_pow]; norm_num, hfac.2.1, hfac.2.2⟩

/-! ### 5. General `P_{2k}`, Even-`d` `N - D` Equator Reduction, and Non-Vacuity -/

/-- For `q < p` (`2 * k < q + p`) and nonzero phase `c ≠ 0`, signature reversal is symmetric iff
the conformal anomaly `gjmsProductZeta p q k 0` vanishes. -/
theorem signatureReversedProductNegLogDet_comm_iff_of_lt {c : ℝ} (hc : c ≠ 0) {q p k : ℕ}
    (hqp : q < p) (hdim : 2 * k < q + p) :
    signatureReversedProductNegLogDet c q p k = signatureReversedProductNegLogDet c p q k ↔
      gjmsProductZeta p q k 0 = 0 := by
  rw [signatureReversedProductNegLogDet_of_lt c hqp,
    signatureReversedProductNegLogDet_of_le c hqp.le, productNegLogDet_def]
  exact deriv_phase_mul_eq_iff (Complex.ofReal_ne_zero.mpr hc)
    (differentiableAt_gjmsProductZeta_zero (by rwa [Nat.add_comm]))

/-- Signature symmetry `signatureReversedProductNegLogDet c q p k = ... p q k` in odd total
dimension `Odd (q + p)` with `2 * k < q + p`, deduced from conformal anomaly vanishing
(`gjmsProductZeta_zero`) and `deriv_phase_mul_gjmsProductZeta_eq`. -/
theorem signatureReversedProductNegLogDet_comm (c : ℝ) {q p k : ℕ} (hd : Odd (q + p))
    (hdim : 2 * k < q + p) :
    signatureReversedProductNegLogDet c q p k = signatureReversedProductNegLogDet c p q k := by
  have hne : q ≠ p := fun h ↦ by
    subst h; rw [← two_mul] at hd; exact (Nat.not_odd_iff_even.mpr (even_two_mul q)) hd
  rcases lt_or_gt_of_ne hne with hqp | hpq
  · rw [signatureReversedProductNegLogDet_of_lt c hqp,
      signatureReversedProductNegLogDet_of_le c hqp.le,
      deriv_phase_mul_gjmsProductZeta_eq (c : ℂ) (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm])]
  · rw [signatureReversedProductNegLogDet_of_le c hpq.le,
      signatureReversedProductNegLogDet_of_lt c hpq,
      deriv_phase_mul_gjmsProductZeta_eq (c : ℂ) hd hdim]

/-- When `Odd (q + p)`, `2 * k < q + p`, and `Even (min q p)`,
`signatureReversedProductNegLogDet c q p k = 2 * singleSphereNegLogDet (q + p) k`. -/
theorem signatureReversedProductNegLogDet_of_even_min (c : ℝ) {q p k : ℕ} (hd : Odd (q + p))
    (hdim : 2 * k < q + p) (hmin : Even (min q p)) :
    signatureReversedProductNegLogDet c q p k = 2 * singleSphereNegLogDet (q + p) k := by
  have hne : q ≠ p := fun h ↦ by
    subst h; rw [← two_mul] at hd; exact (Nat.not_odd_iff_even.mpr (even_two_mul q)) hd
  rcases lt_or_gt_of_ne hne with hqp | hpq
  · have hq : Even q := by rwa [min_eq_left hqp.le] at hmin
    rw [signatureReversedProductNegLogDet_comm c hd hdim,
      signatureReversedProductNegLogDet_of_le c hqp.le,
      (productNegLogDet_eq_mul_singleSphereNegLogDet hqp (by rwa [Nat.add_comm])
        (by rwa [Nat.add_comm])).1, hq.neg_one_pow, Nat.add_comm]; norm_num
  · have hp : Even p := by rwa [min_eq_right hpq.le] at hmin
    rw [signatureReversedProductNegLogDet_of_le c hpq.le,
      (productNegLogDet_eq_mul_singleSphereNegLogDet hpq hd hdim).1, hp.neg_one_pow]; norm_num

/-- When `Odd (q + p)`, `2 * k < q + p`, and `Odd (min q p)`,
`signatureReversedProductNegLogDet c q p k` vanishes. -/
theorem signatureReversedProductNegLogDet_of_odd_min (c : ℝ) {q p k : ℕ} (hd : Odd (q + p))
    (hdim : 2 * k < q + p) (hmin : Odd (min q p)) :
    signatureReversedProductNegLogDet c q p k = 0 := by
  have hne : q ≠ p := fun h ↦ by
    subst h; rw [← two_mul] at hd; exact (Nat.not_odd_iff_even.mpr (even_two_mul q)) hd
  rcases lt_or_gt_of_ne hne with hqp | hpq
  · have hq : Odd q := by rwa [min_eq_left hqp.le] at hmin
    rw [signatureReversedProductNegLogDet_comm c hd hdim,
      signatureReversedProductNegLogDet_of_le c hqp.le,
      (productNegLogDet_eq_mul_singleSphereNegLogDet hqp (by rwa [Nat.add_comm])
        (by rwa [Nat.add_comm])).1, hq.neg_one_pow]; norm_num
  · have hp : Odd p := by rwa [min_eq_right hpq.le] at hmin
    rw [signatureReversedProductNegLogDet_of_le c hpq.le,
      (productNegLogDet_eq_mul_singleSphereNegLogDet hpq hd hdim).1, hp.neg_one_pow]; norm_num

/-- Main theorem for `P_{2k}` on `S^q × S^p` in odd total dimension `d = q + p > 2k`:
analyticity of both `gjmsProductZeta` and `signatureReversedProductZeta c` at `s = 0`, vanishing
conformal anomaly `ζ_{P_{2k}}(0) = 0`, signature symmetry derived from anomaly vanishing,
doubling to `2 * singleSphereNegLogDet (q + p) k` for even `min q p`, and vanishing for odd
`min q p`. -/
theorem gjmsProductDet_odd_dim (c : ℝ) {q p k : ℕ} (hk : 1 ≤ k) (hd : Odd (q + p))
    (hdim : 2 * k < q + p) :
    2 < q + p ∧ DifferentiableAt ℂ (gjmsProductZeta q p k) 0 ∧
      DifferentiableAt ℂ (signatureReversedProductZeta c q p k) 0 ∧
      gjmsProductZeta q p k 0 = 0 ∧
      signatureReversedProductNegLogDet c q p k = signatureReversedProductNegLogDet c p q k ∧
      (Even (min q p) →
        signatureReversedProductNegLogDet c q p k = 2 * singleSphereNegLogDet (q + p) k) ∧
      (Odd (min q p) → signatureReversedProductNegLogDet c q p k = 0) :=
  ⟨by omega, differentiableAt_gjmsProductZeta_zero hdim,
    differentiableAt_signatureReversedProductZeta_zero c hdim, gjmsProductZeta_zero hd hdim,
    signatureReversedProductNegLogDet_comm c hd hdim,
    signatureReversedProductNegLogDet_of_even_min c hd hdim,
    signatureReversedProductNegLogDet_of_odd_min c hd hdim⟩

/-- In dimension `d ≥ 1` (`2 * k < d`), subtracting `.N` and `.D` single-sphere hemisphere zetas
reduces via `BarnesZeta.barnesZeta_unit_succ_sub` to the `(d - 1)`-dimensional equator sum. -/
theorem singleSphereHemisphereZeta_sub_eq_equator {d k : ℕ} (hd1 : 1 ≤ d)
    (hdim : 2 * k < d) (s : ℂ) :
    singleSphereHemisphereZeta d k .N s - singleSphereHemisphereZeta d k .D s =
      ∑ m : Fin k, (BarnesZeta.barnesZeta (fun _ : Fin (d - 1) ↦ (1 : ℝ))
          (((d : ℂ) / 2 - 1) + gjmsShift k m) s + BarnesZeta.barnesZeta
          (fun _ : Fin (d - 1) ↦ (1 : ℝ)) (((d : ℂ) / 2) + gjmsShift k m) s) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd1
  rw [Nat.add_sub_cancel, singleSphereHemisphereZeta_def, singleSphereHemisphereZeta_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hp := shift_bounds_of_two_mul_lt hdim m
  let c : ℂ := ((d' + 1 : ℕ) : ℂ) / 2 + gjmsShift k m
  simp only [conformalShift_N, conformalShift_D, ofReal_add, ofReal_sub, ofReal_div,
    ofReal_natCast, ofReal_one, ofReal_ofNat]
  rw [show (((d' + 1 : ℕ) : ℂ) - 1) / 2 + 1 / 2 + gjmsShift k m = c by dsimp [c]; ring,
    show (((d' + 1 : ℕ) : ℂ) - 1) / 2 - 1 / 2 + gjmsShift k m = c - 1 by dsimp [c]; ring,
    show (((d' + 1 : ℕ) : ℂ) + 1) / 2 + 1 / 2 + gjmsShift k m = c + 1 by dsimp [c]; ring,
    show (((d' + 1 : ℕ) : ℂ) + 1) / 2 - 1 / 2 + gjmsShift k m = c - 1 + 1 by dsimp [c]; ring,
    show (((d' + 1 : ℕ) : ℂ) / 2 - 1) + gjmsShift k m = c - 1 by dsimp [c]; ring,
    show (((d' + 1 : ℕ) : ℂ) / 2) + gjmsShift k m = c by dsimp [c],
    ← BarnesZeta.barnesZeta_unit_succ_sub d'
      (by have := hp.1.1; push_cast at this; simp [c]; linarith),
    ← BarnesZeta.barnesZeta_unit_succ_sub d' (by simpa [c] using hp.2.1.1)]
  ring
/-- In even dimension `d` (`2 * k < d`), the subtracted single-sphere conformal anomaly at `s = 0`
vanishes via odd-dimensional reflection on the equator `S^{d-1}`. -/
theorem singleSphereHemisphereZeta_sub_zero {d k : ℕ} (hd : Even d) (hdim : 2 * k < d) :
    singleSphereHemisphereZeta d k .N 0 - singleSphereHemisphereZeta d k .D 0 = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hd_odd : Odd (d - 1) := by obtain ⟨t, rfl⟩ := hd; exact ⟨t - 1, by omega⟩
  rw [singleSphereHemisphereZeta_sub_eq_equator hd1 hdim]
  let Z := BarnesZeta.barnesZeta (fun _ : Fin (d - 1) ↦ (1 : ℝ))
  change ∑ m : Fin k, (Z (((d : ℂ) / 2 - 1) + gjmsShift k m) 0 +
    Z (((d : ℂ) / 2) + gjmsShift k m) 0) = 0
  rw [Finset.sum_add_distrib, (Fintype.sum_equiv Fin.revPerm
      (fun m ↦ Z (((d : ℂ) / 2) + gjmsShift k (Fin.rev m)) 0)
      (fun m ↦ Z (((d : ℂ) / 2) + gjmsShift k m) 0) fun _ ↦ rfl).symm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hdimR : 2 * (k : ℝ) + 2 ≤ d := by
    obtain ⟨t, rfl⟩ := hd; exact_mod_cast (by omega : 2 * k + 2 ≤ t + t)
  have hm := gjmsShift_mem_Icc m
  exact bz_refl_shift hd_odd (a := (d : ℝ) / 2 - 1 + gjmsShift k m) (by linarith)
    (by rw [Nat.cast_sub hd1]; linarith) (by push_cast; ring)
    (by rw [Nat.cast_sub hd1, gjmsShift_rev]; push_cast; ring)
/-- In dimension `d ≥ 1` (`2 * k < d`), the derivative at `s = 0` of `N - D` reduces to the
`(d - 1)`-dimensional equator-sphere Barnes zeta derivatives. -/
theorem deriv_singleSphereHemisphereZeta_sub_eq_equator {d k : ℕ} (hd1 : 1 ≤ d)
    (hdim : 2 * k < d) :
    deriv (fun s ↦ singleSphereHemisphereZeta d k .N s -
        singleSphereHemisphereZeta d k .D s) 0 =
      ∑ m : Fin k, (deriv (BarnesZeta.barnesZeta (fun _ : Fin (d - 1) ↦ (1 : ℝ))
          (((d : ℂ) / 2 - 1) + gjmsShift k m)) 0 + deriv (BarnesZeta.barnesZeta
          (fun _ : Fin (d - 1) ↦ (1 : ℝ)) (((d : ℂ) / 2) + gjmsShift k m)) 0) := by
  let Z := BarnesZeta.barnesZeta (fun _ : Fin (d - 1) ↦ (1 : ℝ))
  rw [show (fun s ↦ singleSphereHemisphereZeta d k .N s - singleSphereHemisphereZeta d k .D s) =
      fun s ↦ ∑ m : Fin k, (Z (((d : ℂ) / 2 - 1) + gjmsShift k m) s +
        Z (((d : ℂ) / 2) + gjmsShift k m) s) from
      funext (singleSphereHemisphereZeta_sub_eq_equator hd1 hdim)]
  exact (HasDerivAt.fun_sum fun m _ ↦
    (hasDerivAt_unitZeta0 (d := d - 1)
        (by simpa using (shift_bounds_of_two_mul_lt hdim m).1.1)).fun_add
      (hasDerivAt_unitZeta0 (d := d - 1)
        (by simpa using (shift_bounds_of_two_mul_lt hdim m).2.1.1))).deriv

/-- Exact evaluation `ζ'(-2) = -ζ(3) / (4π²)` via the Riemann zeta functional equation. -/
theorem deriv_riemannZeta_neg_two :
    deriv riemannZeta (-2) = -(riemannZeta 3) / (4 * (Real.pi : ℂ) ^ 2) := by
  have hrz : HasDerivAt riemannZeta (deriv riemannZeta (-2)) (1 - 3) := by
    rw [show (1 - 3 : ℂ) = -2 by norm_num]
    exact (differentiableAt_riemannZeta (by norm_num : (-2 : ℂ) ≠ 1)).hasDerivAt
  have hf : HasDerivAt (fun s : ℂ ↦ riemannZeta (1 - s)) (-deriv riemannZeta (-2)) 3 :=
    (hrz.comp (3 : ℂ) ((hasDerivAt_id (3 : ℂ)).const_sub 1)).congr_deriv (by ring)
  let h : ℂ → ℂ := fun s ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * riemannZeta s
  let c : ℂ → ℂ := fun s ↦ Complex.cos ((Real.pi : ℂ) * s / 2)
  have hev : (fun s : ℂ ↦ riemannZeta (1 - s)) =ᶠ[𝓝 (3 : ℂ)] fun s ↦ h s * c s := by
    filter_upwards [Metric.ball_mem_nhds (3 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    have hre := abs_lt.mp <| (Complex.abs_re_le_norm (s - 3)).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hs)
    rw [sub_re, re_ofNat] at hre
    have hs1 : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n heq ↦ by
      linarith [show s.re = -(n : ℝ) by simp [heq], Nat.cast_nonneg (α := ℝ) n]
    dsimp only [h, c]
    rw [riemannZeta_one_sub hs1 fun heq ↦ by linarith [show s.re = 1 by simp [heq]]]; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hgam : DifferentiableAt ℂ Complex.Gamma 3 :=
    Complex.differentiableAt_Gamma 3 fun m hm ↦ by
      have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hh : DifferentiableAt ℂ h 3 :=
    ((((differentiableAt_id.neg.const_cpow (Or.inl (mul_ne_zero two_ne_zero hpi))).const_mul 2).mul
      hgam).mul (differentiableAt_riemannZeta (by norm_num : (3 : ℂ) ≠ 1)))
  have h3 : (Real.pi : ℂ) * 3 / 2 = (Real.pi : ℂ) / 2 + Real.pi := by ring
  have hc : HasDerivAt c ((Real.pi : ℂ) / 2) 3 :=
    ((Complex.hasDerivAt_cos _).comp (3 : ℂ) (by
      simpa using ((hasDerivAt_id (3 : ℂ)).const_mul (Real.pi : ℂ)).div_const 2)).congr_deriv
      (by rw [h3, Complex.sin_add_pi, Complex.sin_pi_div_two]; ring)
  have hprod := hh.hasDerivAt.fun_mul hc
  rw [show c 3 = 0 by dsimp only [c]; rw [h3, Complex.cos_add_pi, Complex.cos_pi_div_two,
    neg_zero], mul_zero, zero_add] at hprod
  have heq := hev.deriv_eq.symm.trans hf.deriv; rw [hprod.deriv] at heq; dsimp only [h] at heq
  rw [show Complex.Gamma (3 : ℂ) = 2 by
      rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial 2]
      norm_num,
    show (2 * (Real.pi : ℂ)) ^ (-(3 : ℂ)) = (8 * (Real.pi : ℂ) ^ 3)⁻¹ by
      rw [Complex.cpow_neg, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      ring] at heq
  rw [← neg_neg (deriv riemannZeta (-2)), ← heq]; field_simp [hpi]; ring

/-- Closed-form formula `singleSphereNegLogDet 3 1 = 3 ζ(3)/(8π²) - (log 2)/4`. -/
theorem singleSphereNegLogDet_three_one_eq :
    singleSphereNegLogDet 3 1 =
      3 * riemannZeta 3 / (8 * (Real.pi : ℂ) ^ 2) - ((Real.log 2 / 4 : ℝ) : ℂ) := by
  have hev : singleSphereZeta 3 1 =ᶠ[𝓝 (0 : ℂ)] fun s ↦
      2 * ((2 : ℂ) ^ (s - 2) - 1) * riemannZeta (s - 2) +
        (1 / 2 : ℂ) * ((2 : ℂ) ^ s - 1) * riemannZeta s := by
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (by simp : (0 : ℂ).re < 1)] with s (hs : s.re < 1)
    rw [singleSphereZeta_eq_sum, Fin.sum_univ_one, gjmsShift_def]
    simp only [Fin.val_zero, Nat.cast_one, sub_self, neg_zero, CharP.cast_eq_zero, mul_zero,
      ofReal_zero, add_zero]
    rw [show ((3 : ℕ) : ℂ) / 2 - 1 = 1 / 2 by norm_num,
      show ((3 : ℕ) : ℂ) / 2 = 3 / 2 by norm_num, show (3 / 2 : ℂ) + 1 = 5 / 2 by norm_num]
    exact barnesZeta_finThree_half_combo fun n hn heq ↦ by
      linarith [show s.re = (n : ℝ) by simp [heq], show (1 : ℝ) ≤ n from by exact_mod_cast hn]
  have hlin : HasDerivAt (fun s : ℂ ↦ s - 2) 1 0 := (hasDerivAt_id (0 : ℂ)).sub_const 2
  have h1L : HasDerivAt (fun s : ℂ ↦ 2 * ((2 : ℂ) ^ (s - 2) - 1))
      (2 * ((2 : ℂ) ^ (-2 : ℂ) * Complex.log 2)) 0 := by
    simpa using (((hlin.const_cpow (Or.inl two_ne_zero)).sub_const 1).const_mul 2).congr_deriv
      (by simp)
  have hrz : HasDerivAt riemannZeta (deriv riemannZeta (-2)) ((0 : ℂ) - 2) := by
    rw [zero_sub]; exact (differentiableAt_riemannZeta (by norm_num : (-2 : ℂ) ≠ 1)).hasDerivAt
  have h1R : HasDerivAt (fun s : ℂ ↦ riemannZeta (s - 2)) (deriv riemannZeta (-2)) 0 :=
    (hrz.comp (0 : ℂ) hlin).congr_deriv (mul_one _)
  have h1P := h1L.fun_mul h1R
  rw [show (0 : ℂ) - 2 = -2 by norm_num, show riemannZeta (-2) = 0 by
    simpa using riemannZeta_neg_two_mul_nat_add_one 0, mul_zero, zero_add] at h1P
  have h2L : HasDerivAt (fun s : ℂ ↦ (1 / 2 : ℂ) * ((2 : ℂ) ^ s - 1))
      ((1 / 2 : ℂ) * Complex.log 2) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℂ)).const_cpow
      (Or.inl two_ne_zero)).sub_const 1).const_mul (1 / 2 : ℂ)).congr_deriv (by simp)
  have h2P := h2L.fun_mul (differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt
  simp only [Complex.cpow_zero, sub_self, mul_zero] at h2P
  rw [singleSphereNegLogDet_def, hev.deriv_eq, (h1P.fun_add h2P).deriv, deriv_riemannZeta_neg_two,
    riemannZeta_zero, show (2 : ℂ) ^ (-2 : ℂ) = 1 / 4 by
      rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      norm_num,
    show Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) from
      (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm]; push_cast; ring

private lemma sum_inv_cube_le (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (1 / ((k : ℝ) + 1) ^ 3) ≤ 4 / 3 - 1 / (3 * ((N : ℝ) + 1)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]; push_cast
    have hstep : 1 / ((N : ℝ) + 1 + 1) ^ 3 ≤
        1 / (3 * ((N : ℝ) + 1)) - 1 / (3 * ((N : ℝ) + 1 + 1)) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (N : ℝ)]
    linarith
/-- Bounds `(riemannZeta 3).im = 0` and `1 < (riemannZeta 3).re < 3 / 2`. -/
theorem riemannZeta_three_bounds :
    (riemannZeta 3).im = 0 ∧ 1 < (riemannZeta 3).re ∧ (riemannZeta 3).re < 3 / 2 := by
  let f : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ 3
  have hf_sum : Summable f := ((Real.summable_nat_rpow_inv.mpr
      (by norm_num : (1 : ℝ) < 3)).comp_injective Nat.succ_injective).congr fun n ↦ by
    dsimp [f, Function.comp]; rw [Nat.cast_succ, ← Real.rpow_natCast, one_div]; norm_num
  have hz_real : riemannZeta 3 = ((∑' n : ℕ, f n : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : (1 : ℝ) < (3 : ℂ).re),
      tsum_congr fun (n : ℕ) ↦ (show 1 / ((n : ℂ) + 1) ^ (3 : ℂ) = ((f n : ℝ) : ℂ) by
        dsimp [f]; rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
        push_cast; rfl), ← Complex.ofReal_tsum]
  have hgt : 1 < ∑' n : ℕ, f n := by
    have h2 := hf_sum.sum_le_tsum (Finset.range 2) fun n _ ↦ by dsimp [f]; positivity
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
    exact (by dsimp [f]; norm_num : (1 : ℝ) < f 0 + f 1).trans_le h2
  have hlt : ∑' n : ℕ, f n < 3 / 2 := by
    refine (Real.tsum_le_of_sum_le (fun n ↦ by dsimp [f]; positivity) fun u ↦ ?_).trans_lt
      (by norm_num : (4 / 3 : ℝ) < 3 / 2)
    obtain ⟨N, hN⟩ := u.exists_nat_subset_range
    exact ((Finset.sum_le_sum_of_subset_of_nonneg (hN.trans (Finset.range_mono (Nat.le_succ N)))
      fun _ _ _ ↦ by positivity).trans (sum_inv_cube_le N)).trans
      (by linarith [show (0 : ℝ) < 1 / (3 * ((N : ℝ) + 1)) by positivity])
  exact ⟨by rw [hz_real, ofReal_im], by rw [hz_real, ofReal_re]; exact hgt,
    by rw [hz_real, ofReal_re]; exact hlt⟩
/-- Non-vacuity on `S³`: `(singleSphereNegLogDet 3 1).re < 0` and `.im = 0`. -/
theorem singleSphereNegLogDet_three_one_lt_zero :
    (singleSphereNegLogDet 3 1).re < 0 ∧ (singleSphereNegLogDet 3 1).im = 0 := by
  obtain ⟨him, _, hlt⟩ := riemannZeta_three_bounds
  have hpi := Real.pi_gt_three; have hlog := Real.log_two_gt_d9
  have hpi2 : (72 : ℝ) < 8 * Real.pi ^ 2 := by nlinarith
  have hz : riemannZeta 3 = ((riemannZeta 3).re : ℂ) := Complex.ext rfl (by simp [him])
  rw [singleSphereNegLogDet_three_one_eq, hz]
  simp only [show 3 * (((riemannZeta 3).re : ℂ)) / (8 * (Real.pi : ℂ) ^ 2) -
      ((Real.log 2 / 4 : ℝ) : ℂ) =
      ((3 * (riemannZeta 3).re / (8 * Real.pi ^ 2) - Real.log 2 / 4 : ℝ) : ℂ) by push_cast; rfl,
    ofReal_re, ofReal_im]
  have hfrac : 3 * (riemannZeta 3).re / (8 * Real.pi ^ 2) < 1 / 16 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  exact ⟨by linarith, trivial⟩
/-- Non-vacuity: `singleSphereNegLogDet 3 1 ≠ 0`. -/
theorem singleSphereNegLogDet_three_one_ne_zero : singleSphereNegLogDet 3 1 ≠ 0 := fun h0 ↦
  lt_irrefl 0 (h0 ▸ singleSphereNegLogDet_three_one_lt_zero.1)
/-- Non-vacuity separation in dimension `d = 3`:
`signatureReversedProductNegLogDet c 3 0 1 ≠ signatureReversedProductNegLogDet c 2 1 1`. -/
theorem signatureReversedProductNegLogDet_three_zero_ne_two_one (c : ℝ) :
    signatureReversedProductNegLogDet c 3 0 1 ≠ signatureReversedProductNegLogDet c 2 1 1 := by
  rw [signatureReversedProductNegLogDet_of_even_min c (by decide) (by decide) (by decide),
    signatureReversedProductNegLogDet_of_odd_min c (by decide) (by decide) (by decide)]
  exact mul_ne_zero two_ne_zero singleSphereNegLogDet_three_one_ne_zero

private lemma coeff_bernoulliPowerSeries_pow4_le_four :
    PowerSeries.coeff 0 ((bernoulliPowerSeries ℚ) ^ 4) = 1 ∧
      PowerSeries.coeff 1 ((bernoulliPowerSeries ℚ) ^ 4) = -2 ∧
      PowerSeries.coeff 2 ((bernoulliPowerSeries ℚ) ^ 4) = 11 / 6 ∧
      PowerSeries.coeff 3 ((bernoulliPowerSeries ℚ) ^ 4) = -1 ∧
      PowerSeries.coeff 4 ((bernoulliPowerSeries ℚ) ^ 4) = 251 / 720 := by
  set B := bernoulliPowerSeries ℚ
  have hc : ∀ k, PowerSeries.coeff k B = _root_.bernoulli k / (k.factorial : ℚ) := fun k ↦ by
    simp [B, bernoulliPowerSeries]
  have hb0 : PowerSeries.coeff 0 B = 1 := by simp [hc]
  have hb1 : PowerSeries.coeff 1 B = -1 / 2 := by simp [hc, bernoulli_one]
  have hb2 : PowerSeries.coeff 2 B = 1 / 12 := by rw [hc, bernoulli_two]; norm_num [Nat.factorial]
  have hb3 : PowerSeries.coeff 3 B = 0 := by
    rw [hc, bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3)]; simp
  have hb4 : PowerSeries.coeff 4 B = -1 / 720 := by
    rw [hc, bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]
    norm_num [Nat.factorial]
  have h2 : ∀ k ≤ 4, PowerSeries.coeff k (B ^ 2) =
      if k = 0 then 1 else if k = 1 then -1 else if k = 2 then 5 / 12
      else if k = 3 then -1 / 12 else 1 / 240 := by
    intro k _
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
        rfl | rfl | rfl | rfl | rfl <;>
      simp [sq B, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4] <;> norm_num
  have h4 : B ^ 4 = B ^ 2 * B ^ 2 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [h4, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, h2] <;> norm_num

private lemma barnesZeta_finFour_zero_eval (a : ℚ) (ha : 0 < a) :
    BarnesZeta.barnesZeta (fun _ : Fin 4 ↦ (1 : ℝ)) ((a : ℝ) : ℂ) 0 =
      ((PowerSeries.coeff 4 ((PowerSeries.rescale a) (PowerSeries.exp ℚ) *
        (bernoulliPowerSeries ℚ) ^ 4) : ℚ) : ℂ) := by
  have haC : 0 < ((a : ℝ) : ℂ).re := by simpa using ha
  rw [BarnesZeta.barnesZeta_zero (fun _ ↦ one_ne_zero)
      (by rwa [BarnesZeta.barnesEffectiveOffset_of_nonneg (fun _ ↦ zero_le_one)]),
    Fintype.card_fin,
    show (fun _ : Fin 4 ↦ ((1 : ℝ) : ℂ)) = algebraMap ℚ ℂ ∘ (fun _ : Fin 4 ↦ (1 : ℚ)) by
      ext; simp,
    ← Polynomial.map_weightedNorlundBernoulli (algebraMap ℚ ℂ) 4 (fun _ : Fin 4 ↦ (1 : ℚ)),
    show ((a : ℝ) : ℂ) = algebraMap ℚ ℂ a by simp, Polynomial.eval_map, Polynomial.eval₂_hom,
    Polynomial.eval_weightedNorlundBernoulli, PowerSeries.norlundBernoulliSeries_def,
    show ∏ _ : Fin 4, PowerSeries.rescale (1 : ℚ) (bernoulliPowerSeries ℚ) =
      (bernoulliPowerSeries ℚ) ^ 4 by simp [PowerSeries.rescale_one]]
  simp only [mul_comm, map_mul, eq_ratCast, Rat.cast_natCast]
  have hfac : ((4 : ℕ).factorial : ℂ) ≠ 0 := by norm_num [Nat.factorial]
  field_simp [hfac]; norm_num

/-- Non-vanishing even-dimensional conformal anomaly on `S⁴ × S⁰`:
`gjmsProductZeta 4 0 1 0 = -2 / 45 ≠ 0`. -/
theorem gjmsProductZeta_four_zero_one_zero : gjmsProductZeta 4 0 1 0 = -2 / 45 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := coeff_bernoulliPowerSeries_pow4_le_four
  have hsum4 (q : ℚ) (hq : 0 < q) :
      BarnesZeta.barnesZeta (fun _ : Fin 4 ↦ (1 : ℝ)) ((q : ℝ) : ℂ) 0 =
        ((PowerSeries.coeff 4 ((PowerSeries.rescale q) (PowerSeries.exp ℚ) *
          (bernoulliPowerSeries ℚ) ^ 4) : ℚ) : ℂ) := barnesZeta_finFour_zero_eval q hq
  have hz1 : BarnesZeta.barnesZeta (fun _ : Fin 4 ↦ (1 : ℝ)) 1 0 = -19 / 720 := by
    have h := hsum4 1 zero_lt_one
    simp only [Rat.cast_one, Complex.ofReal_one, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply, h0, h1, h2, h3, h4] at h
    rw [h]; norm_num [Nat.factorial]
  have hz2 : BarnesZeta.barnesZeta (fun _ : Fin 4 ↦ (1 : ℝ)) 2 0 = 11 / 720 := by
    have h := hsum4 2 (by norm_num)
    simp only [Rat.cast_ofNat, Complex.ofReal_ofNat, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_self, RingHom.id_apply, h0, h1, h2, h3, h4] at h
    rw [h]; norm_num [Nat.factorial]
  have hz3 : BarnesZeta.barnesZeta (fun _ : Fin 4 ↦ (1 : ℝ)) 3 0 = -19 / 720 := by
    have hr := BarnesZeta.barnesZeta_neg_nat_reflection_ones 4 0 (a := (1 : ℂ))
      (by norm_num) (by norm_num)
    simp only [Nat.cast_zero, neg_zero, add_zero] at hr
    rw [show ((4 : ℕ) : ℂ) - 1 = 3 by norm_num, hz1] at hr
    rw [hr]; norm_num
  rw [gjmsProductZeta_eq_mul_singleSphereZeta (by decide : 2 * 1 < 4 + 0), singleSphereZeta_eq_sum,
    Fin.sum_univ_one, show gjmsShift 1 0 = 0 by rw [gjmsShift_def]; norm_num]
  norm_num [hz1, hz2, hz3]

/-- Even-dimensional failure of signature symmetry: on `S⁰ × S⁴` (`d = 4, k = 1`), any nonzero
conformal-anomaly phase `c ≠ 0` produces a nonzero imaginary shift `-2 / 45 * c` and breaks
symmetry `signatureReversedProductNegLogDet c 0 4 1 ≠ signatureReversedProductNegLogDet c 4 0 1`. -/
theorem signatureReversedProductNegLogDet_even_dim_asymm {c : ℝ} (hc : c ≠ 0) :
    (signatureReversedProductNegLogDet c 0 4 1).im =
        (signatureReversedProductNegLogDet c 4 0 1).im + c * (-2 / 45) ∧
      (signatureReversedProductNegLogDet c 0 4 1).im ≠
        (signatureReversedProductNegLogDet c 4 0 1).im ∧
      signatureReversedProductNegLogDet c 0 4 1 ≠ signatureReversedProductNegLogDet c 4 0 1 := by
  have him : (gjmsProductZeta 4 0 1 0).im = 0 := by
    rw [gjmsProductZeta_four_zero_one_zero]; norm_num
  have hne : gjmsProductZeta 4 0 1 0 ≠ 0 := by
    rw [gjmsProductZeta_four_zero_one_zero]; norm_num
  have hre : (gjmsProductZeta 4 0 1 0).re = -2 / 45 := by
    rw [gjmsProductZeta_four_zero_one_zero]; norm_num
  have h := deriv_phase_mul_im_of_real hc
    (differentiableAt_gjmsProductZeta_zero (by decide : 2 * 1 < 4 + 0)) him hne
  rw [hre] at h
  rw [signatureReversedProductNegLogDet_of_lt c (by decide : 0 < 4),
    signatureReversedProductNegLogDet_of_le c (by decide : 0 ≤ 4), productNegLogDet_def]
  exact ⟨h.1, h.2, fun heq ↦ h.2 (congrArg Complex.im heq)⟩

end

end Papers.arxiv_2310_12027
