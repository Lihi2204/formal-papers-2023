/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotian Dai, Zhenyun Qin, "Bell Polynomial
   Approach and Wronskian Technique to Good Boussinesq Equation", arXiv:2305.06853 (v1),
   https://arxiv.org/abs/2305.06853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06853.BellFoundations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bilinear Bäcklund Transformation and Lax Pair (`arXiv:2305.06853v1`)

Formalization of Section 3.3 of Xiaotian Dai and Zhenyun Qin, *"Bell Polynomial Approach and
Wronskian Technique to Good Boussinesq Equation"* (`arXiv:2305.06853v1`):

1. **Two-Field Difference Identity (Section 3.3, Eqs. `\label{eq311}`–`\label{eq314}`)**:
   Remainder `twoFieldRemainder`, decomposition of `E(q₁) - E(q₂)` in terms of `v = (q₁ - q₂)/2`
   and `w = (q₁ + q₂)/2`, and reduction under `𝒴_{2x}(v, w) + 𝒴_t(v, w) = λ`.
2. **Bilinear Bäcklund Transformation (Section 3.3, Eqs. (3.15)–(3.18))**:
   Coupled binary Bell system `IsBinaryBellBacklundPair`, Hirota bilinear Bäcklund system
   `IsBilinearBacklundPair`, logarithmic equivalence, and invariance of the bilinear Good
   Boussinesq equation.
3. **Hopf–Cole Linearization and Lax Pair (Section 3.3, Eqs. (3.19)–(3.21))**:
   Five Hopf–Cole binary Bell identities (`binaryBell2D_hopfCole_identities`), equivalence with
   `IsGoodBoussinesqLaxPair`, compatibility condition `ψ_{2x,t} = ψ_{t,2x}` yielding the Good
   Boussinesq equation, and an explicit non-vacuity witness.

## Main declarations

* `Papers.arxiv_2305_06853.twoFieldRemainder`,
  `Papers.arxiv_2305_06853.potentialBoussinesqResidual_sub_eq_twoField`,
  `Papers.arxiv_2305_06853.twoFieldRemainder_eq_of_constraint`,
  `Papers.arxiv_2305_06853.potentialBoussinesqResidual_sub_eq_deriv_of_constraint`.
* `Papers.arxiv_2305_06853.IsBinaryBellBacklundPair`,
  `Papers.arxiv_2305_06853.potentialBoussinesqResidual_eq_of_binaryBellBacklund`,
  `Papers.arxiv_2305_06853.IsBilinearBacklundPair`,
  `Papers.arxiv_2305_06853.isBilinearBacklundPair_iff_binaryBellBacklund`,
  `Papers.arxiv_2305_06853.bilinearBacklund_preserves_bilinearBoussinesq`.
* `Papers.arxiv_2305_06853.IsGoodBoussinesqLaxPair`,
  `Papers.arxiv_2305_06853.binaryBell2D_hopfCole_identities`,
  `Papers.arxiv_2305_06853.isBinaryBellBacklundPair_iff_laxPair`,
  `Papers.arxiv_2305_06853.laxPair_compatibility_goodBoussinesq`,
  `Papers.arxiv_2305_06853.exists_nondegenerate_laxPair_and_backlund`.

## Source correspondence

* `main.tex` (`arXiv:2305.06853v1`), Section 3.3
  (lines 335–397, Eqs. `\label{eq311}`–`\label{eq314}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_06853

open Filter Set TauCeti IntegrablePDE
open scoped ContDiff Topology

/-! ### 1. Calculus and Low-Order Binary Bell Helpers -/

section CalculusHelpers

private lemma diffAt_fst {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1 :=
  (hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) p.1

private lemma diffAt_snd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun t ↦ f (p.1, t)) p.2 :=
  (hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p.2

private lemma partialX_mul {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : ℝ × ℝ) : ∂ₓ (fun q ↦ f q * g q) p = ∂ₓ f p * g p + f p * ∂ₓ g p := by
  rw [partialX_def, partialX_def, partialX_def]
  exact deriv_mul (diffAt_fst hf p) (diffAt_fst hg p)

private lemma partialT_mul {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : ℝ × ℝ) : ∂ₜ (fun q ↦ f q * g q) p = ∂ₜ f p * g p + f p * ∂ₜ g p := by
  rw [partialT_def, partialT_def, partialT_def]
  exact deriv_mul (diffAt_snd hf p) (diffAt_snd hg p)

private lemma partialX_const (c : ℝ) (p : ℝ × ℝ) : ∂ₓ (fun _ : ℝ × ℝ ↦ c) p = 0 := by
  rw [partialX_def]; exact deriv_const p.1 c

private lemma partialT_const (c : ℝ) (p : ℝ × ℝ) : ∂ₜ (fun _ : ℝ × ℝ ↦ c) p = 0 := by
  rw [partialT_def]; exact deriv_const p.2 c

private lemma partialX_neg {f : ℝ × ℝ → ℝ} (p : ℝ × ℝ) : ∂ₓ (fun r ↦ -f r) p = -∂ₓ f p := by
  rw [partialX_def]; exact deriv.neg

private lemma partialX_div_const {f : ℝ × ℝ → ℝ} (c : ℝ) (p : ℝ × ℝ) :
    ∂ₓ (fun r ↦ f r / c) p = ∂ₓ f p / c := by
  rw [partialX_def, partialX_def, deriv_div_const]

private lemma binaryBell2D_0_1 {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    binaryBell2D 0 1 v w p = ∂ₜ v p := by
  have hword : multiIndexWord ![0, 1] = ([1] : List (Fin 2)) := by
    simp [multiIndexWord_def, List.finRange_succ, List.finRange_zero]
  have h1 : wordMultiIndex ([1] : List (Fin 2)) = ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hod : Odd (∑ i : Fin 2, (![0, 1] : Fin 2 → ℕ) i) := by simp
  rw [binaryBell2D_def, binaryBellFn_def, binaryBellJet_def, multiBellJet_def, hword,
    wordBellJet_cons]
  simp only [wordBellJet_nil, List.revzip, List.sublists'_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, mul_one, h1]
  rw [binaryJet_of_odd _ _ hod, ← iterPartialX_iterPartialT_eq_multiPartialDeriv hv 0 1 p]
  simp

private lemma eventuallyEq_zero_deriv_fst {A ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hprod : ∀ q, A q * ψ q = 0) {p : ℝ × ℝ} (hp : ψ p ≠ 0) : ∂ₓ A p = 0 := by
  have hopen : IsOpen {x : ℝ | ψ (x, p.2) ≠ 0} :=
    isOpen_ne.preimage (hψ.continuous.comp (continuous_id.prodMk continuous_const))
  have hev : (fun x ↦ A (x, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hp] with x hx
    exact (mul_eq_zero.mp (hprod (x, p.2))).resolve_right hx
  rw [partialX_def, hev.deriv_eq, deriv_const]

end CalculusHelpers

/-! ### 2. Two-Field Difference Identity (Section 3.3, Eqs. `\label{eq311}`–`\label{eq314}`) -/

section TwoFieldDifference

/-- Two-field Wronskian remainder `R(v, w)` (`Eq. (3.12b)`):
`2 (𝒴_{2x}(v, w) ∂ₓ 𝒴_x(v, w) - ∂ₓ 𝒴_{2x}(v, w) 𝒴_x(v, w)) + 2 v_{tt}`. -/
def twoFieldRemainder (v w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * (binaryBell2D 2 0 v w p * ∂ₓ (binaryBell2D 1 0 v w) p -
    ∂ₓ (binaryBell2D 2 0 v w) p * binaryBell2D 1 0 v w p) + 2 * ∂ₜ^[2] v p

/-- Definitional formula for `twoFieldRemainder`. -/
theorem twoFieldRemainder_def (v w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    twoFieldRemainder v w p =
      2 * (binaryBell2D 2 0 v w p * ∂ₓ (binaryBell2D 1 0 v w) p -
        ∂ₓ (binaryBell2D 2 0 v w) p * binaryBell2D 1 0 v w p) + 2 * ∂ₜ^[2] v p := rfl

/-- Two-field difference identity: for smooth `q₁, q₂ : ℝ × ℝ → ℝ`, setting
`v = (q₁ - q₂) / 2` and `w = (q₁ + q₂) / 2` gives
`E(q₁) - E(q₂) = (2 / 3) ∂ₓ 𝒴_{3x}(v, w) - 2 ∂ₓ 𝒴_x(v, w) + R(v, w)`. -/
theorem potentialBoussinesqResidual_sub_eq_twoField {q₁ q₂ : ℝ × ℝ → ℝ}
    (hq₁ : ContDiff ℝ ∞ q₁) (hq₂ : ContDiff ℝ ∞ q₂) (p : ℝ × ℝ) :
    let v : ℝ × ℝ → ℝ := fun r ↦ (q₁ r - q₂ r) / 2
    let w : ℝ × ℝ → ℝ := fun r ↦ (q₁ r + q₂ r) / 2
    potentialBoussinesqResidual q₁ p - potentialBoussinesqResidual q₂ p =
      (2 / 3 : ℝ) * ∂ₓ (binaryBell2D 3 0 v w) p - 2 * ∂ₓ (binaryBell2D 1 0 v w) p +
        twoFieldRemainder v w p := by
  intro v w
  have hv : ContDiff ℝ ∞ v := (hq₁.sub hq₂).div_const 2
  have hw : ContDiff ℝ ∞ w := (hq₁.add hq₂).div_const 2
  have hq1_eq : q₁ = fun r ↦ w r + v r := by ext r; simp [v, w]; ring
  have hq2_eq : q₂ = fun r ↦ w r - v r := by ext r; simp [v, w]; ring
  have h10 : binaryBell2D 1 0 v w = ∂ₓ v := funext fun r ↦ binaryBell2D_1_0 hv w r
  have h20 : binaryBell2D 2 0 v w = fun r ↦ ∂ₓ^[2] w r + (∂ₓ v r) ^ 2 :=
    funext fun r ↦ binaryBell2D_2_0 hv hw r
  have h30 : binaryBell2D 3 0 v w =
      fun r ↦ ∂ₓ^[3] v r + 3 * ∂ₓ^[2] w r * ∂ₓ v r + (∂ₓ v r) ^ 3 :=
    funext fun r ↦ binaryBell2D_3_0 hv hw r
  have hw2 := contDiff_partialX_iterate hw 2
  have hv1 := hv.partialX
  have hv3 := contDiff_partialX_iterate hv 3
  have hd20 : ∂ₓ (binaryBell2D 2 0 v w) p = ∂ₓ^[3] w p + 2 * ∂ₓ v p * ∂ₓ^[2] v p := by
    rw [h20, partialX_add hw2 (hv1.pow 2) p, partialX_sq hv1 p]; rfl
  have hd30 : ∂ₓ (binaryBell2D 3 0 v w) p =
      ∂ₓ^[4] v p + 3 * ∂ₓ^[3] w p * ∂ₓ v p + 3 * ∂ₓ^[2] w p * ∂ₓ^[2] v p +
        3 * (∂ₓ v p) ^ 2 * ∂ₓ^[2] v p := by
    have hcube : ∂ₓ (fun r ↦ (∂ₓ v r) ^ 3) p = 3 * (∂ₓ v p) ^ 2 * ∂ₓ^[2] v p := by
      have hfun : (fun r ↦ (∂ₓ v r) ^ 3) = fun r ↦ (∂ₓ v r) ^ 2 * ∂ₓ v r := by ext r; ring
      rw [hfun, partialX_mul (hv1.pow 2) hv1 p, partialX_sq hv1 p]
      change (2 * ∂ₓ v p * ∂ₓ^[2] v p) * ∂ₓ v p + (∂ₓ v p) ^ 2 * ∂ₓ^[2] v p = _; ring
    rw [h30, partialX_add (hv3.add ((contDiff_const.mul hw2).mul hv1)) (hv1.pow 3) p,
      partialX_add hv3 ((contDiff_const.mul hw2).mul hv1) p,
      partialX_mul (contDiff_const.mul hw2) hv1 p, partialX_const_mul 3 hw2 p, hcube]
    change ∂ₓ^[4] v p + (3 * ∂ₓ^[3] w p * ∂ₓ v p + 3 * ∂ₓ^[2] w p * ∂ₓ^[2] v p) +
      3 * (∂ₓ v p) ^ 2 * ∂ₓ^[2] v p = _; ring
  have hdt2 : ∂ₜ^[2] q₁ p - ∂ₜ^[2] q₂ p = 2 * ∂ₜ^[2] v p := by
    rw [hq1_eq, hq2_eq, partialT_iterate_add 2 hw hv, partialT_iterate_sub 2 hw hv]; dsimp; ring
  have hdx2 : ∂ₓ^[2] q₁ p - ∂ₓ^[2] q₂ p = 2 * ∂ₓ^[2] v p := by
    rw [hq1_eq, hq2_eq, partialX_iterate_add 2 hw hv, partialX_iterate_sub 2 hw hv]; dsimp; ring
  have hdx4 : ∂ₓ^[4] q₁ p - ∂ₓ^[4] q₂ p = 2 * ∂ₓ^[4] v p := by
    rw [hq1_eq, hq2_eq, partialX_iterate_add 4 hw hv, partialX_iterate_sub 4 hw hv]; dsimp; ring
  have hsq : (∂ₓ^[2] q₁ p) ^ 2 - (∂ₓ^[2] q₂ p) ^ 2 = 4 * ∂ₓ^[2] w p * ∂ₓ^[2] v p := by
    rw [hq1_eq, hq2_eq, partialX_iterate_add 2 hw hv, partialX_iterate_sub 2 hw hv]; dsimp; ring
  rw [potentialBoussinesqResidual_def, potentialBoussinesqResidual_def,
    twoFieldRemainder_def, hd30, hd20, h20, h10]
  change (∂ₜ^[2] q₁ p - ∂ₓ^[2] q₁ p + (∂ₓ^[2] q₁ p) ^ 2 + (1 / 3 : ℝ) * ∂ₓ^[4] q₁ p) -
    (∂ₜ^[2] q₂ p - ∂ₓ^[2] q₂ p + (∂ₓ^[2] q₂ p) ^ 2 + (1 / 3 : ℝ) * ∂ₓ^[4] q₂ p) =
    (2 / 3 : ℝ) * (∂ₓ^[4] v p + 3 * ∂ₓ^[3] w p * ∂ₓ v p + 3 * ∂ₓ^[2] w p * ∂ₓ^[2] v p +
      3 * (∂ₓ v p) ^ 2 * ∂ₓ^[2] v p) - 2 * ∂ₓ^[2] v p +
      (2 * ((∂ₓ^[2] w p + (∂ₓ v p) ^ 2) * ∂ₓ^[2] v p -
        (∂ₓ^[3] w p + 2 * ∂ₓ v p * ∂ₓ^[2] v p) * ∂ₓ v p) + 2 * ∂ₜ^[2] v p)
  linarith [hdt2, hdx2, hdx4, hsq]

/-- Reduction of `R(v, w)` under the constraint `𝒴_{2x}(v, w) + 𝒴_t(v, w) = λ`
(`\label{eq313}`–`\label{eq314}`). -/
theorem twoFieldRemainder_eq_of_constraint {v w : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (hw : ContDiff ℝ ∞ w) {lam : ℝ}
    (hcon : ∀ r, binaryBell2D 2 0 v w r + binaryBell2D 0 1 v w r = lam) (p : ℝ × ℝ) :
    twoFieldRemainder v w p =
      2 * (lam * ∂ₓ (binaryBell2D 1 0 v w) p - ∂ₓ (binaryBell2D 1 1 v w) p) := by
  have h20_eq : binaryBell2D 2 0 v w = fun r ↦ lam - ∂ₜ v r := by
    ext r; linarith [hcon r, binaryBell2D_0_1 hv w r]
  have hd20 : ∂ₓ (binaryBell2D 2 0 v w) p = -∂ₓ (∂ₜ v) p := by
    rw [h20_eq, partialX_sub contDiff_const hv.partialT p, partialX_const]; ring
  have hw2_eq : ∂ₓ^[2] w = fun r ↦ lam - (∂ₓ v r) ^ 2 - ∂ₜ v r := by
    ext r; have h := hcon r; rw [binaryBell2D_2_0 hv hw r, binaryBell2D_0_1 hv w r] at h; linarith
  have hdt_w2 : ∂ₜ (∂ₓ^[2] w) p = -2 * ∂ₓ v p * ∂ₓ (∂ₜ v) p - ∂ₜ^[2] v p := by
    rw [hw2_eq, partialT_sub (contDiff_const.sub (hv.partialX.pow 2)) hv.partialT p,
      partialT_sub contDiff_const (hv.partialX.pow 2) p, partialT_const, partialT_sq hv.partialX p,
      (partialX_partialT_comm (hv.of_le (by simp)) p).symm]
    change 0 - 2 * ∂ₓ v p * ∂ₓ (∂ₜ v) p - ∂ₜ^[2] v p = _; ring
  have hschw_w : ∂ₓ (∂ₓ (∂ₜ w)) p = ∂ₜ (∂ₓ^[2] w) p := by
    change ∂ₓ^[2] (∂ₜ w) p = _; rw [← partialT_partialX_iterate_comm hw 2 p]
  have hd11 : ∂ₓ (binaryBell2D 1 1 v w) p =
      ∂ₓ (∂ₓ (∂ₜ w)) p + ∂ₓ^[2] v p * ∂ₜ v p + ∂ₓ v p * ∂ₓ (∂ₜ v) p := by
    have h11_eq : binaryBell2D 1 1 v w = fun r ↦ ∂ₓ (∂ₜ w) r + ∂ₓ v r * ∂ₜ v r :=
      funext fun r ↦ binaryBell2D_1_1 hv hw r
    rw [h11_eq, partialX_add hw.partialT.partialX (hv.partialX.mul hv.partialT) p,
      partialX_mul hv.partialX hv.partialT p]
    change ∂ₓ (∂ₓ (∂ₜ w)) p + (∂ₓ^[2] v p * ∂ₜ v p + ∂ₓ v p * ∂ₓ (∂ₜ v) p) = _; ring
  have h10 : binaryBell2D 1 0 v w = ∂ₓ v := funext fun r ↦ binaryBell2D_1_0 hv w r
  rw [twoFieldRemainder_def, hd20, hd11, h20_eq, h10, hschw_w, hdt_w2]
  change 2 * ((lam - ∂ₜ v p) * ∂ₓ^[2] v p - (-∂ₓ (∂ₜ v) p) * ∂ₓ v p) + 2 * ∂ₜ^[2] v p =
    2 * (lam * ∂ₓ^[2] v p -
      (-2 * ∂ₓ v p * ∂ₓ (∂ₜ v) p - ∂ₜ^[2] v p + ∂ₓ^[2] v p * ∂ₜ v p + ∂ₓ v p * ∂ₓ (∂ₜ v) p))
  ring

/-- Total spatial derivative form of `E(q₁) - E(q₂)` under the first Bäcklund constraint
(`\label{eq311}`–`\label{eq314}`). -/
theorem potentialBoussinesqResidual_sub_eq_deriv_of_constraint {q₁ q₂ : ℝ × ℝ → ℝ}
    (hq₁ : ContDiff ℝ ∞ q₁) (hq₂ : ContDiff ℝ ∞ q₂) {lam : ℝ}
    (hcon : ∀ r,
      binaryBell2D 2 0 (fun s ↦ (q₁ s - q₂ s) / 2) (fun s ↦ (q₁ s + q₂ s) / 2) r +
      binaryBell2D 0 1 (fun s ↦ (q₁ s - q₂ s) / 2) (fun s ↦ (q₁ s + q₂ s) / 2) r = lam)
    (p : ℝ × ℝ) :
    let v : ℝ × ℝ → ℝ := fun r ↦ (q₁ r - q₂ r) / 2
    let w : ℝ × ℝ → ℝ := fun r ↦ (q₁ r + q₂ r) / 2
    potentialBoussinesqResidual q₁ p - potentialBoussinesqResidual q₂ p =
      ∂ₓ (fun r ↦ (2 / 3 : ℝ) * binaryBell2D 3 0 v w r - 2 * binaryBell2D 1 0 v w r +
        2 * lam * binaryBell2D 1 0 v w r - 2 * binaryBell2D 1 1 v w r) p := by
  intro v w
  have hv : ContDiff ℝ ∞ v := (hq₁.sub hq₂).div_const 2
  have hw : ContDiff ℝ ∞ w := (hq₁.add hq₂).div_const 2
  have hy10 : ContDiff ℝ ∞ (binaryBell2D 1 0 v w) := by
    rw [show binaryBell2D 1 0 v w = ∂ₓ v from funext (binaryBell2D_1_0 hv w)]; exact hv.partialX
  have hy30 : ContDiff ℝ ∞ (binaryBell2D 3 0 v w) := by
    rw [show binaryBell2D 3 0 v w =
      fun r ↦ ∂ₓ^[3] v r + 3 * ∂ₓ^[2] w r * ∂ₓ v r + (∂ₓ v r) ^ 3 from
        funext (binaryBell2D_3_0 hv hw)]
    exact ((contDiff_partialX_iterate hv 3).add
      ((contDiff_const.mul (contDiff_partialX_iterate hw 2)).mul hv.partialX)).add
      (hv.partialX.pow 3)
  have hy11 : ContDiff ℝ ∞ (binaryBell2D 1 1 v w) := by
    rw [show binaryBell2D 1 1 v w = fun r ↦ ∂ₓ (∂ₜ w) r + ∂ₓ v r * ∂ₜ v r from
      funext (binaryBell2D_1_1 hv hw)]
    exact hw.partialT.partialX.add (hv.partialX.mul hv.partialT)
  rw [potentialBoussinesqResidual_sub_eq_twoField hq₁ hq₂ p,
    twoFieldRemainder_eq_of_constraint hv hw hcon p,
    partialX_sub (((contDiff_const.mul hy30).sub (contDiff_const.mul hy10)).add
      (contDiff_const.mul hy10)) (contDiff_const.mul hy11) p,
    partialX_add ((contDiff_const.mul hy30).sub (contDiff_const.mul hy10))
      (contDiff_const.mul hy10) p,
    partialX_sub (contDiff_const.mul hy30) (contDiff_const.mul hy10) p,
    partialX_const_mul (2 / 3 : ℝ) hy30 p, partialX_const_mul 2 hy10 p,
    partialX_const_mul (2 * lam) hy10 p, partialX_const_mul 2 hy11 p]
  ring

end TwoFieldDifference

/-! ### 3. Coupled $\mathcal{Y}$-System and Bilinear Bäcklund Transformation (Eqs. (3.15)–(3.18)) -/

section BacklundTransformation

/-- Coupled binary Bell system (`Eqs. (3.15)–(3.16)`):
`𝒴_{2x}(v, w) + 𝒴_t(v, w) = λ` and
`(2 / 3) 𝒴_{3x}(v, w) - 2 𝒴_x(v, w) + 2 λ 𝒴_x(v, w) - 2 𝒴_{xt}(v, w) = 0`. -/
def IsBinaryBellBacklundPair (lam : ℝ) (v w : ℝ × ℝ → ℝ) : Prop :=
  (∀ p, binaryBell2D 2 0 v w p + binaryBell2D 0 1 v w p = lam) ∧
  (∀ p, (2 / 3 : ℝ) * binaryBell2D 3 0 v w p - 2 * binaryBell2D 1 0 v w p +
    2 * lam * binaryBell2D 1 0 v w p - 2 * binaryBell2D 1 1 v w p = 0)

/-- Definitional characterization of `IsBinaryBellBacklundPair`. -/
theorem isBinaryBellBacklundPair_def (lam : ℝ) (v w : ℝ × ℝ → ℝ) :
    IsBinaryBellBacklundPair lam v w ↔
      (∀ p, binaryBell2D 2 0 v w p + binaryBell2D 0 1 v w p = lam) ∧
      (∀ p, (2 / 3 : ℝ) * binaryBell2D 3 0 v w p - 2 * binaryBell2D 1 0 v w p +
        2 * lam * binaryBell2D 1 0 v w p - 2 * binaryBell2D 1 1 v w p = 0) := Iff.rfl

/-- Bäcklund invariance of the potential Good Boussinesq residual (`Eqs. (3.15)–(3.16)`):
if `v = (q₁ - q₂) / 2` and `w = (q₁ + q₂) / 2` satisfy `IsBinaryBellBacklundPair lam v w`, then
`E(q₁) = E(q₂)` everywhere. -/
theorem potentialBoussinesqResidual_eq_of_binaryBellBacklund {q₁ q₂ : ℝ × ℝ → ℝ}
    (hq₁ : ContDiff ℝ ∞ q₁) (hq₂ : ContDiff ℝ ∞ q₂) {lam : ℝ}
    (hbb : IsBinaryBellBacklundPair lam
      (fun r ↦ (q₁ r - q₂ r) / 2) (fun r ↦ (q₁ r + q₂ r) / 2)) (p : ℝ × ℝ) :
    potentialBoussinesqResidual q₁ p = potentialBoussinesqResidual q₂ p := by
  have hsub := potentialBoussinesqResidual_sub_eq_deriv_of_constraint hq₁ hq₂ hbb.1 p
  dsimp only at hsub
  have hzero : (fun r ↦ (2 / 3 : ℝ) *
      binaryBell2D 3 0 (fun s ↦ (q₁ s - q₂ s) / 2) (fun s ↦ (q₁ s + q₂ s) / 2) r -
      2 * binaryBell2D 1 0 (fun s ↦ (q₁ s - q₂ s) / 2) (fun s ↦ (q₁ s + q₂ s) / 2) r +
      2 * lam * binaryBell2D 1 0 (fun s ↦ (q₁ s - q₂ s) / 2) (fun s ↦ (q₁ s + q₂ s) / 2) r -
      2 * binaryBell2D 1 1 (fun s ↦ (q₁ s - q₂ s) / 2) (fun s ↦ (q₁ s + q₂ s) / 2) r) =
      fun _ ↦ (0 : ℝ) := funext fun r ↦ hbb.2 r
  rw [hzero, partialX_const] at hsub; linarith

/-- Hirota bilinear Bäcklund transformation (`Eqs. (3.17)–(3.18)`):
`(D_x^2 + D_t - λ) F · G = 0` and
`((2 / 3) D_x^3 - 2 D_x + 2 λ D_x - 2 D_x D_t) F · G = 0`. -/
def IsBilinearBacklundPair (lam : ℝ) (F G : ℝ × ℝ → ℝ) : Prop :=
  (∀ p, hirotaD2D 2 0 F G p + hirotaD2D 0 1 F G p - lam * (F p * G p) = 0) ∧
  (∀ p, (2 / 3 : ℝ) * hirotaD2D 3 0 F G p - 2 * hirotaD2D 1 0 F G p +
    2 * lam * hirotaD2D 1 0 F G p - 2 * hirotaD2D 1 1 F G p = 0)

/-- Definitional characterization of `IsBilinearBacklundPair`. -/
theorem isBilinearBacklundPair_def (lam : ℝ) (F G : ℝ × ℝ → ℝ) :
    IsBilinearBacklundPair lam F G ↔
      (∀ p, hirotaD2D 2 0 F G p + hirotaD2D 0 1 F G p - lam * (F p * G p) = 0) ∧
      (∀ p, (2 / 3 : ℝ) * hirotaD2D 3 0 F G p - 2 * hirotaD2D 1 0 F G p +
        2 * lam * hirotaD2D 1 0 F G p - 2 * hirotaD2D 1 1 F G p = 0) := Iff.rfl

/-- Equivalence between the bilinear Bäcklund system (`Eqs. (3.17)–(3.18)`) and the binary Bell
Bäcklund system (`Eqs. (3.15)–(3.16)`) for smooth positive functions `F, G`. -/
theorem isBilinearBacklundPair_iff_binaryBellBacklund {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hFpos : ∀ p, 0 < F p) (hGpos : ∀ p, 0 < G p)
    (lam : ℝ) :
    IsBilinearBacklundPair lam F G ↔
      IsBinaryBellBacklundPair lam
        (fun r ↦ Real.log (F r / G r)) (fun r ↦ Real.log (F r * G r)) := by
  rw [isBilinearBacklundPair_def, isBinaryBellBacklundPair_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · have hfg : F p * G p ≠ 0 := (mul_pos (hFpos p) (hGpos p)).ne'
      rw [binaryBell2D_log_eq_hirotaD2D_div 2 0 hF hG (hFpos p) (hGpos p),
        binaryBell2D_log_eq_hirotaD2D_div 0 1 hF hG (hFpos p) (hGpos p)]
      have h1p := h1 p; field_simp [hfg]; rw [div_eq_iff hfg]; linarith
    · have hfg : F p * G p ≠ 0 := (mul_pos (hFpos p) (hGpos p)).ne'
      rw [binaryBell2D_log_eq_hirotaD2D_div 3 0 hF hG (hFpos p) (hGpos p),
        binaryBell2D_log_eq_hirotaD2D_div 1 0 hF hG (hFpos p) (hGpos p),
        binaryBell2D_log_eq_hirotaD2D_div 1 1 hF hG (hFpos p) (hGpos p)]
      have h2p := h2 p; field_simp [hfg]; rw [div_eq_iff hfg]; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · have hfg : F p * G p ≠ 0 := (mul_pos (hFpos p) (hGpos p)).ne'
      have h1p := h1 p
      rw [binaryBell2D_log_eq_hirotaD2D_div 2 0 hF hG (hFpos p) (hGpos p),
        binaryBell2D_log_eq_hirotaD2D_div 0 1 hF hG (hFpos p) (hGpos p)] at h1p
      field_simp [hfg] at h1p; rw [div_eq_iff hfg] at h1p; linarith
    · have hfg : F p * G p ≠ 0 := (mul_pos (hFpos p) (hGpos p)).ne'
      have h2p := h2 p
      rw [binaryBell2D_log_eq_hirotaD2D_div 3 0 hF hG (hFpos p) (hGpos p),
        binaryBell2D_log_eq_hirotaD2D_div 1 0 hF hG (hFpos p) (hGpos p),
        binaryBell2D_log_eq_hirotaD2D_div 1 1 hF hG (hFpos p) (hGpos p)] at h2p
      field_simp [hfg] at h2p; rw [div_eq_iff hfg] at h2p; linarith

/-- Bilinear Bäcklund invariance (`Eqs. (3.17)–(3.18)`): if `F, G > 0` are smooth and satisfy
`IsBilinearBacklundPair lam F G`, then `F` solves the bilinear Good Boussinesq equation if and
only if `G` does. -/
theorem bilinearBacklund_preserves_bilinearBoussinesq {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hFpos : ∀ p, 0 < F p) (hGpos : ∀ p, 0 < G p)
    {lam : ℝ} (hbil : IsBilinearBacklundPair lam F G) :
    (∀ p, bilinearBoussinesqOp F F p = 0) ↔ (∀ p, bilinearBoussinesqOp G G p = 0) := by
  let q₁ : ℝ × ℝ → ℝ := fun r ↦ 2 * Real.log (F r)
  let q₂ : ℝ × ℝ → ℝ := fun r ↦ 2 * Real.log (G r)
  have hv_eq : (fun r ↦ (q₁ r - q₂ r) / 2) = fun r ↦ Real.log (F r / G r) := by
    ext r; simp only [q₁, q₂, Real.log_div (hFpos r).ne' (hGpos r).ne']; ring
  have hw_eq : (fun r ↦ (q₁ r + q₂ r) / 2) = fun r ↦ Real.log (F r * G r) := by
    ext r; simp only [q₁, q₂, Real.log_mul (hFpos r).ne' (hGpos r).ne']; ring
  have hbb : IsBinaryBellBacklundPair lam
      (fun r ↦ (q₁ r - q₂ r) / 2) (fun r ↦ (q₁ r + q₂ r) / 2) := by
    rw [hv_eq, hw_eq]
    exact (isBilinearBacklundPair_iff_binaryBellBacklund hF hG hFpos hGpos lam).mp hbil
  have hpot_eq : ∀ p, potentialBoussinesqResidual q₁ p = potentialBoussinesqResidual q₂ p :=
    fun p ↦ potentialBoussinesqResidual_eq_of_binaryBellBacklund
      (contDiff_const.mul (contDiff_log_of_pos hF hFpos))
      (contDiff_const.mul (contDiff_log_of_pos hG hGpos)) hbb p
  constructor
  · intro hFF p
    have h2 : potentialBoussinesqResidual q₂ p = 0 := by
      rw [← hpot_eq p, bilinearBoussinesq_log_bridge hF hFpos p, hFF p, mul_zero]
    rw [bilinearBoussinesq_log_bridge hG hGpos p, mul_eq_zero, inv_eq_zero] at h2
    exact h2.resolve_left (pow_ne_zero 2 (hGpos p).ne')
  · intro hGG p
    have h1 : potentialBoussinesqResidual q₁ p = 0 := by
      rw [hpot_eq p, bilinearBoussinesq_log_bridge hG hGpos p, hGG p, mul_zero]
    rw [bilinearBoussinesq_log_bridge hF hFpos p, mul_eq_zero, inv_eq_zero] at h1
    exact h1.resolve_left (pow_ne_zero 2 (hFpos p).ne')

end BacklundTransformation

/-! ### 4. Hopf–Cole Linearization and Lax Pair (Section 3.3, Eqs. (3.19)–(3.21)) -/

section LaxPair

/-- Lax pair for the Good Boussinesq equation with spectral parameter `λ` (`Eqs. (3.20)–(3.21)`):
`ψ_{xx} + ψ_t + (u - λ) ψ = 0` and
`ψ_{xxx} + (3 u + 3 λ - 3) ψ_x - 3 uInt ψ - 3 ψ_{xt} = 0`, where `∂ₓ uInt = ∂ₜ u`. -/
def IsGoodBoussinesqLaxPair (lam : ℝ) (u uInt ψ : ℝ × ℝ → ℝ) : Prop :=
  (∀ p, ∂ₓ^[2] ψ p + ∂ₜ ψ p + (u p - lam) * ψ p = 0) ∧
  (∀ p, ∂ₓ^[3] ψ p + (3 * u p + 3 * lam - 3) * ∂ₓ ψ p - 3 * uInt p * ψ p -
    3 * ∂ₓ (∂ₜ ψ) p = 0)

/-- Definitional characterization of `IsGoodBoussinesqLaxPair`. -/
theorem isGoodBoussinesqLaxPair_def (lam : ℝ) (u uInt ψ : ℝ × ℝ → ℝ) :
    IsGoodBoussinesqLaxPair lam u uInt ψ ↔
      (∀ p, ∂ₓ^[2] ψ p + ∂ₜ ψ p + (u p - lam) * ψ p = 0) ∧
      (∀ p, ∂ₓ^[3] ψ p + (3 * u p + 3 * lam - 3) * ∂ₓ ψ p - 3 * uInt p * ψ p -
        3 * ∂ₓ (∂ₜ ψ) p = 0) := Iff.rfl

private lemma binaryBell2D_diag_eq_multiBell2D (m n : ℕ) (y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    binaryBell2D m n y y p = multiBell2D m n y p := by
  rw [binaryBell2D_def, binaryBellFn_def, binaryBellJet_def, multiBell2D_def, multiBellFn_def]
  congr 1; ext β
  by_cases hodd : Odd (∑ i, β i)
  · rw [binaryJet_of_odd _ _ hodd]
  · rw [binaryJet_of_even _ _ (Nat.not_odd_iff_even.mp hodd)]

private lemma multiBell2D_1_0_eq {y : ℝ × ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (p : ℝ × ℝ) :
    multiBell2D 1 0 y p = ∂ₓ y p := by
  rw [← binaryBell2D_diag_eq_multiBell2D, binaryBell2D_1_0 hy y p]

private lemma multiBell2D_0_1_eq {y : ℝ × ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (p : ℝ × ℝ) :
    multiBell2D 0 1 y p = ∂ₜ y p := by
  rw [← binaryBell2D_diag_eq_multiBell2D, binaryBell2D_0_1 hy y p]

private lemma multiBell2D_2_0_eq {y : ℝ × ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (p : ℝ × ℝ) :
    multiBell2D 2 0 y p = ∂ₓ^[2] y p + (∂ₓ y p) ^ 2 := by
  rw [← binaryBell2D_diag_eq_multiBell2D, binaryBell2D_2_0 hy hy p]

private lemma multiBell2D_3_0_eq {y : ℝ × ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (p : ℝ × ℝ) :
    multiBell2D 3 0 y p = ∂ₓ^[3] y p + 3 * ∂ₓ^[2] y p * ∂ₓ y p + (∂ₓ y p) ^ 3 := by
  rw [← binaryBell2D_diag_eq_multiBell2D, binaryBell2D_3_0 hy hy p]

/-- Hopf–Cole binary Bell identities (`Eq. (3.19)`): for smooth `q, ψ` with `ψ > 0`, setting
`v = ln ψ` and `w = v + q` linearizes the five binary Bell polynomials entering the Bäcklund
system in terms of `ψ`. -/
theorem binaryBell2D_hopfCole_identities {q ψ : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hψ : ContDiff ℝ ∞ ψ) (hψpos : ∀ p, 0 < ψ p) (p : ℝ × ℝ) :
    let v : ℝ × ℝ → ℝ := fun r ↦ Real.log (ψ r)
    let w : ℝ × ℝ → ℝ := fun r ↦ v r + q r
    binaryBell2D 0 1 v w p = ∂ₜ ψ p / ψ p ∧
    binaryBell2D 1 0 v w p = ∂ₓ ψ p / ψ p ∧
    binaryBell2D 2 0 v w p = ∂ₓ^[2] q p + ∂ₓ^[2] ψ p / ψ p ∧
    binaryBell2D 3 0 v w p = 3 * ∂ₓ^[2] q p * (∂ₓ ψ p / ψ p) + ∂ₓ^[3] ψ p / ψ p ∧
    binaryBell2D 1 1 v w p = ∂ₓ (∂ₜ q) p + ∂ₓ (∂ₜ ψ) p / ψ p := by
  intro v w
  have hv : ContDiff ℝ ∞ v := contDiff_log_of_pos hψ hψpos
  have hw : ContDiff ℝ ∞ w := hv.add hq
  have hv10 : ∂ₓ v p = ∂ₓ ψ p / ψ p := by
    rw [← multiBell2D_1_0_eq hv p, multiBell2D_log_eq_div 1 0 hψ (hψpos p)]; rfl
  have hv01 : ∂ₜ v p = ∂ₜ ψ p / ψ p := by
    rw [← multiBell2D_0_1_eq hv p, multiBell2D_log_eq_div 0 1 hψ (hψpos p)]; rfl
  have hv20 : ∂ₓ^[2] v p + (∂ₓ v p) ^ 2 = ∂ₓ^[2] ψ p / ψ p := by
    rw [← multiBell2D_2_0_eq hv p, multiBell2D_log_eq_div 2 0 hψ (hψpos p)]; rfl
  have hv30 : ∂ₓ^[3] v p + 3 * ∂ₓ^[2] v p * ∂ₓ v p + (∂ₓ v p) ^ 3 = ∂ₓ^[3] ψ p / ψ p := by
    rw [← multiBell2D_3_0_eq hv p, multiBell2D_log_eq_div 3 0 hψ (hψpos p)]; rfl
  have hv11 : ∂ₓ (∂ₜ v) p + ∂ₓ v p * ∂ₜ v p = ∂ₓ (∂ₜ ψ) p / ψ p := by
    rw [← multiBell2D_1_1 hv p, multiBell2D_log_eq_div 1 1 hψ (hψpos p)]; rfl
  have hw20 : ∂ₓ^[2] w p = ∂ₓ^[2] v p + ∂ₓ^[2] q p := congrFun (partialX_iterate_add 2 hv hq) p
  have hw11 : ∂ₓ (∂ₜ w) p = ∂ₓ (∂ₜ v) p + ∂ₓ (∂ₜ q) p := by
    rw [show ∂ₜ w = fun r ↦ ∂ₜ v r + ∂ₜ q r from funext (partialT_add hv hq),
      partialX_add hv.partialT hq.partialT p]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [binaryBell2D_0_1 hv w p, hv01]
  · rw [binaryBell2D_1_0 hv w p, hv10]
  · rw [binaryBell2D_2_0 hv hw p, hw20]; linarith
  · rw [binaryBell2D_3_0 hv hw p, hw20, hv10]; rw [hv10] at hv30; linear_combination hv30
  · rw [binaryBell2D_1_1 hv hw p, hw11]; linarith

/-- Equivalence between the coupled binary Bell system (`Eqs. (3.15)–(3.16)`) and the Good
Boussinesq Lax pair (`Eqs. (3.20)–(3.21)`) under `v = ln ψ`, `w = v + q`, `u = q_{xx}`, and
`uInt = q_{xt}`. -/
theorem isBinaryBellBacklundPair_iff_laxPair {q ψ : ℝ × ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hψ : ContDiff ℝ ∞ ψ) (hψpos : ∀ p, 0 < ψ p) (lam : ℝ) :
    IsBinaryBellBacklundPair lam (fun r ↦ Real.log (ψ r)) (fun r ↦ Real.log (ψ r) + q r) ↔
      IsGoodBoussinesqLaxPair lam (∂ₓ^[2] q) (∂ₓ (∂ₜ q)) ψ := by
  rw [isBinaryBellBacklundPair_def, isGoodBoussinesqLaxPair_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · obtain ⟨h01, _, h20, _, _⟩ := binaryBell2D_hopfCole_identities hq hψ hψpos p
      have h1p := h1 p; rw [h20, h01] at h1p
      have hmul := congrArg (fun x ↦ ψ p * x) h1p
      field_simp [(hψpos p).ne'] at hmul; linarith
    · obtain ⟨_, h10, _, h30, h11⟩ := binaryBell2D_hopfCole_identities hq hψ hψpos p
      have h2p := h2 p; rw [h30, h10, h11] at h2p
      have hmul := congrArg (fun x ↦ (3 / 2 : ℝ) * ψ p * x) h2p
      field_simp [(hψpos p).ne'] at hmul; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · obtain ⟨h01, _, h20, _, _⟩ := binaryBell2D_hopfCole_identities hq hψ hψpos p
      have hψne : ψ p ≠ 0 := (hψpos p).ne'; rw [h20, h01]; have h1p := h1 p
      calc ∂ₓ^[2] q p + ∂ₓ^[2] ψ p / ψ p + ∂ₜ ψ p / ψ p
          = (∂ₓ^[2] ψ p + ∂ₜ ψ p + ∂ₓ^[2] q p * ψ p) / ψ p := by field_simp [hψne]; ring
        _ = (lam * ψ p) / ψ p := by congr 1; linarith
        _ = lam := by field_simp [hψne]
    · obtain ⟨_, h10, _, h30, h11⟩ := binaryBell2D_hopfCole_identities hq hψ hψpos p
      have hψne : ψ p ≠ 0 := (hψpos p).ne'; rw [h30, h10, h11]; have h2p := h2 p
      calc (2 / 3 : ℝ) * (3 * ∂ₓ^[2] q p * (∂ₓ ψ p / ψ p) + ∂ₓ^[3] ψ p / ψ p) -
            2 * (∂ₓ ψ p / ψ p) + 2 * lam * (∂ₓ ψ p / ψ p) -
            2 * (∂ₓ (∂ₜ q) p + ∂ₓ (∂ₜ ψ) p / ψ p)
          = (2 / 3 : ℝ) * (∂ₓ^[3] ψ p + (3 * ∂ₓ^[2] q p + 3 * lam - 3) * ∂ₓ ψ p -
              3 * ∂ₓ (∂ₜ q) p * ψ p - 3 * ∂ₓ (∂ₜ ψ) p) / ψ p := by field_simp [hψne]; ring
        _ = 0 := by rw [h2p]; ring

/-- Compatibility condition `ψ_{2x,t} = ψ_{t,2x}` for the Good Boussinesq Lax pair: any smooth
solution `(u, uInt, ψ)` of `IsGoodBoussinesqLaxPair lam u uInt ψ` with `∂ₓ uInt = ∂ₜ u` satisfies
`goodBoussinesqResidual u p * ψ p = 0` everywhere. -/
theorem laxPair_compatibility_goodBoussinesq {u uInt ψ : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (huInt : ContDiff ℝ ∞ uInt) (hψ : ContDiff ℝ ∞ ψ)
    (hint : ∀ p, ∂ₓ uInt p = ∂ₜ u p) {lam : ℝ}
    (hlax : IsGoodBoussinesqLaxPair lam u uInt ψ) (p : ℝ × ℝ) :
    goodBoussinesqResidual u p * ψ p = 0 := by
  by_cases hψ0 : ψ p = 0
  · rw [hψ0, mul_zero]
  have hψt : ∂ₜ ψ = fun r ↦ -∂ₓ^[2] ψ r - (u r - lam) * ψ r := by ext r; linarith [hlax.1 r]
  have hψxt : ∀ r, ∂ₓ (∂ₜ ψ) r = -∂ₓ^[3] ψ r - ∂ₓ u r * ψ r - (u r - lam) * ∂ₓ ψ r := fun r ↦ by
    rw [hψt, partialX_sub (contDiff_partialX_iterate hψ 2).neg ((hu.sub contDiff_const).mul hψ) r,
      partialX_mul (hu.sub contDiff_const) hψ r, partialX_sub hu contDiff_const r,
      partialX_const, partialX_neg]
    change -∂ₓ^[3] ψ r - ((∂ₓ u r - 0) * ψ r + (u r - lam) * ∂ₓ ψ r) = _; ring
  have hψ3 : ∀ r, 4 * ∂ₓ^[3] ψ r =
      (3 - 6 * u r) * ∂ₓ ψ r + (3 * uInt r - 3 * ∂ₓ u r) * ψ r := fun r ↦ by
    have h2 := hlax.2 r; rw [hψxt r] at h2; linarith
  have hψ4 : ∀ r, 4 * ∂ₓ^[4] ψ r =
      -6 * ∂ₓ u r * ∂ₓ ψ r + (3 - 6 * u r) * ∂ₓ^[2] ψ r +
        (3 * ∂ₜ u r - 3 * ∂ₓ^[2] u r) * ψ r + (3 * uInt r - 3 * ∂ₓ u r) * ∂ₓ ψ r := fun r ↦ by
    have h3f : ∂ₓ^[3] ψ = fun s ↦ ((3 - 6 * u s) * ∂ₓ ψ s + (3 * uInt s - 3 * ∂ₓ u s) * ψ s) / 4 :=
      funext fun s ↦ by linarith [hψ3 s]
    have hc1 := ((contDiff_const (c := (3 : ℝ))).sub
      ((contDiff_const (c := (6 : ℝ))).mul hu)).mul hψ.partialX
    have hc2 := (((contDiff_const (c := (3 : ℝ))).mul huInt).sub
      ((contDiff_const (c := (3 : ℝ))).mul hu.partialX)).mul hψ
    change 4 * ∂ₓ (∂ₓ^[3] ψ) r = _
    rw [h3f, partialX_div_const, partialX_add hc1 hc2 r,
      partialX_mul (contDiff_const.sub (contDiff_const.mul hu)) hψ.partialX r,
      partialX_sub contDiff_const (contDiff_const.mul hu) r, partialX_const,
      partialX_const_mul 6 hu r,
      partialX_mul ((contDiff_const.mul huInt).sub (contDiff_const.mul hu.partialX)) hψ r,
      partialX_sub (contDiff_const.mul huInt) (contDiff_const.mul hu.partialX) r,
      partialX_const_mul 3 huInt r, partialX_const_mul 3 hu.partialX r, hint r]
    change 4 * (((0 - 6 * ∂ₓ u r) * ∂ₓ ψ r + (3 - 6 * u r) * ∂ₓ^[2] ψ r +
      ((3 * ∂ₜ u r - 3 * ∂ₓ^[2] u r) * ψ r + (3 * uInt r - 3 * ∂ₓ u r) * ∂ₓ ψ r)) / 4) = _; ring
  have hψtxx : ∀ r, 4 * ∂ₓ^[2] (∂ₜ ψ) r =
      (2 * u r + 4 * lam - 3) * ∂ₓ^[2] ψ r + (∂ₓ u r - 3 * uInt r) * ∂ₓ ψ r +
        (-3 * ∂ₜ u r - ∂ₓ^[2] u r) * ψ r := fun r ↦ by
    have hp1 : ∂ₓ (fun s ↦ (u s - lam) * ψ s) =
        fun s ↦ ∂ₓ u s * ψ s + (u s - lam) * ∂ₓ ψ s := by
      ext s; rw [partialX_mul (hu.sub contDiff_const) hψ s, partialX_sub hu contDiff_const s,
        partialX_const]; ring
    rw [hψt, congrFun (partialX_iterate_sub 2 (contDiff_partialX_iterate hψ 2).neg
      ((hu.sub contDiff_const).mul hψ)) r, Function.iterate_succ_apply', Function.iterate_one,
      funext fun s ↦ partialX_neg (f := ∂ₓ^[2] ψ) s, partialX_neg,
      Function.iterate_succ_apply' ∂ₓ 1 (fun x ↦ (u x - lam) * ψ x), Function.iterate_one, hp1,
      partialX_add (hu.partialX.mul hψ) ((hu.sub contDiff_const).mul hψ.partialX) r,
      partialX_mul hu.partialX hψ r, partialX_mul (hu.sub contDiff_const) hψ.partialX r,
      partialX_sub hu contDiff_const r, partialX_const]
    have h4 := hψ4 r
    change 4 * (-∂ₓ^[4] ψ r - (∂ₓ^[2] u r * ψ r + ∂ₓ u r * ∂ₓ ψ r +
      ((∂ₓ u r - 0) * ∂ₓ ψ r + (u r - lam) * ∂ₓ^[2] ψ r))) = _; linarith
  have hdiff : ∀ r, (3 * ∂ₜ uInt r - 3 * ∂ₓ u r + 6 * u r * ∂ₓ u r + ∂ₓ^[3] u r) * ψ r = 0 := by
    intro r
    have hschw : ∂ₓ (fun s ↦ 4 * ∂ₓ^[2] (∂ₜ ψ) s) r = ∂ₜ (fun s ↦ 4 * ∂ₓ^[3] ψ s) r := by
      rw [partialX_const_mul 4 (contDiff_partialX_iterate hψ.partialT 2) r,
        partialT_const_mul 4 (contDiff_partialX_iterate hψ 3) r,
        ← Function.iterate_succ_apply' ∂ₓ 2 (∂ₜ ψ), partialT_partialX_iterate_comm hψ 3 r]
    have hlhs : ∂ₓ (fun s ↦ 4 * ∂ₓ^[2] (∂ₜ ψ) s) r =
        (2 * u r + 4 * lam - 3) * ∂ₓ^[3] ψ r + (3 * ∂ₓ u r - 3 * uInt r) * ∂ₓ^[2] ψ r -
          6 * ∂ₜ u r * ∂ₓ ψ r + (-3 * ∂ₓ (∂ₜ u) r - ∂ₓ^[3] u r) * ψ r := by
      have hc1 := ((((contDiff_const (c := (2 : ℝ))).mul hu).add
        (contDiff_const (c := 4 * lam))).sub
        (contDiff_const (c := (3 : ℝ)))).mul (contDiff_partialX_iterate hψ 2)
      have hc2 := (hu.partialX.sub ((contDiff_const (c := (3 : ℝ))).mul huInt)).mul hψ.partialX
      have hc3 := (((contDiff_const (c := -(3 : ℝ))).mul hu.partialT).sub
        (contDiff_partialX_iterate hu 2)).mul hψ
      rw [funext hψtxx, partialX_add (hc1.add hc2) hc3 r, partialX_add hc1 hc2 r,
        partialX_mul (((contDiff_const.mul hu).add contDiff_const).sub contDiff_const)
          (contDiff_partialX_iterate hψ 2) r,
        partialX_sub ((contDiff_const.mul hu).add contDiff_const) contDiff_const r,
        partialX_add (contDiff_const.mul hu) contDiff_const r,
        partialX_const_mul 2 hu r, partialX_const, partialX_const,
        partialX_mul (hu.partialX.sub (contDiff_const.mul huInt)) hψ.partialX r,
        partialX_sub hu.partialX (contDiff_const.mul huInt) r, partialX_const_mul 3 huInt r,
        partialX_mul ((contDiff_const.mul hu.partialT).sub (contDiff_partialX_iterate hu 2)) hψ r,
        partialX_sub (contDiff_const.mul hu.partialT) (contDiff_partialX_iterate hu 2) r,
        partialX_const_mul (-3) hu.partialT r, hint r]
      change ((2 * ∂ₓ u r + 0 - 0) * ∂ₓ^[2] ψ r + (2 * u r + 4 * lam - 3) * ∂ₓ^[3] ψ r) +
        ((∂ₓ^[2] u r - 3 * ∂ₜ u r) * ∂ₓ ψ r + (∂ₓ u r - 3 * uInt r) * ∂ₓ^[2] ψ r) +
        ((-3 * ∂ₓ (∂ₜ u) r - ∂ₓ^[3] u r) * ψ r + (-3 * ∂ₜ u r - ∂ₓ^[2] u r) * ∂ₓ ψ r) = _; ring
    have hrhs : ∂ₜ (fun s ↦ 4 * ∂ₓ^[3] ψ s) r =
        (6 * u r - 3) * ∂ₓ^[3] ψ r + (3 * ∂ₓ u r - 3 * uInt r) * ∂ₓ^[2] ψ r +
          (-6 * ∂ₜ u r - (3 - 6 * u r) * (u r - lam)) * ∂ₓ ψ r +
          (-(3 - 6 * u r) * ∂ₓ u r + 3 * ∂ₜ uInt r - 3 * ∂ₜ (∂ₓ u) r -
            (3 * uInt r - 3 * ∂ₓ u r) * (u r - lam)) * ψ r := by
      have hc1 := ((contDiff_const (c := (3 : ℝ))).sub
        ((contDiff_const (c := (6 : ℝ))).mul hu)).mul hψ.partialX
      have hc2 := (((contDiff_const (c := (3 : ℝ))).mul huInt).sub
        ((contDiff_const (c := (3 : ℝ))).mul hu.partialX)).mul hψ
      rw [funext hψ3, partialT_add hc1 hc2 r,
        partialT_mul (contDiff_const.sub (contDiff_const.mul hu)) hψ.partialX r,
        partialT_sub contDiff_const (contDiff_const.mul hu) r, partialT_const,
        partialT_const_mul 6 hu r,
        partialT_mul ((contDiff_const.mul huInt).sub (contDiff_const.mul hu.partialX)) hψ r,
        partialT_sub (contDiff_const.mul huInt) (contDiff_const.mul hu.partialX) r,
        partialT_const_mul 3 huInt r, partialT_const_mul 3 hu.partialX r,
        (partialX_partialT_comm (hψ.of_le (by simp)) r).symm, hψxt r, hψt]
      change (0 - 6 * ∂ₜ u r) * ∂ₓ ψ r + (3 - 6 * u r) *
        (-∂ₓ^[3] ψ r - ∂ₓ u r * ψ r - (u r - lam) * ∂ₓ ψ r) +
        ((3 * ∂ₜ uInt r - 3 * ∂ₜ (∂ₓ u) r) * ψ r +
          (3 * uInt r - 3 * ∂ₓ u r) * (-∂ₓ^[2] ψ r - (u r - lam) * ψ r)) = _; ring
    have hst : ∂ₜ (∂ₓ u) r = ∂ₓ (∂ₜ u) r := (partialX_partialT_comm (hu.of_le (by simp)) r).symm
    have h3 := hψ3 r
    rw [hlhs, hrhs, hst] at hschw; linear_combination -hschw - (u r - lam) * h3
  let A : ℝ × ℝ → ℝ := fun r ↦ 3 * ∂ₜ uInt r - 3 * ∂ₓ u r + 6 * u r * ∂ₓ u r + ∂ₓ^[3] u r
  have hA0 : ∂ₓ A p = 0 := eventuallyEq_zero_deriv_fst hψ hdiff hψ0
  have hdA : ∂ₓ A p = 3 * goodBoussinesqResidual u p := by
    have hc1 := ((contDiff_const (c := (3 : ℝ))).mul huInt.partialT).sub
      ((contDiff_const (c := (3 : ℝ))).mul hu.partialX)
    have hc2 := ((contDiff_const (c := (6 : ℝ))).mul hu).mul hu.partialX
    have hdt2 : ∂ₓ (∂ₜ uInt) p = ∂ₜ^[2] u p := by
      rw [partialX_partialT_comm (huInt.of_le (by simp)) p, funext hint]; rfl
    dsimp only [A]
    rw [partialX_add (hc1.add hc2) (contDiff_partialX_iterate hu 3) p, partialX_add hc1 hc2 p,
      partialX_sub (contDiff_const.mul huInt.partialT) (contDiff_const.mul hu.partialX) p,
      partialX_const_mul 3 huInt.partialT p, partialX_const_mul 3 hu.partialX p,
      partialX_mul (contDiff_const.mul hu) hu.partialX p, partialX_const_mul 6 hu p,
      hdt2, goodBoussinesqResidual_eq hu p]
    change 3 * ∂ₜ^[2] u p - 3 * ∂ₓ^[2] u p + (6 * ∂ₓ u p * ∂ₓ u p + 6 * u p * ∂ₓ^[2] u p) +
      ∂ₓ^[4] u p = _; ring
  have hres0 : goodBoussinesqResidual u p = 0 := by linarith
  rw [hres0, zero_mul]

private lemma travelingExp_laxPair :
    let k : ℝ := Real.sqrt 3 / 2
    let om : ℝ := 1 / 4
    let ψ₂ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (k * p.1 + om * p.2)
    ContDiff ℝ ∞ ψ₂ ∧ ∂ₓ ψ₂ = (fun p ↦ k * ψ₂ p) ∧ ∂ₜ ψ₂ = (fun p ↦ om * ψ₂ p) ∧
      ∂ₓ^[2] ψ₂ = (fun p ↦ k ^ 2 * ψ₂ p) ∧ ∂ₓ^[3] ψ₂ = (fun p ↦ k ^ 3 * ψ₂ p) ∧
      ∂ₓ (∂ₜ ψ₂) = (fun p ↦ (k * om) * ψ₂ p) ∧ IsGoodBoussinesqLaxPair 1 0 0 ψ₂ := by
  dsimp only
  set k : ℝ := Real.sqrt 3 / 2; set om : ℝ := 1 / 4
  set ψ₂ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (k * p.1 + om * p.2)
  have hk2 : k ^ 2 = 3 / 4 := by dsimp [k]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hk3 : k ^ 3 = (3 / 4 : ℝ) * k := by calc k ^ 3 = k ^ 2 * k := by ring
    _ = (3 / 4 : ℝ) * k := by rw [hk2]
  have hψ₂_eq : ψ₂ = fun p : ℝ × ℝ ↦ Real.exp (k * p.1 + om * p.2 + 0) := by ext p; simp [ψ₂]
  have hψ₂ : ContDiff ℝ ∞ ψ₂ :=
    Real.contDiff_exp.comp ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd))
  have hψ₂x : ∂ₓ ψ₂ = fun p ↦ k * ψ₂ p := by ext p; rw [hψ₂_eq, partialX_exp_affine]
  have hψ₂t : ∂ₜ ψ₂ = fun p ↦ om * ψ₂ p := by ext p; rw [hψ₂_eq, partialT_exp_affine]
  have hψ₂xx : ∂ₓ^[2] ψ₂ = fun p ↦ k ^ 2 * ψ₂ p := by
    ext p; rw [Function.iterate_succ_apply', Function.iterate_one, hψ₂x,
      partialX_const_mul k hψ₂ p, hψ₂x]; ring
  have hψ₂xxx : ∂ₓ^[3] ψ₂ = fun p ↦ k ^ 3 * ψ₂ p := by
    ext p; rw [Function.iterate_succ_apply', hψ₂xx, partialX_const_mul (k ^ 2) hψ₂ p, hψ₂x]; ring
  have hψ₂xt : ∂ₓ (∂ₜ ψ₂) = fun p ↦ (k * om) * ψ₂ p := by
    ext p; rw [hψ₂t, partialX_const_mul om hψ₂ p, hψ₂x]; ring
  refine ⟨hψ₂, hψ₂x, hψ₂t, hψ₂xx, hψ₂xxx, hψ₂xt, ⟨fun p ↦ ?_, fun p ↦ ?_⟩⟩
  · rw [hψ₂xx, hψ₂t]; dsimp only [Pi.zero_apply, om] at *; linear_combination ψ₂ p * hk2
  · rw [hψ₂xxx, hψ₂x, hψ₂xt]; dsimp only [Pi.zero_apply]; rw [hk3]; dsimp [k, om]; ring

/-- Non-vacuity witness for the Good Boussinesq Lax pair and bilinear Bäcklund transformation:
on the trivial background `G = 1` (`u = 0`, `uInt = 0`) with `λ = 1`, the traveling exponential
`ψ(x, t) = F(x, t) = exp ((√3 / 2) x + (1 / 4) t)` satisfies both `IsGoodBoussinesqLaxPair` and
`IsBilinearBacklundPair`. -/
theorem exists_nondegenerate_laxPair_and_backlund :
    let F : ℝ × ℝ → ℝ := fun p ↦ Real.exp ((Real.sqrt 3 / 2) * p.1 + (1 / 4 : ℝ) * p.2)
    let G : ℝ × ℝ → ℝ := fun _ ↦ 1
    ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧ (∀ p, 0 < F p) ∧ (∀ p, 0 < G p) ∧ F ≠ G ∧
      IsGoodBoussinesqLaxPair 1 0 0 F ∧ IsBilinearBacklundPair 1 F G := by
  dsimp only
  set F : ℝ × ℝ → ℝ := fun p ↦ Real.exp ((Real.sqrt 3 / 2) * p.1 + (1 / 4 : ℝ) * p.2)
  set G : ℝ × ℝ → ℝ := fun _ ↦ 1
  obtain ⟨hF, _, _, _, _, _, hlax⟩ := travelingExp_laxPair
  have hFpos : ∀ p, 0 < F p := fun p ↦ Real.exp_pos _
  have hGpos : ∀ p, 0 < G p := fun _ ↦ zero_lt_one
  have hFG : F ≠ G := fun heq ↦ by
    have h0 := congrFun heq (1, 0); simp only [F, G, mul_one, mul_zero, add_zero] at h0
    linarith [Real.one_lt_exp_iff.mpr (show (0 : ℝ) < Real.sqrt 3 / 2 by positivity)]
  have hbb : IsBinaryBellBacklundPair 1 (fun r ↦ Real.log (F r)) (fun r ↦ Real.log (F r) + 0) := by
    have h0x : ∂ₓ^[2] (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = 0 := by
      ext p; change ∂ₓ (∂ₓ (fun _ : ℝ × ℝ ↦ (0 : ℝ))) p = 0
      rw [funext (partialX_const 0), partialX_const]
    have h0xt : ∂ₓ (∂ₜ (fun _ : ℝ × ℝ ↦ (0 : ℝ))) = 0 := by
      ext p; rw [funext (partialT_const 0), partialX_const]; rfl
    exact (isBinaryBellBacklundPair_iff_laxPair contDiff_const hF hFpos 1).mpr (by rwa [h0x, h0xt])
  have hbil : IsBilinearBacklundPair 1 F G := by
    have hG : ContDiff ℝ ∞ G := contDiff_const
    rw [isBilinearBacklundPair_iff_binaryBellBacklund hF hG hFpos hGpos 1]
    have hv : (fun r ↦ Real.log (F r / G r)) = fun r ↦ Real.log (F r) := by ext r; simp [G]
    have hw : (fun r ↦ Real.log (F r * G r)) = fun r ↦ Real.log (F r) + 0 := by ext r; simp [G]
    rwa [hv, hw]
  exact ⟨hF, contDiff_const, hFpos, hGpos, hFG, hlax, hbil⟩

end LaxPair

end Papers.arxiv_2305_06853
