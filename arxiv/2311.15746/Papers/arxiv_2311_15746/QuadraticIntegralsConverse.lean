module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15746.QuadraticIntegralsFamily

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Complex.Basic

/-!
# Elementary `(Sys7)` Solution and `(Sys8)` Converse Parameter Necessity

Formalization of the elementary solution to `(Sys7)` when `s₂ = s₃ = s₄ = s₅ = 0` and converse
parameter necessity from `(Sys8)` in Appendix A of
`heisenberg-motion.tex`:
- the auxiliary function `appendixPhi` and elementary solution `appendixH` solving `(Sys7)`
  when `s₂ = s₃ = s₄ = s₅ = 0` (`differentiableAt_appendixH`, `sys7Residual_appendixH_eq_zero`);
- sufficiency (`sys8Residual_appendixH_zero_eq_zero`) and converse parameter necessity
  (`sys8Residual_appendixH_eq_zero_imp_params`) for `(Sys8)`, proving that `c₁ = c₅ = c₆ = c₈ =
  c₉ = s₁ = 0` and `ψ` has vanishing gradient everywhere.

## Main declarations

- `HeisenbergKepler.appendixPhi`, `HeisenbergKepler.appendixH`,
  `HeisenbergKepler.differentiableAt_appendixH`, `HeisenbergKepler.sys7Residual_appendixH_eq_zero`,
  `HeisenbergKepler.sys8Residual_appendixH_zero_eq_zero`,
  `HeisenbergKepler.sys8Residual_appendixH_eq_zero_imp_params`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`, Appendix
`\label{AppendixIntegrals}`):
- Elementary `\eqref{Sys7}` solution (`s₂ = s₃ = s₄ = s₅ = 0`) and `\eqref{Sys8}` parameter
  analysis: `appendixPhi`, `appendixH`, `sys7Residual_appendixH_eq_zero`,
  `sys8Residual_appendixH_zero_eq_zero`, `sys8Residual_appendixH_eq_zero_imp_params`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_15746

namespace HeisenbergKepler

/-! ### Private Calculus Helpers -/

section PrivateSolutionHelpers

private lemma mul_sqrt_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x * √x = x ^ ((3 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos,
      Real.rpow_one]

private lemma partialDeriv_eq_of_hasDerivAt {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} {i : Fin n} {d : ℝ} (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • Pi.single i 1)) d 0) :
    Dynamics.partialDeriv i f x = d := by
  rw [Dynamics.partialDeriv_apply]
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const _)
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single i 1) := by
    simpa using hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt (0 : ℝ) hl).unique hd

private lemma hasDerivAt_coord_add_smul {n : ℕ} (u v : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ (u + t • v) j) (v j) 0 := by
  rw [show (fun t : ℝ ↦ (u + t • v) j) = fun t ↦ u j + t * v j by funext t; simp [smul_eq_mul]]
  simpa using (hasDerivAt_const (0 : ℝ) (u j)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (v j))

private lemma differentiableAt_finCoord {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    DifferentiableAt ℝ (fun w : Fin n → ℝ ↦ w i) u :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).differentiableAt

private lemma differentiableAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hx : g x ≠ 0) : DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hx)

private lemma differentiableAt_cylAngleZ (q : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ ![y 1, y 2]) q :=
  differentiableAt_pi.mpr fun i ↦ by
    fin_cases i <;> [exact differentiableAt_finCoord q 1; exact differentiableAt_finCoord q 2]

private lemma partialDeriv_coord {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    Dynamics.partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, Dynamics.partialDeriv_coord_self]
  · simp only [hij, ↓reduceIte, Dynamics.partialDeriv_coord_of_ne hij]

private lemma partialDeriv_comp_cylAngleZ {f : (Fin 2 → ℝ) → ℝ} {q : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f ![q 1, q 2]) (i : Fin 3) :
    Dynamics.partialDeriv i (fun y : Fin 3 → ℝ ↦ f ![y 1, y 2]) q =
      if i = 0 then 0 else if i = 1 then Dynamics.partialDeriv 0 f ![q 1, q 2]
      else Dynamics.partialDeriv 1 f ![q 1, q 2] := by
  have hcomp := Dynamics.partialDeriv_comp_vec (g := f)
    (φ := fun y : Fin 3 → ℝ ↦ ![y 1, y 2]) (x := q) hf (differentiableAt_cylAngleZ q) i
  change Dynamics.partialDeriv i (fun y : Fin 3 → ℝ ↦ f ![y 1, y 2]) q = _ at hcomp
  rw [hcomp, Fin.sum_univ_two]
  have h0 : (fun y : Fin 3 → ℝ ↦ (![y 1, y 2] : Fin 2 → ℝ) 0) = fun y ↦ y 1 := rfl
  have h1 : (fun y : Fin 3 → ℝ ↦ (![y 1, y 2] : Fin 2 → ℝ) 1) = fun y ↦ y 2 := rfl
  rw [h0, h1, partialDeriv_coord, partialDeriv_coord]
  fin_cases i <;> simp

private lemma hasDerivAt_angleZ_comp {f : (Fin 2 → ℝ) → ℝ} {q : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f ![q 1, q 2]) (i : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ f ![(q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) 1,
        (q + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) 2])
      (if i = 0 then 0 else if i = 1 then Dynamics.partialDeriv 0 f ![q 1, q 2]
      else Dynamics.partialDeriv 1 f ![q 1, q 2]) 0 := by
  let e : Fin 3 → ℝ := Pi.single i 1
  have hl : HasDerivAt (fun t : ℝ ↦ q + t • e) e 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) q).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e)
  have hg : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ f ![y 1, y 2]) q :=
    hf.comp q (differentiableAt_cylAngleZ q)
  have hfd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ f ![y 1, y 2])
      (fderiv ℝ (fun y : Fin 3 → ℝ ↦ f ![y 1, y 2]) q) (q + (0 : ℝ) • e) := by
    simpa using hg.hasFDerivAt
  have hc := hfd.comp_hasDerivAt 0 hl
  have hpd : fderiv ℝ (fun y : Fin 3 → ℝ ↦ f ![y 1, y 2]) q e =
      if i = 0 then 0 else if i = 1 then Dynamics.partialDeriv 0 f ![q 1, q 2]
      else Dynamics.partialDeriv 1 f ![q 1, q 2] := by
    rw [← Dynamics.partialDeriv_apply]; exact partialDeriv_comp_cylAngleZ hf i
  rwa [hpd] at hc

end PrivateSolutionHelpers

/-! ### Elementary Solution to `(Sys7)` and `(Sys8)` Parameter Necessity -/

section ConverseParameterAnalysis

/-- Auxiliary polynomial/trigonometric function `φ(r, θ, z)` in the elementary solution of
`\eqref{Sys7}` when `s₂ = s₃ = s₄ = s₅ = 0`. -/
noncomputable def appendixPhi (c : Fin 9 → ℝ) (q : Fin 3 → ℝ) : ℝ :=
  (c 8 * (q 0) ^ 2 + q 2 * (4 * c 7 + c 2 * (q 0) ^ 2 + c 5 * (q 0) ^ 2 * q 2 -
      4 * c 4 * (q 2) ^ 2)) * Real.cos (2 * q 1) +
    (c 7 * (q 0) ^ 2 + q 2 * (-4 * c 8 + c 1 * (q 0) ^ 2 + c 4 * (q 0) ^ 2 * q 2 +
      4 * c 5 * (q 2) ^ 2)) * Real.sin (2 * q 1) + 8 * q 2 * (c 3 * (q 2) ^ 2 - c 6)

lemma appendixPhi_def (c : Fin 9 → ℝ) (q : Fin 3 → ℝ) : appendixPhi c q =
    (c 8 * (q 0) ^ 2 + q 2 * (4 * c 7 + c 2 * (q 0) ^ 2 + c 5 * (q 0) ^ 2 * q 2 -
        4 * c 4 * (q 2) ^ 2)) * Real.cos (2 * q 1) +
      (c 7 * (q 0) ^ 2 + q 2 * (-4 * c 8 + c 1 * (q 0) ^ 2 + c 4 * (q 0) ^ 2 * q 2 +
        4 * c 5 * (q 2) ^ 2)) * Real.sin (2 * q 1) + 8 * q 2 * (c 3 * (q 2) ^ 2 - c 6) := rfl

/-- Elementary solution `h(r, θ, z) = ψ(θ, z) + k / (4 z √(r^4 + 16 z^2)) * φ(r, θ, z)` to
`\eqref{Sys7}` in the case `s₂ = s₃ = s₄ = s₅ = 0`. -/
noncomputable def appendixH (k : ℝ) (c : Fin 9 → ℝ) (ψ : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) : ℝ :=
  ψ ![q 1, q 2] + (k / (4 * q 2 * √((q 0) ^ 4 + 16 * (q 2) ^ 2))) * appendixPhi c q

lemma appendixH_def (k : ℝ) (c : Fin 9 → ℝ) (ψ : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) :
    appendixH k c ψ q =
      ψ ![q 1, q 2] + (k / (4 * q 2 * √((q 0) ^ 4 + 16 * (q 2) ^ 2))) * appendixPhi c q := rfl

private lemma differentiableAt_appendixPhi (c : Fin 9 → ℝ) (q : Fin 3 → ℝ) :
    DifferentiableAt ℝ (appendixPhi c) q := by
  have h0 := differentiableAt_finCoord q 0; have h1 := differentiableAt_finCoord q 1
  have h2 := differentiableAt_finCoord q 2
  have hp1 := ((h0.fun_pow 2).const_mul (c 8)).fun_add (h2.fun_mul
    ((((differentiableAt_const (4 * c 7)).fun_add ((h0.fun_pow 2).const_mul (c 2))).fun_add
      (((h0.fun_pow 2).const_mul (c 5)).fun_mul h2)).fun_sub ((h2.fun_pow 2).const_mul (4 * c 4))))
  have hp2 := ((h0.fun_pow 2).const_mul (c 7)).fun_add (h2.fun_mul
    ((((differentiableAt_const (-4 * c 8)).fun_add ((h0.fun_pow 2).const_mul (c 1))).fun_add
      (((h0.fun_pow 2).const_mul (c 4)).fun_mul h2)).fun_add ((h2.fun_pow 2).const_mul (4 * c 5))))
  have hp3 := (h2.const_mul 8).fun_mul (((h2.fun_pow 2).const_mul (c 3)).fun_sub
    (differentiableAt_const (c 6)))
  exact ((hp1.fun_mul (Real.differentiableAt_cos.comp q (h1.const_mul 2))).fun_add
    (hp2.fun_mul (Real.differentiableAt_sin.comp q (h1.const_mul 2)))).fun_add hp3

/-- Differentiability of `appendixH k c ψ` at every `q` with `q 2 ≠ 0` when `ψ` is
differentiable at `![q 1, q 2]`. -/
theorem differentiableAt_appendixH (k : ℝ) (c : Fin 9 → ℝ) {ψ : (Fin 2 → ℝ) → ℝ}
    {q : Fin 3 → ℝ} (hz : q 2 ≠ 0) (hψ : DifferentiableAt ℝ ψ ![q 1, q 2]) :
    DifferentiableAt ℝ (appendixH k c ψ) q := by
  have hDpos : 0 < (q 0) ^ 4 + 16 * (q 2) ^ 2 := by positivity
  have hden := ((differentiableAt_finCoord q 2).const_mul 4).fun_mul
    ((((differentiableAt_finCoord q 0).fun_pow 4).fun_add
      (((differentiableAt_finCoord q 2).fun_pow 2).const_mul 16)).sqrt hDpos.ne')
  have hfrac := differentiableAt_fun_div (differentiableAt_const k) hden
    (mul_ne_zero (mul_ne_zero (by norm_num) hz) (Real.sqrt_ne_zero'.mpr hDpos))
  exact (hψ.comp q (differentiableAt_cylAngleZ q)).fun_add
    (hfrac.fun_mul (differentiableAt_appendixPhi c q))

private lemma partialDeriv_appendixH (k : ℝ) (c : Fin 9 → ℝ) {ψ : (Fin 2 → ℝ) → ℝ}
    {q : Fin 3 → ℝ} (hz : q 2 ≠ 0) (hψ : DifferentiableAt ℝ ψ ![q 1, q 2]) :
    let r := q 0; let θ := q 1; let z := q 2; let D := r ^ 4 + 16 * z ^ 2
    let phi_r := 2 * r * (c 8 + z * (c 2 + c 5 * z)) * Real.cos (2 * θ) +
      2 * r * (c 7 + z * (c 1 + c 4 * z)) * Real.sin (2 * θ)
    let phi_th := -2 * (c 8 * r ^ 2 + z * (4 * c 7 + c 2 * r ^ 2 + c 5 * r ^ 2 * z -
        4 * c 4 * z ^ 2)) * Real.sin (2 * θ) +
      2 * (c 7 * r ^ 2 + z * (-4 * c 8 + c 1 * r ^ 2 + c 4 * r ^ 2 * z +
        4 * c 5 * z ^ 2)) * Real.cos (2 * θ)
    let phi_z := (4 * c 7 + c 2 * r ^ 2 + 2 * c 5 * r ^ 2 * z - 12 * c 4 * z ^ 2) *
        Real.cos (2 * θ) +
      (-4 * c 8 + c 1 * r ^ 2 + 2 * c 4 * r ^ 2 * z + 12 * c 5 * z ^ 2) *
        Real.sin (2 * θ) + (24 * c 3 * z ^ 2 - 8 * c 6)
    Dynamics.partialDeriv 0 (appendixH k c ψ) q =
        k * (D * phi_r - 2 * r ^ 3 * appendixPhi c q) / (4 * z * D * √D) ∧
      Dynamics.partialDeriv 1 (appendixH k c ψ) q =
        Dynamics.partialDeriv 0 ψ ![θ, z] + k * phi_th / (4 * z * √D) ∧
      Dynamics.partialDeriv 2 (appendixH k c ψ) q =
        Dynamics.partialDeriv 1 ψ ![θ, z] +
          k * (z * D * phi_z - (r ^ 4 + 32 * z ^ 2) * appendixPhi c q) / (4 * z ^ 2 * D * √D) := by
  intro r θ z D phi_r phi_th phi_z
  have hDpos : 0 < D := by positivity
  have hsne : √D ≠ 0 := Real.sqrt_ne_zero'.mpr hDpos
  have hsq : √D ^ 2 = D := Real.sq_sqrt hDpos.le
  have hdiff := differentiableAt_appendixH k c hz hψ
  have hpd : ∀ i : Fin 3, Dynamics.partialDeriv i (appendixH k c ψ) q =
      (if i = 0 then 0 else if i = 1 then Dynamics.partialDeriv 0 ψ ![θ, z]
        else Dynamics.partialDeriv 1 ψ ![θ, z]) +
        (((0 * (4 * z * √D) - k * (4 * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 2 * √D +
          4 * z * ((4 * r ^ 3 * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 0 +
            32 * z * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 2) / (2 * √D)))) / (4 * z * √D) ^ 2) *
          appendixPhi c q + (k / (4 * z * √D)) *
            (phi_r * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 0 +
              phi_th * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 1 +
              phi_z * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 2)) := fun i ↦ by
    let e : Fin 3 → ℝ := Pi.single i 1
    have h0 := hasDerivAt_coord_add_smul q e 0; have h1 := hasDerivAt_coord_add_smul q e 1
    have h2 := hasDerivAt_coord_add_smul q e 2
    have hp1 := ((h0.fun_pow 2).const_mul (c 8)).fun_add (h2.fun_mul
      ((((hasDerivAt_const 0 (4 * c 7)).fun_add ((h0.fun_pow 2).const_mul (c 2))).fun_add
        (((h0.fun_pow 2).const_mul (c 5)).fun_mul h2)).fun_sub
          ((h2.fun_pow 2).const_mul (4 * c 4))))
    have hp2 := ((h0.fun_pow 2).const_mul (c 7)).fun_add (h2.fun_mul
      ((((hasDerivAt_const 0 (-4 * c 8)).fun_add ((h0.fun_pow 2).const_mul (c 1))).fun_add
        (((h0.fun_pow 2).const_mul (c 4)).fun_mul h2)).fun_add
          ((h2.fun_pow 2).const_mul (4 * c 5))))
    have hp3 := (h2.const_mul 8).fun_mul (((h2.fun_pow 2).const_mul (c 3)).fun_sub
      (hasDerivAt_const 0 (c 6)))
    have hphi : HasDerivAt (fun t : ℝ ↦ appendixPhi c (q + t • e))
        (phi_r * e 0 + phi_th * e 1 + phi_z * e 2) 0 :=
      (((hp1.fun_mul (h1.const_mul 2).cos).fun_add
        (hp2.fun_mul (h1.const_mul 2).sin)).fun_add hp3).congr_deriv (by
          simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one]
          dsimp only [phi_r, phi_th, phi_z]; ring)
    have hDl := (h0.fun_pow 4).fun_add ((h2.fun_pow 2).const_mul 16)
    have hden := (h2.const_mul 4).fun_mul
      (HasDerivAt.sqrt (f := fun t : ℝ ↦ (q + t • e) 0 ^ 4 + 16 * (q + t • e) 2 ^ 2) hDl
        (by simpa using hDpos.ne'))
    have hfrac := (hasDerivAt_const (0 : ℝ) k).fun_div hden
      (by simpa using mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hz) hsne)
    refine partialDeriv_eq_of_hasDerivAt hdiff ((hasDerivAt_angleZ_comp hψ i).fun_add
      ((hfrac.fun_mul hphi).congr_deriv ?_))
    simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one]
    dsimp only [D, r, z, e]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hpd 0]; dsimp only [r, θ, z]; simp; field_simp [hz, hsne, hDpos.ne']
    rw [hsq]; dsimp only [D]; ring
  · rw [hpd 1]; dsimp only [r, θ, z]; simp; field_simp [hz, hsne]
  · rw [hpd 2]; dsimp only [r, θ, z]; simp; field_simp [hz, hsne, hDpos.ne']
    rw [hsq]; dsimp only [D]; ring

/-- When `s₂ = s₃ = s₄ = s₅ = 0`, `appendixH k c ψ` satisfies `\eqref{Sys7}` identically at
every point `q` with `q 2 ≠ 0` where `ψ` is differentiable at `![q 1, q 2]`. -/
theorem sys7Residual_appendixH_eq_zero (k : ℝ) (c : Fin 9 → ℝ) {s : Fin 5 → ℝ}
    (hs1 : s 1 = 0) (hs2 : s 2 = 0) (hs3 : s 3 = 0) (hs4 : s 4 = 0)
    (ψ : (Fin 2 → ℝ) → ℝ) {q : Fin 3 → ℝ} (hz : q 2 ≠ 0)
    (hψ : DifferentiableAt ℝ ψ ![q 1, q 2]) :
    sys7Residual k c s (appendixH k c ψ) q = 0 := by
  obtain ⟨hr, _, _⟩ := partialDeriv_appendixH k c hz hψ
  set D := q 0 ^ 4 + 16 * q 2 ^ 2
  have hDpos : 0 ≤ D := by positivity
  have hDne : D ≠ 0 := fun _ ↦ hz (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0 ^ 2)]))
  have hsne : √D ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hDpos hDne.symm)
  have hterm : D ^ ((3 : ℝ) / 2) * Dynamics.partialDeriv 0 (appendixH k c ψ) q =
      k * (D * (2 * q 0 * (c 8 + q 2 * (c 2 + c 5 * q 2)) * Real.cos (2 * q 1) +
        2 * q 0 * (c 7 + q 2 * (c 1 + c 4 * q 2)) * Real.sin (2 * q 1)) -
        2 * q 0 ^ 3 * appendixPhi c q) / (4 * q 2) := by
    rw [hr, ← mul_sqrt_eq_rpow_three_halves hDpos]; field_simp [hz, hDne, hsne]
  rw [sys7Residual_def, hterm, hs1, hs2, hs3, hs4, appendixPhi_def]
  dsimp only [D]; field_simp [hz]; ring

private lemma sys8Residual_appendixH_eq (k : ℝ) (c : Fin 9 → ℝ) {s : Fin 5 → ℝ}
    (hs1 : s 1 = 0) (hs2 : s 2 = 0) (hs3 : s 3 = 0) (hs4 : s 4 = 0)
    (ψ : (Fin 2 → ℝ) → ℝ) {q : Fin 3 → ℝ} (hz : q 2 ≠ 0)
    (hψ : DifferentiableAt ℝ ψ ![q 1, q 2]) :
    let r := q 0; let θ := q 1; let z := q 2
    let R8 := (c 4 * z ^ 2 - c 7) * Real.sin (2 * θ) + (c 5 * z ^ 2 - c 8) * Real.cos (2 * θ)
    let R6 := 8 * c 0 * z ^ 2 + 4 * z * (c 4 * z ^ 2 + c 7) * Real.cos (2 * θ) -
      4 * z * (c 5 * z ^ 2 + c 8) * Real.sin (2 * θ)
    4 * z ^ 2 * sys8Residual k c s (appendixH k c ψ) q =
      4 * z ^ 2 * (r ^ 4 + 16 * z ^ 2) ^ ((3 : ℝ) / 2) *
          (r ^ 2 * Dynamics.partialDeriv 1 ψ ![θ, z] + 2 * Dynamics.partialDeriv 0 ψ ![θ, z]) +
        k * (R8 * (r ^ 8 + 64 * z ^ 2 * r ^ 4 + 256 * z ^ 4) +
          R6 * r ^ 2 * (r ^ 4 - 16 * z ^ 2) - 128 * s 0 * z ^ 3 * r ^ 4) := by
  intro r θ z R8 R6
  obtain ⟨_, hth, hz'⟩ := partialDeriv_appendixH k c hz hψ
  set D := q 0 ^ 4 + 16 * q 2 ^ 2
  have hDpos : 0 ≤ D := by positivity
  have hDne : D ≠ 0 := fun _ ↦ hz (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0 ^ 2)]))
  have hsne : √D ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hDpos hDne.symm)
  set c2θ := Real.cos (2 * q 1); set s2θ := Real.sin (2 * q 1); set Φ := appendixPhi c q
  set pz1 := 24 * c 3 * q 2 ^ 2 - 8 * c 6
  set pzc := 4 * c 7 + c 2 * q 0 ^ 2 + 2 * c 5 * q 0 ^ 2 * q 2 - 12 * c 4 * q 2 ^ 2
  set pzs := -4 * c 8 + c 1 * q 0 ^ 2 + 2 * c 4 * q 0 ^ 2 * q 2 + 12 * c 5 * q 2 ^ 2
  set ptc := 2 * (c 7 * q 0 ^ 2 + q 2 * (-4 * c 8 + c 1 * q 0 ^ 2 + c 4 * q 0 ^ 2 * q 2 +
    4 * c 5 * q 2 ^ 2))
  set pts := -2 * (c 8 * q 0 ^ 2 + q 2 * (4 * c 7 + c 2 * q 0 ^ 2 + c 5 * q 0 ^ 2 * q 2 -
    4 * c 4 * q 2 ^ 2))
  set Φ1 := 8 * q 2 * (c 3 * q 2 ^ 2 - c 6)
  set Φc := c 8 * q 0 ^ 2 + q 2 * (4 * c 7 + c 2 * q 0 ^ 2 + c 5 * q 0 ^ 2 * q 2 -
    4 * c 4 * q 2 ^ 2)
  set Φs := c 7 * q 0 ^ 2 + q 2 * (-4 * c 8 + c 1 * q 0 ^ 2 + c 4 * q 0 ^ 2 * q 2 +
    4 * c 5 * q 2 ^ 2)
  set pz := pzc * c2θ + pzs * s2θ + pz1
  set pt := pts * s2θ + ptc * c2θ
  have hsplit : q 0 ^ 2 * Dynamics.partialDeriv 2 (appendixH k c ψ) q +
      2 * Dynamics.partialDeriv 1 (appendixH k c ψ) q =
      (q 0 ^ 2 * Dynamics.partialDeriv 1 ψ ![q 1, q 2] +
        2 * Dynamics.partialDeriv 0 ψ ![q 1, q 2]) +
        k * (q 0 ^ 2 * (q 2 * D * pz - (q 0 ^ 4 + 32 * q 2 ^ 2) * Φ) + 2 * q 2 * D * pt) /
          (4 * q 2 ^ 2 * D * √D) := by
    rw [hth, hz']; dsimp only [pz, pt, pz1, pzc, pzs, ptc, pts]
    field_simp [hz, hDne, hsne]; ring
  have hterm : 4 * q 2 ^ 2 * (D ^ ((3 : ℝ) / 2) *
      (q 0 ^ 2 * Dynamics.partialDeriv 2 (appendixH k c ψ) q +
        2 * Dynamics.partialDeriv 1 (appendixH k c ψ) q)) =
      4 * q 2 ^ 2 * D ^ ((3 : ℝ) / 2) *
          (q 0 ^ 2 * Dynamics.partialDeriv 1 ψ ![q 1, q 2] +
            2 * Dynamics.partialDeriv 0 ψ ![q 1, q 2]) +
        k * (q 0 ^ 2 * (q 2 * D * pz - (q 0 ^ 4 + 32 * q 2 ^ 2) * Φ) + 2 * q 2 * D * pt) := by
    rw [hsplit, mul_add, mul_add, ← mul_sqrt_eq_rpow_three_halves hDpos]
    field_simp [hz, hDne, hsne]
  have hΦ : Φ = Φc * c2θ + Φs * s2θ + Φ1 := appendixPhi_def c q
  set r1 := 2 * c 0 * q 0 ^ 2 * (q 0 ^ 4 - 16 * q 2 ^ 2) -
    4 * q 0 ^ 2 * q 2 * (8 * c 6 + 8 * s 0 * q 0 ^ 2 + c 3 * (q 0 ^ 4 + 8 * q 2 ^ 2))
  set rc := q 0 ^ 2 * (4 * c 8 * q 0 ^ 2 + c 1 * (q 0 ^ 4 + 16 * q 2 ^ 2) - 2 * q 2 * (-8 * c 7 +
    2 * c 2 * q 0 ^ 2 + c 4 * q 0 ^ 4 + 6 * c 5 * q 0 ^ 2 * q 2 - 8 * c 4 * q 2 ^ 2))
  set rs := q 0 ^ 2 * (-4 * c 7 * q 0 ^ 2 + c 2 * (q 0 ^ 4 + 16 * q 2 ^ 2) + 2 * q 2 * (8 * c 8 +
    2 * c 1 * q 0 ^ 2 - c 5 * q 0 ^ 4 + 6 * c 4 * q 0 ^ 2 * q 2 + 8 * c 5 * q 2 ^ 2))
  set P1 := 4 * q 2 ^ 2 * r1 + q 0 ^ 2 * (q 2 * D * pz1 - (q 0 ^ 4 + 32 * q 2 ^ 2) * Φ1)
  set Pc := -4 * q 2 ^ 2 * rc + q 0 ^ 2 * (q 2 * D * pzc - (q 0 ^ 4 + 32 * q 2 ^ 2) * Φc) +
    2 * q 2 * D * ptc
  set Ps := 4 * q 2 ^ 2 * rs + q 0 ^ 2 * (q 2 * D * pzs - (q 0 ^ 4 + 32 * q 2 ^ 2) * Φs) +
    2 * q 2 * D * pts
  have h1 : P1 = 8 * c 0 * q 2 ^ 2 * q 0 ^ 2 * (q 0 ^ 4 - 16 * q 2 ^ 2) -
      128 * s 0 * q 2 ^ 3 * q 0 ^ 4 := by dsimp only [P1, r1, pz1, Φ1, D]; ring
  have hc : Pc = (c 5 * q 2 ^ 2 - c 8) * (q 0 ^ 8 + 64 * q 2 ^ 2 * q 0 ^ 4 + 256 * q 2 ^ 4) +
      4 * q 2 * (c 4 * q 2 ^ 2 + c 7) * q 0 ^ 2 * (q 0 ^ 4 - 16 * q 2 ^ 2) := by
    dsimp only [Pc, rc, pzc, Φc, ptc, D]; ring
  have hs : Ps = (c 4 * q 2 ^ 2 - c 7) * (q 0 ^ 8 + 64 * q 2 ^ 2 * q 0 ^ 4 + 256 * q 2 ^ 4) -
      4 * q 2 * (c 5 * q 2 ^ 2 + c 8) * q 0 ^ 2 * (q 0 ^ 4 - 16 * q 2 ^ 2) := by
    dsimp only [Ps, rs, pzs, Φs, pts, D]; ring
  have hsum : P1 + c2θ * Pc + s2θ * Ps =
      R8 * (q 0 ^ 8 + 64 * q 2 ^ 2 * q 0 ^ 4 + 256 * q 2 ^ 4) +
        R6 * q 0 ^ 2 * (q 0 ^ 4 - 16 * q 2 ^ 2) - 128 * s 0 * q 2 ^ 3 * q 0 ^ 4 := by
    rw [h1, hc, hs]; dsimp only [R8, R6]; ring
  have hgrp : 4 * q 2 ^ 2 * (r1 - rc * c2θ + rs * s2θ) +
      (q 0 ^ 2 * (q 2 * D * pz - (q 0 ^ 4 + 32 * q 2 ^ 2) * Φ) + 2 * q 2 * D * pt) =
      P1 + c2θ * Pc + s2θ * Ps := by
    dsimp only [P1, Pc, Ps, pz, pt]; rw [hΦ]; ring
  rw [sys8Residual_def, hs1, hs2, hs3, hs4]
  simp only [mul_zero, neg_zero, zero_mul, add_zero, sub_zero]
  have h_res_eq : 4 * z ^ 2 * (D ^ ((3 : ℝ) / 2) *
        (q 0 ^ 2 * Dynamics.partialDeriv 2 (appendixH k c ψ) q +
          2 * Dynamics.partialDeriv 1 (appendixH k c ψ) q) +
      2 * c 0 * k * q 0 ^ 2 * (q 0 ^ 4 - 16 * q 2 ^ 2) -
      k * q 0 ^ 2 * (4 * c 8 * q 0 ^ 2 + c 1 * (q 0 ^ 4 + 16 * q 2 ^ 2) - 2 * q 2 * (-8 * c 7 +
        2 * c 2 * q 0 ^ 2 + c 4 * q 0 ^ 4 + 6 * c 5 * q 0 ^ 2 * q 2 - 8 * c 4 * q 2 ^ 2)) *
        Real.cos (2 * q 1) +
      k * q 0 ^ 2 * (-4 * c 7 * q 0 ^ 2 + c 2 * (q 0 ^ 4 + 16 * q 2 ^ 2) + 2 * q 2 * (8 * c 8 +
        2 * c 1 * q 0 ^ 2 - c 5 * q 0 ^ 4 + 6 * c 4 * q 0 ^ 2 * q 2 + 8 * c 5 * q 2 ^ 2)) *
        Real.sin (2 * q 1) -
      4 * k * q 0 ^ 2 * q 2 * (8 * c 6 + 8 * s 0 * q 0 ^ 2 + c 3 * (q 0 ^ 4 + 8 * q 2 ^ 2))) =
      4 * q 2 ^ 2 * (D ^ ((3 : ℝ) / 2) *
        (q 0 ^ 2 * Dynamics.partialDeriv 2 (appendixH k c ψ) q +
          2 * Dynamics.partialDeriv 1 (appendixH k c ψ) q)) +
        k * (4 * q 2 ^ 2 * (r1 - rc * c2θ + rs * s2θ)) := by
    dsimp only [z, r1, rc, rs, c2θ, s2θ]; ring
  have hk_eq := hgrp.trans hsum
  dsimp only [r, θ, z]
  rw [h_res_eq, hterm]
  linear_combination k * hk_eq

/-- When `ψ = 0`, `c 0 = c 4 = c 5 = c 7 = c 8 = 0`, and `s = 0`, `appendixH k c 0` satisfies
`\eqref{Sys8}` identically for all `q` with `q 2 ≠ 0`. -/
theorem sys8Residual_appendixH_zero_eq_zero (k : ℝ) {c : Fin 9 → ℝ}
    (hc0 : c 0 = 0) (hc4 : c 4 = 0) (hc5 : c 5 = 0) (hc7 : c 7 = 0) (hc8 : c 8 = 0)
    {q : Fin 3 → ℝ} (hz : q 2 ≠ 0) :
    sys8Residual k c 0 (appendixH k c 0) q = 0 := by
  have heq := sys8Residual_appendixH_eq k c (s := 0) rfl rfl rfl rfl (fun _ ↦ (0 : ℝ)) hz
    (differentiableAt_const 0)
  have h00 : Dynamics.partialDeriv 0 (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) ![q 1, q 2] = 0 :=
    Dynamics.partialDeriv_const 0 0 _
  have h01 : Dynamics.partialDeriv 1 (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) ![q 1, q 2] = 0 :=
    Dynamics.partialDeriv_const 1 0 _
  dsimp only at heq
  rw [hc0, hc4, hc5, hc7, hc8, h00, h01] at heq
  norm_num at heq
  exact heq.resolve_left hz

private lemma const_of_partialDeriv_eq_zero_off_z0 {ψ : (Fin 2 → ℝ) → ℝ}
    (hψ : Differentiable ℝ ψ)
    (hpd : ∀ θ z : ℝ, z ≠ 0 →
      Dynamics.partialDeriv 0 ψ ![θ, z] = 0 ∧ Dynamics.partialDeriv 1 ψ ![θ, z] = 0) :
    ∀ tz : Fin 2 → ℝ, ψ tz = ψ ![0, 1] := by
  have hfd0 : ∀ x : Fin 2 → ℝ, x 1 ≠ 0 → fderiv ℝ ψ x = 0 := fun x hx ↦ by
    have hx' : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    have h0 := hpd (x 0) (x 1) hx; rw [← hx'] at h0
    ext v
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
    rw [hv, map_add, map_smul, map_smul, ← Dynamics.partialDeriv_apply,
      ← Dynamics.partialDeriv_apply, h0.1, h0.2, smul_zero, smul_zero, add_zero]; rfl
  have hconst_half : ∀ (s : Set (Fin 2 → ℝ)), Convex ℝ s → (∀ x ∈ s, x 1 ≠ 0) →
      ∀ x ∈ s, ∀ y ∈ s, ψ x = ψ y := fun s hs hnz x hx y hy ↦ by
    have h0 : ‖ψ y - ψ x‖ ≤ 0 * ‖y - x‖ := hs.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hψ w) (fun w hw ↦ by rw [hfd0 w (hnz w hw), norm_zero]) hx hy
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h0; exact h0.symm
  have hpos : ∀ x y : Fin 2 → ℝ, 0 < x 1 → 0 < y 1 → ψ x = ψ y := fun x y hx hy ↦
    hconst_half {w : Fin 2 → ℝ | 0 < w 1} (fun u hu v hv a b ha hb hab ↦ by
      change 0 < a * u 1 + b * v 1; change 0 < u 1 at hu; change 0 < v 1 at hv
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith [mul_pos ha' hu, mul_nonneg hb hv.le]) (fun _ h ↦ ne_of_gt h) x hx y hy
  have hneg : ∀ x y : Fin 2 → ℝ, x 1 < 0 → y 1 < 0 → ψ x = ψ y := fun x y hx hy ↦
    hconst_half {w : Fin 2 → ℝ | w 1 < 0} (fun u hu v hv a b ha hb hab ↦ by
      change a * u 1 + b * v 1 < 0; change u 1 < 0 at hu; change v 1 < 0 at hv
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith [mul_pos ha' (neg_pos.mpr hu), mul_nonneg hb (neg_nonneg.mpr hv.le)])
      (fun _ h ↦ ne_of_lt h) x hx y hy
  have hzero_eq : ∀ θ : ℝ, ψ ![θ, 0] = ψ ![0, 1] ∧ ψ ![θ, 0] = ψ ![0, -1] := fun θ ↦ by
    have hcont : Continuous (fun τ : ℝ ↦ ψ ![θ, τ]) := hψ.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i <;> [exact continuous_const; exact continuous_id])
    exact ⟨tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦
        hpos ![0, 1] ![θ, τ] one_pos hτ)),
      tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 0)))
      (tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦
        hneg ![0, -1] ![θ, τ] (by norm_num) hτ))⟩
  have hpm : ψ ![0, -1] = ψ ![0, 1] := (hzero_eq 0).2.symm.trans (hzero_eq 0).1
  intro tz
  rcases lt_trichotomy (tz 1) 0 with hlt | heq | hgt
  · exact (hneg tz ![0, -1] hlt (by norm_num)).trans hpm
  · rw [show tz = ![tz 0, 0] by ext i; fin_cases i <;> simp [heq]]; exact (hzero_eq (tz 0)).1
  · exact hpos tz ![0, 1] hgt one_pos

private lemma sys8Residual_appendixH_eq_zero_pointwise {k : ℝ} (hk : k ≠ 0) (c : Fin 9 → ℝ)
    {s : Fin 5 → ℝ} (hs1 : s 1 = 0) (hs2 : s 2 = 0) (hs3 : s 3 = 0) (hs4 : s 4 = 0)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    (hsys : ∀ q : Fin 3 → ℝ, 0 < q 0 → q 2 ≠ 0 →
      sys8Residual k c s (appendixH k c ψ) q = 0) (θ z : ℝ) (hz : z ≠ 0) :
    Dynamics.partialDeriv 0 ψ ![θ, z] = 0 ∧
      Dynamics.partialDeriv 1 ψ ![θ, z] = 0 ∧ s 0 = 0 ∧
      (c 4 * z ^ 2 - c 7) * Real.sin (2 * θ) + (c 5 * z ^ 2 - c 8) * Real.cos (2 * θ) = 0 ∧
      8 * c 0 * z ^ 2 + 4 * z * (c 4 * z ^ 2 + c 7) * Real.cos (2 * θ) -
        4 * z * (c 5 * z ^ 2 + c 8) * Real.sin (2 * θ) = 0 := by
  set ψth := Dynamics.partialDeriv 0 ψ ![θ, z]; set ψz := Dynamics.partialDeriv 1 ψ ![θ, z]
  set R8 := (c 4 * z ^ 2 - c 7) * Real.sin (2 * θ) + (c 5 * z ^ 2 - c 8) * Real.cos (2 * θ)
  set R6 := 8 * c 0 * z ^ 2 + 4 * z * (c 4 * z ^ 2 + c 7) * Real.cos (2 * θ) -
    4 * z * (c 5 * z ^ 2 + c 8) * Real.sin (2 * θ)
  let R : Polynomial ℝ := Polynomial.C R8 * (Polynomial.X ^ 4 + Polynomial.C (64 * z ^ 2) *
      Polynomial.X ^ 2 + Polynomial.C (256 * z ^ 4)) + Polynomial.C R6 * Polynomial.X *
      (Polynomial.X ^ 2 - Polynomial.C (16 * z ^ 2)) - Polynomial.C (128 * s 0 * z ^ 3) *
      Polynomial.X ^ 2
  let P : Polynomial ℝ := Polynomial.C (16 * z ^ 4) * (Polynomial.X ^ 2 +
      Polynomial.C (16 * z ^ 2)) ^ 3 * (Polynomial.C ψz * Polynomial.X +
      Polynomial.C (2 * ψth)) ^ 2 - Polynomial.C (k ^ 2) * R ^ 2
  have hP_eval : ∀ u ∈ Set.Ioi (0 : ℝ), P.IsRoot u := fun u hu ↦ by
    set r := √u; have hr2 : r ^ 2 = u := Real.sq_sqrt (le_of_lt hu)
    have heq := sys8Residual_appendixH_eq k c hs1 hs2 hs3 hs4 ψ (q := ![r, θ, z]) hz (hψ ![θ, z])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq
    rw [hsys ![r, θ, z] (Real.sqrt_pos.mpr hu) hz, mul_zero,
      ← mul_sqrt_eq_rpow_three_halves (by positivity : 0 ≤ r ^ 4 + 16 * z ^ 2)] at heq
    set S := R8 * (u ^ 4 + 64 * z ^ 2 * u ^ 2 + 256 * z ^ 4) +
      R6 * u * (u ^ 2 - 16 * z ^ 2) - 128 * s 0 * z ^ 3 * u ^ 2
    have hiso : 4 * z ^ 2 * (u ^ 2 + 16 * z ^ 2) * √(u ^ 2 + 16 * z ^ 2) *
        (u * ψz + 2 * ψth) = -(k * S) := by
      have hr4 : r ^ 4 = u ^ 2 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]
      have hr8 : r ^ 8 = u ^ 4 := by rw [show r ^ 8 = (r ^ 4) ^ 2 by ring, hr4]; ring
      rw [hr2, hr4, hr8] at heq
      change 0 = 4 * z ^ 2 * ((u ^ 2 + 16 * z ^ 2) * √(u ^ 2 + 16 * z ^ 2)) *
          (u * ψz + 2 * ψth) + k * S at heq
      linarith
    have hsq : (4 * z ^ 2 * (u ^ 2 + 16 * z ^ 2) * (ψz * u + 2 * ψth)) ^ 2 *
        (u ^ 2 + 16 * z ^ 2) = (k * S) ^ 2 := by
      have hs : √(u ^ 2 + 16 * z ^ 2) ^ 2 = u ^ 2 + 16 * z ^ 2 := Real.sq_sqrt (by positivity)
      have hsq' := congrArg (fun x : ℝ ↦ x ^ 2) hiso
      linear_combination hsq' -
        (4 * z ^ 2 * (u ^ 2 + 16 * z ^ 2) * (u * ψz + 2 * ψth)) ^ 2 * hs
    have hReval : R.eval u = S := by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, R, S]
    have hPeval : P.eval u = 16 * z ^ 4 * (u ^ 2 + 16 * z ^ 2) ^ 3 * (ψz * u + 2 * ψth) ^ 2 -
        k ^ 2 * (R.eval u) ^ 2 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, P]
    rw [Polynomial.IsRoot, hPeval, hReval]; linear_combination hsq
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.Ioi_infinite (0 : ℝ)).mono hP_eval)
  have hC := congrArg (Polynomial.eval₂ Complex.ofRealHom (4 * Complex.I * (z : ℂ))) hP0
  simp only [Polynomial.eval₂_zero, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Complex.ofRealHom_eq_coe, P] at hC
  have hI2 : (4 * Complex.I * (z : ℂ)) ^ 2 = -((16 * z ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [mul_pow, mul_pow, Complex.I_sq]; ring
  rw [show (4 * Complex.I * (z : ℂ)) ^ 2 + ((16 * z ^ 2 : ℝ) : ℂ) = 0 by
    rw [hI2]; push_cast; ring,
    zero_pow (by norm_num), mul_zero, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hC
  have hR0 : R.eval₂ Complex.ofRealHom (4 * Complex.I * (z : ℂ)) = 0 := hC.elim
    (fun h ↦ absurd (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp h)) hk)
    eq_zero_of_pow_eq_zero
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Complex.ofRealHom_eq_coe, R] at hR0
  rw [show (4 * Complex.I * (z : ℂ)) ^ 4 = ((256 * z ^ 4 : ℝ) : ℂ) by
    rw [show (4 * Complex.I * (z : ℂ)) ^ 4 = ((4 * Complex.I * (z : ℂ)) ^ 2) ^ 2 by ring, hI2]
    push_cast; ring, hI2] at hR0
  have hR0' : ((-512 * z ^ 4 * R8 + 2048 * s 0 * z ^ 5 : ℝ) : ℂ) +
      ((-128 * z ^ 3 * R6 : ℝ) : ℂ) * Complex.I = 0 := by
    convert hR0 using 1; push_cast; ring
  have him := congrArg Complex.im hR0'; have hre := congrArg Complex.re hR0'
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
    mul_zero, zero_add, add_zero, mul_one, Complex.zero_im, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, sub_zero, Complex.zero_re] at him hre
  have hR6_zero : R6 = 0 := (mul_eq_zero.mp him).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hz))
  have hR8_eq : R8 = 4 * s 0 * z := by
    have : -512 * z ^ 4 * (R8 - 4 * s 0 * z) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 4 hz))]
  have hquad : ∀ u : ℝ, 0 < u →
      16 * z ^ 4 * (ψz * u + 2 * ψth) ^ 2 = k ^ 2 * R8 ^ 2 * (u ^ 2 + 16 * z ^ 2) :=
    fun u _ ↦ by
      have hPu := congrArg (Polynomial.eval u) hP0
      simp only [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, P, R]
        at hPu
      rw [hR6_zero, hR8_eq] at hPu
      have hfac : 16 * z ^ 4 * (u ^ 2 + 16 * z ^ 2) ^ 3 * (ψz * u + 2 * ψth) ^ 2 -
          k ^ 2 * (4 * s 0 * z * (u ^ 4 + 64 * z ^ 2 * u ^ 2 + 256 * z ^ 4) +
            0 * u * (u ^ 2 - 16 * z ^ 2) - 128 * s 0 * z ^ 3 * u ^ 2) ^ 2 =
          (u ^ 2 + 16 * z ^ 2) ^ 3 * (16 * z ^ 4 * (ψz * u + 2 * ψth) ^ 2 -
            k ^ 2 * (4 * s 0 * z) ^ 2 * (u ^ 2 + 16 * z ^ 2)) := by ring
      rw [hfac, mul_eq_zero] at hPu
      have hres := hPu.resolve_left (by positivity : (u ^ 2 + 16 * z ^ 2) ^ 3 ≠ 0)
      rw [← hR8_eq] at hres; linarith
  have hu1 := hquad 1 (by norm_num); have hu2 := hquad 2 (by norm_num)
  have hu3 := hquad 3 (by norm_num)
  set A := 16 * z ^ 4 * ψz ^ 2 - k ^ 2 * R8 ^ 2; set B := 64 * z ^ 4 * ψz * ψth
  set C0 := 64 * z ^ 4 * ψth ^ 2 - 16 * k ^ 2 * R8 ^ 2 * z ^ 2
  have hA0 : A = 0 := by linarith
  have hB0 : B = 0 := by linarith
  have hC0 : C0 = 0 := by linarith
  have hprod0 : ψz * ψth = 0 := (mul_eq_zero.mp (show 64 * z ^ 4 * (ψz * ψth) = 0 by
    dsimp only [B] at hB0; linarith)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 4 hz))
  have hR8_zero : R8 = 0 := by
    rcases mul_eq_zero.mp hprod0 with h | h
    · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (show k ^ 2 * R8 ^ 2 = 0 by
        dsimp only [A] at hA0; rw [h] at hA0; linarith)).resolve_left (pow_ne_zero 2 hk))
    · have h16 : 16 * (k ^ 2 * R8 ^ 2) * z ^ 2 = 0 := by
        dsimp only [C0] at hC0; rw [h] at hC0; linarith
      have hkR : k ^ 2 * R8 ^ 2 = 0 := ((mul_eq_zero.mp h16).resolve_right
        (pow_ne_zero 2 hz) |> mul_eq_zero.mp).resolve_left (by norm_num)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hkR).resolve_left (pow_ne_zero 2 hk))
  have hψz_zero : ψz = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (show 16 * z ^ 4 * ψz ^ 2 = 0 by
    dsimp only [A] at hA0; rw [hR8_zero] at hA0; linarith)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 4 hz)))
  have hψth_zero : ψth = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (show 64 * z ^ 4 * ψth ^ 2 = 0 by
    dsimp only [C0] at hC0; rw [hR8_zero] at hC0; linarith)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 4 hz)))
  exact ⟨hψth_zero, hψz_zero, (mul_eq_zero.mp (by linarith : 4 * z * s 0 = 0)).resolve_left
    (mul_ne_zero (by norm_num) hz), hR8_zero, hR6_zero⟩

/-- Converse parameter necessity for `\eqref{Sys8}`: when `k ≠ 0`, `s₂ = s₃ = s₄ = s₅ = 0`, and
`ψ` is differentiable everywhere, if `appendixH k c ψ` satisfies `\eqref{Sys8}` for all `r > 0`,
`θ`, and `z ≠ 0`, then `c₁ = c₅ = c₆ = c₈ = c₉ = s₁ = 0` (`c 0 = c 4 = c 5 = c 7 = c 8 = s 0 = 0`)
and `ψ` has vanishing gradient everywhere. -/
theorem sys8Residual_appendixH_eq_zero_imp_params {k : ℝ} (hk : k ≠ 0) (c : Fin 9 → ℝ)
    {s : Fin 5 → ℝ} (hs1 : s 1 = 0) (hs2 : s 2 = 0) (hs3 : s 3 = 0) (hs4 : s 4 = 0)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    (hsys : ∀ q : Fin 3 → ℝ, 0 < q 0 → q 2 ≠ 0 →
      sys8Residual k c s (appendixH k c ψ) q = 0) :
    c 0 = 0 ∧ c 4 = 0 ∧ c 5 = 0 ∧ c 7 = 0 ∧ c 8 = 0 ∧ s 0 = 0 ∧
      ∀ tz : Fin 2 → ℝ, Dynamics.partialDeriv 0 ψ tz = 0 ∧ Dynamics.partialDeriv 1 ψ tz = 0 := by
  have hpoint := sys8Residual_appendixH_eq_zero_pointwise hk c hs1 hs2 hs3 hs4 hψ hsys
  obtain ⟨_, _, hs0, hR8_0, hR6_0⟩ := hpoint 0 1 one_ne_zero
  obtain ⟨_, _, _, hR8_pi4, hR6_pi4⟩ := hpoint (Real.pi / 4) 1 one_ne_zero
  obtain ⟨_, _, _, _, hR6_pi2⟩ := hpoint (Real.pi / 2) 1 one_ne_zero
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, one_pow, mul_one, sub_zero] at hR8_0 hR6_0
  rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    Real.cos_pi_div_two] at hR8_pi4 hR6_pi4
  rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi] at hR6_pi2
  have hc4 : c 4 = 0 := by linarith
  have hc7 : c 7 = 0 := by linarith
  have hc5 : c 5 = 0 := by linarith
  have hc8 : c 8 = 0 := by linarith
  have hc0 : c 0 = 0 := by linarith
  have hψ_const : ψ = fun _ ↦ ψ ![0, 1] := funext (const_of_partialDeriv_eq_zero_off_z0 hψ
    fun θ z hz ↦ ⟨(hpoint θ z hz).1, (hpoint θ z hz).2.1⟩)
  refine ⟨hc0, hc4, hc5, hc7, hc8, hs0, fun tz ↦ ?_⟩
  rw [hψ_const, Dynamics.partialDeriv_const, Dynamics.partialDeriv_const]; exact ⟨rfl, rfl⟩

end ConverseParameterAnalysis

end HeisenbergKepler

end Papers.arxiv_2311_15746
