module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Kozlov, "Conservation laws of mean
   field games equations", arXiv:2305.06871 (v1), https://arxiv.org/abs/2305.06871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06871.Defs
public import Papers.arxiv_2305_06871.Generators
public import Papers.arxiv_2305_06871.DeterminingEqs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lie Point Symmetry Admissibility and Branch Predicates for the 1D MFG System

Establishes the vector-space structure of Lie point symmetries, derivative formulas for canonical
Hamiltonian and coupling families, sufficiency (admissibility) of every basis, special, and
repaired logarithmic symmetry generator, and the branch predicates used by the necessity proofs in
`SymmetryClassification` and `SymmetrySpecialCases`.

## Main declarations

- `EqOnGen`, `genShiftT`, `genShiftT2`, `isLieSymmetry_zero`, `isLieSymmetry_smul`,
  `isLieSymmetry_add`: generator equality on a domain and vector-space structure of symmetries.
- `isLieSymmetry_genX1`, `isLieSymmetry_genX2`, `isLieSymmetry_genX3`, `isLieSymmetry_genXf`,
  `isLieSymmetry_genXa4`, `isLieSymmetry_genXa4_cubic`, `isLieSymmetry_genXa4_quadratic`,
  `isLieSymmetry_genXc4`, `isLieSymmetry_genXb4`, `isLieSymmetry_genXc`,
  `isLieSymmetry_genXc5`, `isLieSymmetry_genXLog`, `isLieSymmetry_genXZLog`: admissibility of
  all basis, special, and logarithmic symmetry generators.
- `IsGenericHamiltonian`, `IsBasicOrLogSymmetry`, `IsPowerHBasis`, `IsExpHBasis`,
  `IsQuadraticHBasis`, `IsLogHBasis`, `IsZLogHBasis`: canonical branch predicates.
- `deriv_eq_on`, `rpow_sub_one_mul`, `deriv_rpow_pos`, `derivs_power_H`–`derivs_z2log_H`: shared
  derivative identities reused by the necessity classification modules.

## Source correspondence

Corresponds to the sufficiency direction and symmetry basis definitions of Section 4, Theorem 4.1
(`\label{theorem-symmetries}`, equations `\label{basis}`–`\label{special_5b}`), Table 1, and
Remark 4.2 of Roman Kozlov, *Conservation laws of mean field games equations* (`arXiv:2305.06871v1`,
`main.tex`), together with the repaired logarithmic Hamiltonian
branches and quadratic-Hamiltonian power-coupling branch documented in
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2305_06871

public section

/-! ### Domain Equality, Shift Generators, and Linearity of Lie Symmetries -/

/-- Pointwise equality of two `PointGenerator`s on a coordinate domain `Ω`. -/
def EqOnGen (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (X Y : PointGenerator) : Prop :=
  ∀ p ∈ Ω, X.ξt p = Y.ξt p ∧ X.ξx p = Y.ξx p ∧ X.ηu p = Y.ηu p ∧ X.ηm p = Y.ηm p

lemma eqOnGen_def (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (X Y : PointGenerator) :
    EqOnGen Ω X Y =
      (∀ p ∈ Ω, X.ξt p = Y.ξt p ∧ X.ξx p = Y.ξx p ∧ X.ηu p = Y.ηu p ∧ X.ηm p = Y.ηm p) := by
  rfl

@[simp]
lemma eqOnGen_iff {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {X Y : PointGenerator} :
    EqOnGen Ω X Y ↔
      ∀ p ∈ Ω, X.ξt p = Y.ξt p ∧ X.ξx p = Y.ξx p ∧ X.ηu p = Y.ηu p ∧ X.ηm p = Y.ηm p := by
  rfl

/-- Linear-in-`t` value-function shift `t ∂_u` compensating an additive constant in `f(m)`. -/
def genShiftT : PointGenerator :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun q ↦ q.1, fun _ ↦ 0⟩

/-- Quadratic-in-`t` value-function shift `t² ∂_u` compensating an additive constant in
`f(m) = α m² + c₀` for the projective generator `X_5^c`. -/
def genShiftT2 : PointGenerator :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun q ↦ q.1 ^ 2, fun _ ↦ 0⟩

@[simp] lemma genShiftT_ξt (q : ℝ × ℝ × ℝ × ℝ) : genShiftT.ξt q = 0 := by rfl
@[simp] lemma genShiftT_ξx (q : ℝ × ℝ × ℝ × ℝ) : genShiftT.ξx q = 0 := by rfl
@[simp] lemma genShiftT_ηu (q : ℝ × ℝ × ℝ × ℝ) : genShiftT.ηu q = q.1 := by rfl
@[simp] lemma genShiftT_ηm (q : ℝ × ℝ × ℝ × ℝ) : genShiftT.ηm q = 0 := by rfl

@[simp] lemma genShiftT2_ξt (q : ℝ × ℝ × ℝ × ℝ) : genShiftT2.ξt q = 0 := by rfl
@[simp] lemma genShiftT2_ξx (q : ℝ × ℝ × ℝ × ℝ) : genShiftT2.ξx q = 0 := by rfl
@[simp] lemma genShiftT2_ηu (q : ℝ × ℝ × ℝ × ℝ) : genShiftT2.ηu q = q.1 ^ 2 := by rfl
@[simp] lemma genShiftT2_ηm (q : ℝ × ℝ × ℝ × ℝ) : genShiftT2.ηm q = 0 := by rfl

private lemma pT_zero (p : ℝ × ℝ × ℝ × ℝ) : pT (0 : ℝ × ℝ × ℝ × ℝ → ℝ) p = 0 := by
  rw [pT_def]; exact deriv_const p.1 0
private lemma pX_zero (p : ℝ × ℝ × ℝ × ℝ) : pX (0 : ℝ × ℝ × ℝ × ℝ → ℝ) p = 0 := by
  rw [pX_def]; exact deriv_const p.2.1 0
private lemma pU_zero (p : ℝ × ℝ × ℝ × ℝ) : pU (0 : ℝ × ℝ × ℝ × ℝ → ℝ) p = 0 := by
  rw [pU_def]; exact deriv_const p.2.2.1 0
private lemma pM_zero (p : ℝ × ℝ × ℝ × ℝ) : pM (0 : ℝ × ℝ × ℝ × ℝ → ℝ) p = 0 := by
  rw [pM_def]; exact deriv_const p.2.2.2 0

private lemma pT_smul (c : ℝ) (g : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    pT (c • g) p = c * pT g p := by rw [pT_def, pT_def]; exact deriv_const_mul_field c
private lemma pX_smul (c : ℝ) (g : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    pX (c • g) p = c * pX g p := by rw [pX_def, pX_def]; exact deriv_const_mul_field c
private lemma pU_smul (c : ℝ) (g : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    pU (c • g) p = c * pU g p := by rw [pU_def, pU_def]; exact deriv_const_mul_field c
private lemma pM_smul (c : ℝ) (g : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    pM (c • g) p = c * pM g p := by rw [pM_def, pM_def]; exact deriv_const_mul_field c

private lemma p_smul_fun {d : (ℝ × ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ × ℝ → ℝ}
    (h : ∀ (c : ℝ) g p, d (c • g) p = c * d g p) (c : ℝ) (g : ℝ × ℝ × ℝ × ℝ → ℝ) :
    d (c • g) = c • d g := funext fun p ↦ h c g p

/-- Differentiability along the `t`-coordinate slice of a 4-variable function. -/
lemma diffAt_t4 {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun t' : ℝ ↦ g (t', p.2.1, p.2.2.1, p.2.2.2)) p.1 :=
  hg.comp p.1 (differentiableAt_id.prodMk ((differentiableAt_const _).prodMk
    ((differentiableAt_const _).prodMk (differentiableAt_const _))))
/-- Differentiability along the `x`-coordinate slice of a 4-variable function. -/
lemma diffAt_x4 {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun x' : ℝ ↦ g (p.1, x', p.2.2.1, p.2.2.2)) p.2.1 :=
  hg.comp p.2.1 ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk
    ((differentiableAt_const _).prodMk (differentiableAt_const _))))
/-- Differentiability along the `u`-coordinate slice of a 4-variable function. -/
lemma diffAt_u4 {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun u' : ℝ ↦ g (p.1, p.2.1, u', p.2.2.2)) p.2.2.1 :=
  hg.comp p.2.2.1 ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
    (differentiableAt_id.prodMk (differentiableAt_const _))))
/-- Differentiability along the `m`-coordinate slice of a 4-variable function. -/
lemma diffAt_m4 {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun m' : ℝ ↦ g (p.1, p.2.1, p.2.2.1, m')) p.2.2.2 :=
  hg.comp p.2.2.2 ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
    ((differentiableAt_const _).prodMk differentiableAt_id)))

private lemma pT_add_at {g₁ g₂ : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (h1 : DifferentiableAt ℝ g₁ p) (h2 : DifferentiableAt ℝ g₂ p) :
    pT (g₁ + g₂) p = pT g₁ p + pT g₂ p := by
  rw [pT_def, pT_def, pT_def]; exact deriv_add (diffAt_t4 h1) (diffAt_t4 h2)
private lemma pX_add_at {g₁ g₂ : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (h1 : DifferentiableAt ℝ g₁ p) (h2 : DifferentiableAt ℝ g₂ p) :
    pX (g₁ + g₂) p = pX g₁ p + pX g₂ p := by
  rw [pX_def, pX_def, pX_def]; exact deriv_add (diffAt_x4 h1) (diffAt_x4 h2)
private lemma pU_add_at {g₁ g₂ : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (h1 : DifferentiableAt ℝ g₁ p) (h2 : DifferentiableAt ℝ g₂ p) :
    pU (g₁ + g₂) p = pU g₁ p + pU g₂ p := by
  rw [pU_def, pU_def, pU_def]; exact deriv_add (diffAt_u4 h1) (diffAt_u4 h2)
private lemma pM_add_at {g₁ g₂ : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (h1 : DifferentiableAt ℝ g₁ p) (h2 : DifferentiableAt ℝ g₂ p) :
    pM (g₁ + g₂) p = pM g₁ p + pM g₂ p := by
  rw [pM_def, pM_def, pM_def]; exact deriv_add (diffAt_m4 h1) (diffAt_m4 h2)

private lemma jetDxx_add_at {g₁ g₂ : ℝ × ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)}
    {p : ℝ × ℝ × ℝ × ℝ} (hΩ : IsOpen Ω) (hp : p ∈ Ω)
    (h1 : ContDiffOn ℝ 2 g₁ Ω) (h2 : ContDiffOn ℝ 2 g₂ Ω) (ux mx uxx mxx : ℝ) :
    jetDxx (g₁ + g₂) p ux mx uxx mxx =
      jetDxx g₁ p ux mx uxx mxx + jetDxx g₂ p ux mx uxx mxx := by
  have hc1 := h1.contDiffAt (hΩ.mem_nhds hp); have hc2 := h2.contDiffAt (hΩ.mem_nhds hp)
  have hd1 := hc1.differentiableAt (by simp); have hd2 := hc2.differentiableAt (by simp)
  have hSnd : ∀ (d₁ d₂ : (ℝ × ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ × ℝ → ℝ),
      (∀ f₁ f₂, f₁ =ᶠ[nhds p] f₂ → d₁ f₁ p = d₁ f₂ p) →
      (∀ f₁ f₂, DifferentiableAt ℝ f₁ p → DifferentiableAt ℝ f₂ p →
        d₁ (f₁ + f₂) p = d₁ f₁ p + d₁ f₂ p) →
      (∀ q, DifferentiableAt ℝ g₁ q → DifferentiableAt ℝ g₂ q →
        d₂ (g₁ + g₂) q = d₂ g₁ q + d₂ g₂ q) →
      DifferentiableAt ℝ (d₂ g₁) p → DifferentiableAt ℝ (d₂ g₂) p →
      d₁ (d₂ (g₁ + g₂)) p = d₁ (d₂ g₁) p + d₁ (d₂ g₂) p := fun d₁ d₂ hCg hA1 hA2 hD1 hD2 ↦
    (hCg (d₂ (g₁ + g₂)) (d₂ g₁ + d₂ g₂) (Filter.eventually_of_mem (hΩ.mem_nhds hp) fun q hq ↦
      hA2 q ((h1.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp))
        ((h2.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)))).trans (hA1 _ _ hD1 hD2)
  have hCgX : ∀ f₁ f₂, f₁ =ᶠ[nhds p] f₂ → pX f₁ p = pX f₂ p := fun f₁ f₂ h ↦
    pX_def f₁ ▸ pX_def f₂ ▸ Filter.EventuallyEq.deriv_eq ((continuousAt_const.prodMk
      (continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const))).eventually h)
  have hCgU : ∀ f₁ f₂, f₁ =ᶠ[nhds p] f₂ → pU f₁ p = pU f₂ p := fun f₁ f₂ h ↦
    pU_def f₁ ▸ pU_def f₂ ▸ Filter.EventuallyEq.deriv_eq ((continuousAt_const.prodMk
      (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const))).eventually h)
  have hCgM : ∀ f₁ f₂, f₁ =ᶠ[nhds p] f₂ → pM f₁ p = pM f₂ p := fun f₁ f₂ h ↦
    pM_def f₁ ▸ pM_def f₂ ▸ Filter.EventuallyEq.deriv_eq ((continuousAt_const.prodMk
      (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))).eventually h)
  have hX1 := (contDiffAt_pX (m := 1) hc1).differentiableAt (by simp)
  have hX2 := (contDiffAt_pX (m := 1) hc2).differentiableAt (by simp)
  have hU1 := (contDiffAt_pU (m := 1) hc1).differentiableAt (by simp)
  have hU2 := (contDiffAt_pU (m := 1) hc2).differentiableAt (by simp)
  have hM1 := (contDiffAt_pM (m := 1) hc1).differentiableAt (by simp)
  have hM2 := (contDiffAt_pM (m := 1) hc2).differentiableAt (by simp)
  simp only [jetDxx_apply, pU_add_at hd1 hd2, pM_add_at hd1 hd2,
    hSnd pX pX hCgX (fun _ _ ↦ pX_add_at) (fun _ ↦ pX_add_at) hX1 hX2,
    hSnd pX pU hCgX (fun _ _ ↦ pX_add_at) (fun _ ↦ pU_add_at) hU1 hU2,
    hSnd pX pM hCgX (fun _ _ ↦ pX_add_at) (fun _ ↦ pM_add_at) hM1 hM2,
    hSnd pU pU hCgU (fun _ _ ↦ pU_add_at) (fun _ ↦ pU_add_at) hU1 hU2,
    hSnd pU pM hCgU (fun _ _ ↦ pU_add_at) (fun _ ↦ pM_add_at) hM1 hM2,
    hSnd pM pM hCgM (fun _ _ ↦ pM_add_at) (fun _ ↦ pM_add_at) hM1 hM2]; ring

/-- The zero generator is a Lie point symmetry for every `(ε, H, f, Ω, I_H)`. -/
theorem isLieSymmetry_zero (ε : ℝ) (H f : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (I_H : Set ℝ) :
    IsLieSymmetry ε H f Ω I_H 0 := by
  refine isLieSymmetry_iff.mpr ⟨isSmoothGenerator_iff.mpr
    ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩,
    fun p _ ux _ ut mt mx utx mtx ↦ ?_⟩
  have hz : ∀ d : (ℝ × ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ × ℝ → ℝ,
      (∀ q, d 0 q = 0) → d (0 : ℝ × ℝ × ℝ × ℝ → ℝ) = 0 := fun _ hd ↦ funext hd
  simp only [detE1_apply, detE2_apply, zetaUt_apply, zetaMt_apply, zetaUx_apply, zetaMx_apply,
    zetaUxx_apply, zetaMxx_apply, jetDt_apply, jetDx_apply, jetDxx_apply, zero_ξt, zero_ξx,
    zero_ηu, zero_ηm, Pi.zero_apply, hz pX pX_zero, hz pU pU_zero, hz pM pM_zero,
    pT_zero, pX_zero, pU_zero, pM_zero]
  exact ⟨by ring, by ring⟩

/-- Scalar multiples of a Lie point symmetry remain Lie point symmetries. -/
theorem isLieSymmetry_smul {ε : ℝ} {H f : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ}
    {X : PointGenerator} (c : ℝ) (hX : IsLieSymmetry ε H f Ω I_H X) :
    IsLieSymmetry ε H f Ω I_H (c • X) := by
  rcases isLieSymmetry_iff.mp hX with ⟨hS, hDet⟩
  rcases isSmoothGenerator_iff.mp hS with ⟨h1, h2, h3, h4⟩
  refine isLieSymmetry_iff.mpr ⟨isSmoothGenerator_iff.mpr
    ⟨contDiffOn_const.mul h1, contDiffOn_const.mul h2, contDiffOn_const.mul h3,
      contDiffOn_const.mul h4⟩, fun p hp ux hux ut mt mx utx mtx ↦ ?_⟩
  rcases hDet p hp ux hux ut mt mx utx mtx with ⟨hE1, hE2⟩
  refine ⟨?_, ?_⟩
  · rw [show detE1 ε H f (c • X) p ut mt ux mx utx = c * detE1 ε H f X p ut mt ux mx utx by
      simp only [detE1_apply, zetaUt_apply, zetaUx_apply, zetaUxx_apply, jetDt_apply, jetDx_apply,
        jetDxx_apply, smul_ξt, smul_ξx, smul_ηu, smul_ηm, Pi.smul_apply, smul_eq_mul,
        p_smul_fun pX_smul, p_smul_fun pU_smul, p_smul_fun pM_smul,
        pT_smul, pX_smul, pU_smul, pM_smul]; ring, hE1, mul_zero]
  · rw [show detE2 ε H f (c • X) p ut mt ux mx utx mtx = c * detE2 ε H f X p ut mt ux mx utx mtx by
      simp only [detE2_apply, zetaMt_apply, zetaMx_apply, zetaMxx_apply, zetaUx_apply,
        zetaUxx_apply, jetDt_apply, jetDx_apply, jetDxx_apply, smul_ξt, smul_ξx, smul_ηu, smul_ηm,
        Pi.smul_apply, smul_eq_mul, p_smul_fun pX_smul, p_smul_fun pU_smul, p_smul_fun pM_smul,
        pT_smul, pX_smul, pU_smul, pM_smul]; ring, hE2, mul_zero]

/-- The sum of two Lie point symmetries on an open domain `Ω` is a Lie point symmetry. -/
theorem isLieSymmetry_add {ε : ℝ} {H f : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ}
    {X Y : PointGenerator} (hΩ : IsOpen Ω)
    (hX : IsLieSymmetry ε H f Ω I_H X) (hY : IsLieSymmetry ε H f Ω I_H Y) :
    IsLieSymmetry ε H f Ω I_H (X + Y) := by
  rcases isLieSymmetry_iff.mp hX with ⟨hSX, hDetX⟩; rcases isLieSymmetry_iff.mp hY with ⟨hSY, hDetY⟩
  rcases isSmoothGenerator_iff.mp hSX with ⟨hX1, hX2, hX3, hX4⟩
  rcases isSmoothGenerator_iff.mp hSY with ⟨hY1, hY2, hY3, hY4⟩
  refine isLieSymmetry_iff.mpr ⟨isSmoothGenerator_iff.mpr
    ⟨hX1.add hY1, hX2.add hY2, hX3.add hY3, hX4.add hY4⟩,
    fun p hp ux hux ut mt mx utx mtx ↦ ?_⟩
  rcases hDetX p hp ux hux ut mt mx utx mtx with ⟨hEX1, hEX2⟩
  rcases hDetY p hp ux hux ut mt mx utx mtx with ⟨hEY1, hEY2⟩
  have hD : ∀ {g : ℝ × ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 3 g Ω → DifferentiableAt ℝ g p :=
    fun hg ↦ (hg.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have h2 : ∀ {g : ℝ × ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 3 g Ω → ContDiffOn ℝ 2 g Ω :=
    fun hg ↦ hg.of_le (by norm_num)
  have hDt : ∀ {g₁ g₂}, ContDiffOn ℝ 3 g₁ Ω → ContDiffOn ℝ 3 g₂ Ω →
      ∀ a b, jetDt (g₁ + g₂) p a b = jetDt g₁ p a b + jetDt g₂ p a b := fun hg1 hg2 a b ↦ by
    simp only [jetDt_apply, pT_add_at (hD hg1) (hD hg2), pU_add_at (hD hg1) (hD hg2),
      pM_add_at (hD hg1) (hD hg2)]; ring
  have hDx : ∀ {g₁ g₂}, ContDiffOn ℝ 3 g₁ Ω → ContDiffOn ℝ 3 g₂ Ω →
      ∀ a b, jetDx (g₁ + g₂) p a b = jetDx g₁ p a b + jetDx g₂ p a b := fun hg1 hg2 a b ↦ by
    simp only [jetDx_apply, pX_add_at (hD hg1) (hD hg2), pU_add_at (hD hg1) (hD hg2),
      pM_add_at (hD hg1) (hD hg2)]; ring
  refine ⟨?_, ?_⟩
  · rw [show detE1 ε H f (X + Y) p ut mt ux mx utx =
        detE1 ε H f X p ut mt ux mx utx + detE1 ε H f Y p ut mt ux mx utx by
      simp only [detE1_apply, zetaUt_apply, zetaUx_apply, zetaUxx_apply, add_ξt, add_ξx, add_ηu,
        add_ηm, Pi.add_apply, hDt hX1 hY1, hDt hX2 hY2, hDt hX3 hY3, hDx hX1 hY1, hDx hX2 hY2,
        hDx hX3 hY3, jetDxx_add_at hΩ hp (h2 hX1) (h2 hY1), jetDxx_add_at hΩ hp (h2 hX2) (h2 hY2),
        jetDxx_add_at hΩ hp (h2 hX3) (h2 hY3)]; ring, hEX1, hEY1, add_zero]
  · rw [show detE2 ε H f (X + Y) p ut mt ux mx utx mtx =
        detE2 ε H f X p ut mt ux mx utx mtx + detE2 ε H f Y p ut mt ux mx utx mtx by
      simp only [detE2_apply, zetaMt_apply, zetaMx_apply, zetaMxx_apply, zetaUx_apply,
        zetaUxx_apply, add_ξt, add_ξx, add_ηu, add_ηm, Pi.add_apply, hDt hX1 hY1, hDt hX2 hY2,
        hDt hX4 hY4, hDx hX1 hY1, hDx hX2 hY2, hDx hX3 hY3, hDx hX4 hY4,
        jetDxx_add_at hΩ hp (h2 hX1) (h2 hY1), jetDxx_add_at hΩ hp (h2 hX2) (h2 hY2),
        jetDxx_add_at hΩ hp (h2 hX3) (h2 hY3), jetDxx_add_at hΩ hp (h2 hX4) (h2 hY4)]; ring,
      hEX2, hEY2, add_zero]

/-! ### Shared Derivative Helpers for Canonical Hamiltonians and Couplings -/

/-- Two functions agreeing on an open set have the same derivative at every point of the set. -/
lemma deriv_eq_on {f g : ℝ → ℝ} {I : Set ℝ} {z : ℝ} (hI : IsOpen I) (hz : z ∈ I)
    (h : ∀ y ∈ I, f y = g y) : deriv f z = deriv g z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hI.mem_nhds hz) h)

/-- Real-power identity `y ^ (r - 1) * y = y ^ r` for `y > 0`. -/
lemma rpow_sub_one_mul {r y : ℝ} (hy : 0 < y) : y ^ (r - 1) * y = y ^ r := by
  rw [← Real.rpow_add_one (ne_of_gt hy), sub_add_cancel]

/-- Derivative of `y ↦ y ^ r` at `z > 0`. -/
lemma deriv_rpow_pos {r z : ℝ} (hz : 0 < z) :
    deriv (fun y : ℝ ↦ y ^ r) z = r * z ^ (r - 1) :=
  (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz))).deriv

/-- First four derivatives of `H(z) = z ^ p / p + h₂ z²` on an open positive set. -/
lemma derivs_power_H {H : ℝ → ℝ} {I_H : Set ℝ} {p h₂ z : ℝ} (hp : p ≠ 0)
    (hIH : IsOpen I_H) (hPos : I_H ⊆ Set.Ioi 0) (hH : ∀ y ∈ I_H, H y = y ^ p / p + h₂ * y ^ 2)
    (hz : z ∈ I_H) :
    deriv H z = z ^ (p - 1) + 2 * h₂ * z ∧ deriv (deriv H) z = (p - 1) * z ^ (p - 2) + 2 * h₂ ∧
    deriv (deriv (deriv H)) z = (p - 1) * (p - 2) * z ^ (p - 3) ∧
    deriv (deriv (deriv (deriv H))) z = (p - 1) * (p - 2) * (p - 3) * z ^ (p - 4) := by
  have d1 : ∀ y ∈ I_H, deriv H y = y ^ (p - 1) + 2 * h₂ * y := fun y hy ↦ by
    rw [deriv_eq_on hIH hy hH]
    exact (((Real.hasDerivAt_rpow_const (p := p) (Or.inl (ne_of_gt (hPos hy)))).div_const p).add
      ((hasDerivAt_pow 2 y).const_mul h₂)).deriv.trans (by field_simp; ring)
  have d2 : ∀ y ∈ I_H, deriv (deriv H) y = (p - 1) * y ^ (p - 2) + 2 * h₂ := fun y hy ↦ by
    rw [deriv_eq_on hIH hy d1]
    exact ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (ne_of_gt (hPos hy)))).add
      ((hasDerivAt_id y).const_mul (2 * h₂))).deriv.trans
      (by rw [show p - 1 - 1 = p - 2 by ring]; ring)
  have d3 : ∀ y ∈ I_H, deriv (deriv (deriv H)) y = (p - 1) * (p - 2) * y ^ (p - 3) := fun y hy ↦ by
    rw [deriv_eq_on hIH hy d2, deriv_add_const, deriv_const_mul_field, deriv_rpow_pos (hPos hy),
      show p - 2 - 1 = p - 3 by ring]; ring
  exact ⟨d1 z hz, d2 z hz, d3 z hz, by
    rw [deriv_eq_on hIH hz d3, deriv_const_mul_field, deriv_rpow_pos (hPos hz),
      show p - 3 - 1 = p - 4 by ring]; ring⟩

/-- First four derivatives of `H(z) = exp(k z) / k + h₂ z²` on an open set. -/
lemma derivs_exp_H {H : ℝ → ℝ} {I_H : Set ℝ} {k h₂ z : ℝ} (hk : k ≠ 0)
    (hIH : IsOpen I_H) (hH : ∀ y ∈ I_H, H y = Real.exp (k * y) / k + h₂ * y ^ 2) (hz : z ∈ I_H) :
    deriv H z = Real.exp (k * z) + 2 * h₂ * z ∧
    deriv (deriv H) z = k * Real.exp (k * z) + 2 * h₂ ∧
    deriv (deriv (deriv H)) z = k ^ 2 * Real.exp (k * z) ∧
    deriv (deriv (deriv (deriv H))) z = k ^ 3 * Real.exp (k * z) := by
  have hE : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (k * t)) (k * Real.exp (k * y)) y :=
    fun y ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ k * t) k y := by
        simpa using (hasDerivAt_id y).const_mul k
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (k * y)).comp y h1
  have d1 : ∀ y ∈ I_H, deriv H y = Real.exp (k * y) + 2 * h₂ * y := fun y hy ↦ by
    rw [deriv_eq_on hIH hy hH]
    exact (((hE y).div_const k).add ((hasDerivAt_pow 2 y).const_mul h₂)).deriv.trans
      (by field_simp; ring)
  have d2 : ∀ y ∈ I_H, deriv (deriv H) y = k * Real.exp (k * y) + 2 * h₂ := fun y hy ↦ by
    rw [deriv_eq_on hIH hy d1]
    exact ((hE y).add ((hasDerivAt_id y).const_mul (2 * h₂))).deriv.trans (by ring)
  have d3 : ∀ y ∈ I_H, deriv (deriv (deriv H)) y = k ^ 2 * Real.exp (k * y) := fun y hy ↦ by
    rw [deriv_eq_on hIH hy d2, deriv_add_const, deriv_const_mul_field, (hE y).deriv]; ring
  exact ⟨d1 z hz, d2 z hz, d3 z hz, by
    rw [deriv_eq_on hIH hz d3, deriv_const_mul_field, (hE z).deriv]; ring⟩

/-- First three derivatives of `H(z) = z² / 2` on an open set. -/
lemma derivs_quad_H {H : ℝ → ℝ} {I_H : Set ℝ} {z : ℝ} (hIH : IsOpen I_H)
    (hH : ∀ y ∈ I_H, H y = y ^ 2 / 2) (hz : z ∈ I_H) :
    deriv H z = z ∧ deriv (deriv H) z = 1 ∧ deriv (deriv (deriv H)) z = 0 := by
  have d1 : ∀ y ∈ I_H, deriv H y = y := fun y hy ↦ by
    rw [deriv_eq_on hIH hy hH]; exact ((hasDerivAt_pow 2 y).div_const 2).deriv.trans (by ring)
  have d2 : ∀ y ∈ I_H, deriv (deriv H) y = 1 := fun y hy ↦ by rw [deriv_eq_on hIH hy d1, deriv_id'']
  exact ⟨d1 z hz, d2 z hz, by rw [deriv_eq_on hIH hz d2, deriv_const]⟩

/-- First four derivatives of `H(z) = z³ / 3` on an open set. -/
lemma derivs_cubic_H {H : ℝ → ℝ} {I_H : Set ℝ} {z : ℝ} (hIH : IsOpen I_H)
    (hH : ∀ y ∈ I_H, H y = y ^ 3 / 3) (hz : z ∈ I_H) :
    deriv H z = z ^ 2 ∧ deriv (deriv H) z = 2 * z ∧
    deriv (deriv (deriv H)) z = 2 ∧ deriv (deriv (deriv (deriv H))) z = 0 := by
  have d1 : ∀ y ∈ I_H, deriv H y = y ^ 2 := fun y hy ↦ by
    rw [deriv_eq_on hIH hy hH]; exact ((hasDerivAt_pow 3 y).div_const 3).deriv.trans (by ring)
  have d2 : ∀ y ∈ I_H, deriv (deriv H) y = 2 * y := fun y hy ↦ by
    rw [deriv_eq_on hIH hy d1]; exact (hasDerivAt_pow 2 y).deriv.trans (by ring)
  have d3 : ∀ y ∈ I_H, deriv (deriv (deriv H)) y = 2 := fun y hy ↦ by
    rw [deriv_eq_on hIH hy d2]; exact ((hasDerivAt_id y).const_mul 2).deriv.trans (by ring)
  exact ⟨d1 z hz, d2 z hz, d3 z hz, by rw [deriv_eq_on hIH hz d3, deriv_const]⟩

/-- First four derivatives of `H(z) = ln z + h₂ z²` on an open positive set. -/
lemma derivs_log_H {H : ℝ → ℝ} {I_H : Set ℝ} {h₂ z : ℝ} (hIH : IsOpen I_H)
    (hPos : I_H ⊆ Set.Ioi 0) (hH : ∀ y ∈ I_H, H y = Real.log y + h₂ * y ^ 2) (hz : z ∈ I_H) :
    deriv H z = z⁻¹ + 2 * h₂ * z ∧ deriv (deriv H) z = -(z ^ 2)⁻¹ + 2 * h₂ ∧
    deriv (deriv (deriv H)) z = 2 / z ^ 3 ∧ deriv (deriv (deriv (deriv H))) z = -6 / z ^ 4 := by
  have d1 : ∀ y ∈ I_H, deriv H y = y⁻¹ + 2 * h₂ * y := fun y hy ↦ by
    rw [deriv_eq_on hIH hy hH]
    exact ((Real.hasDerivAt_log (ne_of_gt (hPos hy))).add
      ((hasDerivAt_pow 2 y).const_mul h₂)).deriv.trans (by ring)
  have d2 : ∀ y ∈ I_H, deriv (deriv H) y = -(y ^ 2)⁻¹ + 2 * h₂ := fun y hy ↦ by
    rw [deriv_eq_on hIH hy d1]
    exact ((hasDerivAt_inv (ne_of_gt (hPos hy))).add
      ((hasDerivAt_id y).const_mul (2 * h₂))).deriv.trans (by ring)
  have d3 : ∀ y ∈ I_H, deriv (deriv (deriv H)) y = 2 / y ^ 3 := fun y hy ↦ by
    have hy0 := ne_of_gt (hPos hy); rw [deriv_eq_on hIH hy d2, deriv_add_const]
    exact ((hasDerivAt_pow 2 y).inv (pow_ne_zero 2 hy0)).neg.deriv.trans (by field_simp; ring)
  refine ⟨d1 z hz, d2 z hz, d3 z hz, ?_⟩
  have hz0 := ne_of_gt (hPos hz)
  rw [deriv_eq_on hIH hz (fun y hy ↦ (d3 y hy).trans (div_eq_mul_inv _ _)), deriv_const_mul_field]
  change 2 * deriv (fun y : ℝ ↦ y ^ 3)⁻¹ z = -6 / z ^ 4
  rw [((hasDerivAt_pow 3 z).inv (pow_ne_zero 3 hz0)).deriv]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; field_simp; ring

/-- First four derivatives of `H(z) = z ln z + h₂ z²` on an open positive set. -/
lemma derivs_zlog_H {H : ℝ → ℝ} {I_H : Set ℝ} {h₂ z : ℝ} (hIH : IsOpen I_H)
    (hPos : I_H ⊆ Set.Ioi 0) (hH : ∀ y ∈ I_H, H y = y * Real.log y + h₂ * y ^ 2) (hz : z ∈ I_H) :
    deriv H z = Real.log z + 1 + 2 * h₂ * z ∧ deriv (deriv H) z = z⁻¹ + 2 * h₂ ∧
    deriv (deriv (deriv H)) z = -(z ^ 2)⁻¹ ∧ deriv (deriv (deriv (deriv H))) z = 2 / z ^ 3 := by
  have d1 : ∀ y ∈ I_H, deriv H y = Real.log y + 1 + 2 * h₂ * y := fun y hy ↦ by
    have hy0 := ne_of_gt (hPos hy); rw [deriv_eq_on hIH hy hH]
    exact (((hasDerivAt_id y).mul (Real.hasDerivAt_log hy0)).add
      ((hasDerivAt_pow 2 y).const_mul h₂)).deriv.trans (by simp only [id_eq]; field_simp; ring)
  have d2 : ∀ y ∈ I_H, deriv (deriv H) y = y⁻¹ + 2 * h₂ := fun y hy ↦ by
    rw [deriv_eq_on hIH hy d1]
    exact (((Real.hasDerivAt_log (ne_of_gt (hPos hy))).add_const 1).add
      ((hasDerivAt_id y).const_mul (2 * h₂))).deriv.trans (by ring)
  have d3 : ∀ y ∈ I_H, deriv (deriv (deriv H)) y = -(y ^ 2)⁻¹ := fun y hy ↦ by
    rw [deriv_eq_on hIH hy d2, deriv_add_const]; exact (hasDerivAt_inv (ne_of_gt (hPos hy))).deriv
  exact ⟨d1 z hz, d2 z hz, d3 z hz, by
    have hz0 := ne_of_gt (hPos hz); rw [deriv_eq_on hIH hz d3]
    exact ((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hz0)).neg.deriv.trans (by field_simp; ring)⟩

/-- First four derivatives of `H(z) = z² ln z + h₂ z²` on an open positive set. -/
lemma derivs_z2log_H {H : ℝ → ℝ} {I_H : Set ℝ} {h₂ z : ℝ} (hIH : IsOpen I_H)
    (hPos : I_H ⊆ Set.Ioi 0) (hH : ∀ y ∈ I_H, H y = y ^ 2 * Real.log y + h₂ * y ^ 2)
    (hz : z ∈ I_H) :
    deriv H z = 2 * z * Real.log z + (1 + 2 * h₂) * z ∧
    deriv (deriv H) z = 2 * Real.log z + (3 + 2 * h₂) ∧
    deriv (deriv (deriv H)) z = 2 / z ∧ deriv (deriv (deriv (deriv H))) z = -2 / z ^ 2 := by
  have d1 : ∀ y ∈ I_H, deriv H y = 2 * y * Real.log y + (1 + 2 * h₂) * y := fun y hy ↦ by
    have hy0 := ne_of_gt (hPos hy); rw [deriv_eq_on hIH hy hH]
    exact (((hasDerivAt_pow 2 y).mul (Real.hasDerivAt_log hy0)).add
      ((hasDerivAt_pow 2 y).const_mul h₂)).deriv.trans (by field_simp; ring)
  have d2 : ∀ y ∈ I_H, deriv (deriv H) y = 2 * Real.log y + (3 + 2 * h₂) := fun y hy ↦ by
    have hy0 := ne_of_gt (hPos hy); rw [deriv_eq_on hIH hy d1]
    exact (((((hasDerivAt_id y).const_mul 2).mul (Real.hasDerivAt_log hy0)).add
      ((hasDerivAt_id y).const_mul (1 + 2 * h₂)))).deriv.trans
      (by simp only [id_eq]; field_simp; ring)
  have d3 : ∀ y ∈ I_H, deriv (deriv (deriv H)) y = 2 / y := fun y hy ↦ by
    rw [deriv_eq_on hIH hy d2, deriv_add_const, deriv_const_mul_field,
      (Real.hasDerivAt_log (ne_of_gt (hPos hy))).deriv, div_eq_mul_inv]
  exact ⟨d1 z hz, d2 z hz, d3 z hz, by
    have hz0 := ne_of_gt (hPos hz)
    rw [deriv_eq_on hIH hz (fun y hy ↦ (d3 y hy).trans (div_eq_mul_inv _ _)),
      deriv_const_mul_field, (hasDerivAt_inv hz0).deriv]; field_simp⟩

private lemma deriv_log_f {f : ℝ → ℝ} {If : Set ℝ} {α c₀ m : ℝ} (hIf : IsOpen If)
    (hPos : If ⊆ Set.Ioi 0) (hf : ∀ y ∈ If, f y = α * Real.log y + c₀) (hm : m ∈ If) :
    deriv f m = α / m := by
  rw [deriv_eq_on hIf hm hf, deriv_add_const, deriv_const_mul_field,
    (Real.hasDerivAt_log (ne_of_gt (hPos hm))).deriv, div_eq_mul_inv]

private lemma deriv_pow_f {f : ℝ → ℝ} {If : Set ℝ} {α γ m : ℝ} (hIf : IsOpen If)
    (hPos : If ⊆ Set.Ioi 0) (hf : ∀ y ∈ If, f y = α * y ^ γ) (hm : m ∈ If) :
    deriv f m = α * γ * m ^ (γ - 1) := by
  rw [deriv_eq_on hIf hm hf, deriv_const_mul_field, deriv_rpow_pos (hPos hm)]; ring

private lemma deriv_sq_f {f : ℝ → ℝ} {If : Set ℝ} {α m : ℝ} (hIf : IsOpen If)
    (hf : ∀ y ∈ If, f y = α * y ^ 2) (hm : m ∈ If) : deriv f m = 2 * α * m := by
  rw [deriv_eq_on hIf hm hf]; exact ((hasDerivAt_pow 2 m).const_mul α).deriv.trans (by ring)

/-! ### Part 1: Sufficiency (Admissibility of All Symmetry Generators) -/

private noncomputable def polyGen (a₂ a₁ a₀ b₁ b₀ cxx cx cu ct c₀ d₁ d₀ : ℝ) : PointGenerator :=
  ⟨fun q ↦ a₂ * q.1 ^ 2 + a₁ * q.1 + a₀,
   fun q ↦ (a₂ * q.1 + a₁ / 2) * q.2.1 + b₁ * q.1 + b₀,
   fun q ↦ cxx * q.2.1 ^ 2 / 2 + cx * q.2.1 + cu * q.2.2.1 + ct * q.1 + c₀,
   fun q ↦ (d₁ * q.1 + d₀) * q.2.2.2⟩

private theorem isLieSymmetry_polyGen {ε a₂ a₁ a₀ b₁ b₀ cxx cx cu ct c₀ d₁ d₀ : ℝ}
    {H f : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ} (hε : ε ≠ 0)
    (hE1 : ∀ q ∈ Ω, ∀ ux ∈ I_H,
      -ct - ε * cxx + ux * (a₂ * q.2.1 + b₁) +
        (2 * a₂ * q.1 + a₁ - cu) * (H ux - f q.2.2.2) +
        deriv H ux * (cxx * q.2.1 + cx + ux * (cu - (a₂ * q.1 + a₁ / 2))) -
        deriv f q.2.2.2 * ((d₁ * q.1 + d₀) * q.2.2.2) = 0)
    (hE2_m : ∀ q ∈ Ω, ∀ ux ∈ I_H, d₁ - deriv (deriv H) ux * cxx = 0)
    (hE2_uxx : ∀ q ∈ Ω, ∀ ux ∈ I_H,
      -cu * deriv (deriv H) ux -
        deriv (deriv (deriv H)) ux * (cxx * q.2.1 + cx + ux * (cu - (a₂ * q.1 + a₁ / 2))) = 0)
    (hE2_mx : ∀ q ∈ Ω, ∀ ux ∈ I_H,
      a₂ * q.2.1 + b₁ + (a₂ * q.1 + a₁ / 2) * deriv H ux +
        deriv (deriv H) ux * (cxx * q.2.1 + cx + ux * (cu - (a₂ * q.1 + a₁ / 2))) = 0) :
    IsLieSymmetry ε H f Ω I_H (polyGen a₂ a₁ a₀ b₁ b₀ cxx cx cu ct c₀ d₁ d₀) := by
  set X := polyGen a₂ a₁ a₀ b₁ b₀ cxx cx cu ct c₀ d₁ d₀
  have cT : ContDiff ℝ 3 (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1) := contDiff_fst
  have cX : ContDiff ℝ 3 (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1) := contDiff_fst.comp contDiff_snd
  have cU : ContDiff ℝ 3 (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have cM : ContDiff ℝ 3 (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hS : IsSmoothGenerator 3 Ω X := isSmoothGenerator_iff.mpr
    ⟨(((contDiff_const.mul (cT.pow 2)).add (contDiff_const.mul cT)).add contDiff_const).contDiffOn,
     ((((contDiff_const.mul cT).add contDiff_const).mul cX).add
       (contDiff_const.mul cT) |>.add contDiff_const).contDiffOn,
     ((((((contDiff_const.mul (cX.pow 2)).div_const 2).add (contDiff_const.mul cX)).add
       (contDiff_const.mul cU)).add (contDiff_const.mul cT)).add contDiff_const).contDiffOn,
     (((contDiff_const.mul cT).add contDiff_const).mul cM).contDiffOn⟩
  have hTξt : pT X.ξt = fun q ↦ 2 * a₂ * q.1 + a₁ := funext fun q ↦ by
    rw [pT_def]; exact ((((hasDerivAt_pow 2 q.1).const_mul a₂).add
      ((hasDerivAt_id q.1).const_mul a₁)).add_const a₀).deriv.trans (by ring)
  have hXξt : pX X.ξt = 0 := funext fun q ↦ by
    rw [pX_apply]; dsimp only [X, polyGen, Pi.zero_apply]; exact deriv_const q.2.1 _
  have hUξt : pU X.ξt = 0 := funext fun q ↦ by
    rw [pU_apply]; dsimp only [X, polyGen, Pi.zero_apply]; exact deriv_const q.2.2.1 _
  have hMξt : pM X.ξt = 0 := funext fun q ↦ by
    rw [pM_apply]; dsimp only [X, polyGen, Pi.zero_apply]; exact deriv_const q.2.2.2 _
  have hTξx : pT X.ξx = fun q ↦ a₂ * q.2.1 + b₁ := funext fun q ↦ by
    rw [pT_def]; exact (((((hasDerivAt_id q.1).const_mul a₂).add_const (a₁ / 2)).mul_const
      q.2.1).add ((hasDerivAt_id q.1).const_mul b₁) |>.add_const b₀).deriv.trans (by ring)
  have hXξx : pX X.ξx = fun q ↦ a₂ * q.1 + a₁ / 2 := funext fun q ↦ by
    rw [pX_def]; exact ((((hasDerivAt_id q.2.1).const_mul (a₂ * q.1 + a₁ / 2)).add_const
      (b₁ * q.1)).add_const b₀).deriv.trans (by ring)
  have hUξx : pU X.ξx = 0 := funext fun q ↦ by
    rw [pU_apply]; dsimp only [X, polyGen, Pi.zero_apply]; exact deriv_const q.2.2.1 _
  have hMξx : pM X.ξx = 0 := funext fun q ↦ by
    rw [pM_apply]; dsimp only [X, polyGen, Pi.zero_apply]; exact deriv_const q.2.2.2 _
  have hTηu : pT X.ηu = fun _ ↦ ct := funext fun q ↦ by
    rw [pT_def]; exact ((((hasDerivAt_const q.1 (cxx * q.2.1 ^ 2 / 2 + cx * q.2.1 +
      cu * q.2.2.1)).add ((hasDerivAt_id q.1).const_mul ct)).add_const c₀)).deriv.trans (by ring)
  have hXηu : pX X.ηu = fun q ↦ cxx * q.2.1 + cx := funext fun q ↦ by
    rw [pX_def]; exact (((((((hasDerivAt_pow 2 q.2.1).const_mul cxx).div_const 2).add
      ((hasDerivAt_id q.2.1).const_mul cx)).add_const (cu * q.2.2.1)).add_const
      (ct * q.1)).add_const c₀).deriv.trans (by ring)
  have hUηu : pU X.ηu = fun _ ↦ cu := funext fun q ↦ by
    rw [pU_def]; exact (((((hasDerivAt_const q.2.2.1 (cxx * q.2.1 ^ 2 / 2 + cx * q.2.1)).add
      ((hasDerivAt_id q.2.2.1).const_mul cu)).add_const (ct * q.1)).add_const c₀)).deriv.trans
      (by ring)
  have hMηu : pM X.ηu = 0 := funext fun q ↦ by
    rw [pM_apply]; dsimp only [X, polyGen, Pi.zero_apply]; exact deriv_const q.2.2.2 _
  have hTηm : pT X.ηm = fun q ↦ d₁ * q.2.2.2 := funext fun q ↦ by
    rw [pT_def]; exact ((((hasDerivAt_id q.1).const_mul d₁).add_const d₀).mul_const
      q.2.2.2).deriv.trans (by ring)
  have hXηm : pX X.ηm = 0 := funext fun q ↦ by
    rw [pX_apply]; dsimp only [X, polyGen, Pi.zero_apply]; exact deriv_const q.2.1 _
  have hUηm : pU X.ηm = 0 := funext fun q ↦ by
    rw [pU_apply]; dsimp only [X, polyGen, Pi.zero_apply]; exact deriv_const q.2.2.1 _
  have hMηm : pM X.ηm = fun q ↦ d₁ * q.1 + d₀ := funext fun q ↦ by
    rw [pM_def]; exact ((hasDerivAt_id q.2.2.2).const_mul (d₁ * q.1 + d₀)).deriv.trans (by ring)
  have hXXξx : pX (pX X.ξx) = 0 := funext fun q ↦ by
    rw [hXξx, pX_apply]; dsimp only [Pi.zero_apply]; exact deriv_const q.2.1 _
  have hXXηu : pX (pX X.ηu) = fun _ ↦ cxx := funext fun q ↦ by
    rw [hXηu, pX_def]; exact (((hasDerivAt_id q.2.1).const_mul cxx).add_const cx).deriv.trans
      (by ring)
  have hXUηu : pX (pU X.ηu) = 0 := funext fun q ↦ by
    rw [hUηu, pX_apply]; dsimp only [Pi.zero_apply]; exact deriv_const q.2.1 _
  have hUUηu : pU (pU X.ηu) = 0 := funext fun q ↦ by
    rw [hUηu, pU_apply]; dsimp only [Pi.zero_apply]; exact deriv_const q.2.2.1 _
  have hXMηm : pX (pM X.ηm) = 0 := funext fun q ↦ by
    rw [hMηm, pX_apply]; dsimp only [Pi.zero_apply]; exact deriv_const q.2.1 _
  have hUMηm : pU (pM X.ηm) = 0 := funext fun q ↦ by
    rw [hMηm, pU_apply]; dsimp only [Pi.zero_apply]; exact deriv_const q.2.2.1 _
  have hMMηm : pM (pM X.ηm) = 0 := funext fun q ↦ by
    rw [hMηm, pM_apply]; dsimp only [Pi.zero_apply]; exact deriv_const q.2.2.2 _
  refine isLieSymmetry_iff.mpr ⟨hS, fun q hq ux hux ut mt mx utx mtx ↦ ⟨?_, ?_⟩⟩
  · rw [show detE1 ε H f X q ut mt ux mx utx = -ct - ε * cxx + ux * (a₂ * q.2.1 + b₁) +
        (2 * a₂ * q.1 + a₁ - cu) * (H ux - f q.2.2.2) +
        deriv H ux * (cxx * q.2.1 + cx + ux * (cu - (a₂ * q.1 + a₁ / 2))) -
        deriv f q.2.2.2 * ((d₁ * q.1 + d₀) * q.2.2.2) by
      simp only [detE1_apply, zetaUt_apply, zetaUx_apply, zetaUxx_apply, jetDt_apply, jetDx_apply,
        jetDxx_apply, mfgUxxSubst_apply, mfgMxxSubst_apply, hXXξx, hXXηu, hXUηu, hUUηu]
      simp only [hTξt, hXξt, hUξt, hMξt, hTξx, hXξx, hUξx, hMξx, hTηu, hXηu, hUηu, hMηu,
        pX_zero, pU_zero, pM_zero, Pi.zero_apply]; dsimp only [X, polyGen]; field_simp; ring]
    exact hE1 q hq ux hux
  · rw [show detE2 ε H f X q ut mt ux mx utx mtx =
        q.2.2.2 * (d₁ - deriv (deriv H) ux * cxx) +
        q.2.2.2 * mfgUxxSubst ε H f q.2.2.2 ut ux * (-cu * deriv (deriv H) ux -
          deriv (deriv (deriv H)) ux * (cxx * q.2.1 + cx + ux * (cu - (a₂ * q.1 + a₁ / 2)))) -
        mx * (a₂ * q.2.1 + b₁ + (a₂ * q.1 + a₁ / 2) * deriv H ux +
          deriv (deriv H) ux * (cxx * q.2.1 + cx + ux * (cu - (a₂ * q.1 + a₁ / 2)))) by
      simp only [detE2_apply, zetaMt_apply, zetaMx_apply, zetaMxx_apply, zetaUx_apply,
        zetaUxx_apply, jetDt_apply, jetDx_apply, jetDxx_apply, mfgUxxSubst_apply,
        mfgMxxSubst_apply, hXXξx, hXXηu, hXUηu, hUUηu, hXMηm, hUMηm, hMMηm]
      simp only [hTξt, hXξt, hUξt, hMξt, hTξx, hXξx, hUξx, hMξx, hXηu, hUηu, hMηu,
        hTηm, hXηm, hUηm, hMηm, pX_zero, pU_zero, pM_zero, Pi.zero_apply]
      dsimp only [X, polyGen]; field_simp; ring,
      hE2_m q hq ux hux, hE2_uxx q hq ux hux, hE2_mx q hq ux hux]; ring

private lemma pow_f_term_eq {f : ℝ → ℝ} {If : Set ℝ} {α γ c m : ℝ} (hγ : γ ≠ 0) (hIf : IsOpen If)
    (hIfPos : If ⊆ Set.Ioi 0) (hf : ∀ y ∈ If, f y = α * y ^ γ) (hm : m ∈ If) :
    c * f m + deriv f m * (-(c / γ) * m) = 0 := by
  rw [hf m hm, deriv_pow_f hIf hIfPos hf hm]
  have h1 := rpow_sub_one_mul (r := γ) (hIfPos hm); have h2 : (-(c / γ)) * γ = -c := by field_simp
  linear_combination -(c * α) * h1 + α * m ^ (γ - 1) * m * h2

/-- Time translation `X₁ = ∂_t` (`\ref{basis}`) is a Lie symmetry for arbitrary `H` and `f`. -/
theorem isLieSymmetry_genX1 {ε : ℝ} (hε : ε ≠ 0) (H f : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (I_H : Set ℝ) : IsLieSymmetry ε H f Ω I_H genX1 := by
  rw [show genX1 = polyGen 0 0 1 0 0 0 0 0 0 0 0 0 by
    ext q <;> simp only [genX1_ξt, genX1_ξx, genX1_ηu, genX1_ηm, polyGen] <;> ring]
  exact isLieSymmetry_polyGen hε (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)
    (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)

/-- Space translation `X₂ = ∂_x` (`\ref{basis}`) is a Lie symmetry for arbitrary `H` and `f`. -/
theorem isLieSymmetry_genX2 {ε : ℝ} (hε : ε ≠ 0) (H f : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (I_H : Set ℝ) : IsLieSymmetry ε H f Ω I_H genX2 := by
  rw [show genX2 = polyGen 0 0 0 0 1 0 0 0 0 0 0 0 by
    ext q <;> simp only [genX2_ξt, genX2_ξx, genX2_ηu, genX2_ηm, polyGen] <;> ring]
  exact isLieSymmetry_polyGen hε (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)
    (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)

/-- Value-function shift `X₃ = ∂_u` (`\ref{basis}`) is a Lie symmetry for arbitrary `H` and `f`. -/
theorem isLieSymmetry_genX3 {ε : ℝ} (hε : ε ≠ 0) (H f : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (I_H : Set ℝ) : IsLieSymmetry ε H f Ω I_H genX3 := by
  rw [show genX3 = polyGen 0 0 0 0 0 0 0 0 0 1 0 0 by
    ext q <;> simp only [genX3_ξt, genX3_ξx, genX3_ηu, genX3_ηm, polyGen] <;> ring]
  exact isLieSymmetry_polyGen hε (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)
    (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)

/-- Logarithmic-coupling symmetry `X_f = α t ∂_u - m ∂_m` (`\ref{basis_plus}`) is admitted for
arbitrary `H` and `f(m) = α ln m + c₀` on `m > 0`. -/
theorem isLieSymmetry_genXf {ε α c₀ : ℝ} {H f : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H If : Set ℝ} (hε : ε ≠ 0) (hIf : IsOpen If)
    (hIfPos : If ⊆ Set.Ioi 0) (hΩm : ∀ q ∈ Ω, q.2.2.2 ∈ If)
    (hf : ∀ m ∈ If, f m = α * Real.log m + c₀) : IsLieSymmetry ε H f Ω I_H (genXf α) := by
  rw [show genXf α = polyGen 0 0 0 0 0 0 0 0 α 0 0 (-1) by
    ext q <;> simp only [genXf_ξt, genXf_ξx, genXf_ηu, genXf_ηm, polyGen] <;> ring]
  refine isLieSymmetry_polyGen hε (fun q hq _ _ ↦ ?_) (fun _ _ _ _ ↦ by ring)
    (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)
  have hm := hΩm q hq; have hm0 := ne_of_gt (hIfPos hm)
  rw [deriv_log_f hIf hIfPos hf hm]; field_simp; ring

/-- Power-Hamiltonian scaling symmetry `X_4^a` (`\ref{special_2}`) is admitted for
`H(z) = z^p / p` (`p ≠ 0`, `z > 0`) and `f(m) = α m^γ` (`γ ≠ 0`, `m > 0`). -/
theorem isLieSymmetry_genXa4 {ε p α γ : ℝ} {H f : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H If : Set ℝ} (hε : ε ≠ 0) (hp : p ≠ 0) (hγ : γ ≠ 0)
    (hIH : IsOpen I_H) (hIHPos : I_H ⊆ Set.Ioi 0) (hIf : IsOpen If) (hIfPos : If ⊆ Set.Ioi 0)
    (hΩm : ∀ q ∈ Ω, q.2.2.2 ∈ If) (hH : ∀ z ∈ I_H, H z = z ^ p / p)
    (hf : ∀ m ∈ If, f m = α * m ^ γ) : IsLieSymmetry ε H f Ω I_H (genXa4 p γ) := by
  rw [show genXa4 p γ = polyGen 0 (2 * (p - 1)) 0 0 0 0 0 (p - 2) 0 0 0 (-(p / γ)) by
    ext q <;> simp only [genXa4_ξt, genXa4_ξx, genXa4_ηu, genXa4_ηm, polyGen] <;> ring]
  have hH' : ∀ z ∈ I_H, H z = z ^ p / p + 0 * z ^ 2 := fun z hz ↦ by rw [hH z hz]; ring
  refine isLieSymmetry_polyGen hε (fun q hq ux hux ↦ ?_) (fun _ _ _ _ ↦ by ring)
    (fun _ _ ux hux ↦ ?_) (fun _ _ ux hux ↦ ?_)
  · rcases derivs_power_H hp hIH hIHPos hH' hux with ⟨hd1, _, _, _⟩; rw [hH ux hux, hd1]
    linear_combination mul_div_cancel₀ (ux ^ p) hp - rpow_sub_one_mul (r := p) (hIHPos hux) -
      pow_f_term_eq (c := p) hγ hIf hIfPos hf (hΩm q hq)
  · rcases derivs_power_H hp hIH hIHPos hH' hux with ⟨_, hd2, hd3, _⟩; rw [hd2, hd3]
    have h := rpow_sub_one_mul (r := p - 2) (hIHPos hux); rw [show p - 2 - 1 = p - 3 by ring] at h
    linear_combination ((p - 1) * (p - 2)) * h
  · rcases derivs_power_H hp hIH hIHPos hH' hux with ⟨hd1, hd2, _, _⟩; rw [hd1, hd2]
    have h := rpow_sub_one_mul (r := p - 1) (hIHPos hux); rw [show p - 1 - 1 = p - 2 by ring] at h
    linear_combination -(p - 1) * h

/-- Cubic-Hamiltonian scaling symmetry `X_4^a|_{p=3}` (Remark 4.2) is admitted for
`H(z) = z³ / 3` on arbitrary open `I_H` and `f(m) = α m^γ` (`γ ≠ 0`, `m > 0`). -/
theorem isLieSymmetry_genXa4_cubic {ε α γ : ℝ} {H f : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H If : Set ℝ} (hε : ε ≠ 0) (hγ : γ ≠ 0)
    (hIH : IsOpen I_H) (hIf : IsOpen If) (hIfPos : If ⊆ Set.Ioi 0)
    (hΩm : ∀ q ∈ Ω, q.2.2.2 ∈ If) (hH : ∀ z ∈ I_H, H z = z ^ 3 / 3)
    (hf : ∀ m ∈ If, f m = α * m ^ γ) : IsLieSymmetry ε H f Ω I_H (genXa4 3 γ) := by
  rw [show genXa4 3 γ = polyGen 0 4 0 0 0 0 0 1 0 0 0 (-(3 / γ)) by
    ext q <;> simp only [genXa4_ξt, genXa4_ξx, genXa4_ηu, genXa4_ηm, polyGen] <;> ring]
  refine isLieSymmetry_polyGen hε (fun q hq ux hux ↦ ?_) (fun _ _ _ _ ↦ by ring)
    (fun _ _ ux hux ↦ by
      rcases derivs_cubic_H hIH hH hux with ⟨_, hd2, hd3, _⟩; rw [hd2, hd3]; ring)
    (fun _ _ ux hux ↦ by
      rcases derivs_cubic_H hIH hH hux with ⟨hd1, hd2, _, _⟩; rw [hd1, hd2]; ring)
  rcases derivs_cubic_H hIH hH hux with ⟨hd1, _, _, _⟩; rw [hH ux hux, hd1]
  linear_combination -pow_f_term_eq (c := 3) hγ hIf hIfPos hf (hΩm q hq)

/-- Quadratic-Hamiltonian power-coupling scaling symmetry `X_4^a|_{p=2}` (Table 1) is admitted
for `H(z) = z² / 2` on arbitrary open `I_H` and `f(m) = α m^γ` (`γ ≠ 0`, `m > 0`). -/
theorem isLieSymmetry_genXa4_quadratic {ε α γ : ℝ} {H f : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H If : Set ℝ} (hε : ε ≠ 0) (hγ : γ ≠ 0)
    (hIH : IsOpen I_H) (hIf : IsOpen If) (hIfPos : If ⊆ Set.Ioi 0)
    (hΩm : ∀ q ∈ Ω, q.2.2.2 ∈ If) (hH : ∀ z ∈ I_H, H z = z ^ 2 / 2)
    (hf : ∀ m ∈ If, f m = α * m ^ γ) : IsLieSymmetry ε H f Ω I_H (genXa4 2 γ) := by
  rw [show genXa4 2 γ = polyGen 0 2 0 0 0 0 0 0 0 0 0 (-(2 / γ)) by
    ext q <;> simp only [genXa4_ξt, genXa4_ξx, genXa4_ηu, genXa4_ηm, polyGen] <;> ring]
  refine isLieSymmetry_polyGen hε (fun q hq ux hux ↦ ?_) (fun _ _ _ _ ↦ by ring)
    (fun _ _ ux hux ↦ by rcases derivs_quad_H hIH hH hux with ⟨_, hd2, hd3⟩; rw [hd2, hd3]; ring)
    (fun _ _ ux hux ↦ by rcases derivs_quad_H hIH hH hux with ⟨hd1, hd2, _⟩; rw [hd1, hd2]; ring)
  rcases derivs_quad_H hIH hH hux with ⟨hd1, _, _⟩; rw [hH ux hux, hd1]
  linear_combination -pow_f_term_eq (c := 2) hγ hIf hIfPos hf (hΩm q hq)

/-- Quadratic-Hamiltonian / quadratic-coupling scaling symmetry `X_4^c` (`\ref{special_5_2}`)
is admitted for `H(z) = z² / 2` and `f(m) = α m²` on arbitrary open `I_H` and `If`. -/
theorem isLieSymmetry_genXc4 {ε α : ℝ} {H f : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H If : Set ℝ} (hε : ε ≠ 0)
    (hIH : IsOpen I_H) (hIf : IsOpen If) (hΩm : ∀ q ∈ Ω, q.2.2.2 ∈ If)
    (hH : ∀ z ∈ I_H, H z = z ^ 2 / 2) (hf : ∀ m ∈ If, f m = α * m ^ 2) :
    IsLieSymmetry ε H f Ω I_H genXc4 := by
  rw [show genXc4 = polyGen 0 2 0 0 0 0 0 0 0 0 0 (-1) by
    ext q <;> simp only [genXc4_ξt, genXc4_ξx, genXc4_ηu, genXc4_ηm, polyGen] <;> ring]
  refine isLieSymmetry_polyGen hε (fun q hq ux hux ↦ ?_) (fun _ _ _ _ ↦ by ring)
    (fun _ _ ux hux ↦ by rcases derivs_quad_H hIH hH hux with ⟨_, hd2, hd3⟩; rw [hd2, hd3]; ring)
    (fun _ _ ux hux ↦ by rcases derivs_quad_H hIH hH hux with ⟨hd1, hd2, _⟩; rw [hd1, hd2]; ring)
  rcases derivs_quad_H hIH hH hux with ⟨hd1, _, _⟩
  rw [hH ux hux, hf q.2.2.2 (hΩm q hq), hd1, deriv_sq_f hIf hf (hΩm q hq)]; ring

/-- Exponential-Hamiltonian scaling symmetry `X_4^b` (`\ref{special_3}`) is admitted for
`H(z) = exp(k z) / k` (`k ≠ 0`) and `f(m) = α m^γ` (`γ ≠ 0`, `m > 0`). -/
theorem isLieSymmetry_genXb4 {ε k α γ : ℝ} {H f : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H If : Set ℝ} (hε : ε ≠ 0) (hk : k ≠ 0) (hγ : γ ≠ 0)
    (hIH : IsOpen I_H) (hIf : IsOpen If) (hIfPos : If ⊆ Set.Ioi 0)
    (hΩm : ∀ q ∈ Ω, q.2.2.2 ∈ If) (hH : ∀ z ∈ I_H, H z = Real.exp (k * z) / k)
    (hf : ∀ m ∈ If, f m = α * m ^ γ) : IsLieSymmetry ε H f Ω I_H (genXb4 k γ) := by
  rw [show genXb4 k γ = polyGen 0 2 0 0 0 0 (-(1 / k)) 1 0 0 0 (-(1 / γ)) by
    ext q <;> simp only [genXb4_ξt, genXb4_ξx, genXb4_ηu, genXb4_ηm, polyGen] <;> ring]
  have hH' : ∀ z ∈ I_H, H z = Real.exp (k * z) / k + 0 * z ^ 2 := fun z hz ↦ by rw [hH z hz]; ring
  refine isLieSymmetry_polyGen hε (fun q hq ux hux ↦ ?_) (fun _ _ _ _ ↦ by ring)
    (fun _ _ ux hux ↦ by
      rcases derivs_exp_H hk hIH hH' hux with ⟨_, hd2, hd3, _⟩; rw [hd2, hd3]; field_simp; ring)
    (fun _ _ ux hux ↦ by
      rcases derivs_exp_H hk hIH hH' hux with ⟨hd1, hd2, _, _⟩; rw [hd1, hd2]; field_simp; ring)
  rcases derivs_exp_H hk hIH hH' hux with ⟨hd1, _, _, _⟩; rw [hH ux hux, hd1]
  linear_combination -pow_f_term_eq (c := 1) hγ hIf hIfPos hf (hΩm q hq)

/-- Galilean boost `X^c = t ∂_x - x ∂_u` (`\ref{special_5a}`) is admitted for `H(z) = z² / 2`
and arbitrary `f`. -/
theorem isLieSymmetry_genXc {ε : ℝ} {H f : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ}
    (hε : ε ≠ 0) (hIH : IsOpen I_H) (hH : ∀ z ∈ I_H, H z = z ^ 2 / 2) :
    IsLieSymmetry ε H f Ω I_H genXc := by
  rw [show genXc = polyGen 0 0 0 1 0 0 (-1) 0 0 0 0 0 by
    ext q <;> simp only [genXc_ξt, genXc_ξx, genXc_ηu, genXc_ηm, polyGen] <;> ring]
  exact isLieSymmetry_polyGen hε
    (fun _ _ ux hux ↦ by rcases derivs_quad_H hIH hH hux with ⟨hd1, _, _⟩; rw [hd1]; ring)
    (fun _ _ _ _ ↦ by ring)
    (fun _ _ ux hux ↦ by rcases derivs_quad_H hIH hH hux with ⟨_, hd2, hd3⟩; rw [hd2, hd3]; ring)
    (fun _ _ ux hux ↦ by rcases derivs_quad_H hIH hH hux with ⟨hd1, hd2, _⟩; rw [hd1, hd2]; ring)

/-- Projective symmetry `X_5^c` (`\ref{special_5b}`) is admitted for `H(z) = z² / 2` and
`f(m) = α m²` on arbitrary open `I_H` and `If`. -/
theorem isLieSymmetry_genXc5 {ε α : ℝ} {H f : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H If : Set ℝ}
    (hε : ε ≠ 0) (hIH : IsOpen I_H) (hIf : IsOpen If) (hΩm : ∀ q ∈ Ω, q.2.2.2 ∈ If)
    (hH : ∀ z ∈ I_H, H z = z ^ 2 / 2) (hf : ∀ m ∈ If, f m = α * m ^ 2) :
    IsLieSymmetry ε H f Ω I_H (genXc5 ε) := by
  rw [show genXc5 ε = polyGen 1 0 0 0 0 (-1) 0 0 ε 0 (-1) 0 by
    ext q <;> simp only [genXc5_ξt, genXc5_ξx, genXc5_ηu, genXc5_ηm, polyGen] <;> ring]
  refine isLieSymmetry_polyGen hε (fun q hq ux hux ↦ ?_)
    (fun _ _ ux hux ↦ by rcases derivs_quad_H hIH hH hux with ⟨_, hd2, _⟩; rw [hd2]; ring)
    (fun _ _ ux hux ↦ by rcases derivs_quad_H hIH hH hux with ⟨_, hd2, hd3⟩; rw [hd2, hd3]; ring)
    (fun _ _ ux hux ↦ by rcases derivs_quad_H hIH hH hux with ⟨hd1, hd2, _⟩; rw [hd1, hd2]; ring)
  rcases derivs_quad_H hIH hH hux with ⟨hd1, _, _⟩
  rw [hH ux hux, hf q.2.2.2 (hΩm q hq), hd1, deriv_sq_f hIf hf (hΩm q hq)]; ring

/-- Repaired logarithmic-Hamiltonian symmetry `X_{ln} = 2 t ∂_t + x ∂_x + (2 u + t) ∂_u` is
admitted for `H(z) = ln z` (`z > 0`) and arbitrary `f`. -/
theorem isLieSymmetry_genXLog {ε : ℝ} {H f : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ}
    (hε : ε ≠ 0) (hIH : IsOpen I_H) (hIHPos : I_H ⊆ Set.Ioi 0)
    (hH : ∀ z ∈ I_H, H z = Real.log z) : IsLieSymmetry ε H f Ω I_H genXLog := by
  rw [show genXLog = polyGen 0 2 0 0 0 0 0 2 1 0 0 0 by
    ext q <;> simp only [genXLog_ξt, genXLog_ξx, genXLog_ηu, genXLog_ηm, polyGen] <;> ring]
  have hH' : ∀ z ∈ I_H, H z = Real.log z + 0 * z ^ 2 := fun z hz ↦ by rw [hH z hz]; ring
  exact isLieSymmetry_polyGen hε
    (fun _ _ ux hux ↦ by
      rcases derivs_log_H hIH hIHPos hH' hux with ⟨hd1, _, _, _⟩
      have := ne_of_gt (hIHPos hux); rw [hd1]; field_simp; ring)
    (fun _ _ _ _ ↦ by ring)
    (fun _ _ ux hux ↦ by
      rcases derivs_log_H hIH hIHPos hH' hux with ⟨_, hd2, hd3, _⟩
      have := ne_of_gt (hIHPos hux); rw [hd2, hd3]; field_simp; ring)
    (fun _ _ ux hux ↦ by
      rcases derivs_log_H hIH hIHPos hH' hux with ⟨hd1, hd2, _, _⟩
      have := ne_of_gt (hIHPos hux); rw [hd1, hd2]; field_simp; ring)

/-- Repaired entropic-Hamiltonian symmetry `X_{z ln z} = -t ∂_x + u ∂_u + (1/γ) m ∂_m` is
admitted for `H(z) = z ln z` (`z > 0`) and `f(m) = α m^γ` (`γ ≠ 0`, `m > 0`). -/
theorem isLieSymmetry_genXZLog {ε α γ : ℝ} {H f : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H If : Set ℝ} (hε : ε ≠ 0) (hγ : γ ≠ 0)
    (hIH : IsOpen I_H) (hIHPos : I_H ⊆ Set.Ioi 0) (hIf : IsOpen If) (hIfPos : If ⊆ Set.Ioi 0)
    (hΩm : ∀ q ∈ Ω, q.2.2.2 ∈ If) (hH : ∀ z ∈ I_H, H z = z * Real.log z)
    (hf : ∀ m ∈ If, f m = α * m ^ γ) : IsLieSymmetry ε H f Ω I_H (genXZLog γ) := by
  rw [show genXZLog γ = polyGen 0 0 0 (-1) 0 0 0 1 0 0 0 (1 / γ) by
    ext q <;> simp only [genXZLog_ξt, genXZLog_ξx, genXZLog_ηu, genXZLog_ηm, polyGen] <;> ring]
  have hH' : ∀ z ∈ I_H, H z = z * Real.log z + 0 * z ^ 2 := fun z hz ↦ by rw [hH z hz]; ring
  refine isLieSymmetry_polyGen hε (fun q hq ux hux ↦ ?_) (fun _ _ _ _ ↦ by ring)
    (fun _ _ ux hux ↦ by
      rcases derivs_zlog_H hIH hIHPos hH' hux with ⟨_, hd2, hd3, _⟩
      have := ne_of_gt (hIHPos hux); rw [hd2, hd3]; field_simp; ring)
    (fun _ _ ux hux ↦ by
      rcases derivs_zlog_H hIH hIHPos hH' hux with ⟨hd1, hd2, _, _⟩
      have := ne_of_gt (hIHPos hux); rw [hd1, hd2]; field_simp; ring)
  rcases derivs_zlog_H hIH hIHPos hH' hux with ⟨hd1, _, _, _⟩; rw [hH ux hux, hd1]
  have h := pow_f_term_eq (c := -1) hγ hIf hIfPos hf (hΩm q hq)
  rw [show -(-1 / γ) = 1 / γ by ring] at h; linear_combination -h

/-! ### Canonical Symmetry Branch Predicates -/

/-- Generic Hamiltonian predicate: `H` does not match any of the seven classified Hamiltonian
families on any nonempty open convex subinterval `J ⊆ I_H` (ruling out piecewise-glued `C^4`
solutions across a singularity `-b / a` of the classifying ODE). -/
def IsGenericHamiltonian (H : ℝ → ℝ) (I_H : Set ℝ) : Prop :=
  ∀ J ⊆ I_H, IsOpen J → Convex ℝ J → J.Nonempty → ¬ IsClassifiedHamiltonian H J

/-- Basic `{X₁, X₂, X₃}` or logarithmic-coupling `{X₁, X₂, X₃, X_f}` symmetry span. -/
def IsBasicOrLogSymmetry (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (If : Set ℝ) (f : ℝ → ℝ)
    (X : PointGenerator) : Prop :=
  (∃ c₁ c₂ c₃ : ℝ, EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3)) ∨
  (∃ α c₀ c₁ c₂ c₃ c₄ : ℝ, α ≠ 0 ∧ (∀ m ∈ If, f m = α * Real.log m + c₀) ∧
    EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genXf α))

/-- Power-Hamiltonian symmetry classification (`H(z) = z^p / p`): basic/log or power coupling
`f(m) = α m^γ + c₀` admitting `X_4^a` (with `-p c₀ t ∂_u` shift when `c₀ ≠ 0`). -/
def IsPowerHBasis (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (If : Set ℝ) (f : ℝ → ℝ) (p : ℝ)
    (X : PointGenerator) : Prop :=
  IsBasicOrLogSymmetry Ω If f X ∨
  (∃ α γ c₀ c₁ c₂ c₃ c₄ : ℝ, α ≠ 0 ∧ γ ≠ 0 ∧ (∀ m ∈ If, f m = α * m ^ γ + c₀) ∧
    EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 +
      c₄ • (genXa4 p γ + (-p * c₀) • genShiftT)))

/-- Exponential-Hamiltonian symmetry classification (`H(z) = exp(k z) / k`): basic/log or power
coupling `f(m) = α m^γ + c₀` admitting `X_4^b` (with `-c₀ t ∂_u` shift when `c₀ ≠ 0`). -/
def IsExpHBasis (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (If : Set ℝ) (f : ℝ → ℝ) (k : ℝ)
    (X : PointGenerator) : Prop :=
  IsBasicOrLogSymmetry Ω If f X ∨
  (∃ α γ c₀ c₁ c₂ c₃ c₄ : ℝ, α ≠ 0 ∧ γ ≠ 0 ∧ (∀ m ∈ If, f m = α * m ^ γ + c₀) ∧
    EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 +
      c₄ • (genXb4 k γ + (-c₀) • genShiftT)))

/-- Quadratic-Hamiltonian symmetry classification (`H(z) = z² / 2`), covering all four Table 1
subcases (including `f(m) = α m^γ, γ ≠ 2` omitted from Theorem 4.1(c) prose). -/
def IsQuadraticHBasis (ε : ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (If : Set ℝ) (f : ℝ → ℝ)
    (X : PointGenerator) : Prop :=
  (∃ c₁ c₂ c₃ cc : ℝ, EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + cc • genXc)) ∨
  (∃ α c₀ c₁ c₂ c₃ cc c₄ : ℝ, α ≠ 0 ∧ (∀ m ∈ If, f m = α * Real.log m + c₀) ∧
    EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + cc • genXc + c₄ • genXf α)) ∨
  (∃ α γ c₀ c₁ c₂ c₃ cc c₄ : ℝ, α ≠ 0 ∧ γ ≠ 0 ∧ γ ≠ 2 ∧ (∀ m ∈ If, f m = α * m ^ γ + c₀) ∧
    EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + cc • genXc +
      c₄ • (genXa4 2 γ + (-2 * c₀) • genShiftT))) ∨
  (∃ α c₀ c₁ c₂ c₃ cc c₄ c₅ : ℝ, α ≠ 0 ∧ (∀ m ∈ If, f m = α * m ^ 2 + c₀) ∧
    EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + cc • genXc +
      c₄ • (genXc4 + (-2 * c₀) • genShiftT) + c₅ • (genXc5 ε + (-c₀) • genShiftT2)))

/-- Logarithmic-Hamiltonian symmetry classification (`H(z) = ln z`): 4-dim `{X₁, X₂, X₃, X_{ln}}`
for arbitrary `f`, or 5-dim with `X_f` when `f(m) = α ln m + c₀`. -/
def IsLogHBasis (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (If : Set ℝ) (f : ℝ → ℝ) (X : PointGenerator) : Prop :=
  (∃ c₁ c₂ c₃ c₄ : ℝ, EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genXLog)) ∨
  (∃ α c₀ c₁ c₂ c₃ c₄ c₅ : ℝ, α ≠ 0 ∧ (∀ m ∈ If, f m = α * Real.log m + c₀) ∧
    EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genXLog + c₅ • genXf α))

/-- Entropic-Hamiltonian symmetry classification (`H(z) = z ln z`): basic/log or power coupling
`f(m) = α m^γ + c₀` admitting `X_{z ln z}` (with `+c₀ t ∂_u` shift when `c₀ ≠ 0`). -/
def IsZLogHBasis (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (If : Set ℝ) (f : ℝ → ℝ) (X : PointGenerator) : Prop :=
  IsBasicOrLogSymmetry Ω If f X ∨
  (∃ α γ c₀ c₁ c₂ c₃ c₄ : ℝ, α ≠ 0 ∧ γ ≠ 0 ∧ (∀ m ∈ If, f m = α * m ^ γ + c₀) ∧
    EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 +
      c₄ • (genXZLog γ + c₀ • genShiftT)))

@[simp] lemma isGenericHamiltonian_iff {H : ℝ → ℝ} {I_H : Set ℝ} :
    IsGenericHamiltonian H I_H ↔
      ∀ J ⊆ I_H, IsOpen J → Convex ℝ J → J.Nonempty → ¬ IsClassifiedHamiltonian H J := by rfl

@[simp] lemma isBasicOrLogSymmetry_iff {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {If : Set ℝ} {f : ℝ → ℝ}
    {X : PointGenerator} :
    IsBasicOrLogSymmetry Ω If f X ↔
      (∃ c₁ c₂ c₃ : ℝ, EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3)) ∨
      (∃ α c₀ c₁ c₂ c₃ c₄ : ℝ, α ≠ 0 ∧ (∀ m ∈ If, f m = α * Real.log m + c₀) ∧
        EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genXf α)) := by rfl

@[simp] lemma isPowerHBasis_iff {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {If : Set ℝ} {f : ℝ → ℝ} {p : ℝ}
    {X : PointGenerator} :
    IsPowerHBasis Ω If f p X ↔
      IsBasicOrLogSymmetry Ω If f X ∨
      (∃ α γ c₀ c₁ c₂ c₃ c₄ : ℝ, α ≠ 0 ∧ γ ≠ 0 ∧ (∀ m ∈ If, f m = α * m ^ γ + c₀) ∧
        EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 +
          c₄ • (genXa4 p γ + (-p * c₀) • genShiftT))) := by rfl

@[simp] lemma isExpHBasis_iff {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {If : Set ℝ} {f : ℝ → ℝ} {k : ℝ}
    {X : PointGenerator} :
    IsExpHBasis Ω If f k X ↔
      IsBasicOrLogSymmetry Ω If f X ∨
      (∃ α γ c₀ c₁ c₂ c₃ c₄ : ℝ, α ≠ 0 ∧ γ ≠ 0 ∧ (∀ m ∈ If, f m = α * m ^ γ + c₀) ∧
        EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 +
          c₄ • (genXb4 k γ + (-c₀) • genShiftT))) := by rfl

@[simp] lemma isQuadraticHBasis_iff {ε : ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {If : Set ℝ} {f : ℝ → ℝ}
    {X : PointGenerator} :
    IsQuadraticHBasis ε Ω If f X ↔
      (∃ c₁ c₂ c₃ cc : ℝ, EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + cc • genXc)) ∨
      (∃ α c₀ c₁ c₂ c₃ cc c₄ : ℝ, α ≠ 0 ∧ (∀ m ∈ If, f m = α * Real.log m + c₀) ∧
        EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + cc • genXc + c₄ • genXf α)) ∨
      (∃ α γ c₀ c₁ c₂ c₃ cc c₄ : ℝ, α ≠ 0 ∧ γ ≠ 0 ∧ γ ≠ 2 ∧ (∀ m ∈ If, f m = α * m ^ γ + c₀) ∧
        EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + cc • genXc +
          c₄ • (genXa4 2 γ + (-2 * c₀) • genShiftT))) ∨
      (∃ α c₀ c₁ c₂ c₃ cc c₄ c₅ : ℝ, α ≠ 0 ∧ (∀ m ∈ If, f m = α * m ^ 2 + c₀) ∧
        EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + cc • genXc +
          c₄ • (genXc4 + (-2 * c₀) • genShiftT) + c₅ • (genXc5 ε + (-c₀) • genShiftT2))) := by
  rfl

@[simp] lemma isLogHBasis_iff {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {If : Set ℝ} {f : ℝ → ℝ}
    {X : PointGenerator} :
    IsLogHBasis Ω If f X ↔
      (∃ c₁ c₂ c₃ c₄ : ℝ, EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genXLog)) ∨
      (∃ α c₀ c₁ c₂ c₃ c₄ c₅ : ℝ, α ≠ 0 ∧ (∀ m ∈ If, f m = α * Real.log m + c₀) ∧
        EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 + c₄ • genXLog + c₅ • genXf α)) := by
  rfl

@[simp] lemma isZLogHBasis_iff {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {If : Set ℝ} {f : ℝ → ℝ}
    {X : PointGenerator} :
    IsZLogHBasis Ω If f X ↔
      IsBasicOrLogSymmetry Ω If f X ∨
      (∃ α γ c₀ c₁ c₂ c₃ c₄ : ℝ, α ≠ 0 ∧ γ ≠ 0 ∧ (∀ m ∈ If, f m = α * m ^ γ + c₀) ∧
        EqOnGen Ω X (c₁ • genX1 + c₂ • genX2 + c₃ • genX3 +
          c₄ • (genXZLog γ + c₀ • genShiftT))) := by rfl

end

end Papers.arxiv_2305_06871
