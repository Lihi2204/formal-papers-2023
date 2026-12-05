module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Qi Chen, Zhao-Feng Ge, "A Regularized
   $(XP)^2$ Model", arXiv:2308.11648 (v2), https://arxiv.org/abs/2308.11648, DOI:
   https://doi.org/10.1088/1402-4896/ad25d4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral
public import PaperLib.Analysis.SpecialFunctions.JacobiParam
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition

/-!
# Classical Solutions of the Regularized $(XP)^2$ Model

Formalization of Section 2 (`article2-v5.tex:84-146`) of Yu-Qi Chen and Zhao-Feng Ge,
*A Regularized $(XP)^2$ Model* (`arXiv:2308.11648v2`), using standard Lean axioms only.

## Main declarations

* `classicalHamiltonian`, `anisotropicHamiltonian`, `rescalingMap`: regularized Hamiltonians
  (`H-c`, `H-c-g`, `H-c-1`), phase-space confinement, canonical rescaling preserving
  `TauCeti.stdSymplecticForm`, and the `rescalingMapPaper` erratum
  (`anisotropicHamiltonian_paper_rescaling_counterexample`).
* `hamiltonianVectorField_classicalHamiltonian`, `classicalHamiltonian_eq_of_hasDerivAt`:
  Hamilton's equations (`x-dot`, `p-dot`), energy conservation, and the decoupled radical
  erratum counterexample and repair (`classical_radical_eq_missing_factor_two_counterexample`).
* `jacobiSnParam_neg_sq`, `jacobiSnParam_add_ellipticKParam`: imaginary-modulus and
  quarter-period shift identities for `Real.jacobiSnParam` / `Real.jacobiCnParam` /
  `Real.jacobiDnParam` (imported from `PaperLib.Analysis.SpecialFunctions.JacobiParam`).
* `classicalPeriod`, `classicalX`, `classicalP`, `two_mul_sq_mul_classicalPeriod_eq`,
  `footnote1_param_vs_modulus_sq`: exact periodic trajectories on $H = E^2 + a^4$, footnote 1
  parameter clarification, and witnesses at $(a, E) = (1, 3)$ and $(\sqrt{2}, 5)$ (`fig:1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11648

open Real Filter Set intervalIntegral MeasureTheory
open scoped InnerProductSpace

/-! ### Classical Hamiltonians and canonical rescaling -/

/-- The classical regularized $(XP)^2$ Hamiltonian $H(x, p) = (x^2 + a^2)(p^2 + a^2)$
(`article2-v5.tex:88`, `H-c`). -/
def classicalHamiltonian (a : ℝ) (z : ℝ × ℝ) : ℝ := (z.1 ^ 2 + a ^ 2) * (z.2 ^ 2 + a ^ 2)

theorem classicalHamiltonian_def (a : ℝ) :
    classicalHamiltonian a = fun z ↦ (z.1 ^ 2 + a ^ 2) * (z.2 ^ 2 + a ^ 2) := (rfl)

@[simp] theorem classicalHamiltonian_apply (a : ℝ) (z : ℝ × ℝ) :
    classicalHamiltonian a z = (z.1 ^ 2 + a ^ 2) * (z.2 ^ 2 + a ^ 2) := (rfl)

/-- The anisotropic regularized Hamiltonian $H(x, p) = (x^2 + a^2)(p^2 + b^2)$
(`article2-v5.tex:98`, `H-c-g`). -/
def anisotropicHamiltonian (a b : ℝ) (z : ℝ × ℝ) : ℝ := (z.1 ^ 2 + a ^ 2) * (z.2 ^ 2 + b ^ 2)

theorem anisotropicHamiltonian_def (a b : ℝ) :
    anisotropicHamiltonian a b = fun z ↦ (z.1 ^ 2 + a ^ 2) * (z.2 ^ 2 + b ^ 2) := (rfl)

@[simp] theorem anisotropicHamiltonian_apply (a b : ℝ) (z : ℝ × ℝ) :
    anisotropicHamiltonian a b z = (z.1 ^ 2 + a ^ 2) * (z.2 ^ 2 + b ^ 2) := (rfl)

theorem anisotropicHamiltonian_self (a : ℝ) (z : ℝ × ℝ) :
    anisotropicHamiltonian a a z = classicalHamiltonian a z := (rfl)

/-- At $a = 0$, the Hamiltonian reduces to $(x p)^2$. -/
theorem classicalHamiltonian_zero (x p : ℝ) :
    classicalHamiltonian 0 (x, p) = (x * p) ^ 2 := by simp [mul_pow]

/-- Lower bound $a^4 \le H(x, p)$. -/
theorem pow_four_le_classicalHamiltonian (a : ℝ) (z : ℝ × ℝ) :
    a ^ 4 ≤ classicalHamiltonian a z := by
  rw [classicalHamiltonian_apply]; nlinarith [sq_nonneg z.1, sq_nonneg z.2, sq_nonneg a]

theorem classicalHamiltonian_nonneg (a : ℝ) (z : ℝ × ℝ) : 0 ≤ classicalHamiltonian a z :=
  (by positivity : 0 ≤ a ^ 4).trans (pow_four_le_classicalHamiltonian a z)

theorem classicalHamiltonian_pos {a : ℝ} (ha : a ≠ 0) (z : ℝ × ℝ) :
    0 < classicalHamiltonian a z :=
  lt_of_lt_of_le (pow_pos (sq_pos_of_ne_zero ha) 2 |>.trans_eq (by ring))
    (pow_four_le_classicalHamiltonian a z)

private lemma abs_le_div_of_sq_mul_le {a E x : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E)
    (hx : x ^ 2 * a ^ 2 ≤ E ^ 2) : |x| ≤ E / |a| := by
  have hsq : (|x| * |a|) ^ 2 ≤ E ^ 2 := by simpa [mul_pow, sq_abs] using hx
  exact (le_div_iff₀ (abs_pos.2 ha)).2 (abs_le_of_sq_le_sq' hsq hE).2

/-- On $H(x, p) \le E^2 + a^4$ ($a \ne 0$, $E \ge 0$), $|x| \le E / |a|$. -/
theorem abs_fst_le_of_classicalHamiltonian_le {a E : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E)
    {z : ℝ × ℝ} (hH : classicalHamiltonian a z ≤ E ^ 2 + a ^ 4) : |z.1| ≤ E / |a| := by
  rw [classicalHamiltonian_apply] at hH
  exact abs_le_div_of_sq_mul_le ha hE (by nlinarith [sq_nonneg z.1, sq_nonneg z.2, sq_nonneg a])

/-- On $H(x, p) \le E^2 + a^4$ ($a \ne 0$, $E \ge 0$), $|p| \le E / |a|$. -/
theorem abs_snd_le_of_classicalHamiltonian_le {a E : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E)
    {z : ℝ × ℝ} (hH : classicalHamiltonian a z ≤ E ^ 2 + a ^ 4) : |z.2| ≤ E / |a| := by
  rw [classicalHamiltonian_apply] at hH
  exact abs_le_div_of_sq_mul_le ha hE (by nlinarith [sq_nonneg z.1, sq_nonneg z.2, sq_nonneg a])

/-- Phase-space confinement: for $a \ne 0, E \ge 0$, sublevel sets lie in $[-E/|a|, E/|a|]^2$. -/
theorem classicalHamiltonian_sublevel_subset_box {a E : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E) :
    {z : ℝ × ℝ | classicalHamiltonian a z ≤ E ^ 2 + a ^ 4} ⊆
      Icc (-(E / |a|)) (E / |a|) ×ˢ Icc (-(E / |a|)) (E / |a|) := fun _ hz ↦
  ⟨abs_le.1 (abs_fst_le_of_classicalHamiltonian_le ha hE hz),
    abs_le.1 (abs_snd_le_of_classicalHamiltonian_le ha hE hz)⟩

/-- Sublevel sets of `classicalHamiltonian a` are compact when $a \ne 0$. -/
theorem isCompact_classicalHamiltonian_sublevel {a E : ℝ} (ha : a ≠ 0) (hE : 0 ≤ E) :
    IsCompact {z : ℝ × ℝ | classicalHamiltonian a z ≤ E ^ 2 + a ^ 4} := by
  have hcont : Continuous (classicalHamiltonian a) := by rw [classicalHamiltonian_def a]; fun_prop
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_le hcont continuous_const) (classicalHamiltonian_sublevel_subset_box ha hE)

/-- Repaired canonical rescaling $(x, p) \mapsto (r x, p / r)$ with $r = \sqrt{|b| / |a|}$. -/
def rescalingMap (a b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (√(|b| / |a|) * z.1, z.2 / √(|b| / |a|))

theorem rescalingMap_def (a b : ℝ) :
    rescalingMap a b = fun z ↦ (√(|b| / |a|) * z.1, z.2 / √(|b| / |a|)) := (rfl)

@[simp] theorem rescalingMap_apply (a b : ℝ) (z : ℝ × ℝ) :
    rescalingMap a b z = (√(|b| / |a|) * z.1, z.2 / √(|b| / |a|)) := (rfl)

/-- Literal paper scaling $r = \sqrt{|a| / |b|}$ (`article2-v5.tex:101`, swapping $a$ and $b$). -/
def rescalingMapPaper (a b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (√(|a| / |b|) * z.1, z.2 / √(|a| / |b|))

@[simp] theorem rescalingMapPaper_apply (a b : ℝ) (z : ℝ × ℝ) :
    rescalingMapPaper a b z = (√(|a| / |b|) * z.1, z.2 / √(|a| / |b|)) := (rfl)

/-- For nonzero $a, b$, `rescalingMap a b` preserves `TauCeti.stdSymplecticForm`. -/
theorem stdSymplecticForm_rescalingMap {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (u v : ℝ × ℝ) :
    TauCeti.stdSymplecticForm (V := ℝ) (rescalingMap a b u) (rescalingMap a b v) =
      TauCeti.stdSymplecticForm (V := ℝ) u v := by
  have hr : √(|b| / |a|) ≠ 0 :=
    (Real.sqrt_pos.2 (div_pos (abs_pos.2 hb) (abs_pos.2 ha))).ne'
  simp only [TauCeti.stdSymplecticForm_apply, rescalingMap_apply, RCLike.inner_apply, conj_trivial]
  field_simp

private lemma hasFDerivAt_rescalingMap (a b : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (rescalingMap a b)
      ((√(|b| / |a|) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((√(|b| / |a|))⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
  (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).const_mul _).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).const_mul _)).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by simp [rescalingMap_apply, div_eq_mul_inv, mul_comm])

/-- The coordinate functions of `rescalingMap a b` satisfy $\{x', p'\}_{x,p} = 1$. -/
theorem poissonBracket_rescalingMap_coord {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket
        (fun w ↦ (rescalingMap a b w).1) (fun w ↦ (rescalingMap a b w).2) z = 1 := by
  set r := √(|b| / |a|)
  have hr : r ≠ 0 := (Real.sqrt_pos.2 (div_pos (abs_pos.2 hb) (abs_pos.2 ha))).ne'
  have hL := hasFDerivAt_rescalingMap a b z
  have hf1 : HasFDerivAt (fun w ↦ (rescalingMap a b w).1)
      ((innerSL ℝ r).coprod (innerSL ℝ 0)) z :=
    hL.fst.congr_fderiv (by ext <;> simp [r])
  have hf2 : HasFDerivAt (fun w ↦ (rescalingMap a b w).2)
      ((innerSL ℝ 0).coprod (innerSL ℝ r⁻¹)) z :=
    hL.snd.congr_fderiv (by ext <;> simp [r])
  rw [TauCeti.stdSymplecticForm_poissonBracket hf1 hf2]
  simp [inv_mul_cancel₀ hr]

/-- Pullback of any Poisson bracket by `rescalingMap a b` ($a, b \ne 0$). -/
theorem poissonBracket_comp_rescalingMap {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {F G : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hF : DifferentiableAt ℝ F (rescalingMap a b z))
    (hG : DifferentiableAt ℝ G (rescalingMap a b z)) :
    (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket
        (F ∘ rescalingMap a b) (G ∘ rescalingMap a b) z =
      (TauCeti.stdSymplecticForm (V := ℝ)).poissonBracket F G (rescalingMap a b z) := by
  set r := √(|b| / |a|)
  have hr : r ≠ 0 := (Real.sqrt_pos.2 (div_pos (abs_pos.2 hb) (abs_pos.2 ha))).ne'
  have hL := hasFDerivAt_rescalingMap a b z
  have hfield (H : ℝ × ℝ → ℝ) (hH : DifferentiableAt ℝ H (rescalingMap a b z)) :
      (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField (H ∘ rescalingMap a b) z =
        (r⁻¹ * ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField H
            (rescalingMap a b z)).1,
          r * ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField H
            (rescalingMap a b z)).2) := by
    rw [eq_comm, TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff,
      (hH.hasFDerivAt.comp z hL).fderiv]
    intro v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [← (TauCeti.stdSymplecticForm (V := ℝ)).apply_hamiltonianVectorField H]
    simp only [TauCeti.stdSymplecticForm_apply, RCLike.inner_apply, conj_trivial]
    dsimp only [r] at *; field_simp
  rw [TauCeti.SymplecticForm.poissonBracket_def, TauCeti.SymplecticForm.poissonBracket_def,
    hfield F hF, hfield G hG]
  simp only [TauCeti.stdSymplecticForm_apply, RCLike.inner_apply, conj_trivial]; field_simp

/-- Under `rescalingMap a b`, $(x'^2 + |ab|)(p'^2 + |ab|) = (x^2 + a^2)(p^2 + b^2)$
(`article2-v5.tex:103`, `H-c-1`). -/
theorem classicalHamiltonian_rescalingMap {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (z : ℝ × ℝ) :
    classicalHamiltonian √|a * b| (rescalingMap a b z) = anisotropicHamiltonian a b z := by
  have ha' : |a| ≠ 0 := abs_ne_zero.2 ha; have hb' : |b| ≠ 0 := abs_ne_zero.2 hb
  have hr2 : √(|b| / |a|) ^ 2 = |b| / |a| :=
    Real.sq_sqrt (div_nonneg (abs_nonneg b) (abs_nonneg a))
  have hab : √|a * b| ^ 2 = |a| * |b| := by rw [Real.sq_sqrt (abs_nonneg _), abs_mul]
  rw [classicalHamiltonian_apply, rescalingMap_apply, anisotropicHamiltonian_apply,
    mul_pow, div_pow, hr2, hab]
  field_simp; simp only [sq_abs]

/-- The literal paper scaling `rescalingMapPaper a b` swaps $a$ and $b$. -/
theorem anisotropicHamiltonian_rescalingMapPaper_eq_swap {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (z : ℝ × ℝ) :
    classicalHamiltonian √|a * b| (rescalingMapPaper a b z) = anisotropicHamiltonian b a z := by
  simpa only [rescalingMapPaper, rescalingMap, abs_mul, mul_comm |a| |b|] using
    classicalHamiltonian_rescalingMap hb ha z

/-- Erratum counterexample for `article2-v5.tex:101`: at $(a,b,x,p) = (1,2,1,0)$,
$r = \sqrt{|a|/|b|}$ yields $5 \ne 8$ (violating `H-c-1` at `article2-v5.tex:103`). -/
theorem anisotropicHamiltonian_paper_rescaling_counterexample :
    classicalHamiltonian √|(1 : ℝ) * 2| (rescalingMapPaper 1 2 (1, 0)) ≠
      anisotropicHamiltonian 1 2 (1, 0) := by
  rw [anisotropicHamiltonian_rescalingMapPaper_eq_swap one_ne_zero two_ne_zero]
  norm_num [anisotropicHamiltonian_apply]

/-! ### Hamilton's equations, energy conservation, and radical erratum -/

theorem hasFDerivAt_classicalHamiltonian (a x p : ℝ) :
    HasFDerivAt (classicalHamiltonian a)
      ((innerSL ℝ (2 * x * (p ^ 2 + a ^ 2))).coprod (innerSL ℝ (2 * p * (x ^ 2 + a ^ 2))))
      (x, p) := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ 2 + a ^ 2)
      ((2 * x) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, p) := by
    simpa [pow_two] using
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, p))).pow 2).add_const (a ^ 2)
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 ^ 2 + a ^ 2)
      ((2 * p) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, p) := by
    simpa [pow_two] using
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, p))).pow 2).add_const (a ^ 2)
  have hprod : HasFDerivAt (classicalHamiltonian a) _ (x, p) := h1.mul h2
  refine hprod.congr_fderiv ?_; ext <;> simp <;> ring

/-- Hamiltonian vector field of `classicalHamiltonian a`: $(2p(x^2+a^2), -2x(p^2+a^2))$. -/
theorem hamiltonianVectorField_classicalHamiltonian (a x p : ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField (classicalHamiltonian a) (x, p) =
      (2 * p * (x ^ 2 + a ^ 2), -2 * x * (p ^ 2 + a ^ 2)) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_classicalHamiltonian a x p)]
  ext <;> simp

@[simp] theorem hamiltonianVectorField_classicalHamiltonian_apply (a : ℝ) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField (classicalHamiltonian a) z =
      (2 * z.2 * (z.1 ^ 2 + a ^ 2), -2 * z.1 * (z.2 ^ 2 + a ^ 2)) := by
  simpa using hamiltonianVectorField_classicalHamiltonian a z.1 z.2

/-- Integral curve equivalence with componentwise Hamilton equations `x-dot` and `p-dot`
(`article2-v5.tex:111-113`). -/
theorem hasDerivAt_classical_iff {a : ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ} :
    HasDerivAt γ ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (classicalHamiltonian a) (γ t)) t ↔
      HasDerivAt (fun s ↦ (γ s).1) (2 * (γ t).2 * ((γ t).1 ^ 2 + a ^ 2)) t ∧
        HasDerivAt (fun s ↦ (γ s).2) (-2 * (γ t).1 * ((γ t).2 ^ 2 + a ^ 2)) t := by
  rw [hamiltonianVectorField_classicalHamiltonian_apply]
  exact ⟨fun h ↦ ⟨h.fst, h.snd⟩, fun ⟨h1, h2⟩ ↦ h1.prodMk h2⟩

theorem classicalHamiltonian_eq_of_hasDerivWithinAt {a : ℝ} {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (classicalHamiltonian a) (γ t)) s t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    classicalHamiltonian a (γ t) = classicalHamiltonian a (γ t₀) :=
  (TauCeti.stdSymplecticForm (V := ℝ)).apply_eq_of_hasDerivWithinAt_hamiltonianVectorField hs hγ
    (fun t _ ↦ (hasFDerivAt_classicalHamiltonian a (γ t).1 (γ t).2).differentiableAt) ht₀ ht

theorem classicalHamiltonian_eq_of_hasDerivAt {a : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (classicalHamiltonian a) (γ t)) t) (t t₀ : ℝ) :
    classicalHamiltonian a (γ t) = classicalHamiltonian a (γ t₀) :=
  classicalHamiltonian_eq_of_hasDerivWithinAt isPreconnected_univ
    (fun s _ ↦ (hγ s).hasDerivWithinAt) (mem_univ t₀) (mem_univ t)

/-- Erratum Case 1 counterexample (`article2-v5.tex:120-121`): at $(0, E/a)$ on
$H = E^2 + a^4$ ($a, E > 0$), $\dot{x} = 2 a E \ne \sqrt{(x^2+a^2)(E^2 - a^2 x^2)} = a E$. -/
theorem classical_radical_eq_missing_factor_two_counterexample {a E : ℝ}
    (ha : 0 < a) (hE : 0 < E) :
    classicalHamiltonian a (0, E / a) = E ^ 2 + a ^ 4 ∧
      2 * (E / a) * (0 ^ 2 + a ^ 2) ≠ √((0 ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * 0 ^ 2)) := by
  refine ⟨by simp [classicalHamiltonian_apply]; field_simp, ?_⟩
  have hl : 2 * (E / a) * (0 ^ 2 + a ^ 2) = 2 * a * E := by field_simp; ring
  have hr : √((0 ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * 0 ^ 2)) = a * E := by
    rw [show (0 ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * 0 ^ 2) = (a * E) ^ 2 by ring,
      Real.sqrt_sq (mul_pos ha hE).le]
  rw [hl, hr]; nlinarith [mul_pos ha hE]

theorem sq_two_mul_snd_mul_sq_add_of_classicalHamiltonian_eq {a E x p : ℝ}
    (hH : classicalHamiltonian a (x, p) = E ^ 2 + a ^ 4) :
    (2 * p * (x ^ 2 + a ^ 2)) ^ 2 = 4 * (x ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * x ^ 2) := by
  rw [classicalHamiltonian_apply] at hH; linear_combination 4 * (x ^ 2 + a ^ 2) * hH

theorem sq_neg_two_mul_fst_mul_sq_add_of_classicalHamiltonian_eq {a E x p : ℝ}
    (hH : classicalHamiltonian a (x, p) = E ^ 2 + a ^ 4) :
    (-2 * x * (p ^ 2 + a ^ 2)) ^ 2 = 4 * (p ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * p ^ 2) := by
  rw [classicalHamiltonian_apply] at hH; linear_combination 4 * (p ^ 2 + a ^ 2) * hH

theorem two_mul_snd_mul_sq_add_eq_of_nonneg {a E x p : ℝ}
    (hH : classicalHamiltonian a (x, p) = E ^ 2 + a ^ 4) (hp : 0 ≤ p) :
    2 * p * (x ^ 2 + a ^ 2) = 2 * √((x ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * x ^ 2)) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * p * (x ^ 2 + a ^ 2)),
    sq_two_mul_snd_mul_sq_add_of_classicalHamiltonian_eq hH,
    show 4 * (x ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * x ^ 2) =
      2 ^ 2 * ((x ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * x ^ 2)) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem two_mul_snd_mul_sq_add_eq_of_nonpos {a E x p : ℝ}
    (hH : classicalHamiltonian a (x, p) = E ^ 2 + a ^ 4) (hp : p ≤ 0) :
    2 * p * (x ^ 2 + a ^ 2) = -(2 * √((x ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * x ^ 2))) := by
  have hH' : classicalHamiltonian a (x, -p) = E ^ 2 + a ^ 4 := by
    simpa [classicalHamiltonian_apply] using hH
  linarith [two_mul_snd_mul_sq_add_eq_of_nonneg hH' (neg_nonneg.2 hp)]

theorem neg_two_mul_fst_mul_sq_add_eq_of_nonneg {a E x p : ℝ}
    (hH : classicalHamiltonian a (x, p) = E ^ 2 + a ^ 4) (hx : 0 ≤ x) :
    -2 * x * (p ^ 2 + a ^ 2) = -(2 * √((p ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * p ^ 2))) := by
  have hnonneg : 0 ≤ 2 * x * (p ^ 2 + a ^ 2) := by positivity
  have hsq : (2 * x * (p ^ 2 + a ^ 2)) ^ 2 = 4 * (p ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * p ^ 2) := by
    simpa [neg_mul] using sq_neg_two_mul_fst_mul_sq_add_of_classicalHamiltonian_eq hH
  have hpos : 2 * x * (p ^ 2 + a ^ 2) = 2 * √((p ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * p ^ 2)) := by
    rw [← Real.sqrt_sq hnonneg, hsq,
      show 4 * (p ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * p ^ 2) =
        2 ^ 2 * ((p ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * p ^ 2)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  linarith

theorem neg_two_mul_fst_mul_sq_add_eq_of_nonpos {a E x p : ℝ}
    (hH : classicalHamiltonian a (x, p) = E ^ 2 + a ^ 4) (hx : x ≤ 0) :
    -2 * x * (p ^ 2 + a ^ 2) = 2 * √((p ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * p ^ 2)) := by
  have hH' : classicalHamiltonian a (-x, p) = E ^ 2 + a ^ 4 := by
    simpa [classicalHamiltonian_apply] using hH
  linarith [neg_two_mul_fst_mul_sq_add_eq_of_nonneg hH' (neg_nonneg.2 hx)]

theorem sq_deriv_fst_of_hasDerivAt_classical {a E : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (classicalHamiltonian a) (γ t)) t)
    (hE : ∀ t, classicalHamiltonian a (γ t) = E ^ 2 + a ^ 4) (t : ℝ) :
    deriv (fun s ↦ (γ s).1) t ^ 2 =
      4 * ((γ t).1 ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * (γ t).1 ^ 2) := by
  rw [((hasDerivAt_classical_iff.1 (hγ t)).1).deriv]
  exact sq_two_mul_snd_mul_sq_add_of_classicalHamiltonian_eq (hE t)

theorem sq_deriv_snd_of_hasDerivAt_classical {a E : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (classicalHamiltonian a) (γ t)) t)
    (hE : ∀ t, classicalHamiltonian a (γ t) = E ^ 2 + a ^ 4) (t : ℝ) :
    deriv (fun s ↦ (γ s).2) t ^ 2 =
      4 * ((γ t).2 ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * (γ t).2 ^ 2) := by
  rw [((hasDerivAt_classical_iff.1 (hγ t)).2).deriv]
  exact sq_neg_two_mul_fst_mul_sq_add_of_classicalHamiltonian_eq (hE t)

/-! ### Imaginary-modulus and quarter-period Jacobi identities (`article2-v5.tex:123-129`) -/

private theorem jacobiParam_ode_unique (m M : ℝ) (hM : 0 ≤ M) {f g : ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ u, HasDerivAt f ((f u).2.1 * (f u).2.2, -(f u).1 * (f u).2.2,
      -m * (f u).1 * (f u).2.1) u ∧ f u ∈ Metric.closedBall 0 M)
    (hg : ∀ u, HasDerivAt g ((g u).2.1 * (g u).2.2, -(g u).1 * (g u).2.2,
      -m * (g u).1 * (g u).2.1) u ∧ g u ∈ Metric.closedBall 0 M)
    (h0 : f 0 = g 0) : f = g := by
  set L : NNReal := ⟨2 * (1 + |m|) * M, by positivity⟩
  refine ODE_solution_unique_univ (K := L)
    (v := fun _ y ↦ (y.2.1 * y.2.2, -y.1 * y.2.2, -m * y.1 * y.2.1))
    (fun _ ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_) hf hg h0
  simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
    max_le_iff] at hx hy
  obtain ⟨hx1, hx2, hx3⟩ := hx; obtain ⟨hy1, hy2, hy3⟩ := hy
  set d := max |x.1 - y.1| (max |x.2.1 - y.2.1| |x.2.2 - y.2.2|)
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (le_max_left _ _)
  have hmul {a₁ a₂ b₁ b₂ : ℝ} (ha : |a₂| ≤ M) (hb : |b₁| ≤ M)
      (hda : |a₁ - a₂| ≤ d) (hdb : |b₁ - b₂| ≤ d) : |a₁ * b₁ - a₂ * b₂| ≤ 2 * M * d :=
    calc |a₁ * b₁ - a₂ * b₂| = |(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)| := by ring_nf
      _ ≤ |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ d * M + M * d := by gcongr
      _ = 2 * M * d := by ring
  have h1m : 2 * M * d ≤ 2 * (1 + |m|) * M * d := by
    calc 2 * M * d = 2 * 1 * M * d := by ring
      _ ≤ 2 * (1 + |m|) * M * d := by gcongr; linarith [abs_nonneg m]
  have d1 : |x.1 - y.1| ≤ d := le_max_left _ _
  have d2 : |x.2.1 - y.2.1| ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have d3 : |x.2.2 - y.2.2| ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have h1 := (hmul hy2 hx3 d2 d3).trans h1m
  have h2 : |-x.1 * x.2.2 - -y.1 * y.2.2| ≤ 2 * (1 + |m|) * M * d := by
    rw [show -x.1 * x.2.2 - -y.1 * y.2.2 = -(x.1 * x.2.2 - y.1 * y.2.2) by ring, abs_neg]
    exact (hmul hy1 hx3 d1 d3).trans h1m
  have h3 : |-m * x.1 * x.2.1 - -m * y.1 * y.2.1| ≤ 2 * (1 + |m|) * M * d := by
    rw [show -m * x.1 * x.2.1 - -m * y.1 * y.2.1 = -m * (x.1 * x.2.1 - y.1 * y.2.1) by ring,
      abs_mul, abs_neg]
    calc |m| * |x.1 * x.2.1 - y.1 * y.2.1| ≤ |m| * (2 * M * d) :=
          mul_le_mul_of_nonneg_left (hmul hy1 hx2 d1 d2) (abs_nonneg m)
      _ ≤ (1 + |m|) * (2 * M * d) := by gcongr; linarith
      _ = 2 * (1 + |m|) * M * d := by ring
  simp only [Prod.dist_eq, Real.dist_eq]
  rw [show (L : ℝ) = 2 * (1 + |m|) * M from rfl]
  convert max_le h1 (max_le h2 h3)

private theorem jacobiParam_neg_sq_triple (c : ℝ) :
    (fun u ↦ (Real.jacobiSnParam (-(c ^ 2)) u, Real.jacobiCnParam (-(c ^ 2)) u,
      Real.jacobiDnParam (-(c ^ 2)) u)) =
    (fun u ↦
      ((√(1 + c ^ 2))⁻¹ * (TauCeti.Real.jacobiSn (c / √(1 + c ^ 2)) (√(1 + c ^ 2) * u) /
        TauCeti.Real.jacobiDn (c / √(1 + c ^ 2)) (√(1 + c ^ 2) * u)),
      TauCeti.Real.jacobiCn (c / √(1 + c ^ 2)) (√(1 + c ^ 2) * u) /
        TauCeti.Real.jacobiDn (c / √(1 + c ^ 2)) (√(1 + c ^ 2) * u),
      (TauCeti.Real.jacobiDn (c / √(1 + c ^ 2)) (√(1 + c ^ 2) * u))⁻¹)) := by
  set α := √(1 + c ^ 2); set k := c / α
  have hα : 0 < α := Real.sqrt_pos.2 (by positivity)
  have hα2 : α ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hk2 : k ^ 2 < 1 := by rw [div_pow, hα2, div_lt_one (by positivity)]; linarith
  have h1k2 : 1 - k ^ 2 = α⁻¹ ^ 2 := by rw [div_pow, inv_pow, hα2]; field_simp; ring
  have hm : -(c ^ 2) < 1 := by nlinarith [sq_nonneg c]
  refine jacobiParam_ode_unique (-(c ^ 2)) (max 1 α) (zero_le_one.trans (le_max_left _ _))
    (fun v ↦ ?_) (fun v ↦ ?_) (by simp)
  · have hdn2 := Real.jacobiDnParam_sq_add_mul_jacobiSnParam_sq hm.le v
    have hsn2 : Real.jacobiSnParam (-(c ^ 2)) v ^ 2 ≤ 1 := by
      rw [Real.jacobiSnParam_def]; exact Real.sin_sq_le_one _
    have hdn0 : 0 ≤ Real.jacobiDnParam (-(c ^ 2)) v := (Real.jacobiDnParam_pos hm v).le
    have hdn_le : Real.jacobiDnParam (-(c ^ 2)) v ≤ max 1 α := by
      have hsq : Real.jacobiDnParam (-(c ^ 2)) v ^ 2 ≤ α ^ 2 := by
        rw [hα2]; nlinarith [sq_nonneg c]
      exact (abs_le_of_sq_le_sq' hsq hα.le).2.trans (le_max_right _ _)
    refine ⟨(Real.hasDerivAt_jacobiSnParam hm v).prodMk
      ((Real.hasDerivAt_jacobiCnParam hm v).prodMk (Real.hasDerivAt_jacobiDnParam hm v)), ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    rw [abs_of_nonneg hdn0]
    exact ⟨(Real.abs_sin_le_one _).trans (le_max_left _ _),
      (Real.abs_cos_le_one _).trans (le_max_left _ _), hdn_le⟩
  · have hs' : HasDerivAt (fun w ↦ TauCeti.Real.jacobiSn k (α * w))
        (TauCeti.Real.jacobiCn k (α * v) * TauCeti.Real.jacobiDn k (α * v) * α) v :=
      ((TauCeti.Real.hasDerivAt_jacobiSn hk2 (α * v)).comp v
        ((hasDerivAt_id v).const_mul α)).congr_deriv (by ring)
    have hc' : HasDerivAt (fun w ↦ TauCeti.Real.jacobiCn k (α * w))
        (-TauCeti.Real.jacobiSn k (α * v) * TauCeti.Real.jacobiDn k (α * v) * α) v :=
      ((TauCeti.Real.hasDerivAt_jacobiCn hk2 (α * v)).comp v
        ((hasDerivAt_id v).const_mul α)).congr_deriv (by ring)
    have hd' : HasDerivAt (fun w ↦ TauCeti.Real.jacobiDn k (α * w))
        (-k ^ 2 * TauCeti.Real.jacobiSn k (α * v) * TauCeti.Real.jacobiCn k (α * v) * α) v :=
      ((TauCeti.Real.hasDerivAt_jacobiDn hk2 (α * v)).comp v
        ((hasDerivAt_id v).const_mul α)).congr_deriv (by ring)
    have hdn_pos := TauCeti.Real.jacobiDn_pos hk2 (α * v)
    have hsc := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k (α * v)
    have hdm := TauCeti.Real.jacobiDn_sq_add_sq_mul_jacobiSn_sq hk2.le (α * v)
    have hg1 : HasDerivAt
        (fun w ↦ α⁻¹ * (TauCeti.Real.jacobiSn k (α * w) / TauCeti.Real.jacobiDn k (α * w)))
        ((TauCeti.Real.jacobiCn k (α * v) / TauCeti.Real.jacobiDn k (α * v)) *
          (TauCeti.Real.jacobiDn k (α * v))⁻¹) v := by
      refine ((hs'.div hd' hdn_pos.ne').const_mul α⁻¹).congr_deriv ?_
      have hnum : TauCeti.Real.jacobiCn k (α * v) * TauCeti.Real.jacobiDn k (α * v) * α *
            TauCeti.Real.jacobiDn k (α * v) -
          TauCeti.Real.jacobiSn k (α * v) * (-k ^ 2 * TauCeti.Real.jacobiSn k (α * v) *
            TauCeti.Real.jacobiCn k (α * v) * α) = α * TauCeti.Real.jacobiCn k (α * v) := by
        calc _ = α * TauCeti.Real.jacobiCn k (α * v) * (TauCeti.Real.jacobiDn k (α * v) ^ 2 +
              k ^ 2 * TauCeti.Real.jacobiSn k (α * v) ^ 2) := by ring
          _ = α * TauCeti.Real.jacobiCn k (α * v) := by rw [hdm]; ring
      rw [hnum]; field_simp
    have hg2 : HasDerivAt
        (fun w ↦ TauCeti.Real.jacobiCn k (α * w) / TauCeti.Real.jacobiDn k (α * w))
        (-(α⁻¹ * (TauCeti.Real.jacobiSn k (α * v) / TauCeti.Real.jacobiDn k (α * v))) *
          (TauCeti.Real.jacobiDn k (α * v))⁻¹) v := by
      refine (hc'.div hd' hdn_pos.ne').congr_deriv ?_
      have hsub : α * (k ^ 2 * TauCeti.Real.jacobiCn k (α * v) ^ 2 -
          TauCeti.Real.jacobiDn k (α * v) ^ 2) = -(α⁻¹) := by
        rw [show k ^ 2 * TauCeti.Real.jacobiCn k (α * v) ^ 2 -
            TauCeti.Real.jacobiDn k (α * v) ^ 2 = -(1 - k ^ 2) by
            linear_combination k ^ 2 * hsc - hdm, h1k2]
        field_simp
      calc (-TauCeti.Real.jacobiSn k (α * v) * TauCeti.Real.jacobiDn k (α * v) * α *
            TauCeti.Real.jacobiDn k (α * v) -
          TauCeti.Real.jacobiCn k (α * v) * (-k ^ 2 * TauCeti.Real.jacobiSn k (α * v) *
            TauCeti.Real.jacobiCn k (α * v) * α)) / TauCeti.Real.jacobiDn k (α * v) ^ 2
          = TauCeti.Real.jacobiSn k (α * v) * (α * (k ^ 2 * TauCeti.Real.jacobiCn k (α * v) ^ 2 -
              TauCeti.Real.jacobiDn k (α * v) ^ 2)) / TauCeti.Real.jacobiDn k (α * v) ^ 2 := by ring
        _ = -(α⁻¹ * (TauCeti.Real.jacobiSn k (α * v) / TauCeti.Real.jacobiDn k (α * v))) *
              (TauCeti.Real.jacobiDn k (α * v))⁻¹ := by rw [hsub, pow_two]; ring
    have hg3 : HasDerivAt (fun w ↦ (TauCeti.Real.jacobiDn k (α * w))⁻¹)
        (-(-(c ^ 2)) * (α⁻¹ * (TauCeti.Real.jacobiSn k (α * v) /
          TauCeti.Real.jacobiDn k (α * v))) * (TauCeti.Real.jacobiCn k (α * v) /
          TauCeti.Real.jacobiDn k (α * v))) v := by
      refine (hd'.inv hdn_pos.ne').congr_deriv ?_
      have hkc : k ^ 2 * α = c ^ 2 * α⁻¹ := by simp only [k, div_pow]; field_simp
      calc -(-k ^ 2 * TauCeti.Real.jacobiSn k (α * v) * TauCeti.Real.jacobiCn k (α * v) * α) /
            TauCeti.Real.jacobiDn k (α * v) ^ 2
          = (k ^ 2 * α) * (TauCeti.Real.jacobiSn k (α * v) * TauCeti.Real.jacobiCn k (α * v)) /
              TauCeti.Real.jacobiDn k (α * v) ^ 2 := by ring
        _ = _ := by rw [hkc]; ring
    have hdn_ge : α⁻¹ ≤ TauCeti.Real.jacobiDn k (α * v) := by
      have hs1 : TauCeti.Real.jacobiSn k (α * v) ^ 2 ≤ 1 := by
        rw [TauCeti.Real.jacobiSn_def]; exact Real.sin_sq_le_one _
      have hsq : (α⁻¹) ^ 2 ≤ TauCeti.Real.jacobiDn k (α * v) ^ 2 := by
        rw [← h1k2]; nlinarith [sq_nonneg k]
      exact (abs_le_of_sq_le_sq' hsq hdn_pos.le).2
    have hsn1 : |TauCeti.Real.jacobiSn k (α * v)| ≤ 1 := by
      rw [TauCeti.Real.jacobiSn_def]; exact Real.abs_sin_le_one _
    have hcn1 : |TauCeti.Real.jacobiCn k (α * v)| ≤ 1 := by
      rw [TauCeti.Real.jacobiCn_def]; exact Real.abs_cos_le_one _
    have hinv : (TauCeti.Real.jacobiDn k (α * v))⁻¹ ≤ α :=
      (inv_anti₀ (inv_pos.2 hα) hdn_ge).trans_eq (inv_inv α)
    refine ⟨hg1.prodMk (hg2.prodMk hg3), ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul, abs_div, abs_of_pos (inv_pos.2 hα), abs_of_pos hdn_pos]
      have hq := (div_le_div₀ zero_le_one hsn1 (inv_pos.2 hα) hdn_ge).trans_eq
        (by rw [one_div, inv_inv])
      exact ((mul_le_mul_of_nonneg_left hq (inv_pos.2 hα).le).trans_eq
        (inv_mul_cancel₀ hα.ne')).trans (le_max_left _ _)
    · rw [abs_div, abs_of_pos hdn_pos]
      exact ((div_le_div₀ zero_le_one hcn1 (inv_pos.2 hα) hdn_ge).trans_eq
        (by rw [one_div, inv_inv])).trans (le_max_right _ _)
    · rw [abs_inv, abs_of_pos hdn_pos]; exact hinv.trans (le_max_right _ _)

/-- Imaginary-modulus bridge for `Real.jacobiSnParam (-c^2)`. -/
theorem jacobiSnParam_neg_sq (c u : ℝ) :
    Real.jacobiSnParam (-(c ^ 2)) u =
      (√(1 + c ^ 2))⁻¹ *
        (TauCeti.Real.jacobiSn (c / √(1 + c ^ 2)) (√(1 + c ^ 2) * u) /
          TauCeti.Real.jacobiDn (c / √(1 + c ^ 2)) (√(1 + c ^ 2) * u)) :=
  congrArg (fun p ↦ (p u).1) (jacobiParam_neg_sq_triple c)

private lemma jacobiCnParam_neg_sq (c u : ℝ) :
    Real.jacobiCnParam (-(c ^ 2)) u =
      TauCeti.Real.jacobiCn (c / √(1 + c ^ 2)) (√(1 + c ^ 2) * u) /
        TauCeti.Real.jacobiDn (c / √(1 + c ^ 2)) (√(1 + c ^ 2) * u) :=
  congrArg (fun p ↦ (p u).2.1) (jacobiParam_neg_sq_triple c)

private lemma jacobiDnParam_neg_sq (c u : ℝ) :
    Real.jacobiDnParam (-(c ^ 2)) u =
      (TauCeti.Real.jacobiDn (c / √(1 + c ^ 2)) (√(1 + c ^ 2) * u))⁻¹ :=
  congrArg (fun p ↦ (p u).2.2) (jacobiParam_neg_sq_triple c)

private lemma jacobiSn_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    TauCeti.Real.jacobiSn k (u + TauCeti.Real.legendreK k) =
      TauCeti.Real.jacobiCn k u / TauCeti.Real.jacobiDn k u := by
  rw [TauCeti.Real.jacobiSn_add hk, TauCeti.Real.jacobiSn_legendreK hk,
    TauCeti.Real.jacobiCn_legendreK hk, TauCeti.Real.jacobiDn_legendreK hk]
  have hd := TauCeti.Real.jacobiDn_pos hk u
  have hd2 := TauCeti.Real.jacobiDn_sq hk.le u
  simp only [one_pow, mul_one, mul_zero, zero_mul, zero_add]
  rw [← hd2]; field_simp

private lemma jacobiDn_add_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    TauCeti.Real.jacobiDn k (u + TauCeti.Real.legendreK k) =
      √(1 - k ^ 2) / TauCeti.Real.jacobiDn k u := by
  rw [TauCeti.Real.jacobiDn_add hk, TauCeti.Real.jacobiSn_legendreK hk,
    TauCeti.Real.jacobiCn_legendreK hk, TauCeti.Real.jacobiDn_legendreK hk]
  have hd := TauCeti.Real.jacobiDn_pos hk u
  have hd2 := TauCeti.Real.jacobiDn_sq hk.le u
  simp only [one_pow, mul_one, mul_zero, sub_zero]
  rw [← hd2]; field_simp

/-- Quarter-period shift:
$\mathrm{sn}(u + \mathcal{K}(m) \mid m) = \mathrm{cn}(u \mid m) / \mathrm{dn}(u \mid m)$. -/
theorem jacobiSnParam_add_ellipticKParam {m : ℝ} (hm : m < 1) (u : ℝ) :
    Real.jacobiSnParam m (u + TauCeti.Real.ellipticKParam m) =
      Real.jacobiCnParam m u / Real.jacobiDnParam m u := by
  rcases le_or_gt 0 m with hm0 | hm0
  · set k := √m
    have hk2 : k ^ 2 = m := Real.sq_sqrt hm0
    have hlt : k ^ 2 < 1 := hk2.symm ▸ hm
    have hm_eq : m = k ^ 2 := hk2.symm
    have hkeq : TauCeti.Real.ellipticKParam m = TauCeti.Real.legendreK k :=
      TauCeti.Real.ellipticKParam_eq_legendreK hm0
    rw [hkeq, hm_eq, Real.jacobiSnParam_sq, Real.jacobiCnParam_sq, Real.jacobiDnParam_sq_param,
      jacobiSn_add_legendreK hlt]
  · set c := √(-m)
    have hc2 : m = -(c ^ 2) := by rw [Real.sq_sqrt (by linarith), neg_neg]
    set α := √(1 + c ^ 2)
    have hα : 0 < α := Real.sqrt_pos.2 (by positivity)
    have hα2 : α ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)
    set k := c / α
    have hlt : k ^ 2 < 1 := by rw [div_pow, hα2, div_lt_one (by positivity)]; linarith
    have h1k : √(1 - k ^ 2) = α⁻¹ := by
      rw [show 1 - k ^ 2 = (α⁻¹) ^ 2 by rw [div_pow, inv_pow, hα2]; field_simp; ring,
        Real.sqrt_sq (inv_pos.2 hα).le]
    rw [hc2, TauCeti.Real.ellipticKParam_neg_sq, jacobiSnParam_neg_sq, jacobiCnParam_neg_sq,
      jacobiDnParam_neg_sq]
    change α⁻¹ * (TauCeti.Real.jacobiSn k (α * (u + TauCeti.Real.legendreK k / α)) /
        TauCeti.Real.jacobiDn k (α * (u + TauCeti.Real.legendreK k / α))) =
      (TauCeti.Real.jacobiCn k (α * u) / TauCeti.Real.jacobiDn k (α * u)) /
        (TauCeti.Real.jacobiDn k (α * u))⁻¹
    rw [mul_add, mul_div_cancel₀ _ hα.ne', jacobiSn_add_legendreK hlt,
      jacobiDn_add_legendreK hlt, h1k]
    have hd := (TauCeti.Real.jacobiDn_pos hlt (α * u)).ne'
    field_simp

/-! ### Exact classical trajectories and period (`Te`, `article2-v5.tex:123-146`) -/

/-- The classical oscillation period
$T_E = \frac{2}{a^2}\mathcal{K}(-E^2/a^4)$ (`article2-v5.tex:134-137`, `Te`). -/
def classicalPeriod (a E : ℝ) : ℝ :=
  (2 / a ^ 2) * TauCeti.Real.ellipticKParam (-E ^ 2 / a ^ 4)

theorem classicalPeriod_def (a E : ℝ) :
    classicalPeriod a E = (2 / a ^ 2) * TauCeti.Real.ellipticKParam (-E ^ 2 / a ^ 4) := (rfl)

theorem classicalPeriod_eq_integral (a E : ℝ) :
    classicalPeriod a E = (2 / a ^ 2) *
      ∫ θ in (0 : ℝ)..π / 2, (1 + E ^ 2 / a ^ 4 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
  rw [classicalPeriod_def, TauCeti.Real.ellipticKParam_def]
  congr 1; exact integral_congr fun θ _ ↦ by congr 1; ring

private lemma neg_sq_div_pow_four_lt_one (a E : ℝ) : -E ^ 2 / a ^ 4 < 1 := by
  have h : 0 ≤ E ^ 2 / a ^ 4 := by positivity
  linarith [show -E ^ 2 / a ^ 4 = -(E ^ 2 / a ^ 4) by ring]

theorem classicalPeriod_pos {a : ℝ} (ha : a ≠ 0) (E : ℝ) : 0 < classicalPeriod a E := by
  rw [classicalPeriod_def]
  exact mul_pos (div_pos two_pos (sq_pos_of_ne_zero ha))
    (TauCeti.Real.ellipticKParam_pos (neg_sq_div_pow_four_lt_one a E))

theorem classicalPeriod_eq_legendreK (a E : ℝ) :
    classicalPeriod a E =
      (2 / a ^ 2) * TauCeti.Real.legendreK ((E / a ^ 2) / √(1 + (E / a ^ 2) ^ 2)) /
        √(1 + (E / a ^ 2) ^ 2) := by
  rw [classicalPeriod_def, show -E ^ 2 / a ^ 4 = -((E / a ^ 2) ^ 2) by ring,
    TauCeti.Real.ellipticKParam_neg_sq, mul_div_assoc]

/-- Exact position solution $x(t) = \frac{E}{a}\,\mathrm{sn}(2 a^2 t \mid -E^2/a^4)$
(`article2-v5.tex:127`). -/
def classicalX (a E t : ℝ) : ℝ :=
  (E / a) * Real.jacobiSnParam (-E ^ 2 / a ^ 4) (2 * a ^ 2 * t)

/-- Exact momentum solution $p(t) = \frac{E}{a}\,\mathrm{sn}(2 a^2 (t + T_E/4) \mid -E^2/a^4)$
(`article2-v5.tex:128`). -/
def classicalP (a E t : ℝ) : ℝ :=
  (E / a) * Real.jacobiSnParam (-E ^ 2 / a ^ 4) (2 * a ^ 2 * (t + classicalPeriod a E / 4))

theorem classicalX_def (a E t : ℝ) :
    classicalX a E t = (E / a) * Real.jacobiSnParam (-E ^ 2 / a ^ 4) (2 * a ^ 2 * t) := (rfl)

theorem classicalP_def (a E t : ℝ) :
    classicalP a E t =
      (E / a) * Real.jacobiSnParam (-E ^ 2 / a ^ 4) (2 * a ^ 2 * (t + classicalPeriod a E / 4)) :=
  (rfl)

@[simp] theorem classicalX_zero (a E : ℝ) : classicalX a E 0 = 0 := by simp [classicalX_def]

private lemma classical_quarter_arg {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    2 * a ^ 2 * (classicalPeriod a E / 4) = TauCeti.Real.ellipticKParam (-E ^ 2 / a ^ 4) := by
  rw [classicalPeriod_def]; set K := TauCeti.Real.ellipticKParam (-E ^ 2 / a ^ 4); field_simp; ring

theorem classicalP_eq_cn_div_dn {a : ℝ} (ha : a ≠ 0) (E t : ℝ) :
    classicalP a E t =
      (E / a) * (Real.jacobiCnParam (-E ^ 2 / a ^ 4) (2 * a ^ 2 * t) /
        Real.jacobiDnParam (-E ^ 2 / a ^ 4) (2 * a ^ 2 * t)) := by
  rw [classicalP_def, mul_add, classical_quarter_arg ha E,
    jacobiSnParam_add_ellipticKParam (neg_sq_div_pow_four_lt_one a E)]

@[simp] theorem classicalP_zero {a : ℝ} (ha : a ≠ 0) (E : ℝ) : classicalP a E 0 = E / a := by
  simp [classicalP_eq_cn_div_dn ha]

private lemma classical_dn_sq_mul {a : ℝ} (ha : a ≠ 0) (E u : ℝ) :
    a ^ 4 * Real.jacobiDnParam (-E ^ 2 / a ^ 4) u ^ 2 =
      a ^ 4 + E ^ 2 * Real.jacobiSnParam (-E ^ 2 / a ^ 4) u ^ 2 := by
  have hdm :=
    Real.jacobiDnParam_sq_add_mul_jacobiSnParam_sq (neg_sq_div_pow_four_lt_one a E).le u
  have hmul : a ^ 4 * (-E ^ 2 / a ^ 4) = -E ^ 2 := by field_simp
  linear_combination a ^ 4 * hdm - Real.jacobiSnParam (-E ^ 2 / a ^ 4) u ^ 2 * hmul

/-- The exact trajectory $(x(t), p(t))$ lies on $H = E^2 + a^4$. -/
theorem classicalHamiltonian_classicalTrajectory {a : ℝ} (ha : a ≠ 0) (E t : ℝ) :
    classicalHamiltonian a (classicalX a E t, classicalP a E t) = E ^ 2 + a ^ 4 := by
  set m := -E ^ 2 / a ^ 4; set u := 2 * a ^ 2 * t
  have hd : Real.jacobiDnParam m u ≠ 0 :=
    (Real.jacobiDnParam_pos (neg_sq_div_pow_four_lt_one a E) u).ne'
  have hsc := Real.jacobiSnParam_sq_add_jacobiCnParam_sq m u
  have hdn := classical_dn_sq_mul ha E u
  rw [classicalHamiltonian_apply, classicalX_def, classicalP_eq_cn_div_dn ha]
  have h1 : (E / a * Real.jacobiSnParam m u) ^ 2 + a ^ 2 =
      a ^ 2 * Real.jacobiDnParam m u ^ 2 := by
    field_simp; linear_combination -hdn
  have h2 : (E / a * (Real.jacobiCnParam m u / Real.jacobiDnParam m u)) ^ 2 + a ^ 2 =
      (E ^ 2 + a ^ 4) / (a ^ 2 * Real.jacobiDnParam m u ^ 2) := by
    field_simp; linear_combination E ^ 2 * hsc + hdn
  change ((E / a * Real.jacobiSnParam m u) ^ 2 + a ^ 2) *
    ((E / a * (Real.jacobiCnParam m u / Real.jacobiDnParam m u)) ^ 2 + a ^ 2) = E ^ 2 + a ^ 4
  rw [h1, h2]; field_simp

theorem hasDerivAt_classicalX {a : ℝ} (ha : a ≠ 0) (E t : ℝ) :
    HasDerivAt (classicalX a E) (2 * classicalP a E t * (classicalX a E t ^ 2 + a ^ 2)) t := by
  set m := -E ^ 2 / a ^ 4; set u := 2 * a ^ 2 * t
  have hm : m < 1 := neg_sq_div_pow_four_lt_one a E
  have hdn := classical_dn_sq_mul ha E u
  have hderiv : HasDerivAt (classicalX a E)
      ((E / a) * (2 * a ^ 2 * (Real.jacobiCnParam m u * Real.jacobiDnParam m u))) t :=
    (((Real.hasDerivAt_jacobiSnParam hm u).comp t
      ((hasDerivAt_id t).const_mul (2 * a ^ 2))).const_mul (E / a)).congr_deriv (by ring)
  refine hderiv.congr_deriv ?_
  rw [classicalX_def, classicalP_eq_cn_div_dn ha]
  have hd : Real.jacobiDnParam m u ≠ 0 := (Real.jacobiDnParam_pos hm u).ne'
  have hx : (E / a * Real.jacobiSnParam m u) ^ 2 + a ^ 2 =
      a ^ 2 * Real.jacobiDnParam m u ^ 2 := by
    field_simp; linear_combination -hdn
  change E / a * (2 * a ^ 2 * (Real.jacobiCnParam m u * Real.jacobiDnParam m u)) =
    2 * (E / a * (Real.jacobiCnParam m u / Real.jacobiDnParam m u)) *
      ((E / a * Real.jacobiSnParam m u) ^ 2 + a ^ 2)
  rw [hx]; field_simp

theorem hasDerivAt_classicalP {a : ℝ} (ha : a ≠ 0) (E t : ℝ) :
    HasDerivAt (classicalP a E) (-2 * classicalX a E t * (classicalP a E t ^ 2 + a ^ 2)) t := by
  set m := -E ^ 2 / a ^ 4; set u := 2 * a ^ 2 * t
  have hm : m < 1 := neg_sq_div_pow_four_lt_one a E
  have hdn : a ^ 4 * Real.jacobiDnParam m u ^ 2 = a ^ 4 + E ^ 2 * Real.jacobiSnParam m u ^ 2 :=
    classical_dn_sq_mul ha E u
  have hsc := Real.jacobiSnParam_sq_add_jacobiCnParam_sq m u
  have hdm := Real.jacobiDnParam_sq_add_mul_jacobiSnParam_sq hm.le u
  have hP_eq : ∀ s, classicalP a E s =
      (E / a) * (Real.jacobiCnParam m (2 * a ^ 2 * s) /
        Real.jacobiDnParam m (2 * a ^ 2 * s)) :=
    classicalP_eq_cn_div_dn ha E
  have hdn_pos : ∀ s, Real.jacobiDnParam m (2 * a ^ 2 * s) ≠ 0 :=
    fun s ↦ (Real.jacobiDnParam_pos hm _).ne'
  have hc' : HasDerivAt (fun s ↦ Real.jacobiCnParam m (2 * a ^ 2 * s))
      (-Real.jacobiSnParam m u * Real.jacobiDnParam m u * (2 * a ^ 2)) t :=
    ((Real.hasDerivAt_jacobiCnParam hm u).comp t
      ((hasDerivAt_id t).const_mul (2 * a ^ 2))).congr_deriv (by ring)
  have hd' : HasDerivAt (fun s ↦ Real.jacobiDnParam m (2 * a ^ 2 * s))
      (-m * Real.jacobiSnParam m u * Real.jacobiCnParam m u * (2 * a ^ 2)) t :=
    ((Real.hasDerivAt_jacobiDnParam hm u).comp t
      ((hasDerivAt_id t).const_mul (2 * a ^ 2))).congr_deriv (by ring)
  have hderiv : HasDerivAt (classicalP a E)
      ((E / a) * ((-Real.jacobiSnParam m u * Real.jacobiDnParam m u * (2 * a ^ 2) *
          Real.jacobiDnParam m u -
        Real.jacobiCnParam m u *
          (-m * Real.jacobiSnParam m u * Real.jacobiCnParam m u * (2 * a ^ 2))) /
          Real.jacobiDnParam m u ^ 2)) t :=
    ((hc'.div hd' (hdn_pos t)).const_mul (E / a)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp; rw [hP_eq s])
  refine hderiv.congr_deriv ?_
  rw [classicalX_def, hP_eq]
  have hd : Real.jacobiDnParam m u ≠ 0 := hdn_pos t
  have h1m : a ^ 4 * (1 - m) = E ^ 2 + a ^ 4 := by
    have hmul : a ^ 4 * m = -E ^ 2 := by simp only [m]; field_simp
    linear_combination -hmul
  have hp : (E / a * (Real.jacobiCnParam m u / Real.jacobiDnParam m u)) ^ 2 + a ^ 2 =
      (E ^ 2 + a ^ 4) / (a ^ 2 * Real.jacobiDnParam m u ^ 2) := by
    field_simp; linear_combination E ^ 2 * hsc + hdn
  have hnum : Real.jacobiDnParam m u ^ 2 - m * Real.jacobiCnParam m u ^ 2 = 1 - m := by
    linear_combination hdm - m * hsc
  rw [hp]
  calc E / a * ((-Real.jacobiSnParam m u * Real.jacobiDnParam m u * (2 * a ^ 2) *
            Real.jacobiDnParam m u -
          Real.jacobiCnParam m u *
            (-m * Real.jacobiSnParam m u * Real.jacobiCnParam m u * (2 * a ^ 2))) /
        Real.jacobiDnParam m u ^ 2)
      = -2 * a * E * Real.jacobiSnParam m u *
          (Real.jacobiDnParam m u ^ 2 - m * Real.jacobiCnParam m u ^ 2) /
            Real.jacobiDnParam m u ^ 2 := by
        field_simp; ring
    _ = -2 * a * E * Real.jacobiSnParam m u * (1 - m) / Real.jacobiDnParam m u ^ 2 := by
        rw [hnum]
    _ = -2 * (E / a * Real.jacobiSnParam m u) * (a ^ 4 * (1 - m)) /
          (a ^ 2 * Real.jacobiDnParam m u ^ 2) := by field_simp
    _ = -2 * (E / a * Real.jacobiSnParam m u) *
          ((E ^ 2 + a ^ 4) / (a ^ 2 * Real.jacobiDnParam m u ^ 2)) := by
        rw [h1m, mul_div_assoc]

theorem hasDerivAt_classicalTrajectory {a : ℝ} (ha : a ≠ 0) (E t : ℝ) :
    HasDerivAt (fun s ↦ (classicalX a E s, classicalP a E s))
      ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (classicalHamiltonian a) (classicalX a E t, classicalP a E t)) t :=
  hasDerivAt_classical_iff.2 ⟨hasDerivAt_classicalX ha E t, hasDerivAt_classicalP ha E t⟩

private lemma legendreKParam_eq_ellipticKParam (m : ℝ) :
    Real.legendreKParam m = TauCeti.Real.ellipticKParam m := by
  rw [Real.legendreKParam_def, Real.legendreFParam_def, TauCeti.Real.ellipticKParam_def]

private lemma classical_half_arg {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    2 * a ^ 2 * (classicalPeriod a E / 2) =
      2 * Real.legendreKParam (-E ^ 2 / a ^ 4) := by
  rw [classicalPeriod_def, ← legendreKParam_eq_ellipticKParam]
  set K := Real.legendreKParam (-E ^ 2 / a ^ 4); field_simp

theorem classicalX_antiperiodic {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    Function.Antiperiodic (classicalX a E) (classicalPeriod a E / 2) := fun t ↦ by
  rw [classicalX_def, mul_add, classical_half_arg ha E,
    Real.jacobiSnParam_antiperiodic (neg_sq_div_pow_four_lt_one a E)]
  simp [classicalX_def]

theorem classicalP_antiperiodic {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    Function.Antiperiodic (classicalP a E) (classicalPeriod a E / 2) := fun t ↦ by
  have harg : 2 * a ^ 2 * (t + classicalPeriod a E / 2 + classicalPeriod a E / 4) =
      2 * a ^ 2 * (t + classicalPeriod a E / 4) +
        2 * Real.legendreKParam (-E ^ 2 / a ^ 4) := by
    linear_combination classical_half_arg ha E
  rw [classicalP_def, harg, Real.jacobiSnParam_antiperiodic (neg_sq_div_pow_four_lt_one a E)]
  simp [classicalP_def]

theorem classicalX_periodic {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    Function.Periodic (classicalX a E) (classicalPeriod a E) := by
  simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
    (classicalX_antiperiodic ha E).periodic_two_mul

theorem classicalP_periodic {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    Function.Periodic (classicalP a E) (classicalPeriod a E) := by
  simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
    (classicalP_antiperiodic ha E).periodic_two_mul

theorem classicalTrajectory_radical_counterexample_at_zero {a E : ℝ}
    (ha : 0 < a) (hE : 0 < E) :
    deriv (classicalX a E) 0 ≠
      √((classicalX a E 0 ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * classicalX a E 0 ^ 2)) := by
  rw [(hasDerivAt_classicalX ha.ne' E 0).deriv, classicalX_zero, classicalP_zero ha.ne']
  exact (classical_radical_eq_missing_factor_two_counterexample ha hE).2

/-- Erratum Case 1 counterexample (`article2-v5.tex:121`): at $(E/a, 0)$ on
$H = E^2 + a^4$ ($a, E > 0$), $\dot{p} = -2 a E \ne -\sqrt{(p^2+a^2)(E^2 - a^2 p^2)} = -a E$. -/
theorem classical_p_radical_eq_missing_factor_two_counterexample {a E : ℝ}
    (ha : 0 < a) (hE : 0 < E) :
    classicalHamiltonian a (E / a, 0) = E ^ 2 + a ^ 4 ∧
      -2 * (E / a) * (0 ^ 2 + a ^ 2) ≠ -√((0 ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * 0 ^ 2)) := by
  refine ⟨by simp [classicalHamiltonian_apply]; field_simp, ?_⟩
  have hl : -2 * (E / a) * (0 ^ 2 + a ^ 2) = -(2 * a * E) := by field_simp; ring
  have hr : -√((0 ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * 0 ^ 2)) = -(a * E) := by
    rw [show (0 ^ 2 + a ^ 2) * (E ^ 2 - a ^ 2 * 0 ^ 2) = (a * E) ^ 2 by ring,
      Real.sqrt_sq (mul_pos ha hE).le]
  rw [hl, hr]; nlinarith [mul_pos ha hE]

/-- Period scaling for footnote 1 (`article2-v5.tex:124`) and `Te` (`article2-v5.tex:134-137`):
for $a \ne 0$, the real period $4\mathcal{K}(-E^2/a^4)$ in the rescaled elliptic argument
$u = 2 a^2 t$ corresponds to $2 a^2 T_E$. -/
theorem two_mul_sq_mul_classicalPeriod_eq {a : ℝ} (ha : a ≠ 0) (E : ℝ) :
    (2 * a ^ 2) * classicalPeriod a E = 4 * TauCeti.Real.ellipticKParam (-E ^ 2 / a ^ 4) := by
  rw [classicalPeriod_def]
  have : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  field_simp
  ring

/-- Footnote 1 (`article2-v5.tex:124`) writes `1 - m^2 \sin^2\phi` in the integral defining
$\mathrm{sn}(u \mid m)$ while writing periods $4\mathcal{K}(m), 2i\mathcal{K}(1-m)$ and using
linear parameter $m = -E^2/a^4 < 0$ at `article2-v5.tex:127-128` and `Te`
(`article2-v5.tex:134-137`): for $a, E \ne 0$, $m^2 = (-E^2/a^4)^2 > 0 > -E^2/a^4 = m$,
and on $k^2 < 1$ the modulus convention agrees via
`Real.jacobiSnParam (k ^ 2) u = TauCeti.Real.jacobiSn k u`. -/
theorem footnote1_param_vs_modulus_sq {a E : ℝ} (ha : a ≠ 0) (hE : E ≠ 0) :
    (-E ^ 2 / a ^ 4) ^ 2 ≠ -E ^ 2 / a ^ 4 ∧
      ∀ {k : ℝ}, k ^ 2 < 1 → ∀ u : ℝ,
        Real.jacobiSnParam (k ^ 2) u = TauCeti.Real.jacobiSn k u := by
  have hm_neg : -E ^ 2 / a ^ 4 < 0 := by
    have hpos : 0 < E ^ 2 / a ^ 4 := div_pos (sq_pos_of_ne_zero hE) (by positivity)
    linarith [show -E ^ 2 / a ^ 4 = -(E ^ 2 / a ^ 4) by ring]
  exact ⟨(hm_neg.trans (sq_pos_of_neg hm_neg)).ne', fun {k} _ u ↦ Real.jacobiSnParam_sq k u⟩

/-- Non-vacuity witness at $(a, E) = (1, 3)$. -/
theorem classicalTrajectory_witness_one_three :
    0 < classicalPeriod 1 3 ∧
      classicalX 1 3 0 = 0 ∧
      classicalP 1 3 0 = 3 ∧
      (∀ t, classicalHamiltonian 1 (classicalX 1 3 t, classicalP 1 3 t) = 10) ∧
      (∀ t, HasDerivAt (fun s ↦ (classicalX 1 3 s, classicalP 1 3 s))
        ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
          (classicalHamiltonian 1) (classicalX 1 3 t, classicalP 1 3 t)) t) ∧
      Function.Periodic (classicalX 1 3) (classicalPeriod 1 3) ∧
      Function.Periodic (classicalP 1 3) (classicalPeriod 1 3) := by
  refine ⟨classicalPeriod_pos one_ne_zero 3, classicalX_zero 1 3, ?_, ?_,
    hasDerivAt_classicalTrajectory one_ne_zero 3,
    classicalX_periodic one_ne_zero 3, classicalP_periodic one_ne_zero 3⟩
  · simp [one_ne_zero]
  · intro t; simpa [one_pow] using
      (classicalHamiltonian_classicalTrajectory one_ne_zero 3 t).trans (by norm_num)

/-- Non-vacuity witness for Figure 1 (`fig:1`, `article2-v5.tex:141-146`) at
$(a, E) = (\sqrt{2}, 5)$ (`article2-v5.tex:144`). -/
theorem classicalTrajectory_witness_fig1 :
    0 < classicalPeriod √2 5 ∧
      classicalX √2 5 0 = 0 ∧
      classicalP √2 5 0 = 5 / √2 ∧
      (∀ t, classicalHamiltonian √2 (classicalX √2 5 t, classicalP √2 5 t) = 29) ∧
      (∀ t, HasDerivAt (fun s ↦ (classicalX √2 5 s, classicalP √2 5 s))
        ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
          (classicalHamiltonian √2) (classicalX √2 5 t, classicalP √2 5 t)) t) ∧
      Function.Periodic (classicalX √2 5) (classicalPeriod √2 5) ∧
      Function.Periodic (classicalP √2 5) (classicalPeriod √2 5) := by
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  refine ⟨classicalPeriod_pos h2 5, classicalX_zero √2 5, classicalP_zero h2 5, ?_,
    hasDerivAt_classicalTrajectory h2 5,
    classicalX_periodic h2 5, classicalP_periodic h2 5⟩
  intro t
  rw [classicalHamiltonian_classicalTrajectory h2 5 t,
    show (√2 : ℝ) ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
  norm_num

end Papers.arxiv_2308_11648
