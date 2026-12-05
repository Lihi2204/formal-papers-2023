module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravshan Ashurov and Oqila Mukhiddinova, "Inverse problem of determining the order of the
fractional derivative in the Rayleigh-Stokes equation", arXiv:2303.10669 (v1),
https://arxiv.org/abs/2303.10669. Original paper copyright (c) 2023 Ravshan Ashurov and Oqila
Mukhiddinova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

/-!
# Abel–Volterra Uniqueness and Spectral Mode Projection for the Fractional Rayleigh–Stokes Problem

Develops the Banach- and Hilbert-space commutation theory for left-sided Riemann–Liouville
fractional integrals and derivatives, formulates the guarded scalar fractional Rayleigh–Stokes
Cauchy problem on $[0, T]$ and $[0, \infty)$, establishes its equivalence with the second-kind
Abel–Volterra integral equation and uniqueness on $[0, T]$, and proves the Hilbert-space spectral
mode projection theorem reducing abstract Rayleigh–Stokes evolutions to scalar Cauchy problems.

## Main declarations

- `RiemannLiouvilleIntegrable.comp_continuousLinearMap`,
  `continuousLinearMap_riemannLiouvilleIntegral`,
  `hasDerivAt_continuousLinearMap_riemannLiouvilleIntegral`,
  `differentiableAt_continuousLinearMap_riemannLiouvilleIntegral`,
  `continuousLinearMap_riemannLiouvilleDeriv`: commutation of continuous
  $\mathbb{R}$-linear maps with `MeasureTheory.riemannLiouvilleIntegral` and
  `MeasureTheory.riemannLiouvilleDeriv`.
- `riemannLiouvilleIntegral_eqOn_Icc`,
  `riemannLiouvilleIntegral_eqOn_Ioo`,
  `differentiableOn_riemannLiouvilleIntegral_congr_Ioo`,
  `riemannLiouvilleDeriv_eqOn_Ioo`: local congruence on $(a, b)$ and $[a, b]$.
- `IsScalarCauchySolution`, `IsScalarCauchySolutionIci`: guarded
  solution predicates on $[0, T]$ and $[0, \infty)$ for the scalar fractional Rayleigh–Stokes
  Cauchy problem $y'(t) + \lambda (y(t) + \gamma\,\partial_t^\alpha y(t)) = 0$, $y(0) = y_0$.
- `isScalarCauchySolutionIci_of_volterra`,
  `isScalarCauchySolution_of_volterra`,
  `volterra_of_isScalarCauchySolution`,
  `volterra_eq_zero_of_isScalarCauchySolution_zero`: two-way Abel–Volterra integral
  equation reformulation.
- `eq_zero_of_volterra_eq_zero`,
  `IsScalarCauchySolution.eq_zero_of_zero`,
  `IsScalarCauchySolution.unique`,
  `IsScalarCauchySolution.eq_mul_of_one`: contraction uniqueness for the
  second-kind Abel–Volterra equation and uniqueness and linear scaling representation for the
  scalar Rayleigh–Stokes Cauchy problem on $[0, T]$.
- `isScalarCauchySolution_re_inner`,
  `isScalarCauchySolution_im_inner`,
  `isScalarCauchySolution_real_inner`,
  `inner_eq_mul_of_isScalarCauchySolution_one`,
  `inner_eq_inner_of_same_order`: Hilbert-space eigenmode projection and modal
  uniqueness for the abstract fractional Rayleigh–Stokes evolution equation.

## Source correspondence

* `main_ustozim_arxiv2.tex` (`arXiv:2303.10669v1`):
  - Section 1 & Section 2: Banach- and
    Hilbert-space Riemann–Liouville operators and abstract regularity guards.
  - Section 3: `IsScalarCauchySolution`,
    `IsScalarCauchySolutionIci`,
    `isScalarCauchySolutionIci_of_volterra`,
    `volterra_eq_zero_of_isScalarCauchySolution_zero`,
    `IsScalarCauchySolution.unique`,
    `IsScalarCauchySolution.eq_mul_of_one`.
  - Section 6 (`\label{eq1}`, spectral mode equations for
    $T_k^j(t) = (u_j(t), v_k)$):
    `isScalarCauchySolution_re_inner`,
    `isScalarCauchySolution_im_inner`,
    `inner_eq_mul_of_isScalarCauchySolution_one`,
    `inner_eq_inner_of_same_order`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2303_10669

/-! ### Continuous Linear Map Commutation and Local Congruence -/

section ContinuousLinearMapIntegrable

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Composition with a continuous $\mathbb{R}$-linear map preserves
`MeasureTheory.RiemannLiouvilleIntegrable`. -/
theorem RiemannLiouvilleIntegrable.comp_continuousLinearMap
    {β a t : ℝ} {u : ℝ → E} (hu : RiemannLiouvilleIntegrable β a u t) (L : E →L[ℝ] F) :
    RiemannLiouvilleIntegrable β a (L ∘ u) t := by
  rw [riemannLiouvilleIntegrable_iff] at hu ⊢
  exact (L.integrable_comp hu).congr
    (Eventually.of_forall fun τ ↦ L.map_smul ((t - τ) ^ (β - 1) / Real.Gamma β) (u τ))

end ContinuousLinearMapIntegrable

section ContinuousLinearMapCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A continuous $\mathbb{R}$-linear map between real Banach spaces commutes with
`MeasureTheory.riemannLiouvilleIntegral` on Riemann–Liouville integrable functions. -/
theorem continuousLinearMap_riemannLiouvilleIntegral (L : E →L[ℝ] F)
    {β a t : ℝ} {u : ℝ → E} (hu : RiemannLiouvilleIntegrable β a u t) :
    L (riemannLiouvilleIntegral β a u t) = riemannLiouvilleIntegral β a (L ∘ u) t := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← L.integral_comp_comm hu]
  exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ L.map_smul _ _

/-- If `u` is Riemann–Liouville integrable of order `β` on an open set `s` containing `t` and
`MeasureTheory.riemannLiouvilleIntegral β a u` has derivative `v` at `t`, then
`MeasureTheory.riemannLiouvilleIntegral β a (L ∘ u)` has derivative `L v` at `t`. -/
theorem hasDerivAt_continuousLinearMap_riemannLiouvilleIntegral (L : E →L[ℝ] F)
    {β a t : ℝ} {u : ℝ → E} {v : E} {s : Set ℝ} (hs : IsOpen s) (ht : t ∈ s)
    (hint : ∀ τ ∈ s, RiemannLiouvilleIntegrable β a u τ)
    (hd : HasDerivAt (riemannLiouvilleIntegral β a u) v t) :
    HasDerivAt (riemannLiouvilleIntegral β a (L ∘ u)) (L v) t := by
  have hev : riemannLiouvilleIntegral β a (L ∘ u) =ᶠ[𝓝 t]
      fun τ ↦ L (riemannLiouvilleIntegral β a u τ) :=
    eventuallyEq_of_mem (hs.mem_nhds ht) fun τ hτ ↦
      (continuousLinearMap_riemannLiouvilleIntegral L (hint τ hτ)).symm
  exact (L.hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq hev

/-- If `u` is Riemann–Liouville integrable of order `β` on an open set `s` containing `t` and
`MeasureTheory.riemannLiouvilleIntegral β a u` is differentiable at `t`, then
`MeasureTheory.riemannLiouvilleIntegral β a (L ∘ u)` is differentiable at `t`. -/
theorem differentiableAt_continuousLinearMap_riemannLiouvilleIntegral (L : E →L[ℝ] F)
    {β a t : ℝ} {u : ℝ → E} {s : Set ℝ} (hs : IsOpen s) (ht : t ∈ s)
    (hint : ∀ τ ∈ s, RiemannLiouvilleIntegrable β a u τ)
    (hd : DifferentiableAt ℝ (riemannLiouvilleIntegral β a u) t) :
    DifferentiableAt ℝ (riemannLiouvilleIntegral β a (L ∘ u)) t :=
  (hasDerivAt_continuousLinearMap_riemannLiouvilleIntegral L hs ht hint
    hd.hasDerivAt).differentiableAt

/-- A continuous $\mathbb{R}$-linear map between real Banach spaces commutes with
`MeasureTheory.riemannLiouvilleDeriv` at any point `t` of an open set `s` on which `u` is
Riemann–Liouville integrable of order `1 - α` and
`MeasureTheory.riemannLiouvilleIntegral (1 - α) a u` is differentiable at `t`. -/
theorem continuousLinearMap_riemannLiouvilleDeriv (L : E →L[ℝ] F)
    {α a t : ℝ} {u : ℝ → E} {s : Set ℝ} (hs : IsOpen s) (ht : t ∈ s)
    (hint : ∀ τ ∈ s, RiemannLiouvilleIntegrable (1 - α) a u τ)
    (hd : DifferentiableAt ℝ (riemannLiouvilleIntegral (1 - α) a u) t) :
    L (riemannLiouvilleDeriv α a u t) = riemannLiouvilleDeriv α a (L ∘ u) t := by
  rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
  exact (hasDerivAt_continuousLinearMap_riemannLiouvilleIntegral L hs ht hint
    hd.hasDerivAt).deriv.symm

end ContinuousLinearMapCalculus

section LocalCongruence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `u₁` and `u₂` agree on `Set.Ioo a b`, then their Riemann–Liouville fractional integrals
anchored at `a` agree on `Set.Icc a b`. -/
theorem riemannLiouvilleIntegral_eqOn_Icc {β a b : ℝ} {u₁ u₂ : ℝ → E}
    (h : EqOn u₁ u₂ (Ioo a b)) :
    EqOn (riemannLiouvilleIntegral β a u₁) (riemannLiouvilleIntegral β a u₂) (Icc a b) :=
  fun _ ht ↦ riemannLiouvilleIntegral_congr (h.mono (Ioo_subset_Ioo_right ht.2))

/-- If `u₁` and `u₂` agree on `Set.Ioo a b`, then their Riemann–Liouville fractional integrals
anchored at `a` agree on `Set.Ioo a b`. -/
theorem riemannLiouvilleIntegral_eqOn_Ioo {β a b : ℝ} {u₁ u₂ : ℝ → E}
    (h : EqOn u₁ u₂ (Ioo a b)) :
    EqOn (riemannLiouvilleIntegral β a u₁) (riemannLiouvilleIntegral β a u₂) (Ioo a b) :=
  (riemannLiouvilleIntegral_eqOn_Icc h).mono Ioo_subset_Icc_self

/-- If `u₁` and `u₂` agree on `Set.Ioo a b`, then differentiability of
`MeasureTheory.riemannLiouvilleIntegral β a` on `Set.Ioo a b` is equivalent for `u₁` and `u₂`. -/
theorem differentiableOn_riemannLiouvilleIntegral_congr_Ioo {β a b : ℝ} {u₁ u₂ : ℝ → E}
    (h : EqOn u₁ u₂ (Ioo a b)) :
    DifferentiableOn ℝ (riemannLiouvilleIntegral β a u₁) (Ioo a b) ↔
      DifferentiableOn ℝ (riemannLiouvilleIntegral β a u₂) (Ioo a b) :=
  differentiableOn_congr (riemannLiouvilleIntegral_eqOn_Ioo h)

/-- If `u₁` and `u₂` agree on `Set.Ioo a b`, then their Riemann–Liouville fractional derivatives
anchored at `a` agree on `Set.Ioo a b`. -/
theorem riemannLiouvilleDeriv_eqOn_Ioo {α a b : ℝ} {u₁ u₂ : ℝ → E}
    (h : EqOn u₁ u₂ (Ioo a b)) :
    EqOn (riemannLiouvilleDeriv α a u₁) (riemannLiouvilleDeriv α a u₂) (Ioo a b) := by
  intro t ht
  rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
  exact (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
    (riemannLiouvilleIntegral_eqOn_Ioo h)).deriv_eq

end LocalCongruence

/-! ### Guarded Scalar Fractional Rayleigh–Stokes Cauchy Problem -/

/-- Guarded solution predicate on `[0, T]` for the scalar fractional Rayleigh–Stokes Cauchy problem
$y'(t) + \lambda (y(t) + \gamma\,\partial_t^\alpha y(t)) = 0$ on $(0, T)$ with initial condition
$y(0) = y_0$. -/
def IsScalarCauchySolution (γ α lam T y₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Icc 0 T) ∧ y 0 = y₀ ∧
    DifferentiableOn ℝ y (Ioo 0 T) ∧ ContinuousOn (deriv y) (Ioo 0 T) ∧
    DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 y) (Ioo 0 T) ∧
    ContinuousOn (riemannLiouvilleDeriv α 0 y) (Ioo 0 T) ∧
    ∀ t ∈ Ioo 0 T, deriv y t + lam * (y t + γ * riemannLiouvilleDeriv α 0 y t) = 0

/-- Definitional unfolding of `IsScalarCauchySolution`. -/
lemma isScalarCauchySolution_def (γ α lam T y₀ : ℝ) (y : ℝ → ℝ) :
    IsScalarCauchySolution γ α lam T y₀ y =
      (ContinuousOn y (Icc 0 T) ∧ y 0 = y₀ ∧
        DifferentiableOn ℝ y (Ioo 0 T) ∧ ContinuousOn (deriv y) (Ioo 0 T) ∧
        DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 y) (Ioo 0 T) ∧
        ContinuousOn (riemannLiouvilleDeriv α 0 y) (Ioo 0 T) ∧
        ∀ t ∈ Ioo 0 T, deriv y t + lam * (y t + γ * riemannLiouvilleDeriv α 0 y t) = 0) := rfl

@[simp, grind =] theorem isScalarCauchySolution_iff {γ α lam T y₀ : ℝ} {y : ℝ → ℝ} :
    IsScalarCauchySolution γ α lam T y₀ y ↔
      ContinuousOn y (Icc 0 T) ∧ y 0 = y₀ ∧
        DifferentiableOn ℝ y (Ioo 0 T) ∧ ContinuousOn (deriv y) (Ioo 0 T) ∧
        DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 y) (Ioo 0 T) ∧
        ContinuousOn (riemannLiouvilleDeriv α 0 y) (Ioo 0 T) ∧
        ∀ t ∈ Ioo 0 T, deriv y t + lam * (y t + γ * riemannLiouvilleDeriv α 0 y t) = 0 := Iff.rfl

/-- Guarded solution predicate on `[0, ∞)` for the scalar fractional Rayleigh–Stokes Cauchy problem
$y'(t) + \lambda (y(t) + \gamma\,\partial_t^\alpha y(t)) = 0$ on $(0, \infty)$ with initial
condition $y(0) = y_0$. -/
def IsScalarCauchySolutionIci (γ α lam y₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Ici 0) ∧ y 0 = y₀ ∧
    DifferentiableOn ℝ y (Ioi 0) ∧ ContinuousOn (deriv y) (Ioi 0) ∧
    DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 y) (Ioi 0) ∧
    ContinuousOn (riemannLiouvilleDeriv α 0 y) (Ioi 0) ∧
    ∀ t ∈ Ioi 0, deriv y t + lam * (y t + γ * riemannLiouvilleDeriv α 0 y t) = 0

/-- Definitional unfolding of `IsScalarCauchySolutionIci`. -/
lemma isScalarCauchySolutionIci_def (γ α lam y₀ : ℝ) (y : ℝ → ℝ) :
    IsScalarCauchySolutionIci γ α lam y₀ y =
      (ContinuousOn y (Ici 0) ∧ y 0 = y₀ ∧
        DifferentiableOn ℝ y (Ioi 0) ∧ ContinuousOn (deriv y) (Ioi 0) ∧
        DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 y) (Ioi 0) ∧
        ContinuousOn (riemannLiouvilleDeriv α 0 y) (Ioi 0) ∧
        ∀ t ∈ Ioi 0, deriv y t + lam * (y t + γ * riemannLiouvilleDeriv α 0 y t) = 0) := rfl

@[simp, grind =] theorem isScalarCauchySolutionIci_iff {γ α lam y₀ : ℝ} {y : ℝ → ℝ} :
    IsScalarCauchySolutionIci γ α lam y₀ y ↔
      ContinuousOn y (Ici 0) ∧ y 0 = y₀ ∧
        DifferentiableOn ℝ y (Ioi 0) ∧ ContinuousOn (deriv y) (Ioi 0) ∧
        DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 y) (Ioi 0) ∧
        ContinuousOn (riemannLiouvilleDeriv α 0 y) (Ioi 0) ∧
        ∀ t ∈ Ioi 0, deriv y t + lam * (y t + γ * riemannLiouvilleDeriv α 0 y t) = 0 := Iff.rfl

/-- Continuity of a scalar Cauchy solution on `[0, T]`. -/
theorem IsScalarCauchySolution.continuousOn {γ α lam T y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsScalarCauchySolution γ α lam T y₀ y) : ContinuousOn y (Icc 0 T) := hy.1

/-- Initial value of a scalar Cauchy solution at `t = 0`. -/
theorem IsScalarCauchySolution.eval_zero {γ α lam T y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsScalarCauchySolution γ α lam T y₀ y) : y 0 = y₀ := hy.2.1

/-- Differentiability of a scalar Cauchy solution on `(0, T)`. -/
theorem IsScalarCauchySolution.differentiableOn {γ α lam T y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsScalarCauchySolution γ α lam T y₀ y) : DifferentiableOn ℝ y (Ioo 0 T) := hy.2.2.1

/-- Continuity of `deriv y` on `(0, T)` for a scalar Cauchy solution. -/
theorem IsScalarCauchySolution.continuousOn_deriv {γ α lam T y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsScalarCauchySolution γ α lam T y₀ y) : ContinuousOn (deriv y) (Ioo 0 T) := hy.2.2.2.1

/-- Differentiability of `riemannLiouvilleIntegral (1 - α) 0 y` on `(0, T)` for a scalar Cauchy
solution. -/
theorem IsScalarCauchySolution.differentiableOn_riemannLiouvilleIntegral
    {γ α lam T y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsScalarCauchySolution γ α lam T y₀ y) :
    DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 y) (Ioo 0 T) := hy.2.2.2.2.1

/-- Continuity of `riemannLiouvilleDeriv α 0 y` on `(0, T)` for a scalar Cauchy solution. -/
theorem IsScalarCauchySolution.continuousOn_riemannLiouvilleDeriv
    {γ α lam T y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsScalarCauchySolution γ α lam T y₀ y) :
    ContinuousOn (riemannLiouvilleDeriv α 0 y) (Ioo 0 T) := hy.2.2.2.2.2.1

/-- Pointwise fractional differential equation on `(0, T)` for a scalar Cauchy solution. -/
theorem IsScalarCauchySolution.ode_on_Ioo {γ α lam T y₀ t : ℝ} {y : ℝ → ℝ}
    (hy : IsScalarCauchySolution γ α lam T y₀ y) (ht : t ∈ Ioo 0 T) :
    deriv y t + lam * (y t + γ * riemannLiouvilleDeriv α 0 y t) = 0 := hy.2.2.2.2.2.2 t ht

/-- Every scalar Cauchy solution on `[0, T]` is Riemann–Liouville integrable of order `1 - α > 0`
at every `t ∈ [0, T]`. -/
theorem IsScalarCauchySolution.riemannLiouvilleIntegrable {γ α lam T y₀ t : ℝ} {y : ℝ → ℝ}
    (hy : IsScalarCauchySolution γ α lam T y₀ y) (hα : 0 < 1 - α) (ht : t ∈ Icc 0 T) :
    RiemannLiouvilleIntegrable (1 - α) 0 y t :=
  ContinuousOn.riemannLiouvilleIntegrable hα (hy.continuousOn.mono (Icc_subset_Icc_right ht.2))

/-- Every scalar Cauchy solution on `[0, ∞)` restricts to `[0, T]` for any `T : ℝ`. -/
theorem IsScalarCauchySolutionIci.restrict {γ α lam y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsScalarCauchySolutionIci γ α lam y₀ y) (T : ℝ) :
    IsScalarCauchySolution γ α lam T y₀ y := by
  rcases hy with ⟨hcont, h0, hdiff, hderiv, hrldiff, hrlcont, hode⟩
  exact ⟨hcont.mono Icc_subset_Ici_self, h0, hdiff.mono Ioo_subset_Ioi_self,
    hderiv.mono Ioo_subset_Ioi_self, hrldiff.mono Ioo_subset_Ioi_self,
    hrlcont.mono Ioo_subset_Ioi_self, fun t ht ↦ hode t ht.1⟩

/-- Every scalar Cauchy solution on `[0, ∞)` is Riemann–Liouville integrable of order `1 - α > 0`
at every `t : ℝ`. -/
theorem IsScalarCauchySolutionIci.riemannLiouvilleIntegrable {γ α lam y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsScalarCauchySolutionIci γ α lam y₀ y) (hα : 0 < 1 - α) (t : ℝ) :
    RiemannLiouvilleIntegrable (1 - α) 0 y t := by
  rcases le_or_gt t 0 with hle | hlt
  · exact riemannLiouvilleIntegrable_of_le hle y
  · exact (hy.restrict t).riemannLiouvilleIntegrable hα ⟨hlt.le, le_rfl⟩

/-- The zero function satisfies `IsScalarCauchySolutionIci` with initial value `0`. -/
theorem isScalarCauchySolutionIci_zero (γ α lam : ℝ) :
    IsScalarCauchySolutionIci γ α lam 0 0 := by
  have hd0 : deriv (0 : ℝ → ℝ) = 0 := by ext t; exact deriv_const t (0 : ℝ)
  have hrl0 : riemannLiouvilleIntegral (1 - α) 0 (0 : ℝ → ℝ) = 0 := by
    ext t; exact riemannLiouvilleIntegral_zero (1 - α) 0 t
  have hrld0 : riemannLiouvilleDeriv α 0 (0 : ℝ → ℝ) = 0 := by
    ext t; rw [riemannLiouvilleDeriv_def, hrl0, hd0]
  refine ⟨continuousOn_const, rfl, differentiableOn_const 0, ?_, ?_, ?_, fun t _ ↦ ?_⟩
  · rw [hd0]; exact continuousOn_const
  · rw [hrl0]; exact differentiableOn_const 0
  · rw [hrld0]; exact continuousOn_const
  · rw [hd0, hrld0]; simp

/-- The zero function satisfies `IsScalarCauchySolution` on `[0, T]` with initial value `0`. -/
theorem isScalarCauchySolution_zero (γ α lam T : ℝ) :
    IsScalarCauchySolution γ α lam T 0 0 :=
  (isScalarCauchySolutionIci_zero γ α lam).restrict T

/-- A function satisfies `IsScalarCauchySolutionIci` on `[0, ∞)` if and only if it satisfies
`IsScalarCauchySolution` on `[0, T]` for every `T > 0`. -/
theorem isScalarCauchySolutionIci_iff_forall_pos {γ α lam y₀ : ℝ} {y : ℝ → ℝ} :
    IsScalarCauchySolutionIci γ α lam y₀ y ↔
      ∀ T > 0, IsScalarCauchySolution γ α lam T y₀ y := by
  refine ⟨fun hy T _ ↦ hy.restrict T, fun h ↦ ?_⟩
  refine ⟨?_, (h 1 one_pos).eval_zero,
    fun t (ht : 0 < t) ↦ ((h (t + 1) (by linarith)).differentiableOn.differentiableAt
      (Ioo_mem_nhds ht (lt_add_one t))).differentiableWithinAt,
    fun t (ht : 0 < t) ↦ ((h (t + 1) (by linarith)).continuousOn_deriv.continuousAt
      (Ioo_mem_nhds ht (lt_add_one t))).continuousWithinAt,
    fun t (ht : 0 < t) ↦
      ((h (t + 1) (by linarith)).differentiableOn_riemannLiouvilleIntegral.differentiableAt
        (Ioo_mem_nhds ht (lt_add_one t))).differentiableWithinAt,
    fun t (ht : 0 < t) ↦
      ((h (t + 1) (by linarith)).continuousOn_riemannLiouvilleDeriv.continuousAt
        (Ioo_mem_nhds ht (lt_add_one t))).continuousWithinAt,
    fun t (ht : 0 < t) ↦ (h (t + 1) (by linarith)).ode_on_Ioo ⟨ht, lt_add_one t⟩⟩
  intro t (ht : 0 ≤ t)
  have hnhds : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    rw [← Ici_inter_Iic]
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t)))
  exact ((h (t + 1) (by linarith)).continuousOn t ⟨ht, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin
    hnhds

/-- `IsScalarCauchySolution` is closed under multiplication by a real constant `c`. -/
theorem IsScalarCauchySolution.const_mul {γ α lam T y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsScalarCauchySolution γ α lam T y₀ y) (c : ℝ) :
    IsScalarCauchySolution γ α lam T (c * y₀) (fun t ↦ c * y t) := by
  rcases hy with ⟨hcont, h0, hdiff, hderiv, hrldiff, hrlcont, hode⟩
  have hsmul : (fun t ↦ c * y t) = c • y := rfl
  have hrl_eq : riemannLiouvilleIntegral (1 - α) 0 (fun t ↦ c * y t) =
      fun t ↦ c * riemannLiouvilleIntegral (1 - α) 0 y t := by
    ext t; rw [hsmul, riemannLiouvilleIntegral_const_smul, smul_eq_mul]
  have hd_eq : deriv (fun t ↦ c * y t) = fun t ↦ c * deriv y t := by
    ext t; exact deriv_const_mul_field c
  have hrld_eq : riemannLiouvilleDeriv α 0 (fun t ↦ c * y t) =
      fun t ↦ c * riemannLiouvilleDeriv α 0 y t := by
    ext t
    rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def, hrl_eq, deriv_const_mul_field]
  refine ⟨continuousOn_const.mul hcont, congr_arg (c * ·) h0, hdiff.const_mul c,
    ?_, ?_, ?_, fun t ht ↦ ?_⟩
  · rw [hd_eq]; exact continuousOn_const.mul hderiv
  · rw [hrl_eq]; exact hrldiff.const_mul c
  · rw [hrld_eq]; exact continuousOn_const.mul hrlcont
  · rw [hd_eq, hrld_eq]
    dsimp only
    calc c * deriv y t + lam * (c * y t + γ * (c * riemannLiouvilleDeriv α 0 y t))
        = c * (deriv y t + lam * (y t + γ * riemannLiouvilleDeriv α 0 y t)) := by ring
      _ = 0 := by rw [hode t ht, mul_zero]

/-- `IsScalarCauchySolutionIci` is closed under multiplication by a real constant `c`. -/
theorem IsScalarCauchySolutionIci.const_mul {γ α lam y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsScalarCauchySolutionIci γ α lam y₀ y) (c : ℝ) :
    IsScalarCauchySolutionIci γ α lam (c * y₀) (fun t ↦ c * y t) :=
  isScalarCauchySolutionIci_iff_forall_pos.mpr fun T _ ↦ (hy.restrict T).const_mul c

/-- `IsScalarCauchySolution` is closed under negation. -/
theorem IsScalarCauchySolution.neg {γ α lam T y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsScalarCauchySolution γ α lam T y₀ y) :
    IsScalarCauchySolution γ α lam T (-y₀) (-y) := by
  have hneg : (-y) = fun t ↦ (-1 : ℝ) * y t := by ext t; simp
  rw [hneg, show -y₀ = (-1 : ℝ) * y₀ by ring]
  exact hy.const_mul (-1)

/-- `IsScalarCauchySolutionIci` is closed under negation. -/
theorem IsScalarCauchySolutionIci.neg {γ α lam y₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsScalarCauchySolutionIci γ α lam y₀ y) :
    IsScalarCauchySolutionIci γ α lam (-y₀) (-y) :=
  isScalarCauchySolutionIci_iff_forall_pos.mpr fun T _ ↦ (hy.restrict T).neg

/-- For `α < 1`, `IsScalarCauchySolution` is closed under addition. -/
theorem IsScalarCauchySolution.add {γ α lam T y₁₀ y₂₀ : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hα : α < 1)
    (hy₁ : IsScalarCauchySolution γ α lam T y₁₀ y₁)
    (hy₂ : IsScalarCauchySolution γ α lam T y₂₀ y₂) :
    IsScalarCauchySolution γ α lam T (y₁₀ + y₂₀) (y₁ + y₂) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hrl_eqOn : EqOn (riemannLiouvilleIntegral (1 - α) 0 (y₁ + y₂))
      (riemannLiouvilleIntegral (1 - α) 0 y₁ + riemannLiouvilleIntegral (1 - α) 0 y₂)
      (Ioo 0 T) := fun t ht ↦
    riemannLiouvilleIntegral_add
      (hy₁.riemannLiouvilleIntegrable h1α (Ioo_subset_Icc_self ht))
      (hy₂.riemannLiouvilleIntegrable h1α (Ioo_subset_Icc_self ht))
  have hd_eqOn : EqOn (deriv (y₁ + y₂)) (deriv y₁ + deriv y₂) (Ioo 0 T) := fun t ht ↦
    deriv_add (hy₁.differentiableOn.differentiableAt (isOpen_Ioo.mem_nhds ht))
      (hy₂.differentiableOn.differentiableAt (isOpen_Ioo.mem_nhds ht))
  have hrld_eqOn : EqOn (riemannLiouvilleDeriv α 0 (y₁ + y₂))
      (riemannLiouvilleDeriv α 0 y₁ + riemannLiouvilleDeriv α 0 y₂) (Ioo 0 T) := by
    intro t ht
    rw [riemannLiouvilleDeriv_def, Pi.add_apply, riemannLiouvilleDeriv_def,
      riemannLiouvilleDeriv_def]
    rw [(eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hrl_eqOn).deriv_eq]
    exact deriv_add
      (hy₁.differentiableOn_riemannLiouvilleIntegral.differentiableAt (isOpen_Ioo.mem_nhds ht))
      (hy₂.differentiableOn_riemannLiouvilleIntegral.differentiableAt (isOpen_Ioo.mem_nhds ht))
  refine ⟨hy₁.continuousOn.add hy₂.continuousOn, by simp [hy₁.eval_zero, hy₂.eval_zero],
    hy₁.differentiableOn.add hy₂.differentiableOn,
    (hy₁.continuousOn_deriv.add hy₂.continuousOn_deriv).congr hd_eqOn,
    (hy₁.differentiableOn_riemannLiouvilleIntegral.add
      hy₂.differentiableOn_riemannLiouvilleIntegral).congr hrl_eqOn,
    (hy₁.continuousOn_riemannLiouvilleDeriv.add
      hy₂.continuousOn_riemannLiouvilleDeriv).congr hrld_eqOn,
    fun t ht ↦ ?_⟩
  rw [hd_eqOn ht, hrld_eqOn ht]
  dsimp only [Pi.add_apply]
  have h1 := hy₁.ode_on_Ioo ht
  have h2 := hy₂.ode_on_Ioo ht
  linarith

/-- For `α < 1`, `IsScalarCauchySolution` is closed under subtraction. -/
theorem IsScalarCauchySolution.sub {γ α lam T y₁₀ y₂₀ : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hα : α < 1)
    (hy₁ : IsScalarCauchySolution γ α lam T y₁₀ y₁)
    (hy₂ : IsScalarCauchySolution γ α lam T y₂₀ y₂) :
    IsScalarCauchySolution γ α lam T (y₁₀ - y₂₀) (y₁ - y₂) := by
  simpa only [sub_eq_add_neg] using hy₁.add hα hy₂.neg

/-- For `α < 1`, `IsScalarCauchySolutionIci` is closed under addition. -/
theorem IsScalarCauchySolutionIci.add {γ α lam y₁₀ y₂₀ : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hα : α < 1)
    (hy₁ : IsScalarCauchySolutionIci γ α lam y₁₀ y₁)
    (hy₂ : IsScalarCauchySolutionIci γ α lam y₂₀ y₂) :
    IsScalarCauchySolutionIci γ α lam (y₁₀ + y₂₀) (y₁ + y₂) :=
  isScalarCauchySolutionIci_iff_forall_pos.mpr fun T _ ↦
    (hy₁.restrict T).add hα (hy₂.restrict T)

/-- For `α < 1`, `IsScalarCauchySolutionIci` is closed under subtraction. -/
theorem IsScalarCauchySolutionIci.sub {γ α lam y₁₀ y₂₀ : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hα : α < 1)
    (hy₁ : IsScalarCauchySolutionIci γ α lam y₁₀ y₁)
    (hy₂ : IsScalarCauchySolutionIci γ α lam y₂₀ y₂) :
    IsScalarCauchySolutionIci γ α lam (y₁₀ - y₂₀) (y₁ - y₂) :=
  isScalarCauchySolutionIci_iff_forall_pos.mpr fun T _ ↦
    (hy₁.restrict T).sub hα (hy₂.restrict T)

/-! ### Abel–Volterra Integral Equation Reformulation and Uniqueness -/

private lemma hasDerivAt_setIntegral_Ioo_of_continuousOn_Icc {a b t : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s ↦ ∫ τ in Ioo a s, f τ) (f t) t := by
  let clamp : ℝ → ℝ := fun s ↦ max a (min b s)
  have hab : a ≤ b := ht.1.le.trans ht.2.le
  have hmem : ∀ s, clamp s ∈ Icc a b := fun s ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  let fext : ℝ → ℝ := fun s ↦ f (clamp s)
  have hfext_cont : Continuous fext :=
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  have hfext_eq : EqOn fext f (Icc a b) := fun s hs ↦ by
    simp [fext, clamp, min_eq_right hs.2, max_eq_right hs.1]
  have hderiv : HasDerivAt (fun s ↦ ∫ τ in a..s, fext τ) (fext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hfext_cont.intervalIntegrable a t)
      hfext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hfext_cont.continuousAt
  rw [hfext_eq (Ioo_subset_Icc_self ht)] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦
    (hfext_eq ⟨hτ.1.le, hτ.2.le.trans hs.2.le⟩).symm

/-- **Abel–Volterra sufficiency on `[0, T]`**: if `0 < γ`, `0 < lam`, `y : ℝ → ℝ` is continuous on
`[0, T]` with `y 0 = y₀`, differentiable with continuous derivative on `(0, T)`, and satisfies
`lam * γ * riemannLiouvilleIntegral (1 - α) 0 y t = y₀ - y t - lam * ∫ τ in Ioo 0 t, y τ`
for all `t ∈ (0, T)`, then `y` satisfies `IsScalarCauchySolution γ α lam T y₀ y`. -/
theorem isScalarCauchySolution_of_volterra {γ α lam T y₀ : ℝ} {y : ℝ → ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hy_cont : ContinuousOn y (Icc 0 T)) (hy0 : y 0 = y₀)
    (hy_diff : DifferentiableOn ℝ y (Ioo 0 T)) (hy_deriv : ContinuousOn (deriv y) (Ioo 0 T))
    (hvolt : ∀ t ∈ Ioo 0 T,
      lam * γ * riemannLiouvilleIntegral (1 - α) 0 y t =
        y₀ - y t - lam * ∫ τ in Ioo 0 t, y τ) :
    IsScalarCauchySolution γ α lam T y₀ y := by
  have hlg : lam * γ ≠ 0 := (mul_pos hlam hγ).ne'
  have hrl_hasDeriv : ∀ t ∈ Ioo 0 T, HasDerivAt (riemannLiouvilleIntegral (1 - α) 0 y)
      ((lam * γ)⁻¹ * (-(deriv y t + lam * y t))) t := by
    intro t ht
    have hdy := (hy_diff.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    have hdint := hasDerivAt_setIntegral_Ioo_of_continuousOn_Icc hy_cont ht
    have hdR : HasDerivAt (fun s ↦ (lam * γ)⁻¹ * (y₀ - y s - lam * ∫ τ in Ioo 0 s, y τ))
        ((lam * γ)⁻¹ * (-(deriv y t + lam * y t))) t :=
      ((((hasDerivAt_const t y₀).sub hdy).sub (hdint.const_mul lam)).const_mul
        (lam * γ)⁻¹).congr_deriv (by ring)
    refine hdR.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    calc riemannLiouvilleIntegral (1 - α) 0 y s
        = (lam * γ)⁻¹ * (lam * γ * riemannLiouvilleIntegral (1 - α) 0 y s) := by field_simp [hlg]
      _ = (lam * γ)⁻¹ * (y₀ - y s - lam * ∫ τ in Ioo 0 s, y τ) := by rw [hvolt s hs]
  have hrld_eq : EqOn (riemannLiouvilleDeriv α 0 y)
      (fun t ↦ (lam * γ)⁻¹ * (-(deriv y t + lam * y t))) (Ioo 0 T) := fun t ht ↦ by
    rw [riemannLiouvilleDeriv_def]; exact (hrl_hasDeriv t ht).deriv
  refine ⟨hy_cont, hy0, hy_diff, hy_deriv,
    fun t ht ↦ (hrl_hasDeriv t ht).differentiableAt.differentiableWithinAt, ?_, fun t ht ↦ ?_⟩
  · have hrhs_cont : ContinuousOn
        (fun t ↦ (lam * γ)⁻¹ * -(deriv y t + lam * y t)) (Ioo 0 T) :=
      continuousOn_const.mul
        (hy_deriv.add (continuousOn_const.mul (hy_cont.mono Ioo_subset_Icc_self))).neg
    exact hrhs_cont.congr fun t ht ↦ hrld_eq ht
  · rw [hrld_eq ht]; field_simp [hlam.ne', hγ.ne']; ring

/-- **Abel–Volterra sufficiency on `[0, ∞)`**: if `0 < γ`, `0 < lam`, `y : ℝ → ℝ` is continuous on
`[0, ∞)` with `y 0 = y₀`, differentiable with continuous derivative on `(0, ∞)`, and satisfies
`lam * γ * riemannLiouvilleIntegral (1 - α) 0 y t = y₀ - y t - lam * ∫ τ in Ioo 0 t, y τ`
for all `t > 0`, then `y` satisfies `IsScalarCauchySolutionIci γ α lam y₀ y`. -/
theorem isScalarCauchySolutionIci_of_volterra {γ α lam y₀ : ℝ} {y : ℝ → ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hy_cont : ContinuousOn y (Ici 0)) (hy0 : y 0 = y₀)
    (hy_diff : DifferentiableOn ℝ y (Ioi 0)) (hy_deriv : ContinuousOn (deriv y) (Ioi 0))
    (hvolt : ∀ t > 0,
      lam * γ * riemannLiouvilleIntegral (1 - α) 0 y t =
        y₀ - y t - lam * ∫ τ in Ioo 0 t, y τ) :
    IsScalarCauchySolutionIci γ α lam y₀ y :=
  isScalarCauchySolutionIci_iff_forall_pos.mpr fun T _ ↦
    isScalarCauchySolution_of_volterra (T := T) hγ hlam (hy_cont.mono Icc_subset_Ici_self) hy0
      (hy_diff.mono Ioo_subset_Ioi_self) (hy_deriv.mono Ioo_subset_Ioi_self)
      (fun t ht ↦ hvolt t ht.1)

/-- **Abel–Volterra necessity on `[0, T]`**: for `α < 1`, every solution of
`IsScalarCauchySolution γ α lam T y₀ y` satisfies the second-kind Abel–Volterra integral equation
`y t + lam * (∫ τ in Ioo 0 t, y τ) + lam * γ * riemannLiouvilleIntegral (1 - α) 0 y t = y₀`
for all `t ∈ [0, T]`. -/
theorem volterra_of_isScalarCauchySolution {γ α lam T y₀ : ℝ} {y : ℝ → ℝ}
    (hα : α < 1) (hy : IsScalarCauchySolution γ α lam T y₀ y) :
    ∀ t ∈ Icc 0 T,
      y t + lam * (∫ τ in Ioo 0 t, y τ) +
        lam * γ * riemannLiouvilleIntegral (1 - α) 0 y t = y₀ := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  let F : ℝ → ℝ := fun s ↦
    y s + lam * (∫ τ in Ioo 0 s, y τ) + lam * γ * riemannLiouvilleIntegral (1 - α) 0 y s
  have hF0 : F 0 = y₀ := by
    simp [F, hy.eval_zero]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact hF0
  · have hint_cont : ContinuousOn (fun s ↦ ∫ τ in Ioo 0 s, y τ) (Icc 0 T) :=
      (continuousOn_riemannLiouvilleIntegral one_pos hT hy.continuousOn).congr fun s _ ↦
        (riemannLiouvilleIntegral_one 0 y s).symm
    have hrl_cont : ContinuousOn (riemannLiouvilleIntegral (1 - α) 0 y) (Icc 0 T) :=
      continuousOn_riemannLiouvilleIntegral h1α hT hy.continuousOn
    have hF_cont : ContinuousOn F (Icc 0 t) :=
      ((hy.continuousOn.add (continuousOn_const.mul hint_cont)).add
        (continuousOn_const.mul hrl_cont)).mono (Icc_subset_Icc_right ht.2)
    have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt F 0 s := by
      intro s hs
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hdy : HasDerivAt y (deriv y s) s :=
        (hy.differentiableOn.differentiableAt (isOpen_Ioo.mem_nhds hsT)).hasDerivAt
      have hdint : HasDerivAt (fun r ↦ ∫ τ in Ioo 0 r, y τ) (y s) s :=
        hasDerivAt_setIntegral_Ioo_of_continuousOn_Icc hy.continuousOn hsT
      have hdrl : HasDerivAt (riemannLiouvilleIntegral (1 - α) 0 y)
          (riemannLiouvilleDeriv α 0 y s) s := by
        rw [riemannLiouvilleDeriv_def]
        exact (hy.differentiableOn_riemannLiouvilleIntegral.differentiableAt
          (isOpen_Ioo.mem_nhds hsT)).hasDerivAt
      refine ((hdy.add (hdint.const_mul lam)).add (hdrl.const_mul (lam * γ))).congr_deriv ?_
      calc deriv y s + lam * y s + lam * γ * riemannLiouvilleDeriv α 0 y s
          = deriv y s + lam * (y s + γ * riemannLiouvilleDeriv α 0 y s) := by ring
        _ = 0 := hy.ode_on_Ioo hsT
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) ht_pos hF_cont hF_deriv
    have hsub : F t - F 0 = 0 := by
      have hne : t - 0 ≠ 0 := sub_ne_zero.mpr ht_pos.ne'
      exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith [hF0, hsub]

/-- **Homogeneous Abel–Volterra necessity on `[0, T]`**: for `α < 1`, every homogeneous scalar
Cauchy solution `IsScalarCauchySolution γ α lam T 0 w` satisfies
`w t + lam * (∫ τ in Ioo 0 t, w τ) + lam * γ * riemannLiouvilleIntegral (1 - α) 0 w t = 0`
for all `t ∈ [0, T]`. -/
theorem volterra_eq_zero_of_isScalarCauchySolution_zero {γ α lam T : ℝ} {w : ℝ → ℝ}
    (hα : α < 1) (hw : IsScalarCauchySolution γ α lam T 0 w) :
    ∀ t ∈ Icc 0 T,
      w t + lam * (∫ τ in Ioo 0 t, w τ) +
        lam * γ * riemannLiouvilleIntegral (1 - α) 0 w t = 0 :=
  volterra_of_isScalarCauchySolution hα hw

private lemma riemannLiouvilleIntegral_zero_to_eq_of_eq_zero_on_Icc
    {β a x : ℝ} {w : ℝ → ℝ} (ha : 0 ≤ a) (hw0 : ∀ τ ∈ Icc 0 a, w τ = 0) :
    riemannLiouvilleIntegral β 0 w x = riemannLiouvilleIntegral β a w x := by
  rcases le_or_gt x a with hle | hlt
  · rw [riemannLiouvilleIntegral_of_le hle]
    rcases le_or_gt x 0 with hx0 | hx0
    · exact riemannLiouvilleIntegral_of_le hx0 w
    · rw [riemannLiouvilleIntegral_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
      rw [hw0 τ ⟨hτ.1.le, hτ.2.le.trans hle⟩, smul_zero]
  · have hsub : Ioo a x ⊆ Ioo 0 x := Ioo_subset_Ioo_left ha
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
    symm
    rw [← Measure.restrict_restrict_of_subset hsub, ← integral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    by_cases hτa : τ ∈ Ioo a x
    · exact indicator_of_mem hτa _
    · rw [indicator_of_notMem hτa]
      have hle_a : τ ≤ a := not_lt.mp fun hgt ↦ hτa ⟨hgt, hτ.2⟩
      rw [hw0 τ ⟨hτ.1.le, hle_a⟩, smul_zero]

/-- **Contraction uniqueness for homogeneous second-kind Abel–Volterra equations**: if `0 < β`,
`w : ℝ → ℝ` is continuous on `[0, T]`, and
`w t + c₁ * (∫ τ in Ioo 0 t, w τ) + c₂ * riemannLiouvilleIntegral β 0 w t = 0` for all
`t ∈ [0, T]`, then `w t = 0` for all `t ∈ [0, T]`. -/
theorem eq_zero_of_volterra_eq_zero {β c₁ c₂ T : ℝ} {w : ℝ → ℝ}
    (hβ : 0 < β) (hw_cont : ContinuousOn w (Icc 0 T))
    (hvolt : ∀ t ∈ Icc 0 T,
      w t + c₁ * (∫ τ in Ioo 0 t, w τ) + c₂ * riemannLiouvilleIntegral β 0 w t = 0) :
    ∀ t ∈ Icc 0 T, w t = 0 := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hG1 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  let ψ : ℝ → ℝ := fun δ ↦ |c₁| * δ + |c₂| / Real.Gamma (β + 1) * δ ^ β
  have hψ0 : ψ 0 = 0 := by simp [ψ, Real.zero_rpow hβ.ne']
  have hψ_cont : ContinuousAt ψ 0 :=
    (continuousAt_const.mul continuousAt_id).add
      (continuousAt_const.mul (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)))
  have hmem : {δ : ℝ | ψ δ < 1 / 2} ∈ 𝓝 (0 : ℝ) :=
    hψ_cont (Iio_mem_nhds (by rw [hψ0]; norm_num))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hψδ : ψ δ < 1 / 2 := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact half_lt_self hε
  have hstep : ∀ k : ℕ, ∀ s ∈ Icc 0 (min T (k * δ)), w s = 0 := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hs0 : s = 0 := le_antisymm (hs.2.trans (by simp [min_eq_right hT])) hs.1
      subst hs0
      have hv0 := hvolt 0 ⟨le_rfl, hT⟩
      simpa using hv0
    | succ k ih =>
      let a : ℝ := min T (k * δ)
      let b : ℝ := min T ((k + 1 : ℕ) * δ)
      have ha0 : 0 ≤ a := le_min hT (by positivity)
      have hab : a ≤ b := min_le_min_left T (by push_cast; linarith)
      have hbT : b ≤ T := min_le_left T _
      have hba : b - a ≤ δ := by
        dsimp only [a, b]
        rcases le_total T ((k : ℝ) * δ) with hTk | hkT
        · rw [min_eq_left hTk, min_eq_left (hTk.trans (by push_cast; linarith))]
          linarith
        · rw [min_eq_right hkT]
          have hle : min T (((k + 1 : ℕ) : ℝ) * δ) ≤ ((k + 1 : ℕ) : ℝ) * δ := min_le_right _ _
          have hcast : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
          linarith
      have hcont_ab : ContinuousOn (fun s ↦ ‖w s‖) (Icc a b) :=
        (hw_cont.mono (Icc_subset_Icc ha0 hbT)).norm
      obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hcont_ab
      have hs₀T : s₀ ∈ Icc 0 T := ⟨ha0.trans hs₀.1, hs₀.2.trans hbT⟩
      have hws₀ : ‖w s₀‖ ≤ ψ δ * ‖w s₀‖ := by
        have hv := hvolt s₀ hs₀T
        have heq : w s₀ = -(c₁ * riemannLiouvilleIntegral 1 0 w s₀ +
            c₂ * riemannLiouvilleIntegral β 0 w s₀) := by
          rw [riemannLiouvilleIntegral_one]
          linarith
        have h1_shift : riemannLiouvilleIntegral 1 0 w s₀ = riemannLiouvilleIntegral 1 a w s₀ :=
          riemannLiouvilleIntegral_zero_to_eq_of_eq_zero_on_Icc ha0 ih
        have hβ_shift : riemannLiouvilleIntegral β 0 w s₀ = riemannLiouvilleIntegral β a w s₀ :=
          riemannLiouvilleIntegral_zero_to_eq_of_eq_zero_on_Icc ha0 ih
        have hM : ∀ τ ∈ Ioo a s₀, ‖w τ‖ ≤ ‖w s₀‖ := fun τ hτ ↦
          hmax ⟨hτ.1.le, hτ.2.le.trans hs₀.2⟩
        have hbnd1 : ‖riemannLiouvilleIntegral 1 a w s₀‖ ≤ ‖w s₀‖ * δ := by
          have h := norm_riemannLiouvilleIntegral_le one_pos hs₀.1 hM
          rw [Real.rpow_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
            mul_one, div_one] at h
          exact h.trans (mul_le_mul_of_nonneg_left ((sub_le_sub_right hs₀.2 a).trans hba)
            (norm_nonneg _))
        have hbndβ : ‖riemannLiouvilleIntegral β a w s₀‖ ≤
            ‖w s₀‖ * δ ^ β / Real.Gamma (β + 1) := by
          have h := norm_riemannLiouvilleIntegral_le hβ hs₀.1 hM
          refine h.trans ?_
          have hrpow : (s₀ - a) ^ β ≤ δ ^ β :=
            Real.rpow_le_rpow (sub_nonneg.mpr hs₀.1) ((sub_le_sub_right hs₀.2 a).trans hba) hβ.le
          gcongr
        calc ‖w s₀‖
            = ‖c₁ * riemannLiouvilleIntegral 1 a w s₀ +
                c₂ * riemannLiouvilleIntegral β a w s₀‖ := by
              rw [heq, h1_shift, hβ_shift, norm_neg]
          _ ≤ ‖c₁ * riemannLiouvilleIntegral 1 a w s₀‖ +
                ‖c₂ * riemannLiouvilleIntegral β a w s₀‖ := norm_add_le _ _
          _ = |c₁| * ‖riemannLiouvilleIntegral 1 a w s₀‖ +
                |c₂| * ‖riemannLiouvilleIntegral β a w s₀‖ := by simp [norm_mul]
          _ ≤ |c₁| * (‖w s₀‖ * δ) +
                |c₂| * (‖w s₀‖ * δ ^ β / Real.Gamma (β + 1)) := by gcongr
          _ = ψ δ * ‖w s₀‖ := by dsimp only [ψ]; ring
      have hs₀_zero : ‖w s₀‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖w s₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        linarith [mul_lt_mul_of_pos_right hψδ hpos]
      intro s hs
      rcases le_or_gt s a with hsa | has
      · exact ih s ⟨hs.1, hsa⟩
      · have hle0 : ‖w s‖ ≤ 0 := by
          rw [← hs₀_zero]
          exact hmax ⟨has.le, hs.2⟩
        exact norm_le_zero_iff.mp hle0
  obtain ⟨k, hk⟩ := exists_nat_gt (T / δ)
  have hTk : T ≤ k * δ := by
    have := (div_lt_iff₀ hδ).mp hk
    linarith
  exact hstep k t ⟨ht.1, by rw [min_eq_left hTk]; exact ht.2⟩

/-- **Homogeneous scalar Rayleigh–Stokes uniqueness**: for `α < 1`, every solution of
`IsScalarCauchySolution γ α lam T 0 w` vanishes identically on `[0, T]`. -/
theorem IsScalarCauchySolution.eq_zero_of_zero {γ α lam T : ℝ} {w : ℝ → ℝ}
    (hα : α < 1) (hw : IsScalarCauchySolution γ α lam T 0 w) :
    ∀ t ∈ Icc 0 T, w t = 0 :=
  eq_zero_of_volterra_eq_zero (sub_pos.mpr hα) hw.continuousOn
    (volterra_eq_zero_of_isScalarCauchySolution_zero hα hw)

/-- **Uniqueness for the scalar fractional Rayleigh–Stokes Cauchy problem on `[0, T]`**:
for `α < 1`, any two solutions `y₁, y₂` of `IsScalarCauchySolution γ α lam T y₀` agree at every
point of `[0, T]`. -/
theorem IsScalarCauchySolution.unique {γ α lam T y₀ : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hα : α < 1)
    (h₁ : IsScalarCauchySolution γ α lam T y₀ y₁)
    (h₂ : IsScalarCauchySolution γ α lam T y₀ y₂) :
    ∀ t ∈ Icc 0 T, y₁ t = y₂ t := by
  intro t ht
  have hdiff : IsScalarCauchySolution γ α lam T 0 (y₁ - y₂) := by
    simpa only [sub_self] using h₁.sub hα h₂
  exact sub_eq_zero.mp (hdiff.eq_zero_of_zero hα t ht)

/-- **Linear scaling representation on `[0, T]`**: for `α < 1`, if `B` solves the normalized
scalar Cauchy problem with initial value `1`, then every solution `y` with initial value `y₀`
satisfies `y t = y₀ * B t` on `[0, T]`. -/
theorem IsScalarCauchySolution.eq_mul_of_one {γ α lam T y₀ : ℝ} {y B : ℝ → ℝ}
    (hα : α < 1)
    (hy : IsScalarCauchySolution γ α lam T y₀ y)
    (hB : IsScalarCauchySolution γ α lam T 1 B) :
    ∀ t ∈ Icc 0 T, y t = y₀ * B t := by
  have hscaled : IsScalarCauchySolution γ α lam T y₀ (fun t ↦ y₀ * B t) := by
    simpa only [mul_one] using hB.const_mul y₀
  exact hy.unique hα hscaled

/-! ### Non-Vacuity and Non-Tautology Sanity Checks -/

/-- Nonzero classical limit witness ($\gamma = 0$): for any $\alpha < 1$, $\lambda \in \mathbb{R}$,
and $y_0 \in \mathbb{R}$, $t \mapsto y_0 e^{-\lambda t}$ satisfies
`IsScalarCauchySolutionIci 0 α lam y₀`. -/
theorem isScalarCauchySolutionIci_exp_zero_gamma {α : ℝ} (hα : α < 1) (lam y₀ : ℝ) :
    IsScalarCauchySolutionIci 0 α lam y₀ (fun t ↦ y₀ * Real.exp (-lam * t)) := by
  let y : ℝ → ℝ := fun t ↦ y₀ * Real.exp (-lam * t)
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hy_smooth : ContDiff ℝ 1 y :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hderiv : ∀ t, HasDerivAt y (y₀ * (-lam * Real.exp (-lam * t))) t := fun t ↦ by
    simpa [y, mul_comm] using (((hasDerivAt_id t).const_mul (-lam)).exp).const_mul y₀
  have hderiv_eq : deriv y = fun t ↦ y₀ * (-lam * Real.exp (-lam * t)) :=
    funext fun t ↦ (hderiv t).deriv
  have hd_cont : Continuous (deriv y) := by
    rw [hderiv_eq]
    exact continuous_const.mul (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  refine isScalarCauchySolutionIci_iff_forall_pos.mpr fun T hT ↦ ?_
  have hrl_eq : EqOn (riemannLiouvilleIntegral (1 - α) 0 y)
      (fun s ↦ (∫ τ in Ioo 0 s, riemannLiouvilleIntegral (1 - α) 0 (deriv y) τ) +
        ((s - 0) ^ (1 - α) / Real.Gamma (2 - α)) * y 0) (Ioo 0 T) := by
    intro s hs
    have hftc : EqOn y ((fun _ ↦ y 0) + riemannLiouvilleIntegral 1 0 (deriv y)) (Ioo 0 s) := by
      intro τ hτ
      dsimp only [Pi.add_apply]
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := y) (f' := deriv y) (a := 0) (b := τ)
        (fun r _ ↦ by rw [hderiv_eq]; exact hderiv r) (hd_cont.intervalIntegrable 0 τ)
      rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hτ.1.le, hint_eq]
      ring
    have hint1 : RiemannLiouvilleIntegrable (1 - α) 0 (fun _ : ℝ ↦ y 0) s :=
      ContinuousOn.riemannLiouvilleIntegrable h1α continuousOn_const
    have hint2 : RiemannLiouvilleIntegrable (1 - α) 0
        (riemannLiouvilleIntegral 1 0 (deriv y)) s :=
      ContinuousOn.riemannLiouvilleIntegrable h1α
        ((continuousOn_riemannLiouvilleIntegral one_pos hT.le hd_cont.continuousOn).mono
          (Icc_subset_Icc_right hs.2.le))
    rw [riemannLiouvilleIntegral_congr hftc, riemannLiouvilleIntegral_add hint1 hint2,
      riemannLiouvilleIntegral_const h1α hs.1.le (y 0),
      show 1 - α + 1 = 2 - α by ring, smul_eq_mul,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral h1α one_pos hd_cont.continuousOn
        (Ioo_subset_Icc_self hs),
      add_comm (1 - α) 1,
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos h1α hd_cont.continuousOn
        (Ioo_subset_Icc_self hs),
      riemannLiouvilleIntegral_one, add_comm]
  have hrld_eq : EqOn (riemannLiouvilleDeriv α 0 y)
      (fun s ↦ riemannLiouvilleIntegral (1 - α) 0 (deriv y) s +
        ((s - 0) ^ (-α) / Real.Gamma (1 - α)) * y 0) (Ioo 0 T) := fun s hs ↦ by
    rw [riemannLiouvilleDeriv_eq_caputoDeriv_add hα hy_smooth.contDiffOn hs,
      caputoDeriv_def, smul_eq_mul]
  refine ⟨hy_smooth.continuous.continuousOn, by simp,
    (hy_smooth.differentiable one_ne_zero).differentiableOn, hd_cont.continuousOn, ?_, ?_,
    fun t _ ↦ ?_⟩
  · intro t ht
    have hd1 := hasDerivAt_setIntegral_Ioo_of_continuousOn_Icc
      (continuousOn_riemannLiouvilleIntegral h1α hT.le hd_cont.continuousOn) ht
    have hd2 : DifferentiableAt ℝ
        (fun s : ℝ ↦ ((s - 0) ^ (1 - α) / Real.Gamma (2 - α)) * y 0) t :=
      ((((differentiableAt_id.sub (differentiableAt_const 0)).rpow_const
        (Or.inl (sub_ne_zero.mpr ht.1.ne'))).div_const _).mul_const _)
    exact ((hd1.differentiableAt.add hd2).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hrl_eq)).differentiableWithinAt
  · have hc1 : ContinuousOn (riemannLiouvilleIntegral (1 - α) 0 (deriv y)) (Ioo 0 T) :=
      (continuousOn_riemannLiouvilleIntegral h1α hT.le hd_cont.continuousOn).mono
        Ioo_subset_Icc_self
    have hc2 : ContinuousOn
        (fun s : ℝ ↦ ((s - 0) ^ (-α) / Real.Gamma (1 - α)) * y 0) (Ioo 0 T) :=
      (((((continuousOn_id' (Ioo 0 T)).sub continuousOn_const).rpow_const
        fun s hs ↦ Or.inl (sub_ne_zero.mpr hs.1.ne')).div_const _).mul continuousOn_const)
    exact (hc1.add hc2).congr hrld_eq
  · rw [hderiv_eq]
    dsimp only [y]
    ring

/-- Negative non-tautology witness: for `0 ≤ γ`, `α < 1`, `0 < lam`, `0 < T`, and `y₀ ≠ 0`, the
nonzero constant function `fun _ ↦ y₀` does not satisfy `IsScalarCauchySolution γ α lam T y₀`. -/
theorem not_isScalarCauchySolution_const {γ α lam T y₀ : ℝ}
    (hγ : 0 ≤ γ) (hα : α < 1) (hlam : 0 < lam) (hT : 0 < T) (hy₀ : y₀ ≠ 0) :
    ¬ IsScalarCauchySolution γ α lam T y₀ (fun _ ↦ y₀) := by
  intro hsol
  let t : ℝ := T / 2
  have ht : t ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hode := hsol.ode_on_Ioo ht
  have hd : deriv (fun _ : ℝ ↦ y₀) t = 0 := deriv_const t y₀
  have hrld : riemannLiouvilleDeriv α 0 (fun _ : ℝ ↦ y₀) t =
      (t ^ (-α) / Real.Gamma (1 - α)) * y₀ := by
    rw [riemannLiouvilleDeriv_eq_caputoDeriv_add hα contDiffOn_const ht, caputoDeriv_const,
      zero_add, sub_zero, smul_eq_mul]
  rw [hd, hrld, zero_add] at hode
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα)
  have hpos : 0 < 1 + γ * (t ^ (-α) / Real.Gamma (1 - α)) :=
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg hγ (div_nonneg (Real.rpow_nonneg ht.1.le _) hG.le))
  have hprod : lam * y₀ * (1 + γ * (t ^ (-α) / Real.Gamma (1 - α))) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hly | h1
  · exact (mul_ne_zero hlam.ne' hy₀) hly
  · exact hpos.ne' h1

/-! ### Hilbert-Space Eigenmode Projection to the Scalar Cauchy Problem -/

section ModeProjection

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]

private lemma isScalarCauchySolution_linear_inner (ℓ : 𝕜 →L[ℝ] ℝ)
    {γ α lam T : ℝ} {φ e : H} {u v : ℝ → H}
    (hlam : 0 < lam)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hu0 : u 0 = φ)
    (hu_diff : DifferentiableOn ℝ u (Ioo 0 T)) (hu_deriv_cont : ContinuousOn (deriv u) (Ioo 0 T))
    (hv_int : ∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - α) 0 v t)
    (hv_rl_diff : DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 v) (Ioo 0 T))
    (hv_rl_cont : ContinuousOn (riemannLiouvilleDeriv α 0 v) (Ioo 0 T))
    (hpde : ∀ t ∈ Ioo 0 T, deriv u t + v t + γ • riemannLiouvilleDeriv α 0 v t = 0)
    (heig : ∀ t ∈ Ioo 0 T, ⟪e, v t⟫_𝕜 = (lam : 𝕜) * ⟪e, u t⟫_𝕜) :
    IsScalarCauchySolution γ α lam T (ℓ ⟪e, φ⟫_𝕜) (fun t ↦ ℓ ⟪e, u t⟫_𝕜) := by
  let L : H →L[ℝ] ℝ := ℓ.comp ((innerSL 𝕜 e).restrictScalars ℝ)
  have hL_apply : ∀ x : H, L x = ℓ ⟪e, x⟫_𝕜 := fun _ ↦ rfl
  let y : ℝ → ℝ := L ∘ u
  let ψ : ℝ → ℝ := L ∘ v
  have hψ_eq : EqOn ψ (lam • y) (Ioo 0 T) := by
    intro t ht
    dsimp only [ψ, y, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [hL_apply, hL_apply, heig t ht, ← RCLike.real_smul_eq_coe_mul, ℓ.map_smul, smul_eq_mul]
  have hy_deriv_eq : EqOn (deriv y) (fun t ↦ L (deriv u t)) (Ioo 0 T) := fun t ht ↦
    (L.hasFDerivAt.comp_hasDerivAt t
      (hu_diff.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt).deriv
  have hψ_rl_diff : DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 ψ) (Ioo 0 T) :=
    fun t ht ↦ (differentiableAt_continuousLinearMap_riemannLiouvilleIntegral L isOpen_Ioo ht hv_int
      (hv_rl_diff.differentiableAt (isOpen_Ioo.mem_nhds ht))).differentiableWithinAt
  have hlamy_rl_diff :
      DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 (lam • y)) (Ioo 0 T) :=
    (differentiableOn_riemannLiouvilleIntegral_congr_Ioo hψ_eq).mp hψ_rl_diff
  have hy_rl_eq_inv : riemannLiouvilleIntegral (1 - α) 0 y =
      lam⁻¹ • riemannLiouvilleIntegral (1 - α) 0 (lam • y) := by
    ext t; rw [Pi.smul_apply, riemannLiouvilleIntegral_const_smul, smul_smul,
      inv_mul_cancel₀ hlam.ne', one_smul]
  have hy_rl_diff : DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 y) (Ioo 0 T) := by
    rw [hy_rl_eq_inv]; exact hlamy_rl_diff.const_smul lam⁻¹
  have hy_rld_eq : EqOn (riemannLiouvilleDeriv α 0 y)
      (fun t ↦ lam⁻¹ * L (riemannLiouvilleDeriv α 0 v t)) (Ioo 0 T) := by
    intro t ht
    have h1 := continuousLinearMap_riemannLiouvilleDeriv L isOpen_Ioo ht hv_int
      (hv_rl_diff.differentiableAt (isOpen_Ioo.mem_nhds ht))
    have h2 := riemannLiouvilleDeriv_eqOn_Ioo (α := α) hψ_eq ht
    have h3 : riemannLiouvilleDeriv α 0 y t = lam⁻¹ * riemannLiouvilleDeriv α 0 (lam • y) t := by
      rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def, hy_rl_eq_inv]
      exact deriv_const_mul_field lam⁻¹
    rw [h3, ← h2, ← h1]
  refine ⟨L.continuous.comp_continuousOn hu_cont, congr_arg L hu0,
    L.differentiable.comp_differentiableOn hu_diff,
    (L.continuous.comp_continuousOn hu_deriv_cont).congr hy_deriv_eq, hy_rl_diff,
    (continuousOn_const.mul (L.continuous.comp_continuousOn hv_rl_cont)).congr hy_rld_eq,
    fun t ht ↦ ?_⟩
  have hLpde : L (deriv u t + v t + γ • riemannLiouvilleDeriv α 0 v t) = 0 := by
    rw [hpde t ht, map_zero]
  rw [map_add, map_add, map_smul, smul_eq_mul] at hLpde
  have hdy : deriv y t = L (deriv u t) := hy_deriv_eq ht
  have hvt : L (v t) = lam * y t := hψ_eq ht
  have hrld : riemannLiouvilleDeriv α 0 y t = lam⁻¹ * L (riemannLiouvilleDeriv α 0 v t) :=
    hy_rld_eq ht
  have hLrld : L (riemannLiouvilleDeriv α 0 v t) = lam * riemannLiouvilleDeriv α 0 y t := by
    rw [hrld, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  change deriv y t + lam * (y t + γ * riemannLiouvilleDeriv α 0 y t) = 0
  rw [← hdy, hvt, hLrld] at hLpde
  linarith

/-- **Hilbert-space real-part eigenmode projection**: if `u, v : ℝ → H` satisfy the abstract
fractional Rayleigh–Stokes equation `deriv u t + v t + γ • riemannLiouvilleDeriv α 0 v t = 0` on
`(0, T)` with initial value `u 0 = φ` and `⟪e, v t⟫_𝕜 = (lam : 𝕜) * ⟪e, u t⟫_𝕜` (`0 < lam`), then
`t ↦ RCLike.re ⟪e, u t⟫_𝕜` solves `IsScalarCauchySolution γ α lam T (RCLike.re ⟪e, φ⟫_𝕜)`. -/
theorem isScalarCauchySolution_re_inner {γ α lam T : ℝ} {φ e : H} {u v : ℝ → H} (hlam : 0 < lam)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hu0 : u 0 = φ)
    (hu_diff : DifferentiableOn ℝ u (Ioo 0 T)) (hu_deriv_cont : ContinuousOn (deriv u) (Ioo 0 T))
    (hv_int : ∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - α) 0 v t)
    (hv_rl_diff : DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 v) (Ioo 0 T))
    (hv_rl_cont : ContinuousOn (riemannLiouvilleDeriv α 0 v) (Ioo 0 T))
    (hpde : ∀ t ∈ Ioo 0 T, deriv u t + v t + γ • riemannLiouvilleDeriv α 0 v t = 0)
    (heig : ∀ t ∈ Ioo 0 T, ⟪e, v t⟫_𝕜 = (lam : 𝕜) * ⟪e, u t⟫_𝕜) :
    IsScalarCauchySolution γ α lam T (RCLike.re ⟪e, φ⟫_𝕜) (fun t ↦ RCLike.re ⟪e, u t⟫_𝕜) :=
  isScalarCauchySolution_linear_inner RCLike.reCLM hlam hu_cont hu0 hu_diff hu_deriv_cont
    hv_int hv_rl_diff hv_rl_cont hpde heig

/-- **Hilbert-space imaginary-part eigenmode projection**: if `u, v : ℝ → H` satisfy the abstract
fractional Rayleigh–Stokes equation `deriv u t + v t + γ • riemannLiouvilleDeriv α 0 v t = 0` on
`(0, T)` with initial value `u 0 = φ` and `⟪e, v t⟫_𝕜 = (lam : 𝕜) * ⟪e, u t⟫_𝕜` (`0 < lam`), then
`t ↦ RCLike.im ⟪e, u t⟫_𝕜` solves `IsScalarCauchySolution γ α lam T (RCLike.im ⟪e, φ⟫_𝕜)`. -/
theorem isScalarCauchySolution_im_inner {γ α lam T : ℝ} {φ e : H} {u v : ℝ → H} (hlam : 0 < lam)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hu0 : u 0 = φ)
    (hu_diff : DifferentiableOn ℝ u (Ioo 0 T)) (hu_deriv_cont : ContinuousOn (deriv u) (Ioo 0 T))
    (hv_int : ∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - α) 0 v t)
    (hv_rl_diff : DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 v) (Ioo 0 T))
    (hv_rl_cont : ContinuousOn (riemannLiouvilleDeriv α 0 v) (Ioo 0 T))
    (hpde : ∀ t ∈ Ioo 0 T, deriv u t + v t + γ • riemannLiouvilleDeriv α 0 v t = 0)
    (heig : ∀ t ∈ Ioo 0 T, ⟪e, v t⟫_𝕜 = (lam : 𝕜) * ⟪e, u t⟫_𝕜) :
    IsScalarCauchySolution γ α lam T (RCLike.im ⟪e, φ⟫_𝕜) (fun t ↦ RCLike.im ⟪e, u t⟫_𝕜) :=
  isScalarCauchySolution_linear_inner RCLike.imCLM hlam hu_cont hu0 hu_diff hu_deriv_cont
    hv_int hv_rl_diff hv_rl_cont hpde heig

/-- **Hilbert-space eigenmode representation on `[0, T]`**: if `α < 1`, `0 < lam`, `B` solves the
normalized scalar Cauchy problem `IsScalarCauchySolution γ α lam T 1 B`, and `u, v : ℝ → H` satisfy
the abstract fractional Rayleigh–Stokes equation with `u 0 = φ` and
`⟪e, v t⟫_𝕜 = (lam : 𝕜) * ⟪e, u t⟫_𝕜` on `(0, T)`, then
`⟪e, u t⟫_𝕜 = (B t : 𝕜) * ⟪e, φ⟫_𝕜` for all `t ∈ [0, T]`. -/
theorem inner_eq_mul_of_isScalarCauchySolution_one
    {γ α lam T : ℝ} {φ e : H} {u v : ℝ → H} {B : ℝ → ℝ}
    (hα : α < 1) (hlam : 0 < lam) (hB : IsScalarCauchySolution γ α lam T 1 B)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hu0 : u 0 = φ)
    (hu_diff : DifferentiableOn ℝ u (Ioo 0 T)) (hu_deriv_cont : ContinuousOn (deriv u) (Ioo 0 T))
    (hv_int : ∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - α) 0 v t)
    (hv_rl_diff : DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 v) (Ioo 0 T))
    (hv_rl_cont : ContinuousOn (riemannLiouvilleDeriv α 0 v) (Ioo 0 T))
    (hpde : ∀ t ∈ Ioo 0 T, deriv u t + v t + γ • riemannLiouvilleDeriv α 0 v t = 0)
    (heig : ∀ t ∈ Ioo 0 T, ⟪e, v t⟫_𝕜 = (lam : 𝕜) * ⟪e, u t⟫_𝕜) :
    ∀ t ∈ Icc 0 T, ⟪e, u t⟫_𝕜 = (B t : 𝕜) * ⟪e, φ⟫_𝕜 := by
  have hre := (isScalarCauchySolution_re_inner hlam hu_cont hu0 hu_diff hu_deriv_cont
    hv_int hv_rl_diff hv_rl_cont hpde heig).eq_mul_of_one hα hB
  have him := (isScalarCauchySolution_im_inner hlam hu_cont hu0 hu_diff hu_deriv_cont
    hv_int hv_rl_diff hv_rl_cont hpde heig).eq_mul_of_one hα hB
  intro t ht; apply RCLike.ext
  · rw [hre t ht, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re, mul_comm]
  · rw [him t ht, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_im, mul_comm]

/-- **Modal uniqueness for two Hilbert-space Rayleigh–Stokes solutions of equal order**: if
`α < 1`, `0 < lam`, and `(u₁, v₁)` and `(u₂, v₂)` both satisfy the abstract fractional
Rayleigh–Stokes equation of order `α` on `(0, T)` with the same initial datum `φ` and eigenmode
relation `⟪e, vⱼ t⟫_𝕜 = (lam : 𝕜) * ⟪e, uⱼ t⟫_𝕜`, then `⟪e, u₁ t⟫_𝕜 = ⟪e, u₂ t⟫_𝕜` for all
`t ∈ [0, T]`. -/
theorem inner_eq_inner_of_same_order {γ α lam T : ℝ} {φ e : H} {u₁ v₁ u₂ v₂ : ℝ → H}
    (hα : α < 1) (hlam : 0 < lam)
    (hu₁_cont : ContinuousOn u₁ (Icc 0 T)) (hu₁0 : u₁ 0 = φ)
    (hu₁_diff : DifferentiableOn ℝ u₁ (Ioo 0 T))
    (hu₁_deriv_cont : ContinuousOn (deriv u₁) (Ioo 0 T))
    (hv₁_int : ∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - α) 0 v₁ t)
    (hv₁_rl_diff : DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 v₁) (Ioo 0 T))
    (hv₁_rl_cont : ContinuousOn (riemannLiouvilleDeriv α 0 v₁) (Ioo 0 T))
    (hpde₁ : ∀ t ∈ Ioo 0 T, deriv u₁ t + v₁ t + γ • riemannLiouvilleDeriv α 0 v₁ t = 0)
    (heig₁ : ∀ t ∈ Ioo 0 T, ⟪e, v₁ t⟫_𝕜 = (lam : 𝕜) * ⟪e, u₁ t⟫_𝕜)
    (hu₂_cont : ContinuousOn u₂ (Icc 0 T)) (hu₂0 : u₂ 0 = φ)
    (hu₂_diff : DifferentiableOn ℝ u₂ (Ioo 0 T))
    (hu₂_deriv_cont : ContinuousOn (deriv u₂) (Ioo 0 T))
    (hv₂_int : ∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - α) 0 v₂ t)
    (hv₂_rl_diff : DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 v₂) (Ioo 0 T))
    (hv₂_rl_cont : ContinuousOn (riemannLiouvilleDeriv α 0 v₂) (Ioo 0 T))
    (hpde₂ : ∀ t ∈ Ioo 0 T, deriv u₂ t + v₂ t + γ • riemannLiouvilleDeriv α 0 v₂ t = 0)
    (heig₂ : ∀ t ∈ Ioo 0 T, ⟪e, v₂ t⟫_𝕜 = (lam : 𝕜) * ⟪e, u₂ t⟫_𝕜) :
    ∀ t ∈ Icc 0 T, ⟪e, u₁ t⟫_𝕜 = ⟪e, u₂ t⟫_𝕜 := by
  have hre := (isScalarCauchySolution_re_inner hlam hu₁_cont hu₁0 hu₁_diff hu₁_deriv_cont
    hv₁_int hv₁_rl_diff hv₁_rl_cont hpde₁ heig₁).unique hα
    (isScalarCauchySolution_re_inner hlam hu₂_cont hu₂0 hu₂_diff hu₂_deriv_cont
      hv₂_int hv₂_rl_diff hv₂_rl_cont hpde₂ heig₂)
  have him := (isScalarCauchySolution_im_inner hlam hu₁_cont hu₁0 hu₁_diff hu₁_deriv_cont
    hv₁_int hv₁_rl_diff hv₁_rl_cont hpde₁ heig₁).unique hα
    (isScalarCauchySolution_im_inner hlam hu₂_cont hu₂0 hu₂_diff hu₂_deriv_cont
      hv₂_int hv₂_rl_diff hv₂_rl_cont hpde₂ heig₂)
  exact fun t ht ↦ RCLike.ext (hre t ht) (him t ht)

end ModeProjection

section RealModeProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Specialization of `isScalarCauchySolution_re_inner` to real Hilbert spaces:
if `u, v : ℝ → H` satisfy `deriv u t + v t + γ • riemannLiouvilleDeriv α 0 v t = 0` on `(0, T)`
with `u 0 = φ` and `⟪e, v t⟫_ℝ = lam * ⟪e, u t⟫_ℝ` (`0 < lam`), then `t ↦ ⟪e, u t⟫_ℝ` solves
`IsScalarCauchySolution γ α lam T ⟪e, φ⟫_ℝ`. -/
theorem isScalarCauchySolution_real_inner {γ α lam T : ℝ} {φ e : H} {u v : ℝ → H} (hlam : 0 < lam)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hu0 : u 0 = φ)
    (hu_diff : DifferentiableOn ℝ u (Ioo 0 T)) (hu_deriv_cont : ContinuousOn (deriv u) (Ioo 0 T))
    (hv_int : ∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - α) 0 v t)
    (hv_rl_diff : DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 v) (Ioo 0 T))
    (hv_rl_cont : ContinuousOn (riemannLiouvilleDeriv α 0 v) (Ioo 0 T))
    (hpde : ∀ t ∈ Ioo 0 T, deriv u t + v t + γ • riemannLiouvilleDeriv α 0 v t = 0)
    (heig : ∀ t ∈ Ioo 0 T, ⟪e, v t⟫_ℝ = lam * ⟪e, u t⟫_ℝ) :
    IsScalarCauchySolution γ α lam T ⟪e, φ⟫_ℝ (fun t ↦ ⟪e, u t⟫_ℝ) :=
  isScalarCauchySolution_re_inner (𝕜 := ℝ) hlam hu_cont hu0 hu_diff hu_deriv_cont
    hv_int hv_rl_diff hv_rl_cont hpde heig

end RealModeProjection

end Papers.arxiv_2303_10669
