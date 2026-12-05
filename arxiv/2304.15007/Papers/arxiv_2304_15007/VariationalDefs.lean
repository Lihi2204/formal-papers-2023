module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Mainini and Danilo Percivale,
   "Newton's second law as limit of variational problems", arXiv:2304.15007,
   https://arxiv.org/abs/2304.15007v1, Advances in Continuous and Discrete Models (2023), 20:2023,
   doi:10.1186/s13662-023-03766-4.
   Original paper copyright (c) 2023 Edoardo Mainini and Danilo Percivale, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2304_15007.WeightedSobolev

/-!
# Weighted Variational Functionals and Admissible Spaces

This module defines the rescaled and physical exponentially weighted inertia-energy functionals
$\mathcal{J}_h$ and $\mathcal{F}_h$ together with their admissible trajectory spaces for
Mainini and Percivale (`arXiv:2304.15007`):

* `Papers.arxiv_2304_15007.rescaledEnergyVal`, `Papers.arxiv_2304_15007.rescaledEnergy`:
  the real-valued and extended-real rescaled functional
  $\mathcal{J}_h(\mathbf{u}) = \frac{m}{2} \int_0^\infty |\mathbf{u}''(t)|^2 e^{-t}\,dt
  - h^{-2} \int_0^\infty \mathbf{f}_h(h^{-1} t) \cdot \mathbf{u}(t) e^{-t}\,dt$ on $\mathcal{A}$.
* `Papers.arxiv_2304_15007.admissibleSet`: the rescaled admissible class
  $\{\mathbf{u} \in \mathcal{A} : \mathbf{u}(0) = \mathbf{u}_0,\,
  \mathbf{u}'(0) = h^{-1} \mathbf{v}_0\}$.
* `Papers.arxiv_2304_15007.physicalEnergyVal`, `Papers.arxiv_2304_15007.physicalEnergy`,
  `Papers.arxiv_2304_15007.physicalAdmissibleSet`: the physical energy functional
  $\mathcal{F}_h(\mathbf{y})$ and admissible space $\mathcal{A}_h$.

## Main declarations

* `Papers.arxiv_2304_15007.rescaledEnergyVal`, `Papers.arxiv_2304_15007.rescaledEnergyVal_def`,
  `Papers.arxiv_2304_15007.rescaledEnergy`,
  `Papers.arxiv_2304_15007.rescaledEnergy_of_isAdmissible`,
  `Papers.arxiv_2304_15007.rescaledEnergy_of_not_isAdmissible`.
* `Papers.arxiv_2304_15007.admissibleSet`, `Papers.arxiv_2304_15007.mem_admissibleSet_iff`.
* `Papers.arxiv_2304_15007.physicalEnergyVal`, `Papers.arxiv_2304_15007.physicalEnergyVal_def`,
  `Papers.arxiv_2304_15007.physicalAdmissibleSet`,
  `Papers.arxiv_2304_15007.mem_physicalAdmissibleSet_iff`,
  `Papers.arxiv_2304_15007.physicalEnergy`,
  `Papers.arxiv_2304_15007.physicalEnergy_of_mem`,
  `Papers.arxiv_2304_15007.physicalEnergy_of_not_mem`.

## Source correspondence

* `main.tex` (`\eqref{pb1}`, ,
  lines 377–400, 522–596).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2304_15007

variable {N : ℕ}

/-! ### Rescaled functional and admissible set -/

section Rescaled

/-- The finite real value of the rescaled energy functional `𝓙_h(u)` for `u ∈ 𝒜`:
`(m / 2) ∫₀^∞ |u''(t)|^2 e^{-t} dt - h^{-2} ∫₀^∞ f_h(h^{-1} t) · u(t) e^{-t} dt`. -/
def rescaledEnergyVal (m : ℝ) (f_h : ℝ → EuclideanSpace ℝ (Fin N)) (h : ℕ+)
    (u : ℝ → EuclideanSpace ℝ (Fin N)) : ℝ :=
  (m / 2) * (∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv u t‖ ^ 2 * Real.exp (-t)) -
    ((h : ℝ) ^ 2)⁻¹ *
      ∫ t in Ioi (0 : ℝ), ⟪f_h ((h : ℝ)⁻¹ * t), w21Rep u t⟫_ℝ * Real.exp (-t)

/-- Definitional expansion of `rescaledEnergyVal`. -/
theorem rescaledEnergyVal_def (m : ℝ) (f_h : ℝ → EuclideanSpace ℝ (Fin N)) (h : ℕ+)
    (u : ℝ → EuclideanSpace ℝ (Fin N)) :
    rescaledEnergyVal m f_h h u =
      (m / 2) * (∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv u t‖ ^ 2 * Real.exp (-t)) -
        ((h : ℝ) ^ 2)⁻¹ *
          ∫ t in Ioi (0 : ℝ), ⟪f_h ((h : ℝ)⁻¹ * t), w21Rep u t⟫_ℝ * Real.exp (-t) := by
  rfl

/-- The extended-real rescaled energy functional `𝓙_h : (ℝ → ℝ^N) → EReal` (`+∞` outside `𝒜`). -/
def rescaledEnergy (m : ℝ) (f_h : ℝ → EuclideanSpace ℝ (Fin N)) (h : ℕ+)
    (u : ℝ → EuclideanSpace ℝ (Fin N)) : EReal :=
  by classical exact if IsAdmissible u then (rescaledEnergyVal m f_h h u : EReal) else ⊤

/-- On `𝒜`, `rescaledEnergy` agrees with `(rescaledEnergyVal ... : EReal)`. -/
@[simp, grind =]
theorem rescaledEnergy_of_isAdmissible {m : ℝ} {f_h : ℝ → EuclideanSpace ℝ (Fin N)} {h : ℕ+}
    {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsAdmissible u) :
    rescaledEnergy m f_h h u = (rescaledEnergyVal m f_h h u : EReal) := by
  classical simp [rescaledEnergy, hu]

/-- Outside `𝒜`, `rescaledEnergy` takes value `⊤`. -/
@[simp]
theorem rescaledEnergy_of_not_isAdmissible {m : ℝ} {f_h : ℝ → EuclideanSpace ℝ (Fin N)} {h : ℕ+}
    {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : ¬ IsAdmissible u) :
    rescaledEnergy m f_h h u = ⊤ := by
  classical simp [rescaledEnergy, hu]

/-- Rescaled admissible set `{u ∈ 𝒜 | u(0) = u₀, u'(0) = h⁻¹ v₀}`. -/
def admissibleSet (u₀ v₀ : EuclideanSpace ℝ (Fin N)) (h : ℕ+) :
    Set (ℝ → EuclideanSpace ℝ (Fin N)) :=
  {u | IsAdmissible u ∧ w21TraceZero u = u₀ ∧ w21DerivTraceZero u = (h : ℝ)⁻¹ • v₀}

/-- Membership characterization for `admissibleSet`. -/
@[simp, grind =]
theorem mem_admissibleSet_iff {u₀ v₀ : EuclideanSpace ℝ (Fin N)} {h : ℕ+}
    {u : ℝ → EuclideanSpace ℝ (Fin N)} :
    u ∈ admissibleSet u₀ v₀ h ↔
      IsAdmissible u ∧ w21TraceZero u = u₀ ∧ w21DerivTraceZero u = (h : ℝ)⁻¹ • v₀ :=
  Iff.rfl

end Rescaled

/-! ### Physical functional and admissible set -/

section Physical

/-- The finite real value of the physical energy functional `𝓕_h(y)` for `y ∈ 𝒜_h`:
`(m / (2 h^2)) ∫₀^∞ |y''(t)|^2 e^{-h t} dt - ∫₀^∞ f_h(t) · y(t) e^{-h t} dt`. -/
def physicalEnergyVal (m : ℝ) (f_h : ℝ → EuclideanSpace ℝ (Fin N)) (h : ℕ+)
    (y : ℝ → EuclideanSpace ℝ (Fin N)) : ℝ :=
  (m / (2 * (h : ℝ) ^ 2)) *
      (∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv y t‖ ^ 2 * Real.exp (-(h : ℝ) * t)) -
    ∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep y t⟫_ℝ * Real.exp (-(h : ℝ) * t)

/-- Definitional expansion of `physicalEnergyVal`. -/
theorem physicalEnergyVal_def (m : ℝ) (f_h : ℝ → EuclideanSpace ℝ (Fin N)) (h : ℕ+)
    (y : ℝ → EuclideanSpace ℝ (Fin N)) :
    physicalEnergyVal m f_h h y =
      (m / (2 * (h : ℝ) ^ 2)) *
          (∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv y t‖ ^ 2 * Real.exp (-(h : ℝ) * t)) -
        ∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep y t⟫_ℝ * Real.exp (-(h : ℝ) * t) := by
  rfl

/-- Physical admissible set
`𝒜_h := {y ∈ W^{2,1}_{loc}(ℝ^+; ℝ^N) | ∫₀^∞ |y''(t)|^2 e^{-h t} dt < ∞, y(0) = u₀, y'(0) = v₀}`. -/
def physicalAdmissibleSet (u₀ v₀ : EuclideanSpace ℝ (Fin N)) (h : ℕ+) :
    Set (ℝ → EuclideanSpace ℝ (Fin N)) :=
  {y | IsAdmissibleAt (h : ℝ) y ∧ w21TraceZero y = u₀ ∧ w21DerivTraceZero y = v₀}

/-- Membership characterization for `physicalAdmissibleSet`. -/
@[simp, grind =]
theorem mem_physicalAdmissibleSet_iff {u₀ v₀ : EuclideanSpace ℝ (Fin N)} {h : ℕ+}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} :
    y ∈ physicalAdmissibleSet u₀ v₀ h ↔
      IsAdmissibleAt (h : ℝ) y ∧ w21TraceZero y = u₀ ∧ w21DerivTraceZero y = v₀ :=
  Iff.rfl

/-- The extended-real physical energy functional `𝓕_h : (ℝ → ℝ^N) → EReal` (`+∞` outside `𝒜_h`). -/
def physicalEnergy (m : ℝ) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    (f_h : ℝ → EuclideanSpace ℝ (Fin N)) (h : ℕ+) (y : ℝ → EuclideanSpace ℝ (Fin N)) : EReal :=
  by classical exact
    if y ∈ physicalAdmissibleSet u₀ v₀ h then (physicalEnergyVal m f_h h y : EReal) else ⊤

/-- On `𝒜_h`, `physicalEnergy` agrees with `(physicalEnergyVal ... : EReal)`. -/
@[simp, grind =]
theorem physicalEnergy_of_mem {m : ℝ} {u₀ v₀ : EuclideanSpace ℝ (Fin N)}
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} {h : ℕ+} {y : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ physicalAdmissibleSet u₀ v₀ h) :
    physicalEnergy m u₀ v₀ f_h h y = (physicalEnergyVal m f_h h y : EReal) := by
  classical simp [physicalEnergy, hy]

/-- Outside `𝒜_h`, `physicalEnergy` takes value `⊤`. -/
@[simp]
theorem physicalEnergy_of_not_mem {m : ℝ} {u₀ v₀ : EuclideanSpace ℝ (Fin N)}
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} {h : ℕ+} {y : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy : y ∉ physicalAdmissibleSet u₀ v₀ h) :
    physicalEnergy m u₀ v₀ f_h h y = ⊤ := by
  classical simp [physicalEnergy, hy]

end Physical

end Papers.arxiv_2304_15007
