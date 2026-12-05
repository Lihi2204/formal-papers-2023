module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Scantamburlo, Giovanni F. Gronchi,
   Giulio Baù, "Orbit determination from one position vector and a very short arc of optical
   observations", arXiv:2312.14764 (v1), https://arxiv.org/abs/2312.14764. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Keplerian First Integrals and the Topocentric Spherical Triad

Three-dimensional Keplerian first integrals, their conservation along solutions of Kepler's
two-body ODE, the quadratic integral identities (Lemma 1), and the right-handed orthonormal
topocentric spherical triad for Sections 2 and 3 of E. Scantamburlo, G. F. Gronchi, and
G. Baù, *Orbit determination from one position vector and a very short arc of optical
observations* (`arXiv:2312.14764v1`).

## Main declarations

- `euclidNorm`: Euclidean `L²` norm on `Fin 3 → ℝ` via `EuclideanSpace ℝ (Fin 3)`.
- `angularMomentum`, `keplerEnergy`, `laplaceLenz`, `scaledLaplaceLenz`, `auxEnergy`:
  Keplerian first integrals and their auxiliary polynomial forms.
- `IsKeplerSolution`, `hasDerivAt_angularMomentum`, `hasDerivAt_keplerEnergy`,
  `hasDerivAt_laplaceLenz`, `keplerIntegrals_const`: conservation of the Keplerian first
  integrals along solutions of Kepler's ODE.
- `scaledLaplaceLenz_dot_self`, `sq_mul_norm_laplaceLenz_sq`, `norm_auxScaledLaplaceLenz_sq`:
  quadratic relations between `|\mathbf{L}|^2`, `\mathcal{E}`, and `|\mathbf{c}|^2` (Lemma 1).
- `lineOfSight`, `eastUnit`, `northUnit`, `perpRate`, `hasDerivAt_lineOfSight`: right-handed
  orthonormal topocentric spherical triad and angular-rate vector.

## Source correspondence

- `OD_mixed.tex:180-204` (`s:kepint`, eqs. `kepeq`, `integrals`): Keplerian ODE, first
  integrals, conservation laws, and the expanded Laplace–Lenz formula.
- `OD_mixed.tex:218-272` (`s:problem`, eqs. `position`, `velocity`): spherical triad.
- `OD_mixed.tex:284-315` (`l:cEL`, eq. `cEL_rels`): Lemma 1.

-/

namespace Papers.arxiv_2312_14764

open scoped Matrix

public section

/-! ### Euclidean norm on `Fin 3 → ℝ` via `EuclideanSpace ℝ (Fin 3)` -/

/-- The Euclidean `L²` norm on `Fin 3 → ℝ`, defined via `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def euclidNorm (v : Fin 3 → ℝ) : ℝ :=
  ‖WithLp.toLp 2 v‖

lemma euclidNorm_def (v : Fin 3 → ℝ) : euclidNorm v = ‖WithLp.toLp 2 v‖ := by rfl

lemma euclidNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ euclidNorm v := by
  rw [euclidNorm_def]
  exact norm_nonneg _

lemma euclidNorm_eq_sqrt (v : Fin 3 → ℝ) : euclidNorm v = Real.sqrt (v ⬝ᵥ v) := by
  rw [euclidNorm_def, EuclideanSpace.norm_eq]
  congr 1
  simp [dotProduct, Fin.sum_univ_three, sq, Real.norm_eq_abs]

private lemma dotProduct_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

@[simp]
lemma euclidNorm_sq (v : Fin 3 → ℝ) : euclidNorm v ^ 2 = v ⬝ᵥ v := by
  rw [euclidNorm_eq_sqrt, Real.sq_sqrt (dotProduct_self_nonneg v)]

lemma dotProduct_self_eq_zero_iff (v : Fin 3 → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    simp only [dotProduct, Fin.sum_univ_three] at h
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    ext i
    fin_cases i <;> assumption
  · rintro rfl
    simp

@[simp]
lemma euclidNorm_eq_zero_iff (v : Fin 3 → ℝ) : euclidNorm v = 0 ↔ v = 0 := by
  rw [euclidNorm_def, norm_eq_zero]
  constructor
  · intro h
    ext i
    exact congr_fun (congr_arg WithLp.ofLp h) i
  · rintro rfl
    rfl

lemma euclidNorm_pos_iff (v : Fin 3 → ℝ) : 0 < euclidNorm v ↔ v ≠ 0 := by
  constructor
  · intro h hv
    rw [hv, (euclidNorm_eq_zero_iff 0).mpr rfl] at h
    exact lt_irrefl 0 h
  · intro hv
    exact lt_of_le_of_ne (euclidNorm_nonneg v) (Ne.symm ((euclidNorm_eq_zero_iff v).not.mpr hv))

lemma euclidNorm_ne_zero_iff (v : Fin 3 → ℝ) : euclidNorm v ≠ 0 ↔ v ≠ 0 :=
  (euclidNorm_eq_zero_iff v).not

/-- Componentwise characterization of `HasDerivAt` for curves in `Fin 3 → ℝ`. -/
private lemma hasDerivAt_fin3_iff {r : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ} :
    HasDerivAt r v t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ r s i) (v i) t := by
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ v =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (v i) := by
    ext; simp
  rw [hasDerivAt_iff_hasFDerivAt, hpi, hasFDerivAt_pi]
  simp only [hasDerivAt_iff_hasFDerivAt]

/-- Derivative of a dot product of two differentiable vector-valued functions. -/
lemma hasDerivAt_dotProduct {r₁ r₂ : ℝ → Fin 3 → ℝ} {v₁ v₂ : Fin 3 → ℝ} {t : ℝ}
    (h₁ : HasDerivAt r₁ v₁ t) (h₂ : HasDerivAt r₂ v₂ t) :
    HasDerivAt (fun s ↦ r₁ s ⬝ᵥ r₂ s) (v₁ ⬝ᵥ r₂ t + r₁ t ⬝ᵥ v₂) t := by
  have hc₁ := hasDerivAt_fin3_iff.mp h₁
  have hc₂ := hasDerivAt_fin3_iff.mp h₂
  have hsum : HasDerivAt (fun s ↦ r₁ s 0 * r₂ s 0 + r₁ s 1 * r₂ s 1 + r₁ s 2 * r₂ s 2)
      ((v₁ 0 * r₂ t 0 + r₁ t 0 * v₂ 0) + (v₁ 1 * r₂ t 1 + r₁ t 1 * v₂ 1) +
        (v₁ 2 * r₂ t 2 + r₁ t 2 * v₂ 2)) t :=
    (((hc₁ 0).mul (hc₂ 0)).add ((hc₁ 1).mul (hc₂ 1))).add ((hc₁ 2).mul (hc₂ 2))
  convert hsum using 1
  · ext s; simp [dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three]; ring

/-- Derivative of a cross product of two differentiable vector-valued functions. -/
lemma hasDerivAt_crossProduct {r₁ r₂ : ℝ → Fin 3 → ℝ} {v₁ v₂ : Fin 3 → ℝ} {t : ℝ}
    (h₁ : HasDerivAt r₁ v₁ t) (h₂ : HasDerivAt r₂ v₂ t) :
    HasDerivAt (fun s ↦ r₁ s ⨯₃ r₂ s) (v₁ ⨯₃ r₂ t + r₁ t ⨯₃ v₂) t := by
  have hc₁ := hasDerivAt_fin3_iff.mp h₁
  have hc₂ := hasDerivAt_fin3_iff.mp h₂
  rw [hasDerivAt_fin3_iff]
  intro i
  fin_cases i
  · have h := ((hc₁ 1).mul (hc₂ 2)).sub ((hc₁ 2).mul (hc₂ 1))
    convert h using 1
    · ext s; simp [cross_apply]
    · simp [cross_apply]; ring
  · have h := ((hc₁ 2).mul (hc₂ 0)).sub ((hc₁ 0).mul (hc₂ 2))
    convert h using 1
    · ext s; simp [cross_apply]
    · simp [cross_apply]; ring
  · have h := ((hc₁ 0).mul (hc₂ 1)).sub ((hc₁ 1).mul (hc₂ 0))
    convert h using 1
    · ext s; simp [cross_apply]
    · simp [cross_apply]; ring

/-- Derivative of the Euclidean norm along a differentiable curve away from the origin. -/
lemma hasDerivAt_euclidNorm {r : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ}
    (hr : HasDerivAt r v t) (h0 : r t ≠ 0) :
    HasDerivAt (fun s ↦ euclidNorm (r s)) ((r t ⬝ᵥ v) / euclidNorm (r t)) t := by
  have hdot : HasDerivAt (fun s ↦ r s ⬝ᵥ r s) (v ⬝ᵥ r t + r t ⬝ᵥ v) t :=
    hasDerivAt_dotProduct hr hr
  have hne : r t ⬝ᵥ r t ≠ 0 := (dotProduct_self_eq_zero_iff (r t)).not.mpr h0
  have hsqrt := HasDerivAt.sqrt hdot hne
  have heq : (fun s ↦ Real.sqrt (r s ⬝ᵥ r s)) = (fun s ↦ euclidNorm (r s)) := by
    ext s; exact (euclidNorm_eq_sqrt (r s)).symm
  rw [heq] at hsqrt
  convert hsqrt using 1
  rw [dotProduct_comm v (r t), ← euclidNorm_eq_sqrt]
  have hnorm_ne : euclidNorm (r t) ≠ 0 := (euclidNorm_ne_zero_iff (r t)).mpr h0
  field_simp [hnorm_ne]
  ring

/-! ### Section 2: Keplerian Integrals -/

/-- Specific angular momentum `\mathbf{c} = \mathbf{r} \times \dot{\mathbf{r}}`. -/
def angularMomentum {R : Type*} [CommRing R] (r v : Fin 3 → R) : Fin 3 → R :=
  r ⨯₃ v

lemma angularMomentum_def {R : Type*} [CommRing R] (r v : Fin 3 → R) :
    angularMomentum r v = r ⨯₃ v := by rfl

@[simp]
lemma angularMomentum_apply {R : Type*} [CommRing R] (r v : Fin 3 → R) (i : Fin 3) :
    angularMomentum r v i = (r ⨯₃ v) i := by rfl

/-- Specific Keplerian energy `\mathcal{E} = \frac{1}{2}|\dot{\mathbf{r}}|^2 - \mu/|\mathbf{r}|`. -/
noncomputable def keplerEnergy (μ : ℝ) (r v : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * (v ⬝ᵥ v) - μ / euclidNorm r

lemma keplerEnergy_def (μ : ℝ) (r v : Fin 3 → ℝ) :
    keplerEnergy μ r v = (1 / 2) * (v ⬝ᵥ v) - μ / euclidNorm r := by rfl

/-- Laplace–Lenz (eccentricity) vector
`\mathbf{L} = \frac{1}{\mu}\dot{\mathbf{r}} \times \mathbf{c} - \mathbf{r}/|\mathbf{r}|`. -/
noncomputable def laplaceLenz (μ : ℝ) (r v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / μ) • (v ⨯₃ angularMomentum r v) - (1 / euclidNorm r) • r

lemma laplaceLenz_def (μ : ℝ) (r v : Fin 3 → ℝ) :
    laplaceLenz μ r v = (1 / μ) • (v ⨯₃ angularMomentum r v) - (1 / euclidNorm r) • r := by rfl

/-- Auxiliary polynomial scaled Laplace–Lenz vector
`((v \cdot v) - z) r - (v \cdot r) v`.
For `z = \mu/|\mathbf{r}_1|` this equals `\mu \mathbf{L}_1`;
for `z = z_2` this equals `\mu \widetilde{\mathbf{L}}_2`. -/
def scaledLaplaceLenz {R : Type*} [CommRing R] (z : R) (r v : Fin 3 → R) : Fin 3 → R :=
  (v ⬝ᵥ v - z) • r - (v ⬝ᵥ r) • v

lemma scaledLaplaceLenz_def {R : Type*} [CommRing R] (z : R) (r v : Fin 3 → R) :
    scaledLaplaceLenz z r v = (v ⬝ᵥ v - z) • r - (v ⬝ᵥ r) • v := by rfl

/-- Equivalent cross-product expression
`\mathbf{v} \times (\mathbf{r} \times \mathbf{v}) - z \mathbf{r}` for `scaledLaplaceLenz`. -/
lemma scaledLaplaceLenz_eq_cross {R : Type*} [CommRing R] (z : R) (r v : Fin 3 → R) :
    scaledLaplaceLenz z r v = v ⨯₃ angularMomentum r v - z • r := by
  rw [scaledLaplaceLenz_def, angularMomentum_def, cross_cross_eq_smul_sub_smul']
  ext i
  simp [dotProduct_comm]
  ring

/-- Expanded Laplace–Lenz formula
`\mu \mathbf{L} = (|\dot{\mathbf{r}}|^2 - \mu/|\mathbf{r}|)\mathbf{r}
- (\dot{\mathbf{r}} \cdot \mathbf{r})\dot{\mathbf{r}}`. -/
theorem smul_laplaceLenz_eq_scaledLaplaceLenz {μ : ℝ} (hμ : μ ≠ 0) (r v : Fin 3 → ℝ) :
    μ • laplaceLenz μ r v = scaledLaplaceLenz (μ / euclidNorm r) r v := by
  rw [laplaceLenz_def, scaledLaplaceLenz_eq_cross, smul_sub, smul_smul, smul_smul]
  congr 1
  · rw [mul_one_div_cancel hμ, one_smul]
  · rw [mul_one_div]

/-- Auxiliary polynomial energy `\frac{1}{2}(v \cdot v) - z`. -/
noncomputable def auxEnergy {R : Type*} [CommRing R] [Algebra ℝ R] (z : R) (v : Fin 3 → R) : R :=
  algebraMap ℝ R (1 / 2) * (v ⬝ᵥ v) - z

lemma auxEnergy_def {R : Type*} [CommRing R] [Algebra ℝ R] (z : R) (v : Fin 3 → R) :
    auxEnergy z v = algebraMap ℝ R (1 / 2) * (v ⬝ᵥ v) - z := by rfl

lemma auxEnergy_real_eq_keplerEnergy (μ : ℝ) (r v : Fin 3 → ℝ) :
    auxEnergy (μ / euclidNorm r) v = keplerEnergy μ r v := by
  simp [auxEnergy_def, keplerEnergy_def]

/-- Predicate that `(r, v)` solves Kepler's two-body ODE
`\ddot{\mathbf{r}} = -\mu \mathbf{r}/|\mathbf{r}|^3` on an interval `I`. -/
def IsKeplerSolution (μ : ℝ) (r v : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, r t ≠ 0 ∧ HasDerivAt r (v t) t ∧
    HasDerivAt v (-(μ / euclidNorm (r t) ^ 3) • r t) t

lemma isKeplerSolution_iff (μ : ℝ) (r v : ℝ → Fin 3 → ℝ) (I : Set ℝ) :
    IsKeplerSolution μ r v I ↔
      ∀ t ∈ I, r t ≠ 0 ∧ HasDerivAt r (v t) t ∧
        HasDerivAt v (-(μ / euclidNorm (r t) ^ 3) • r t) t := by rfl

/-- Conservation of angular momentum along a Keplerian orbit. -/
theorem hasDerivAt_angularMomentum {μ : ℝ} {r v : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hsol : IsKeplerSolution μ r v I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ angularMomentum (r s) (v s)) 0 t := by
  rcases (isKeplerSolution_iff _ _ _ _).mp hsol t ht with ⟨_, hr, hv⟩
  have h := hasDerivAt_crossProduct hr hv
  have hfun : (fun s ↦ r s ⨯₃ v s) = fun s ↦ angularMomentum (r s) (v s) := by
    ext s i; exact (angularMomentum_apply (r s) (v s) i).symm
  rw [hfun] at h
  convert h using 1
  rw [cross_self, zero_add, LinearMap.map_smul, cross_self, smul_zero]

/-- Conservation of energy along a Keplerian orbit. -/
theorem hasDerivAt_keplerEnergy {μ : ℝ} {r v : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hsol : IsKeplerSolution μ r v I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ keplerEnergy μ (r s) (v s)) 0 t := by
  rcases (isKeplerSolution_iff _ _ _ _).mp hsol t ht with ⟨h0, hr, hv⟩
  have hvv := (hasDerivAt_dotProduct hv hv).const_mul (1 / 2 : ℝ)
  have hnr := hasDerivAt_euclidNorm hr h0
  have hnr_ne : euclidNorm (r t) ≠ 0 := (euclidNorm_ne_zero_iff (r t)).mpr h0
  have hinv := (hnr.inv hnr_ne).const_mul μ
  have hsub := hvv.sub hinv
  convert hsub using 1
  · ext s; simp [keplerEnergy_def, div_eq_mul_inv]
  · simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm (v t) (r t)]
    field_simp [hnr_ne]
    ring

/-- Conservation of the Laplace–Lenz vector along a Keplerian orbit. -/
theorem hasDerivAt_laplaceLenz {μ : ℝ} (hμ : μ ≠ 0) {r v : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hsol : IsKeplerSolution μ r v I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ laplaceLenz μ (r s) (v s)) 0 t := by
  rcases (isKeplerSolution_iff _ _ _ _).mp hsol t ht with ⟨h0, hr, hv⟩
  have hc := hasDerivAt_angularMomentum hsol ht
  have hvc := hasDerivAt_crossProduct hv hc
  have h1 := hvc.const_smul (1 / μ)
  have hnr := hasDerivAt_euclidNorm hr h0
  have hnr_ne : euclidNorm (r t) ≠ 0 := (euclidNorm_ne_zero_iff (r t)).mpr h0
  have hinv := hnr.inv hnr_ne
  have h2 := hinv.smul hr
  have hsub := h1.sub h2
  convert hsub using 1
  · ext s i; simp [laplaceLenz_def, one_div]
  · have hnorm_sq : r t ⬝ᵥ r t = euclidNorm (r t) ^ 2 := (euclidNorm_sq (r t)).symm
    rw [map_zero, add_zero, angularMomentum_def, map_smul, LinearMap.smul_apply,
      cross_cross_eq_smul_sub_smul', hnorm_sq]
    ext i
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.inv_apply]
    field_simp [hμ, hnr_ne]
    ring

private lemma eq_of_hasDerivAt_zero_on_ordConnected {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {I : Set ℝ} (hI : I.OrdConnected)
    (hf : ∀ t ∈ I, HasDerivAt f 0 t) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    f t₁ = f t₂ := by
  rcases le_total t₁ t₂ with hle | hle
  · have hsub : Set.Icc t₁ t₂ ⊆ I := hI.out ht₁ ht₂
    have hconst := constant_of_has_deriv_right_zero
      (fun t ht ↦ (hf t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf t (hsub ⟨ht.1, le_of_lt ht.2⟩)).hasDerivWithinAt)
      t₂ ⟨hle, le_rfl⟩
    exact hconst.symm
  · have hsub : Set.Icc t₂ t₁ ⊆ I := hI.out ht₂ ht₁
    exact constant_of_has_deriv_right_zero
      (fun t ht ↦ (hf t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf t (hsub ⟨ht.1, le_of_lt ht.2⟩)).hasDerivWithinAt)
      t₁ ⟨hle, le_rfl⟩

/-- Constancy of the three Keplerian integrals on an order-connected interval. -/
theorem keplerIntegrals_const {μ : ℝ} (hμ : μ ≠ 0) {r v : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hsol : IsKeplerSolution μ r v I) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    angularMomentum (r t₁) (v t₁) = angularMomentum (r t₂) (v t₂) ∧
    keplerEnergy μ (r t₁) (v t₁) = keplerEnergy μ (r t₂) (v t₂) ∧
    laplaceLenz μ (r t₁) (v t₁) = laplaceLenz μ (r t₂) (v t₂) :=
  ⟨eq_of_hasDerivAt_zero_on_ordConnected hI (fun _ ht ↦ hasDerivAt_angularMomentum hsol ht) ht₁ ht₂,
   eq_of_hasDerivAt_zero_on_ordConnected hI (fun _ ht ↦ hasDerivAt_keplerEnergy hsol ht) ht₁ ht₂,
   eq_of_hasDerivAt_zero_on_ordConnected hI (fun _ ht ↦ hasDerivAt_laplaceLenz hμ hsol ht) ht₁ ht₂⟩

/-! ### Quadratic Integral Identities -/

/-- Auxiliary vector identity `(\mathbf{v} \times \mathbf{c}) \cdot (\mathbf{v} \times \mathbf{c})
= (\mathbf{v} \cdot \mathbf{v})(\mathbf{c} \cdot \mathbf{c})` for
`\mathbf{c} = \mathbf{r} \times \mathbf{v}`. -/
lemma vel_cross_angmom_dot_self {R : Type*} [CommRing R] (r v : Fin 3 → R) :
    (v ⨯₃ angularMomentum r v) ⬝ᵥ (v ⨯₃ angularMomentum r v) =
      (v ⬝ᵥ v) * (angularMomentum r v ⬝ᵥ angularMomentum r v) := by
  rw [cross_dot_cross, angularMomentum_def, dot_cross_self]
  ring

/-- Auxiliary vector identity `(\mathbf{v} \times \mathbf{c}) \cdot \mathbf{r}
= \mathbf{c} \cdot \mathbf{c}` for `\mathbf{c} = \mathbf{r} \times \mathbf{v}`. -/
lemma vel_cross_angmom_dot_pos {R : Type*} [CommRing R] (r v : Fin 3 → R) :
    (v ⨯₃ angularMomentum r v) ⬝ᵥ r = angularMomentum r v ⬝ᵥ angularMomentum r v := by
  rw [dotProduct_comm, ← triple_product_permutation, angularMomentum_def]

/-- Ring-polymorphic quadratic relation between the scaled Laplace–Lenz vector, auxiliary energy,
and angular momentum: for any scalar `z` and vectors `r, v` over an `ℝ`-algebra `R`,
`|\mu \widetilde{\mathbf{L}}|^2 = 2 \widetilde{\mathcal{E}} |\mathbf{c}|^2 + z^2 |\mathbf{r}|^2`. -/
theorem scaledLaplaceLenz_dot_self {R : Type*} [CommRing R] [Algebra ℝ R]
    (z : R) (r v : Fin 3 → R) :
    scaledLaplaceLenz z r v ⬝ᵥ scaledLaplaceLenz z r v =
      2 * auxEnergy z v * (angularMomentum r v ⬝ᵥ angularMomentum r v) +
        z ^ 2 * (r ⬝ᵥ r) := by
  rw [scaledLaplaceLenz_eq_cross, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    vel_cross_angmom_dot_self, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    dotProduct_comm r (v ⨯₃ angularMomentum r v), vel_cross_angmom_dot_pos, auxEnergy_def]
  have h2 : (2 : R) * algebraMap ℝ R (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℝ R) 2, ← map_mul]
    norm_num
  linear_combination -((v ⬝ᵥ v) * (angularMomentum r v ⬝ᵥ angularMomentum r v)) * h2

/-- Quadratic relation between the true Laplace–Lenz vector, energy, and angular momentum:
`\mu^2 |\mathbf{L}_1|^2 = 2 \mathcal{E}_1 |\mathbf{c}_1|^2 + \mu^2`. -/
theorem sq_mul_norm_laplaceLenz_sq {μ : ℝ} (hμ : μ ≠ 0) {r v : Fin 3 → ℝ} (hr : r ≠ 0) :
    μ ^ 2 * euclidNorm (laplaceLenz μ r v) ^ 2 =
      2 * keplerEnergy μ r v * euclidNorm (angularMomentum r v) ^ 2 + μ ^ 2 := by
  have h1 := scaledLaplaceLenz_dot_self (μ / euclidNorm r) r v
  rw [← smul_laplaceLenz_eq_scaledLaplaceLenz hμ, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, ← euclidNorm_sq,
    auxEnergy_real_eq_keplerEnergy, ← euclidNorm_sq, ← euclidNorm_sq] at h1
  have hnr : euclidNorm r ≠ 0 := (euclidNorm_ne_zero_iff r).mpr hr
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hnr)] at h1
  exact h1

/-- Quadratic relation for the auxiliary scaled Laplace–Lenz vector in Euclidean norms:
`|\mu \widetilde{\mathbf{L}}_2|^2 = 2 \widetilde{\mathcal{E}}_2 |\mathbf{c}_2|^2
+ z_2^2 |\mathbf{r}_2|^2`. -/
theorem norm_auxScaledLaplaceLenz_sq (z₂ : ℝ) (r₂ v₂ : Fin 3 → ℝ) :
    euclidNorm (scaledLaplaceLenz z₂ r₂ v₂) ^ 2 =
      2 * auxEnergy z₂ v₂ * euclidNorm (angularMomentum r₂ v₂) ^ 2 +
        z₂ ^ 2 * euclidNorm r₂ ^ 2 := by
  simpa only [euclidNorm_sq] using scaledLaplaceLenz_dot_self z₂ r₂ v₂

/-! ### Topocentric Spherical Orthonormal Triad -/

/-- Line-of-sight unit vector
`\hat{\mathbf{e}}^\rho = (\cos\delta\cos\alpha, \cos\delta\sin\alpha, \sin\delta)`. -/
noncomputable def lineOfSight (α δ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos δ * Real.cos α, Real.cos δ * Real.sin α, Real.sin δ]

lemma lineOfSight_def (α δ : ℝ) :
    lineOfSight α δ = ![Real.cos δ * Real.cos α, Real.cos δ * Real.sin α, Real.sin δ] := by rfl

@[simp] lemma lineOfSight_zero (α δ : ℝ) : lineOfSight α δ 0 = Real.cos δ * Real.cos α := by rfl
@[simp] lemma lineOfSight_one (α δ : ℝ) : lineOfSight α δ 1 = Real.cos δ * Real.sin α := by rfl
@[simp] lemma lineOfSight_two (α δ : ℝ) : lineOfSight α δ 2 = Real.sin δ := by rfl

/-- East unit vector `\hat{\mathbf{e}}^\alpha = (-\sin\alpha, \cos\alpha, 0)`. -/
noncomputable def eastUnit (α : ℝ) : Fin 3 → ℝ :=
  ![-Real.sin α, Real.cos α, 0]

lemma eastUnit_def (α : ℝ) : eastUnit α = ![-Real.sin α, Real.cos α, 0] := by rfl

@[simp] lemma eastUnit_zero (α : ℝ) : eastUnit α 0 = -Real.sin α := by rfl
@[simp] lemma eastUnit_one (α : ℝ) : eastUnit α 1 = Real.cos α := by rfl
@[simp] lemma eastUnit_two (α : ℝ) : eastUnit α 2 = 0 := by rfl

/-- North unit vector
`\hat{\mathbf{e}}^\delta = (-\sin\delta\cos\alpha, -\sin\delta\sin\alpha, \cos\delta)`. -/
noncomputable def northUnit (α δ : ℝ) : Fin 3 → ℝ :=
  ![-Real.sin δ * Real.cos α, -Real.sin δ * Real.sin α, Real.cos δ]

lemma northUnit_def (α δ : ℝ) :
    northUnit α δ = ![-Real.sin δ * Real.cos α, -Real.sin δ * Real.sin α, Real.cos δ] := by rfl

@[simp] lemma northUnit_zero (α δ : ℝ) : northUnit α δ 0 = -Real.sin δ * Real.cos α := by rfl
@[simp] lemma northUnit_one (α δ : ℝ) : northUnit α δ 1 = -Real.sin δ * Real.sin α := by rfl
@[simp] lemma northUnit_two (α δ : ℝ) : northUnit α δ 2 = Real.cos δ := by rfl

/-- Angular-rate perpendicular vector
`\hat{\mathbf{e}}^\perp = \dot{\alpha}\cos\delta\,\hat{\mathbf{e}}^\alpha
+ \dot{\delta}\,\hat{\mathbf{e}}^\delta`. -/
noncomputable def perpRate (α δ αdot δdot : ℝ) : Fin 3 → ℝ :=
  (αdot * Real.cos δ) • eastUnit α + δdot • northUnit α δ

lemma perpRate_def (α δ αdot δdot : ℝ) :
    perpRate α δ αdot δdot = (αdot * Real.cos δ) • eastUnit α + δdot • northUnit α δ := by rfl

@[simp]
lemma lineOfSight_dot_self (α δ : ℝ) : lineOfSight α δ ⬝ᵥ lineOfSight α δ = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, lineOfSight_zero, lineOfSight_one, lineOfSight_two]
  linear_combination Real.cos δ ^ 2 * Real.cos_sq_add_sin_sq α + Real.cos_sq_add_sin_sq δ

@[simp]
lemma eastUnit_dot_self (α : ℝ) : eastUnit α ⬝ᵥ eastUnit α = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, eastUnit_zero, eastUnit_one, eastUnit_two]
  linear_combination Real.sin_sq_add_cos_sq α

@[simp]
lemma northUnit_dot_self (α δ : ℝ) : northUnit α δ ⬝ᵥ northUnit α δ = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, northUnit_zero, northUnit_one, northUnit_two]
  linear_combination Real.sin δ ^ 2 * Real.cos_sq_add_sin_sq α + Real.sin_sq_add_cos_sq δ

@[simp]
lemma lineOfSight_dot_eastUnit (α δ : ℝ) : lineOfSight α δ ⬝ᵥ eastUnit α = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, lineOfSight_zero, lineOfSight_one, lineOfSight_two,
    eastUnit_zero, eastUnit_one, eastUnit_two]
  ring

@[simp]
lemma lineOfSight_dot_northUnit (α δ : ℝ) : lineOfSight α δ ⬝ᵥ northUnit α δ = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, lineOfSight_zero, lineOfSight_one, lineOfSight_two,
    northUnit_zero, northUnit_one, northUnit_two]
  linear_combination -Real.cos δ * Real.sin δ * Real.cos_sq_add_sin_sq α

@[simp]
lemma eastUnit_dot_northUnit (α δ : ℝ) : eastUnit α ⬝ᵥ northUnit α δ = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, eastUnit_zero, eastUnit_one, eastUnit_two,
    northUnit_zero, northUnit_one, northUnit_two]
  ring

@[simp]
lemma lineOfSight_cross_eastUnit (α δ : ℝ) :
    lineOfSight α δ ⨯₃ eastUnit α = northUnit α δ := by
  ext i
  fin_cases i <;> simp [cross_apply]
  linear_combination Real.cos δ * Real.cos_sq_add_sin_sq α

@[simp]
lemma eastUnit_cross_northUnit (α δ : ℝ) :
    eastUnit α ⨯₃ northUnit α δ = lineOfSight α δ := by
  ext i
  fin_cases i <;> simp [cross_apply]
  · ring
  · ring
  · linear_combination Real.sin δ * Real.sin_sq_add_cos_sq α

@[simp]
lemma northUnit_cross_lineOfSight (α δ : ℝ) :
    northUnit α δ ⨯₃ lineOfSight α δ = eastUnit α := by
  ext i
  fin_cases i <;> simp [cross_apply]
  · linear_combination -Real.sin α * Real.sin_sq_add_cos_sq δ
  · linear_combination Real.cos α * Real.sin_sq_add_cos_sq δ
  · ring

lemma eastUnit_cross_lineOfSight (α δ : ℝ) :
    eastUnit α ⨯₃ lineOfSight α δ = -northUnit α δ := by
  rw [← cross_anticomm, lineOfSight_cross_eastUnit]

lemma lineOfSight_cross_northUnit (α δ : ℝ) :
    lineOfSight α δ ⨯₃ northUnit α δ = -eastUnit α := by
  rw [← cross_anticomm, northUnit_cross_lineOfSight]

/-- Time derivative of the line-of-sight vector:
`\dot{\hat{\mathbf{e}}}^\rho = \hat{\mathbf{e}}^\perp`. -/
theorem hasDerivAt_lineOfSight {α δ : ℝ → ℝ} {α' δ' t : ℝ}
    (hα : HasDerivAt α α' t) (hδ : HasDerivAt δ δ' t) :
    HasDerivAt (fun s ↦ lineOfSight (α s) (δ s)) (perpRate (α t) (δ t) α' δ') t := by
  rw [hasDerivAt_fin3_iff]
  intro i
  fin_cases i
  · have h := ((Real.hasDerivAt_cos (δ t)).comp t hδ).mul ((Real.hasDerivAt_cos (α t)).comp t hα)
    convert h using 1
    · rfl
    · simp [perpRate_def]; ring
  · have h := ((Real.hasDerivAt_cos (δ t)).comp t hδ).mul ((Real.hasDerivAt_sin (α t)).comp t hα)
    convert h using 1
    · rfl
    · simp [perpRate_def]; ring
  · have h := (Real.hasDerivAt_sin (δ t)).comp t hδ
    convert h using 1
    · rfl
    · simp [perpRate_def]; ring

end

end Papers.arxiv_2312_14764
