module
/-
Source paper attribution (adapted work):
Authors: M. G. Cabrera-Padilla, A. Jiménez-Vargas, D. Ruiz-Casternado.
Title: "p-Summing Bloch mappings on the complex unit disc", arXiv:2308.03491 (v2),
https://arxiv.org/abs/2308.03491. Copyright © 2023 the authors; licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Adapted: AI-generated Lean 4 formalization; no author endorsement implied.
-/

public import Papers.arxiv_2308_03491.PSumming

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Banach-Valued Bloch Molecules, Dual Pairing, and Projective Norm

Formalizes Sections 2.1–2.2 (`\section{Banach-valued Bloch molecules on the unit disc}`,
lines 621–767) of `arXiv:2308.03491v2` together with a counterexample refuting the false
isometric equality in Proposition 2.4:

1. **Elementary Bloch tensor functionals & `Definition 2.1`**:
   `blochAtomTensor` ($\gamma_z \otimes x \in \widehat{\mathcal{B}}(\mathbb{D}, X^*)^*$),
   norm identity `norm_blochAtomTensor`, `VectorBlochMoleculeSpace X`
   ($\mathrm{lin}(\Gamma(\mathbb{D})) \otimes X$), finite representation characterization
   `exists_fin_rep_VectorBlochMoleculeSpace`, and fiber uniqueness
   `sum_filter_smul_eq_of_isMoleculeRep_eq_zero`.
2. **Dual pairing (`Proposition 2.2`) & linearization (`Corollary 2.3`)**:
`blochMoleculePairing`, `isDualPair_blochMoleculePairing`,
   `associatedMoleculeFunctional`, and `injective_associatedMoleculeFunctional`.
3. **Projective norm (`Proposition 2.4`) & counterexample**:
   `atomicProjectiveNorm`, `norm_le_atomicProjectiveNorm`, and
   `exists_norm_lt_atomicProjectiveNorm` showing $\|\gamma_0 \otimes 1 - \gamma_{1/8} \otimes 1\|
   \le 16/27 < 2 \le \pi(\gamma_0 \otimes 1 - \gamma_{1/8} \otimes 1)$.

## Main declarations

* `blochAtomTensor`, `norm_blochAtomTensor`, `VectorBlochMoleculeSpace`, `blochAtomTensorMol`,
  `IsMoleculeRep`, `exists_fin_rep_VectorBlochMoleculeSpace`,
  `sum_filter_smul_eq_of_isMoleculeRep_eq_zero`.
* `blochMoleculePairing`, `isDualPair_blochMoleculePairing`, `associatedMoleculeFunctional`,
  `injective_associatedMoleculeFunctional`.
* `atomicProjectiveNorm`, `norm_le_atomicProjectiveNorm`, `exists_norm_lt_atomicProjectiveNorm`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.03491v2`) Sections 2.1–2.2
(lines 621–767): Definition 2.1 (`\label{def-Hol-tensor-product}`, lines 644–660),
Proposition 2.2 (`\label{theo-dual-pair}`, lines 668–679), Corollary 2.3
(`\label{linearization}`, lines 683–693), and Proposition 2.4 (`\label{teo-L}`, lines 708–767).

## Formalization notes

* In `arXiv:2308.03491v2`, Section 2.2, Proposition 2.4 (`\label{teo-L}`, lines 708–767) asserts
  that the operator norm $\|\gamma\|$ on $\mathrm{lin}(\Gamma(\mathbb{D})) \otimes X \subseteq
  \widehat{\mathcal{B}}(\mathbb{D}, X^*)^*$ equals the atomic projective norm $\pi(\gamma)$.
  Theorem `exists_norm_lt_atomicProjectiveNorm` constructs the explicit counterexample
  $\gamma = \gamma_0 \otimes 1 - \gamma_{1/8} \otimes 1$ for $X = \mathbb{C}$, showing
  $\|\gamma\| \le 16/27 < 2 \le \pi(\gamma)$ (the proof's appeal to `[Lemma 2.9]{JimRui-22}` in
  line 762 fails because $z \mapsto \gamma_z \otimes x$ is discontinuous in $\pi$).
-/

public section

namespace Papers.arxiv_2308_03491

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Real

/-! ### 1. Elementary Bloch Tensor Functionals and `Definition 2.1` -/

section BlochTensorDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma one_sub_sq_pos_mol {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma eq_zero_of_forall_dual_eq_zero' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (v : E) (h : ∀ g : StrongDual ℂ E, g v = 0) : v = 0 := by
  by_contra hv
  obtain ⟨g, _, hgv⟩ := exists_dual_vector ℂ v (norm_ne_zero_iff.mpr hv)
  rw [h g] at hgv
  exact hv (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hgv.symm))

private lemma circleIntegral_sub_inv_diff_le {R r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hRr : R < r) (g : NormBlochSpace (StrongDual ℂ X)) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ closedBall (0 : ℂ) R) (hw₂ : w₂ ∈ closedBall (0 : ℂ) R) (x : X) :
    ‖deriv g w₁ x - deriv g w₂ x‖ ≤
      r / ((r - R) ^ 2 * (1 - r ^ 2)) * ‖w₁ - w₂‖ * ‖x‖ * ‖g‖ := by
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have hrR : 0 < r - R := sub_pos.mpr hRr
  let ev : StrongDual ℂ X →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun ℓ ↦ ℓ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      ‖x‖ fun ℓ ↦ (ℓ.le_opNorm x).trans_eq (mul_comm _ _)
  let G : ℂ → ℂ := fun w ↦ deriv g w x
  have hG_diff : DifferentiableOn ℂ G (closedBall (0 : ℂ) r) :=
    (ev.differentiable.comp_differentiableOn (g.differentiableOn.deriv isOpen_ball)).mono
      (closedBall_subset_ball hr1)
  have hw₁_ball : w₁ ∈ ball (0 : ℂ) r := (closedBall_subset_ball hRr) hw₁
  have hw₂_ball : w₂ ∈ ball (0 : ℂ) r := (closedBall_subset_ball hRr) hw₂
  have hci₁ := hG_diff.circleIntegral_sub_inv_smul hw₁_ball
  have hci₂ := hG_diff.circleIntegral_sub_inv_smul hw₂_ball
  simp only [smul_eq_mul] at hci₁ hci₂
  have h2pi_ne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2pi_norm : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hne₁ : ∀ ζ ∈ sphere (0 : ℂ) r, ζ - w₁ ≠ 0 := fun ζ hζ h0 ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp hζ; have h2 := mem_ball_zero_iff.mp hw₁_ball
    rw [sub_eq_zero.mp h0] at h1; linarith
  have hne₂ : ∀ ζ ∈ sphere (0 : ℂ) r, ζ - w₂ ≠ 0 := fun ζ hζ h0 ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp hζ; have h2 := mem_ball_zero_iff.mp hw₂_ball
    rw [sub_eq_zero.mp h0] at h1; linarith
  have hG_cont : ContinuousOn G (sphere (0 : ℂ) r) :=
    hG_diff.continuousOn.mono sphere_subset_closedBall
  have hint₁ : CircleIntegrable (fun ζ ↦ (ζ - w₁)⁻¹ * G ζ) 0 r :=
    (((continuousOn_id.sub continuousOn_const).inv₀ hne₁).mul hG_cont).circleIntegrable hr0.le
  have hint₂ : CircleIntegrable (fun ζ ↦ (ζ - w₂)⁻¹ * G ζ) 0 r :=
    (((continuousOn_id.sub continuousOn_const).inv₀ hne₂).mul hG_cont).circleIntegrable hr0.le
  have hsub_eq : G w₁ - G w₂ =
      (2 * π * I : ℂ)⁻¹ * ∮ ζ in C(0, r), ((w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))) * G ζ := by
    have h1 : (2 * π * I : ℂ) * (G w₁ - G w₂) =
        ∮ ζ in C(0, r), ((w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))) * G ζ := by
      calc
        (2 * π * I : ℂ) * (G w₁ - G w₂)
            = (∮ ζ in C(0, r), (ζ - w₁)⁻¹ * G ζ) - (∮ ζ in C(0, r), (ζ - w₂)⁻¹ * G ζ) := by
              rw [mul_sub, hci₁, hci₂]
        _ = ∮ ζ in C(0, r), ((ζ - w₁)⁻¹ * G ζ - (ζ - w₂)⁻¹ * G ζ) :=
              (circleIntegral.integral_sub hint₁ hint₂).symm
        _ = ∮ ζ in C(0, r), ((w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))) * G ζ :=
              circleIntegral.integral_congr hr0.le fun ζ hζ ↦ by
                have h1' := hne₁ ζ hζ; have h2' := hne₂ ζ hζ; field_simp [h1', h2']; ring
    rw [← h1, inv_mul_cancel_left₀ h2pi_ne]
  have hbd_sph : ∀ ζ ∈ sphere (0 : ℂ) r,
      ‖((w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))) * G ζ‖ ≤
        (‖w₁ - w₂‖ / (r - R) ^ 2) * (‖x‖ * ‖g‖ / (1 - r ^ 2)) := fun ζ hζ ↦ by
    have hζ_norm : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
    have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hζ_norm]; exact hr1
    have hζw₁ : r - R ≤ ‖ζ - w₁‖ := by
      have htri : ‖ζ‖ ≤ ‖ζ - w₁‖ + ‖w₁‖ := by simpa [sub_add_cancel] using norm_add_le (ζ - w₁) w₁
      linarith [mem_closedBall_zero_iff.mp hw₁]
    have hζw₂ : r - R ≤ ‖ζ - w₂‖ := by
      have htri : ‖ζ‖ ≤ ‖ζ - w₂‖ + ‖w₂‖ := by simpa [sub_add_cancel] using norm_add_le (ζ - w₂) w₂
      linarith [mem_closedBall_zero_iff.mp hw₂]
    have hG_bd : ‖G ζ‖ ≤ ‖x‖ * ‖g‖ / (1 - r ^ 2) := by
      have hd := g.one_sub_sq_mul_norm_deriv_le_norm hζ_ball
      rw [hζ_norm] at hd
      calc
        ‖G ζ‖ ≤ ‖deriv g ζ‖ * ‖x‖ := (deriv g ζ).le_opNorm x
        _ ≤ (‖g‖ / (1 - r ^ 2)) * ‖x‖ :=
              mul_le_mul_of_nonneg_right ((le_div_iff₀' h1r).mpr hd) (norm_nonneg x)
        _ = ‖x‖ * ‖g‖ / (1 - r ^ 2) := by ring
    rw [norm_mul, norm_div, norm_mul]
    have hker : ‖w₁ - w₂‖ / (‖ζ - w₁‖ * ‖ζ - w₂‖) ≤ ‖w₁ - w₂‖ / (r - R) ^ 2 := by
      refine div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hrR) ?_
      rw [sq]
      exact mul_le_mul hζw₁ hζw₂ hrR.le (norm_nonneg _)
    exact mul_le_mul hker hG_bd (norm_nonneg _) (by positivity)
  rw [show deriv g w₁ x - deriv g w₂ x = G w₁ - G w₂ from rfl, hsub_eq, norm_mul, h2pi_norm]
  calc
    (2 * π)⁻¹ * ‖∮ ζ in C(0, r), ((w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))) * G ζ‖
        ≤ (2 * π)⁻¹ * (2 * π * r *
            ((‖w₁ - w₂‖ / (r - R) ^ 2) * (‖x‖ * ‖g‖ / (1 - r ^ 2)))) :=
          mul_le_mul_of_nonneg_left
            (circleIntegral.norm_integral_le_of_norm_le_const hr0.le hbd_sph) (by positivity)
    _ = r / ((r - R) ^ 2 * (1 - r ^ 2)) * ‖w₁ - w₂‖ * ‖x‖ * ‖g‖ := by
          field_simp [Real.pi_ne_zero]

/-- The elementary Bloch tensor functional $\gamma_z \otimes x \in \widehat{\mathcal{B}}(\mathbb{D},
X^*)^*$ sending $f \mapsto \langle f'(z), x \rangle$ (`main.tex` lines 631–640). -/
noncomputable def blochAtomTensor {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    StrongDual ℂ (NormBlochSpace (StrongDual ℂ X)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ deriv f z x
      map_add' := fun f g ↦ by rw [f.deriv_add_of_mem g hz]; rfl
      map_smul' := fun c f ↦ by rw [f.deriv_smul_of_mem c hz]; rfl }
    (‖x‖ / (1 - ‖z‖ ^ 2)) fun f ↦ by
      have hpos := one_sub_sq_pos_mol hz
      have hd : ‖deriv f z‖ ≤ ‖f‖ / (1 - ‖z‖ ^ 2) := by
        rw [le_div_iff₀' hpos]
        exact f.one_sub_sq_mul_norm_deriv_le_norm hz
      calc
        ‖deriv f z x‖ ≤ ‖deriv f z‖ * ‖x‖ := (deriv f z).le_opNorm x
        _ ≤ (‖f‖ / (1 - ‖z‖ ^ 2)) * ‖x‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg x)
        _ = ‖x‖ / (1 - ‖z‖ ^ 2) * ‖f‖ := by ring

/-- Definitional unfolding of `blochAtomTensor`. -/
lemma blochAtomTensor_def {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X)
    (f : NormBlochSpace (StrongDual ℂ X)) :
    blochAtomTensor hz x f = deriv f z x := by
  dsimp [blochAtomTensor]

@[simp, grind =] lemma blochAtomTensor_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X)
    (f : NormBlochSpace (StrongDual ℂ X)) :
    blochAtomTensor hz x f = deriv f z x := by
  dsimp [blochAtomTensor]

@[simp] lemma blochAtomTensor_zero_right {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    blochAtomTensor hz (0 : X) = 0 := by
  ext f; simp

@[simp] lemma blochAtomTensor_add_right {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x₁ x₂ : X) :
    blochAtomTensor hz (x₁ + x₂) = blochAtomTensor hz x₁ + blochAtomTensor hz x₂ := by
  ext f; simp

@[simp] lemma blochAtomTensor_neg_right {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    blochAtomTensor hz (-x) = -blochAtomTensor hz x := by
  ext f; simp

@[simp] lemma blochAtomTensor_sub_right {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x₁ x₂ : X) :
    blochAtomTensor hz (x₁ - x₂) = blochAtomTensor hz x₁ - blochAtomTensor hz x₂ := by
  ext f; simp

@[simp] lemma blochAtomTensor_smul_right {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (c : ℂ) (x : X) :
    blochAtomTensor hz (c • x) = c • blochAtomTensor hz x := by
  ext f; simp

/-- Evaluation of `blochAtomTensor hz x` on a rank-one tensor `NormBlochSpace.smulVec g xStar`. -/
lemma blochAtomTensor_apply_smulVec {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X)
    (g : NormBlochSpace ℂ) (xStar : StrongDual ℂ X) :
    blochAtomTensor hz x (NormBlochSpace.smulVec g xStar) = deriv g z * xStar x := by
  rw [blochAtomTensor_apply, NormBlochSpace.deriv_smulVec_of_mem g xStar hz]; rfl

/-- Exact operator norm $\|\gamma_z \otimes x\| = \|x\| / (1 - |z|^2)$ (`main.tex`
lines 635–640). -/
@[simp] theorem norm_blochAtomTensor {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    ‖blochAtomTensor hz x‖ = ‖x‖ / (1 - ‖z‖ ^ 2) := by
  have hpos := one_sub_sq_pos_mol hz
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (by positivity) _) ?_
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨xStar, hxStar_norm, hxStar_x⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)
  let f : NormBlochSpace (StrongDual ℂ X) := NormBlochSpace.smulVec (blochTestFun hz) xStar
  have hf_norm : ‖f‖ = 1 := by
    rw [NormBlochSpace.norm_smulVec, norm_blochTestFun hz, hxStar_norm, mul_one]
  have heval : ‖blochAtomTensor hz x f‖ = ‖x‖ / (1 - ‖z‖ ^ 2) := by
    rw [blochAtomTensor_apply_smulVec, deriv_blochTestFun_self hz, hxStar_x, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hpos.le, norm_algebraMap',
      Real.norm_of_nonneg (norm_nonneg x), inv_mul_eq_div]
  calc
    ‖x‖ / (1 - ‖z‖ ^ 2) = ‖blochAtomTensor hz x f‖ := heval.symm
    _ ≤ ‖blochAtomTensor hz x‖ * ‖f‖ := (blochAtomTensor hz x).le_opNorm f
    _ = ‖blochAtomTensor hz x‖ := by rw [hf_norm, mul_one]

end BlochTensorDefs

section VectorBlochMoleculeSpaceDef

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Definition 2.1**: The linear space of $X$-valued Bloch
molecules $\mathrm{lin}(\Gamma(\mathbb{D})) \otimes X = \mathrm{lin}\{\gamma_z \otimes x :
z \in \mathbb{D},\, x \in X\} \subseteq \widehat{\mathcal{B}}(\mathbb{D}, X^*)^*$. -/
noncomputable def VectorBlochMoleculeSpace :
    Submodule ℂ (StrongDual ℂ (NormBlochSpace (StrongDual ℂ X))) :=
  Submodule.span ℂ {φ | ∃ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (x : X), φ = blochAtomTensor hz x}

/-- Definitional unfolding of `VectorBlochMoleculeSpace`. -/
lemma vectorBlochMoleculeSpace_def :
    VectorBlochMoleculeSpace X =
      Submodule.span ℂ
        {φ | ∃ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (x : X), φ = blochAtomTensor hz x} := by
  dsimp [VectorBlochMoleculeSpace]

@[simp] lemma mem_vectorBlochMoleculeSpace_iff
    (φ : StrongDual ℂ (NormBlochSpace (StrongDual ℂ X))) :
    φ ∈ VectorBlochMoleculeSpace X ↔
      φ ∈ Submodule.span ℂ
        {ψ | ∃ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (x : X), ψ = blochAtomTensor hz x} :=
  Iff.rfl

end VectorBlochMoleculeSpaceDef

section BlochMoleculeReps

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

lemma blochAtomTensor_mem_vectorBlochMoleculeSpace {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (x : X) :
    blochAtomTensor hz x ∈ VectorBlochMoleculeSpace X :=
  Submodule.subset_span ⟨z, hz, x, rfl⟩

/-- Elementary Bloch tensor `blochAtomTensor hz x` viewed as an element of
`VectorBlochMoleculeSpace X`. -/
noncomputable def blochAtomTensorMol {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    VectorBlochMoleculeSpace X :=
  ⟨blochAtomTensor hz x, blochAtomTensor_mem_vectorBlochMoleculeSpace hz x⟩

/-- Definitional unfolding of `blochAtomTensorMol`. -/
lemma blochAtomTensorMol_def {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    (blochAtomTensorMol hz x : StrongDual ℂ (NormBlochSpace (StrongDual ℂ X))) =
      blochAtomTensor hz x := by
  dsimp [blochAtomTensorMol]

@[simp, grind =] lemma coe_blochAtomTensorMol {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    (blochAtomTensorMol hz x : StrongDual ℂ (NormBlochSpace (StrongDual ℂ X))) =
      blochAtomTensor hz x := by
  dsimp [blochAtomTensorMol]

@[simp] lemma blochAtomTensorMol_zero_right {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    blochAtomTensorMol hz (0 : X) = 0 := Subtype.ext (blochAtomTensor_zero_right hz)

@[simp] lemma blochAtomTensorMol_add_right {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x₁ x₂ : X) :
    blochAtomTensorMol hz (x₁ + x₂) = blochAtomTensorMol hz x₁ + blochAtomTensorMol hz x₂ :=
  Subtype.ext (blochAtomTensor_add_right hz x₁ x₂)

@[simp] lemma blochAtomTensorMol_neg_right {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    blochAtomTensorMol hz (-x) = -blochAtomTensorMol hz x :=
  Subtype.ext (blochAtomTensor_neg_right hz x)

@[simp] lemma blochAtomTensorMol_sub_right {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x₁ x₂ : X) :
    blochAtomTensorMol hz (x₁ - x₂) = blochAtomTensorMol hz x₁ - blochAtomTensorMol hz x₂ :=
  Subtype.ext (blochAtomTensor_sub_right hz x₁ x₂)

@[simp] lemma blochAtomTensorMol_smul_right {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (c : ℂ) (x : X) :
    blochAtomTensorMol hz (c • x) = c • blochAtomTensorMol hz x :=
  Subtype.ext (blochAtomTensor_smul_right hz c x)

/-- Predicate asserting that `(n, lam, z, x)` is a finite tensor representation
$\gamma = \sum_{i=1}^n \lambda_i (\gamma_{z_i} \otimes x_i)$. -/
def IsMoleculeRep (γ : VectorBlochMoleculeSpace X) {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X) : Prop :=
  γ.1 = ∑ i : Fin n, lam i • blochAtomTensor (z i).2 (x i)

/-- Definitional unfolding of `IsMoleculeRep`. -/
lemma isMoleculeRep_def (γ : VectorBlochMoleculeSpace X) {n : ℕ}
    (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X) :
    IsMoleculeRep γ lam z x ↔ γ.1 = ∑ i : Fin n, lam i • blochAtomTensor (z i).2 (x i) :=
  Iff.rfl

@[simp, grind =] lemma isMoleculeRep_iff (γ : VectorBlochMoleculeSpace X) {n : ℕ}
    (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X) :
    IsMoleculeRep γ lam z x ↔ γ.1 = ∑ i : Fin n, lam i • blochAtomTensor (z i).2 (x i) :=
  Iff.rfl

lemma isMoleculeRep_zero :
    IsMoleculeRep (0 : VectorBlochMoleculeSpace X)
      (Fin.elim0 : Fin 0 → ℂ) (Fin.elim0 : Fin 0 → ball (0 : ℂ) 1)
      (Fin.elim0 : Fin 0 → X) := by
  simp

lemma isMoleculeRep_blochAtomTensorMol {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (x : X) :
    IsMoleculeRep (blochAtomTensorMol hz x)
      (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ ⟨z, hz⟩) (fun _ : Fin 1 ↦ x) := by
  simp

/-- Every $X$-valued Bloch molecule admits a finite representation
$\gamma = \sum_{i=1}^n \lambda_i (\gamma_{z_i} \otimes x_i)$ (`main.tex` lines 644–649). -/
theorem exists_fin_rep_VectorBlochMoleculeSpace (γ : VectorBlochMoleculeSpace X) :
    ∃ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X),
      IsMoleculeRep γ lam z x := by
  rcases γ with ⟨φ, hφ⟩
  induction hφ using Submodule.span_induction with
  | mem ψ hψ =>
    rcases hψ with ⟨z₀, hz₀, x₀, rfl⟩
    exact ⟨1, fun _ ↦ 1, fun _ ↦ ⟨z₀, hz₀⟩, fun _ ↦ x₀, by simp⟩
  | zero =>
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, by simp⟩
  | add ψ₁ ψ₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨n, lam₁, z₁, x₁, h₁⟩
    rcases ih₂ with ⟨m, lam₂, z₂, x₂, h₂⟩
    refine ⟨n + m, Fin.addCases lam₁ lam₂, Fin.addCases z₁ z₂, Fin.addCases x₁ x₂, ?_⟩
    rw [isMoleculeRep_iff, Fin.sum_univ_add]
    change ψ₁ + ψ₂ = _
    rw [show ψ₁ = (⟨ψ₁, ‹_›⟩ : VectorBlochMoleculeSpace X).1 from rfl,
      show ψ₂ = (⟨ψ₂, ‹_›⟩ : VectorBlochMoleculeSpace X).1 from rfl, h₁, h₂]
    simp
  | smul c ψ _ ih =>
    rcases ih with ⟨n, lam, z, x, h⟩
    refine ⟨n, fun i ↦ c * lam i, z, x, ?_⟩
    rw [isMoleculeRep_iff]
    change c • ψ = _
    rw [show ψ = (⟨ψ, ‹_›⟩ : VectorBlochMoleculeSpace X).1 from rfl, h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_smul _ _ _).symm

private lemma sum_filter_smul_eq_of_forall_smulVec_eq_zero {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X)
    (hpair : ∀ (g : NormBlochSpace ℂ) (xStar : StrongDual ℂ X),
      (∑ i : Fin n, lam i • blochAtomTensor (z i).2 (x i))
        (NormBlochSpace.smulVec g xStar) = 0)
    (w : ball (0 : ℂ) 1) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ z i = w), lam i • x i) = 0 := by
  classical
  refine eq_zero_of_forall_dual_eq_zero' _ fun xStar ↦ ?_
  let m : ball (0 : ℂ) 1 →₀ ℂ := ∑ i : Fin n, Finsupp.single (z i) (lam i * xStar (x i))
  have hm_zero : Finsupp.linearCombination ℂ (fun u : ball (0 : ℂ) 1 ↦ blochAtom u.2) m = 0 := by
    refine BlochFreeSpace.ext (ContinuousLinearMap.ext fun g ↦ ?_)
    rw [BlochFreeSpace.coe_zero, zero_apply, ← BlochFreeSpace.subtypeLM_apply]
    have hmap : BlochFreeSpace.subtypeLM
        (Finsupp.linearCombination ℂ (fun u : ball (0 : ℂ) 1 ↦ blochAtom u.2) m) g =
        (∑ i : Fin n, lam i • blochAtomTensor (z i).2 (x i))
          (NormBlochSpace.smulVec g xStar) := by
      dsimp only [m]
      rw [map_sum, map_sum, sum_apply, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.linearCombination_single, map_smul, BlochFreeSpace.subtypeLM_apply,
        coe_blochAtom, smul_apply, NormBlochSpace.derivEvalCLM_apply,
        smul_apply, blochAtomTensor_apply_smulVec, smul_eq_mul, smul_eq_mul]
      ring
    rw [hmap, hpair g xStar]
  have hm_eq : m = 0 :=
    (linearIndependent_iff_injective_finsuppLinearCombination.mp linearIndependent_blochAtom)
      (hm_zero.trans (map_zero _).symm)
  have hmw : m w = 0 := by rw [hm_eq, Finsupp.coe_zero, Pi.zero_apply]
  have heval_m : m w = ∑ i ∈ Finset.univ.filter (fun i ↦ z i = w), lam i * xStar (x i) := by
    dsimp only [m]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, Finset.filter_insert, ih]
      split_ifs with haw
      · rw [Finset.sum_insert (by simp [ha])]
      · rw [zero_add]
  rw [heval_m] at hmw
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hmw
  rw [map_smul, smul_eq_mul]

/-- Fiber uniqueness for Bloch molecule representations: if
$\sum_{i=1}^n \lambda_i (\gamma_{z_i} \otimes x_i) = 0$, then for every $w \in \mathbb{D}$ the
fiber vector sum $\sum_{z_i = w} \lambda_i x_i$ vanishes in $X$. -/
theorem sum_filter_smul_eq_of_isMoleculeRep_eq_zero {n : ℕ} (lam : Fin n → ℂ)
    (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X)
    (hzero : (∑ i : Fin n, lam i • blochAtomTensor (z i).2 (x i)) = 0)
    (w : ball (0 : ℂ) 1) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ z i = w), lam i • x i) = 0 :=
  sum_filter_smul_eq_of_forall_smulVec_eq_zero lam z x
    (fun g xStar ↦ by rw [hzero, zero_apply]) w

end BlochMoleculeReps

/-! ### 2. Dual Pairing (`Proposition 2.2`) and Linearization (`Corollary 2.3`) -/

section DualPairing

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The canonical bilinear pairing $\langle \gamma, f \rangle = \gamma(f)$ between
$X$-valued Bloch molecules and $\widehat{\mathcal{B}}(\mathbb{D}, X^*)$ (`Proposition 2.2`,
lines 668–675). -/
noncomputable def blochMoleculePairing :
    VectorBlochMoleculeSpace X →ₗ[ℂ] NormBlochSpace (StrongDual ℂ X) →ₗ[ℂ] ℂ where
  toFun γ :=
    { toFun := fun f ↦ γ.1 f
      map_add' := fun f g ↦ map_add γ.1 f g
      map_smul' := fun c f ↦ map_smul γ.1 c f }
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Definitional evaluation of `blochMoleculePairing`. -/
lemma blochMoleculePairing_def (γ : VectorBlochMoleculeSpace X)
    (f : NormBlochSpace (StrongDual ℂ X)) :
    blochMoleculePairing X γ f = γ.1 f := by
  dsimp [blochMoleculePairing]

@[simp, grind =] lemma blochMoleculePairing_apply (γ : VectorBlochMoleculeSpace X)
    (f : NormBlochSpace (StrongDual ℂ X)) :
    blochMoleculePairing X γ f = γ.1 f := by
  dsimp [blochMoleculePairing]

/-- Left separation in `Proposition 2.2`: $\widehat{\mathcal{B}}(\mathbb{D}, X^*)$ separates
points of $\mathrm{lin}(\Gamma(\mathbb{D})) \otimes X$. -/
theorem left_separating_blochMoleculePairing (γ : VectorBlochMoleculeSpace X)
    (h : ∀ f : NormBlochSpace (StrongDual ℂ X), blochMoleculePairing X γ f = 0) : γ = 0 :=
  Subtype.ext (ContinuousLinearMap.ext h)

/-- Right separation in `Proposition 2.2`: $\mathrm{lin}(\Gamma(\mathbb{D})) \otimes X$
separates points of $\widehat{\mathcal{B}}(\mathbb{D}, X^*)$. -/
theorem right_separating_blochMoleculePairing (f : NormBlochSpace (StrongDual ℂ X))
    (h : ∀ γ : VectorBlochMoleculeSpace X, blochMoleculePairing X γ f = 0) : f = 0 := by
  refine NormBlochSpace.ext_of_deriv_eq fun z hz ↦ ContinuousLinearMap.ext fun x ↦ ?_
  simpa using h (blochAtomTensorMol hz x)

/-- **Proposition 2.2**:
$\langle \mathrm{lin}(\Gamma(\mathbb{D})) \otimes X, \widehat{\mathcal{B}}(\mathbb{D}, X^*) \rangle$
is a separating dual pair over $\mathbb{C}$. -/
theorem isDualPair_blochMoleculePairing :
    (∀ γ : VectorBlochMoleculeSpace X,
      (∀ f : NormBlochSpace (StrongDual ℂ X), blochMoleculePairing X γ f = 0) → γ = 0) ∧
    (∀ f : NormBlochSpace (StrongDual ℂ X),
      (∀ γ : VectorBlochMoleculeSpace X, blochMoleculePairing X γ f = 0) → f = 0) :=
  ⟨left_separating_blochMoleculePairing X, right_separating_blochMoleculePairing X⟩

/-- **Corollary 2.3**: The linear monomorphism $\Lambda_0 :
\widehat{\mathcal{B}}(\mathbb{D}, X^*) \to (\mathrm{lin}(\Gamma(\mathbb{D})) \otimes X)'$
associating to $f$ the functional $\Lambda_0(f)(\gamma) = \langle \gamma, f \rangle$. -/
noncomputable def associatedMoleculeFunctional :
    NormBlochSpace (StrongDual ℂ X) →ₗ[ℂ] (VectorBlochMoleculeSpace X →ₗ[ℂ] ℂ) :=
  (blochMoleculePairing X).flip

/-- Definitional unfolding of `associatedMoleculeFunctional`. -/
lemma associatedMoleculeFunctional_def :
    associatedMoleculeFunctional X = (blochMoleculePairing X).flip := by
  dsimp [associatedMoleculeFunctional]

@[simp, grind =] lemma associatedMoleculeFunctional_apply
    (f : NormBlochSpace (StrongDual ℂ X)) (γ : VectorBlochMoleculeSpace X) :
    associatedMoleculeFunctional X f γ = γ.1 f := by
  simp [associatedMoleculeFunctional_def]

/-- Injectivity of `associatedMoleculeFunctional` (`Corollary 2.3`). -/
theorem injective_associatedMoleculeFunctional :
    Function.Injective (associatedMoleculeFunctional X) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker] at hf
  exact right_separating_blochMoleculePairing X f fun γ ↦ DFunLike.congr_fun hf γ

end DualPairing

/-! ### 3. Atomic Projective Norm (`Proposition 2.4`) and Counterexample -/

section ProjectiveNorm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The atomic projective norm $\pi(\gamma) = \inf \left\{ \sum_{i=1}^n \frac{|\lambda_i|}{1 -
|z_i|^2} \|x_i\| : \gamma = \sum_{i=1}^n \lambda_i (\gamma_{z_i} \otimes x_i) \right\}$ on
`VectorBlochMoleculeSpace X` (`Proposition 2.4`, line 716). -/
noncomputable def atomicProjectiveNorm (γ : VectorBlochMoleculeSpace X) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X),
    IsMoleculeRep γ lam z x ∧ r = ∑ i : Fin n, (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) * ‖x i‖}

/-- Definitional unfolding of `atomicProjectiveNorm`. -/
lemma atomicProjectiveNorm_def (γ : VectorBlochMoleculeSpace X) :
    atomicProjectiveNorm γ =
      sInf {r : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X),
        IsMoleculeRep γ lam z x ∧ r = ∑ i : Fin n, (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) * ‖x i‖} := by
  dsimp [atomicProjectiveNorm]

private lemma atomicProjectiveNorm_set_nonempty (γ : VectorBlochMoleculeSpace X) :
    {r : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X),
      IsMoleculeRep γ lam z x ∧
        r = ∑ i : Fin n, (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) * ‖x i‖}.Nonempty := by
  obtain ⟨n, lam, z, x, hrep⟩ := exists_fin_rep_VectorBlochMoleculeSpace γ
  exact ⟨_, n, lam, z, x, hrep, rfl⟩

private lemma atomicProjectiveNorm_set_bddBelow (γ : VectorBlochMoleculeSpace X) :
    BddBelow {r : ℝ | ∃ (n : ℕ) (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X),
      IsMoleculeRep γ lam z x ∧
        r = ∑ i : Fin n, (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) * ‖x i‖} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, lam, z, x, _, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (div_nonneg (norm_nonneg _) (one_sub_sq_pos_mol (z i).2).le) (norm_nonneg _)

/-- Nonnegativity of `atomicProjectiveNorm`. -/
lemma atomicProjectiveNorm_nonneg (γ : VectorBlochMoleculeSpace X) :
    0 ≤ atomicProjectiveNorm γ := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_, _, z, _, _, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (div_nonneg (norm_nonneg _) (one_sub_sq_pos_mol (z i).2).le) (norm_nonneg _)

/-- Upper bound on `atomicProjectiveNorm γ` from any finite representation. -/
lemma atomicProjectiveNorm_le_of_rep {γ : VectorBlochMoleculeSpace X} {n : ℕ}
    (lam : Fin n → ℂ) (z : Fin n → ball (0 : ℂ) 1) (x : Fin n → X)
    (hrep : IsMoleculeRep γ lam z x) :
    atomicProjectiveNorm γ ≤ ∑ i : Fin n, (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) * ‖x i‖ :=
  csInf_le (atomicProjectiveNorm_set_bddBelow γ) ⟨n, lam, z, x, hrep, rfl⟩

@[simp] lemma atomicProjectiveNorm_zero :
    atomicProjectiveNorm (0 : VectorBlochMoleculeSpace X) = 0 :=
  le_antisymm
    ((atomicProjectiveNorm_le_of_rep (Fin.elim0 : Fin 0 → ℂ)
      (Fin.elim0 : Fin 0 → ball (0 : ℂ) 1) (Fin.elim0 : Fin 0 → X)
      isMoleculeRep_zero).trans_eq (by simp))
    (atomicProjectiveNorm_nonneg 0)

/-- **Proposition 2.4 (`\label{teo-L}`, valid inequality)**: The dual operator norm on
`VectorBlochMoleculeSpace X` is bounded above by the atomic projective norm:
$\|\gamma\| \le \pi(\gamma)$ (`main.tex` lines 720–727). -/
theorem norm_le_atomicProjectiveNorm (γ : VectorBlochMoleculeSpace X) :
    ‖γ.1‖ ≤ atomicProjectiveNorm γ := by
  refine le_csInf (atomicProjectiveNorm_set_nonempty γ) ?_
  rintro _ ⟨n, lam, z, x, hrep, rfl⟩
  rw [hrep]
  calc
    ‖∑ i : Fin n, lam i • blochAtomTensor (z i).2 (x i)‖
        ≤ ∑ i : Fin n, ‖lam i • blochAtomTensor (z i).2 (x i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) * ‖x i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, norm_blochAtomTensor]; ring

@[simp] theorem atomicProjectiveNorm_blochAtomTensorMol {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (x : X) :
    atomicProjectiveNorm (blochAtomTensorMol hz x) = ‖x‖ / (1 - ‖z‖ ^ 2) := by
  refine le_antisymm ?_ ?_
  · exact (atomicProjectiveNorm_le_of_rep
      (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ ⟨z, hz⟩) (fun _ : Fin 1 ↦ x)
      (isMoleculeRep_blochAtomTensorMol hz x)).trans_eq (by simp [inv_mul_eq_div])
  · calc
      ‖x‖ / (1 - ‖z‖ ^ 2) = ‖(blochAtomTensorMol hz x :
          StrongDual ℂ (NormBlochSpace (StrongDual ℂ X)))‖ := by simp
      _ ≤ atomicProjectiveNorm (blochAtomTensorMol hz x) :=
          norm_le_atomicProjectiveNorm (blochAtomTensorMol hz x)

/-- **Counterexample to Proposition 2.4 (`\label{teo-L}`, `main.tex` lines 708–767)**:
For $X = \mathbb{C}$ and $\gamma = \gamma_0 \otimes 1 - \gamma_{1/8} \otimes 1$, Cauchy's integral
formula on $C(0, 1/2)$ yields $\|\gamma\| \le 16/27$, whereas linear independence of Bloch atoms
forces $\pi(\gamma) \ge 2$, refuting the claimed equality $\|\gamma\| = \pi(\gamma)$. -/
theorem exists_norm_lt_atomicProjectiveNorm :
    ∃ γ : VectorBlochMoleculeSpace ℂ, ‖γ.1‖ < atomicProjectiveNorm γ := by
  have hz₀ : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz₁ : (1 / 8 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  let γ : VectorBlochMoleculeSpace ℂ :=
    blochAtomTensorMol hz₀ (1 : ℂ) - blochAtomTensorMol hz₁ (1 : ℂ)
  refine ⟨γ, ?_⟩
  have hnorm_le : ‖γ.1‖ ≤ 16 / 27 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_
    have hci := circleIntegral_sub_inv_diff_le (R := 1 / 8) (r := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) f
      (w₁ := 0) (w₂ := 1 / 8)
      (by rw [mem_closedBall_zero_iff]; norm_num)
      (by rw [mem_closedBall_zero_iff]; norm_num) (1 : ℂ)
    have hγf : ‖γ.1 f‖ = ‖deriv f 0 1 - deriv f (1 / 8) 1‖ := rfl
    rw [hγf]
    have hdist : ‖(0 : ℂ) - 1 / 8‖ = 1 / 8 := by norm_num
    rw [hdist, norm_one, mul_one] at hci
    exact hci.trans_eq (by ring)
  have hproj_ge : (2 : ℝ) ≤ atomicProjectiveNorm γ := by
    classical
    refine le_csInf (atomicProjectiveNorm_set_nonempty γ) ?_
    rintro _ ⟨n, lam, z, x, hrep, rfl⟩
    let w₀ : ball (0 : ℂ) 1 := ⟨0, hz₀⟩
    let w₁ : ball (0 : ℂ) 1 := ⟨1 / 8, hz₁⟩
    have hw_ne : w₀ ≠ w₁ := fun h ↦ by
      have h0 : (0 : ℂ) = 1 / 8 := congrArg Subtype.val h
      norm_num at h0
    let F₀ : Finset (Fin n) := Finset.univ.filter (fun i ↦ z i = w₀)
    let F₁ : Finset (Fin n) := Finset.univ.filter (fun i ↦ z i = w₁)
    have hdisj : Disjoint F₀ F₁ :=
      Finset.disjoint_filter.mpr fun i _ h0 h1 ↦ hw_ne (h0.symm.trans h1)
    let m : ℕ := n + 2
    let lam' : Fin m → ℂ := Fin.addCases lam (fun j : Fin 2 ↦ if j = 0 then -1 else 1)
    let z' : Fin m → ball (0 : ℂ) 1 := Fin.addCases z (fun j : Fin 2 ↦ if j = 0 then w₀ else w₁)
    let x' : Fin m → ℂ := Fin.addCases x (fun _ : Fin 2 ↦ (1 : ℂ))
    have hzero' : (∑ i : Fin m, lam' i • blochAtomTensor (z' i).2 (x' i)) = 0 := by
      dsimp only [m, lam', z', x']
      rw [Fin.sum_univ_add, Fin.sum_univ_two]
      simp only [Fin.addCases_left, Fin.addCases_right, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0)]
      rw [← hrep]
      ext g
      have hγg : γ.1 g = blochAtomTensor hz₀ 1 g - blochAtomTensor hz₁ 1 g := rfl
      simp only [add_apply, smul_apply, zero_apply, hγg, smul_eq_mul]
      ring
    have hfib₀ := sum_filter_smul_eq_of_isMoleculeRep_eq_zero lam' z' x' hzero' w₀
    have hfib₁ := sum_filter_smul_eq_of_isMoleculeRep_eq_zero lam' z' x' hzero' w₁
    have hsum₀ : (∑ i ∈ F₀, lam i * x i) = 1 := by
      dsimp only [m, lam', z', x'] at hfib₀
      rw [Finset.sum_filter, Fin.sum_univ_add, Fin.sum_univ_two] at hfib₀
      simp only [Fin.addCases_left, Fin.addCases_right, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, ← Finset.sum_filter] at hfib₀
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw_ne.symm] at hfib₀
      linear_combination hfib₀
    have hsum₁ : (∑ i ∈ F₁, lam i * x i) = -1 := by
      dsimp only [m, lam', z', x'] at hfib₁
      rw [Finset.sum_filter, Fin.sum_univ_add, Fin.sum_univ_two] at hfib₁
      simp only [Fin.addCases_left, Fin.addCases_right, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, ← Finset.sum_filter] at hfib₁
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw_ne] at hfib₁
      linear_combination hfib₁
    have hge₀ : (1 : ℝ) ≤ ∑ i ∈ F₀, (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) * ‖x i‖ := by
      calc
        (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖∑ i ∈ F₀, lam i * x i‖ := by rw [hsum₀]
        _ ≤ ∑ i ∈ F₀, ‖lam i * x i‖ := norm_sum_le _ _
        _ = ∑ i ∈ F₀, (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) * ‖x i‖ := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hzi : (z i : ℂ) = 0 := congrArg Subtype.val (Finset.mem_filter.mp hi).2
              rw [hzi, norm_zero, norm_mul]; ring
    have hge₁ : (1 : ℝ) ≤ ∑ i ∈ F₁, (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) * ‖x i‖ := by
      calc
        (1 : ℝ) = ‖(-1 : ℂ)‖ := by simp
        _ = ‖∑ i ∈ F₁, lam i * x i‖ := by rw [hsum₁]
        _ ≤ ∑ i ∈ F₁, ‖lam i * x i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ F₁, (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) * ‖x i‖ := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hzi : (z i : ℂ) = 1 / 8 := congrArg Subtype.val (Finset.mem_filter.mp hi).2
              rw [hzi, norm_mul]
              have h18 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
              rw [h18]
              have hc : (1 : ℝ) ≤ 1 / (1 - (1 / 8 : ℝ) ^ 2) := by norm_num
              calc
                ‖lam i‖ * ‖x i‖ = 1 * (‖lam i‖ * ‖x i‖) := (one_mul _).symm
                _ ≤ (1 / (1 - (1 / 8 : ℝ) ^ 2)) * (‖lam i‖ * ‖x i‖) :=
                      mul_le_mul_of_nonneg_right hc (by positivity)
                _ = ‖lam i‖ / (1 - (1 / 8 : ℝ) ^ 2) * ‖x i‖ := by ring
    have hsub_le : (∑ i ∈ F₀ ∪ F₁, (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) * ‖x i‖) ≤
        ∑ i : Fin n, (‖lam i‖ / (1 - ‖(z i : ℂ)‖ ^ 2)) * ‖x i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
        mul_nonneg (div_nonneg (norm_nonneg _) (one_sub_sq_pos_mol (z i).2).le) (norm_nonneg _)
    rw [Finset.sum_union hdisj] at hsub_le
    linarith
  linarith

end ProjectiveNorm

end Papers.arxiv_2308_03491
