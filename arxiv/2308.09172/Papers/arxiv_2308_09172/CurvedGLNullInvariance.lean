module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stepien, Krzysztof Pomorski,
   "Bogomolny approach in description of superconducting structures", arXiv:2308.09172 (v1),
   https://arxiv.org/abs/2308.09172v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09172.CurvedGLPartials

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# General $C^2$ Null-Lagrangians and Variational Additivity in Curved GL Theory

Formalization of Section 5 of Stępień & Pomorski (`arXiv:2308.09172v1`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `multiEulerLagrange2D_add`: pointwise additivity of the 4-field 2D Euler–Lagrange operator.
2. `complexPartialFst`, `complexPartialSnd`, and `multiEulerLagrange2D_divergentInvariantGL_eq_zero`
   / `_of_contDiff` / `_poly_witness`: general $C^2$ Euler–Lagrange annihilation for the
   complex-differentiable divergent invariant `dR₂/dφ + dR₃/dz`.
3. `multiEulerLagrange2D_gaugeTopInvariant1_eq_zero`,
   `multiEulerLagrange2D_gaugeTopInvariant1Swapped_eq_zero`, their `ContDiffAt ℂ 2` bridges, and
   sharpness counterexamples showing nonzero Euler–Lagrange variation whenever `λ ≠ -1`
   (respectively `λ ≠ 1`) for non-constant `R₁`.
-/

public section

open Filter
open scoped ContDiff Topology

namespace Papers.arxiv_2308_09172

private lemma hasDerivAt_sq {𝕜 : Type*} [NontriviallyNormedField 𝕜] (x : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x

private lemma diff_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1 :=
  hf.comp p.1 ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const p.2))

private lemma diff_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun y ↦ f (p.1, y)) p.2 :=
  hf.comp p.2 ((differentiableAt_const p.1).prodMk (differentiableAt_id (𝕜 := ℝ)))

private lemma deriv_linear_const_add (a b x : ℂ) : deriv (fun w : ℂ ↦ a * w + b) x = a := by
  have h : deriv (fun w : ℂ ↦ a * w + b) x = a * 1 :=
    (((hasDerivAt_id x).const_mul a).add_const b).deriv
  simp [h]

private lemma hasDerivAt_ofReal_comp {g : ℝ → ℝ} {dg : ℝ} {t : ℝ} (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s ↦ (g s : ℂ)) (dg : ℂ) t := by
  simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hg

private lemma hasDerivAt_complex2_fst {G : ℂ → ℂ → ℂ} {w₀ w₁ : ℂ}
    (hG : DifferentiableAt ℂ (Function.uncurry G) (w₀, w₁)) :
    HasDerivAt (fun w ↦ G w w₁) (deriv (fun w ↦ G w w₁) w₀) w₀ :=
  have h : DifferentiableAt ℂ (Function.uncurry G ∘ fun w : ℂ ↦ (w, w₁)) w₀ :=
    hG.comp w₀ ((differentiableAt_id (𝕜 := ℂ)).prodMk (differentiableAt_const w₁))
  (show DifferentiableAt ℂ (fun w ↦ G w w₁) w₀ from h).hasDerivAt

private lemma hasDerivAt_complex2_snd {G : ℂ → ℂ → ℂ} {w₀ w₁ : ℂ}
    (hG : DifferentiableAt ℂ (Function.uncurry G) (w₀, w₁)) :
    HasDerivAt (fun w ↦ G w₀ w) (deriv (fun w ↦ G w₀ w) w₁) w₁ :=
  have h : DifferentiableAt ℂ (Function.uncurry G ∘ fun w : ℂ ↦ (w₀, w)) w₁ :=
    hG.comp w₁ ((differentiableAt_const w₀).prodMk (differentiableAt_id (𝕜 := ℂ)))
  (show DifferentiableAt ℂ (fun w ↦ G w₀ w) w₁ from h).hasDerivAt

/-- Pointwise additivity of `multiEulerLagrange2D` under slice differentiability at `p`. -/
theorem multiEulerLagrange2D_add
    {L₁ L₂ : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ}
    {o ob ap az : ℝ × ℝ → ℂ} {i : Fin 4} {p : ℝ × ℝ}
    (hu₁ : DifferentiableAt ℂ (fun w ↦ L₁ p (Function.update (fieldTuple4 o ob ap az p) i w)
      (fieldPhiTuple4 o ob ap az p) (fieldZTuple4 o ob ap az p)) (fieldTuple4 o ob ap az p i))
    (hu₂ : DifferentiableAt ℂ (fun w ↦ L₂ p (Function.update (fieldTuple4 o ob ap az p) i w)
      (fieldPhiTuple4 o ob ap az p) (fieldZTuple4 o ob ap az p)) (fieldTuple4 o ob ap az p i))
    (hp₁ : ∀ᶠ x in 𝓝 p.1, DifferentiableAt ℂ (fun w ↦ L₁ (x, p.2) (fieldTuple4 o ob ap az
      (x, p.2)) (Function.update (fieldPhiTuple4 o ob ap az (x, p.2)) i w)
      (fieldZTuple4 o ob ap az (x, p.2))) (fieldPhiTuple4 o ob ap az (x, p.2) i))
    (hp₂ : ∀ᶠ x in 𝓝 p.1, DifferentiableAt ℂ (fun w ↦ L₂ (x, p.2) (fieldTuple4 o ob ap az
      (x, p.2)) (Function.update (fieldPhiTuple4 o ob ap az (x, p.2)) i w)
      (fieldZTuple4 o ob ap az (x, p.2))) (fieldPhiTuple4 o ob ap az (x, p.2) i))
    (hz₁ : ∀ᶠ y in 𝓝 p.2, DifferentiableAt ℂ (fun w ↦ L₁ (p.1, y) (fieldTuple4 o ob ap az
      (p.1, y)) (fieldPhiTuple4 o ob ap az (p.1, y)) (Function.update
      (fieldZTuple4 o ob ap az (p.1, y)) i w)) (fieldZTuple4 o ob ap az (p.1, y) i))
    (hz₂ : ∀ᶠ y in 𝓝 p.2, DifferentiableAt ℂ (fun w ↦ L₂ (p.1, y) (fieldTuple4 o ob ap az
      (p.1, y)) (fieldPhiTuple4 o ob ap az (p.1, y)) (Function.update
      (fieldZTuple4 o ob ap az (p.1, y)) i w)) (fieldZTuple4 o ob ap az (p.1, y) i))
    (hdp₁ : DifferentiableAt ℝ (fun x ↦ multiJetPartialPhi L₁ (x, p.2) (fieldTuple4 o ob ap az
      (x, p.2)) (fieldPhiTuple4 o ob ap az (x, p.2)) (fieldZTuple4 o ob ap az (x, p.2)) i) p.1)
    (hdp₂ : DifferentiableAt ℝ (fun x ↦ multiJetPartialPhi L₂ (x, p.2) (fieldTuple4 o ob ap az
      (x, p.2)) (fieldPhiTuple4 o ob ap az (x, p.2)) (fieldZTuple4 o ob ap az (x, p.2)) i) p.1)
    (hdz₁ : DifferentiableAt ℝ (fun y ↦ multiJetPartialZ L₁ (p.1, y) (fieldTuple4 o ob ap az
      (p.1, y)) (fieldPhiTuple4 o ob ap az (p.1, y)) (fieldZTuple4 o ob ap az (p.1, y)) i) p.2)
    (hdz₂ : DifferentiableAt ℝ (fun y ↦ multiJetPartialZ L₂ (p.1, y) (fieldTuple4 o ob ap az
      (p.1, y)) (fieldPhiTuple4 o ob ap az (p.1, y)) (fieldZTuple4 o ob ap az (p.1, y)) i) p.2) :
    multiEulerLagrange2D (fun q u uPhi uZ ↦ L₁ q u uPhi uZ + L₂ q u uPhi uZ) o ob ap az i p =
      multiEulerLagrange2D L₁ o ob ap az i p + multiEulerLagrange2D L₂ o ob ap az i p := by
  have hU : multiJetPartialU (fun q u uPhi uZ ↦ L₁ q u uPhi uZ + L₂ q u uPhi uZ) p
      (fieldTuple4 o ob ap az p) (fieldPhiTuple4 o ob ap az p) (fieldZTuple4 o ob ap az p) i =
      multiJetPartialU L₁ p (fieldTuple4 o ob ap az p) (fieldPhiTuple4 o ob ap az p)
        (fieldZTuple4 o ob ap az p) i +
      multiJetPartialU L₂ p (fieldTuple4 o ob ap az p) (fieldPhiTuple4 o ob ap az p)
        (fieldZTuple4 o ob ap az p) i := by
    rw [multiJetPartialU_def, multiJetPartialU_def, multiJetPartialU_def]
    exact deriv_fun_add hu₁ hu₂
  have hp_ev : (fun x ↦ multiJetPartialPhi (fun q u uPhi uZ ↦ L₁ q u uPhi uZ + L₂ q u uPhi uZ)
      (x, p.2) (fieldTuple4 o ob ap az (x, p.2)) (fieldPhiTuple4 o ob ap az (x, p.2))
      (fieldZTuple4 o ob ap az (x, p.2)) i) =ᶠ[𝓝 p.1] fun x ↦
      multiJetPartialPhi L₁ (x, p.2) (fieldTuple4 o ob ap az (x, p.2))
        (fieldPhiTuple4 o ob ap az (x, p.2)) (fieldZTuple4 o ob ap az (x, p.2)) i +
      multiJetPartialPhi L₂ (x, p.2) (fieldTuple4 o ob ap az (x, p.2))
        (fieldPhiTuple4 o ob ap az (x, p.2)) (fieldZTuple4 o ob ap az (x, p.2)) i := by
    filter_upwards [hp₁, hp₂] with x hx₁ hx₂
    rw [multiJetPartialPhi_def, multiJetPartialPhi_def, multiJetPartialPhi_def]
    exact deriv_fun_add hx₁ hx₂
  have hz_ev : (fun y ↦ multiJetPartialZ (fun q u uPhi uZ ↦ L₁ q u uPhi uZ + L₂ q u uPhi uZ)
      (p.1, y) (fieldTuple4 o ob ap az (p.1, y)) (fieldPhiTuple4 o ob ap az (p.1, y))
      (fieldZTuple4 o ob ap az (p.1, y)) i) =ᶠ[𝓝 p.2] fun y ↦
      multiJetPartialZ L₁ (p.1, y) (fieldTuple4 o ob ap az (p.1, y))
        (fieldPhiTuple4 o ob ap az (p.1, y)) (fieldZTuple4 o ob ap az (p.1, y)) i +
      multiJetPartialZ L₂ (p.1, y) (fieldTuple4 o ob ap az (p.1, y))
        (fieldPhiTuple4 o ob ap az (p.1, y)) (fieldZTuple4 o ob ap az (p.1, y)) i := by
    filter_upwards [hz₁, hz₂] with y hy₁ hy₂
    rw [multiJetPartialZ_def, multiJetPartialZ_def, multiJetPartialZ_def]
    exact deriv_fun_add hy₁ hy₂
  rw [multiEulerLagrange2D_def, multiEulerLagrange2D_def, multiEulerLagrange2D_def, hU,
    partialPhi_def, partialPhi_def, partialPhi_def, hp_ev.deriv_eq, deriv_fun_add hdp₁ hdp₂,
    partialZ_def, partialZ_def, partialZ_def, hz_ev.deriv_eq, deriv_fun_add hdz₁ hdz₂]; ring

/-- Complex first partial derivative `∂R/∂w` of `R : ℂ × ℂ → ℂ`. -/
noncomputable def complexPartialFst (R : ℂ × ℂ → ℂ) (w wBar : ℂ) : ℂ :=
  deriv (fun z ↦ R (z, wBar)) w
theorem complexPartialFst_def (R : ℂ × ℂ → ℂ) (w wBar : ℂ) :
    complexPartialFst R w wBar = deriv (fun z ↦ R (z, wBar)) w := by
  unfold complexPartialFst; rfl
@[simp] theorem complexPartialFst_apply (R : ℂ × ℂ → ℂ) (w wBar : ℂ) :
    complexPartialFst R w wBar = deriv (fun z ↦ R (z, wBar)) w :=
  complexPartialFst_def R w wBar

/-- Complex second partial derivative `∂R/∂w*` of `R : ℂ × ℂ → ℂ`. -/
noncomputable def complexPartialSnd (R : ℂ × ℂ → ℂ) (w wBar : ℂ) : ℂ :=
  deriv (fun z ↦ R (w, z)) wBar
theorem complexPartialSnd_def (R : ℂ × ℂ → ℂ) (w wBar : ℂ) :
    complexPartialSnd R w wBar = deriv (fun z ↦ R (w, z)) wBar := by
  unfold complexPartialSnd; rfl
@[simp] theorem complexPartialSnd_apply (R : ℂ × ℂ → ℂ) (w wBar : ℂ) :
    complexPartialSnd R w wBar = deriv (fun z ↦ R (w, z)) wBar :=
  complexPartialSnd_def R w wBar

private lemma hasDerivAt_comp_complex₂ {G : ℂ → ℂ → ℂ} {f g : ℝ → ℂ} {t : ℝ}
    (hG : DifferentiableAt ℂ (Function.uncurry G) (f t, g t))
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    HasDerivAt (fun s ↦ G (f s) (g s))
      (deriv (fun z ↦ G z (g t)) (f t) * deriv f t +
        deriv (fun z ↦ G (f t) z) (g t) * deriv g t) t := by
  set L := fderiv ℂ (Function.uncurry G) (f t, g t)
  have h1' : L (1, 0) = deriv (fun z ↦ G z (g t)) (f t) := by
    simpa [Function.comp_def] using (hG.hasFDerivAt.comp_hasDerivAt (f t)
      ((hasDerivAt_id (f t)).prodMk (hasDerivAt_const (f t) (g t)))).deriv.symm
  have h2' : L (0, 1) = deriv (fun z ↦ G (f t) z) (g t) := by
    simpa [Function.comp_def] using (hG.hasFDerivAt.comp_hasDerivAt (g t)
      ((hasDerivAt_const (g t) (f t)).prodMk (hasDerivAt_id (g t)))).deriv.symm
  have hR := (hG.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    (hf.hasDerivAt.prodMk hg.hasDerivAt)
  have hLeval : (L.restrictScalars ℝ) (deriv f t, deriv g t) =
      deriv (fun z ↦ G z (g t)) (f t) * deriv f t +
        deriv (fun z ↦ G (f t) z) (g t) * deriv g t := by
    have hsplit : (deriv f t, deriv g t) = deriv f t • (1, 0) + deriv g t • (0, 1) := by
      ext <;> simp
    change L (deriv f t, deriv g t) = _
    rw [hsplit, map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul, h1', h2']; ring
  rw [← hLeval]; exact hR

private lemma clairaut_complex_contDiffAt {R : ℂ × ℂ → ℂ} {w₀ wBar₀ : ℂ}
    (hR : ContDiffAt ℂ 2 R (w₀, wBar₀)) :
    DifferentiableAt ℂ (Function.uncurry (complexPartialFst R)) (w₀, wBar₀) ∧
    DifferentiableAt ℂ (Function.uncurry (complexPartialSnd R)) (w₀, wBar₀) ∧
    deriv (fun z ↦ complexPartialFst R w₀ z) wBar₀ =
      deriv (fun z ↦ complexPartialSnd R z wBar₀) w₀ := by
  have hsymm := hR.isSymmSndFDerivAt (by simp)
  have hcd1 : ContDiffAt ℂ 1 (fderiv ℂ R) (w₀, wBar₀) := hR.fderiv_right (m := 1) le_rfl
  have hdf := (hcd1.differentiableAt one_ne_zero).hasFDerivAt
  have hev : ∀ᶠ q in 𝓝 (w₀, wBar₀), ContDiffAt ℂ 2 R q := hR.eventually (by simp)
  have hf_ev : (fun q : ℂ × ℂ ↦ complexPartialFst R q.1 q.2) =ᶠ[𝓝 (w₀, wBar₀)]
      fun q ↦ fderiv ℂ R q (1, 0) := by
    filter_upwards [hev] with q hq; rw [complexPartialFst_def]
    exact ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  have hs_ev : (fun q : ℂ × ℂ ↦ complexPartialSnd R q.1 q.2) =ᶠ[𝓝 (w₀, wBar₀)]
      fun q ↦ fderiv ℂ R q (0, 1) := by
    filter_upwards [hev] with q hq; rw [complexPartialSnd_def]
    exact ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
  refine ⟨((hcd1.clm_apply contDiffAt_const).congr_of_eventuallyEq hf_ev).differentiableAt
    one_ne_zero, ((hcd1.clm_apply contDiffAt_const).congr_of_eventuallyEq hs_ev).differentiableAt
    one_ne_zero, ?_⟩
  have hf_sl : (fun z ↦ complexPartialFst R w₀ z) =ᶠ[𝓝 wBar₀]
      fun z ↦ fderiv ℂ R (w₀, z) (1, 0) :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hf_ev
  have hs_sl : (fun z ↦ complexPartialSnd R z wBar₀) =ᶠ[𝓝 w₀]
      fun z ↦ fderiv ℂ R (z, wBar₀) (0, 1) :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hs_ev
  have hfeq : deriv (fun z ↦ fderiv ℂ R (w₀, z) (1, 0)) wBar₀ =
      fderiv ℂ (fderiv ℂ R) (w₀, wBar₀) (0, 1) (1, 0) := by
    have hd := ((hdf.clm_apply (hasFDerivAt_const ((1 : ℂ), (0 : ℂ)) (w₀, wBar₀))).comp_hasDerivAt
      wBar₀ ((hasDerivAt_const wBar₀ w₀).prodMk (hasDerivAt_id wBar₀))).deriv
    simpa [Function.comp_def] using hd
  have hseq : deriv (fun z ↦ fderiv ℂ R (z, wBar₀) (0, 1)) w₀ =
      fderiv ℂ (fderiv ℂ R) (w₀, wBar₀) (1, 0) (0, 1) := by
    have hd := ((hdf.clm_apply (hasFDerivAt_const ((0 : ℂ), (1 : ℂ)) (w₀, wBar₀))).comp_hasDerivAt
      w₀ ((hasDerivAt_id w₀).prodMk (hasDerivAt_const w₀ wBar₀))).deriv
    simpa [Function.comp_def] using hd
  rw [hf_sl.deriv_eq, hfeq, hs_sl.deriv_eq, hseq]; exact hsymm.eq (0, 1) (1, 0)

private lemma multiJetPartialPhi_divergentInvariantGL (R2O R2OB R3O R3OB : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) (i : Fin 4) :
    multiJetPartialPhi (fun _ u uPhi uZ ↦ divergentInvariantGL R2O R2OB R3O R3OB u uPhi uZ)
        q u uPhi uZ i =
      if i = 0 then R2O (u 0) (u 1) else if i = 1 then R2OB (u 0) (u 1) else 0 := by
  rw [multiJetPartialPhi_def]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.isValue, one_ne_zero]
  · rw [show (fun w ↦ divergentInvariantGL R2O R2OB R3O R3OB u (Function.update uPhi 0 w) uZ) =
      fun w ↦ R2O (u 0) (u 1) * w + (R2OB (u 0) (u 1) * uPhi 1 + R3O (u 0) (u 1) * uZ 0 +
        R3OB (u 0) (u 1) * uZ 1) from by ext w; simp; ring, deriv_linear_const_add]
  · rw [show (fun w ↦ divergentInvariantGL R2O R2OB R3O R3OB u (Function.update uPhi 1 w) uZ) =
      fun w ↦ R2OB (u 0) (u 1) * w + (R2O (u 0) (u 1) * uPhi 0 + R3O (u 0) (u 1) * uZ 0 +
        R3OB (u 0) (u 1) * uZ 1) from by ext w; simp; ring, deriv_linear_const_add]
  · simp [divergentInvariantGL_apply]
  · simp [divergentInvariantGL_apply]

private lemma multiJetPartialZ_divergentInvariantGL (R2O R2OB R3O R3OB : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) (i : Fin 4) :
    multiJetPartialZ (fun _ u uPhi uZ ↦ divergentInvariantGL R2O R2OB R3O R3OB u uPhi uZ)
        q u uPhi uZ i =
      if i = 0 then R3O (u 0) (u 1) else if i = 1 then R3OB (u 0) (u 1) else 0 := by
  rw [multiJetPartialZ_def]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.isValue, one_ne_zero]
  · rw [show (fun w ↦ divergentInvariantGL R2O R2OB R3O R3OB u uPhi (Function.update uZ 0 w)) =
      fun w ↦ R3O (u 0) (u 1) * w + (R2O (u 0) (u 1) * uPhi 0 + R2OB (u 0) (u 1) * uPhi 1 +
        R3OB (u 0) (u 1) * uZ 1) from by ext w; simp; ring, deriv_linear_const_add]
  · rw [show (fun w ↦ divergentInvariantGL R2O R2OB R3O R3OB u uPhi (Function.update uZ 1 w)) =
      fun w ↦ R3OB (u 0) (u 1) * w + (R2O (u 0) (u 1) * uPhi 0 + R2OB (u 0) (u 1) * uPhi 1 +
        R3O (u 0) (u 1) * uZ 0) from by ext w; simp; ring, deriv_linear_const_add]
  · simp [divergentInvariantGL_apply]
  · simp [divergentInvariantGL_apply]

/-- General $C^2$ Euler–Lagrange annihilation of `divergentInvariantGL` along `ℝ`-differentiable
`ω, ω*` (`A_φ, A_z` do not enter `divergentInvariantGL`). -/
theorem multiEulerLagrange2D_divergentInvariantGL_eq_zero
    {R2O R2OB R3O R3OB : ℂ → ℂ → ℂ} {omega omegaBar APhi AZ : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hR2O : DifferentiableAt ℂ (Function.uncurry R2O) (omega p, omegaBar p))
    (hR2OB : DifferentiableAt ℂ (Function.uncurry R2OB) (omega p, omegaBar p))
    (hR3O : DifferentiableAt ℂ (Function.uncurry R3O) (omega p, omegaBar p))
    (hR3OB : DifferentiableAt ℂ (Function.uncurry R3OB) (omega p, omegaBar p))
    (hclair2 : deriv (fun z ↦ R2O (omega p) z) (omegaBar p) =
      deriv (fun z ↦ R2OB z (omegaBar p)) (omega p))
    (hclair3 : deriv (fun z ↦ R3O (omega p) z) (omegaBar p) =
      deriv (fun z ↦ R3OB z (omegaBar p)) (omega p))
    (homega : DifferentiableAt ℝ omega p) (homegaBar : DifferentiableAt ℝ omegaBar p)
    (i : Fin 4) :
    multiEulerLagrange2D (fun _ u uPhi uZ ↦ divergentInvariantGL R2O R2OB R3O R3OB u uPhi uZ)
      omega omegaBar APhi AZ i p = 0 := by
  rw [multiEulerLagrange2D_def]
  simp only [multiJetPartialPhi_divergentInvariantGL, multiJetPartialZ_divergentInvariantGL,
    fieldTuple4_zero, fieldTuple4_one]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero]
  · have hU := (((((hasDerivAt_complex2_fst hR2O).mul_const (partialPhi omega p)).fun_add
      ((hasDerivAt_complex2_fst hR2OB).mul_const (partialPhi omegaBar p))).fun_add
      ((hasDerivAt_complex2_fst hR3O).mul_const (partialZ omega p))).fun_add
      ((hasDerivAt_complex2_fst hR3OB).mul_const (partialZ omegaBar p))).deriv
    have hfn : (fun w ↦ divergentInvariantGL R2O R2OB R3O R3OB (Function.update (fieldTuple4
        omega omegaBar APhi AZ p) 0 w) (fieldPhiTuple4 omega omegaBar APhi AZ p)
        (fieldZTuple4 omega omegaBar APhi AZ p)) = fun w ↦ R2O w (omegaBar p) *
        partialPhi omega p + R2OB w (omegaBar p) * partialPhi omegaBar p + R3O w (omegaBar p) *
        partialZ omega p + R3OB w (omegaBar p) * partialZ omegaBar p := by ext w; simp
    have hR2Phi : partialPhi (fun q ↦ R2O (omega q) (omegaBar q)) p =
        deriv (fun z ↦ R2O z (omegaBar p)) (omega p) * partialPhi omega p +
          deriv (fun z ↦ R2O (omega p) z) (omegaBar p) * partialPhi omegaBar p := by
      rw [partialPhi_def, partialPhi_def, partialPhi_def]
      exact (hasDerivAt_comp_complex₂ hR2O (diff_fst homega) (diff_fst homegaBar)).deriv
    have hR3Z : partialZ (fun q ↦ R3O (omega q) (omegaBar q)) p =
        deriv (fun z ↦ R3O z (omegaBar p)) (omega p) * partialZ omega p +
          deriv (fun z ↦ R3O (omega p) z) (omegaBar p) * partialZ omegaBar p := by
      rw [partialZ_def, partialZ_def, partialZ_def]
      exact (hasDerivAt_comp_complex₂ hR3O (diff_snd homega) (diff_snd homegaBar)).deriv
    rw [multiJetPartialU_def, fieldTuple4_zero, hfn, hU, hR2Phi, hR3Z, hclair2, hclair3]; ring
  · have hU := (((((hasDerivAt_complex2_snd hR2O).mul_const (partialPhi omega p)).fun_add
      ((hasDerivAt_complex2_snd hR2OB).mul_const (partialPhi omegaBar p))).fun_add
      ((hasDerivAt_complex2_snd hR3O).mul_const (partialZ omega p))).fun_add
      ((hasDerivAt_complex2_snd hR3OB).mul_const (partialZ omegaBar p))).deriv
    have hfn : (fun w ↦ divergentInvariantGL R2O R2OB R3O R3OB (Function.update (fieldTuple4
        omega omegaBar APhi AZ p) 1 w) (fieldPhiTuple4 omega omegaBar APhi AZ p)
        (fieldZTuple4 omega omegaBar APhi AZ p)) = fun w ↦ R2O (omega p) w *
        partialPhi omega p + R2OB (omega p) w * partialPhi omegaBar p + R3O (omega p) w *
        partialZ omega p + R3OB (omega p) w * partialZ omegaBar p := by ext w; simp
    have hR2Phi : partialPhi (fun q ↦ R2OB (omega q) (omegaBar q)) p =
        deriv (fun z ↦ R2OB z (omegaBar p)) (omega p) * partialPhi omega p +
          deriv (fun z ↦ R2OB (omega p) z) (omegaBar p) * partialPhi omegaBar p := by
      rw [partialPhi_def, partialPhi_def, partialPhi_def]
      exact (hasDerivAt_comp_complex₂ hR2OB (diff_fst homega) (diff_fst homegaBar)).deriv
    have hR3Z : partialZ (fun q ↦ R3OB (omega q) (omegaBar q)) p =
        deriv (fun z ↦ R3OB z (omegaBar p)) (omega p) * partialZ omega p +
          deriv (fun z ↦ R3OB (omega p) z) (omegaBar p) * partialZ omegaBar p := by
      rw [partialZ_def, partialZ_def, partialZ_def]
      exact (hasDerivAt_comp_complex₂ hR3OB (diff_snd homega) (diff_snd homegaBar)).deriv
    rw [multiJetPartialU_def, fieldTuple4_one, hfn, hU, hR2Phi, hR3Z, hclair2, hclair3]; ring
  · rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, multiJetPartialU_def]
    simp [divergentInvariantGL_apply, partialPhi_def, partialZ_def]
  · rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, multiJetPartialU_def]
    simp [divergentInvariantGL_apply, partialPhi_def, partialZ_def]

/-- `ContDiffAt ℂ 2` bridge for `multiEulerLagrange2D_divergentInvariantGL_eq_zero`. -/
theorem multiEulerLagrange2D_divergentInvariantGL_of_contDiff
    {R2 R3 : ℂ × ℂ → ℂ} {omega omegaBar APhi AZ : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hR2 : ContDiffAt ℂ 2 R2 (omega p, omegaBar p))
    (hR3 : ContDiffAt ℂ 2 R3 (omega p, omegaBar p))
    (homega : ContDiffAt ℝ 1 omega p) (homegaBar : ContDiffAt ℝ 1 omegaBar p) (i : Fin 4) :
    multiEulerLagrange2D
      (fun _ u uPhi uZ ↦ divergentInvariantGL (complexPartialFst R2) (complexPartialSnd R2)
        (complexPartialFst R3) (complexPartialSnd R3) u uPhi uZ)
      omega omegaBar APhi AZ i p = 0 := by
  have c2 := clairaut_complex_contDiffAt hR2; have c3 := clairaut_complex_contDiffAt hR3
  exact multiEulerLagrange2D_divergentInvariantGL_eq_zero c2.1 c2.2.1 c3.1 c3.2.1 c2.2.2 c3.2.2
    (homega.differentiableAt one_ne_zero) (homegaBar.differentiableAt one_ne_zero) i

/-- Non-constant polynomial witness: `R₂(w, w*) = w² w*`, `R₃(w, w*) = w (w*)²`. -/
theorem multiEulerLagrange2D_divergentInvariantGL_poly_witness
    {omega omegaBar APhi AZ : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (homega : ContDiffAt ℝ 1 omega p) (homegaBar : ContDiffAt ℝ 1 omegaBar p) (i : Fin 4) :
    multiEulerLagrange2D
      (fun _ u uPhi uZ ↦ divergentInvariantGL (fun w wBar ↦ 2 * w * wBar) (fun w _ ↦ w ^ 2)
        (fun _ wBar ↦ wBar ^ 2) (fun w wBar ↦ 2 * w * wBar) u uPhi uZ)
      omega omegaBar APhi AZ i p = 0 := by
  refine multiEulerLagrange2D_divergentInvariantGL_eq_zero ?_ ?_ ?_ ?_ ?_ ?_
    (homega.differentiableAt one_ne_zero) (homegaBar.differentiableAt one_ne_zero) i
  · exact ((contDiff_const.mul contDiff_fst).mul contDiff_snd).contDiffAt.differentiableAt
      one_ne_zero
  · exact (contDiff_fst.pow 2).contDiffAt.differentiableAt one_ne_zero
  · exact (contDiff_snd.pow 2).contDiffAt.differentiableAt one_ne_zero
  · exact ((contDiff_const.mul contDiff_fst).mul contDiff_snd).contDiffAt.differentiableAt
      one_ne_zero
  · have h1 := ((hasDerivAt_id (omegaBar p)).const_mul (2 * omega p)).deriv
    have h2 := (hasDerivAt_sq (omega p)).deriv
    simp only [id_eq] at h1; rw [h1, h2]; ring
  · have h1 := (hasDerivAt_sq (omegaBar p)).deriv
    have h2 := (((hasDerivAt_id (omega p)).const_mul (2 : ℂ)).mul_const (omegaBar p)).deriv
    simp only [id_eq] at h2; rw [h1, h2]; ring

private lemma hasDerivAt_R1_comp_real {R1 : ℂ → ℂ} {d : ℂ} {f g : ℝ → ℂ} {t : ℝ}
    (hR1 : HasDerivAt R1 d (f t * g t))
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    HasDerivAt (fun s ↦ R1 (f s * g s)) (d * (deriv f t * g t + f t * deriv g t)) t := by
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using
    (hR1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hf.hasDerivAt.fun_mul hg.hasDerivAt)

private lemma contDiffAt_partialFst_partialSnd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 1 (partialFst f) p ∧ ContDiffAt ℝ 1 (partialSnd f) p := by
  have hp : partialFst f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q (1, 0) := by
    filter_upwards [hf.eventually (by simp)] with q hq
    exact (hq.differentiableAt (by norm_num)).hasFDerivAt.partialFst_eq
  have hz : partialSnd f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q (0, 1) := by
    filter_upwards [hf.eventually (by simp)] with q hq
    exact (hq.differentiableAt (by norm_num)).hasFDerivAt.partialSnd_eq
  exact ⟨((hf.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq hp,
    ((hf.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq hz⟩

private lemma contDiffAt_partialPhi_partialZ {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 1 (partialPhi f) p ∧ ContDiffAt ℝ 1 (partialZ f) p :=
  by
  have h := contDiffAt_partialFst_partialSnd hf
  rwa [show partialFst f = partialPhi f from funext fun q ↦ by rw [partialPhi_def, partialFst_def],
    show partialSnd f = partialZ f from funext fun q ↦ by rw [partialZ_def, partialSnd_def]] at h

private lemma partialFst_partialSnd_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    partialFst (partialSnd f) p = partialSnd (partialFst f) p := by
  obtain ⟨U, hUcd, hU, hUp⟩ := eventually_nhds_iff.mp (hf.eventually (by simp))
  exact partialFst_partialSnd_eq_partialSnd_partialFst hU
    (fun q hq ↦ (hUcd q hq).contDiffWithinAt) hUp

private def topInvParam (cI cA : ℂ) (R1 R1' : ℂ → ℂ) (u uPhi uZ : Fin 4 → ℂ) : ℂ :=
  cI * R1' (u 0 * u 1) * Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) +
    cA * R1' (u 0 * u 1) * (u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1) -
      u 2 * (uZ 0 * u 1 + u 0 * uZ 1)) + R1 (u 0 * u 1) * (uZ 2 - uPhi 3)

private lemma multiJetPartialPhi_topInvParam (cI cA : ℂ) (R1 R1' : ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) (i : Fin 4) :
    multiJetPartialPhi (fun _ u uPhi uZ ↦ topInvParam cI cA R1 R1' u uPhi uZ) q u uPhi uZ i =
      match i with
      | 0 => R1' (u 0 * u 1) * (cI * Complex.I * uZ 1 + cA * u 3 * u 1)
      | 1 => R1' (u 0 * u 1) * (-(cI * Complex.I * uZ 0) + cA * u 3 * u 0)
      | 2 => 0 | 3 => -R1 (u 0 * u 1) := by
  rw [multiJetPartialPhi_def]
  fin_cases i <;> dsimp only
  · rw [Fin.zero_eta, show (fun w ↦ topInvParam cI cA R1 R1' u (Function.update uPhi 0 w) uZ) =
      fun w ↦ R1' (u 0 * u 1) * (cI * Complex.I * uZ 1 + cA * u 3 * u 1) * w +
        topInvParam cI cA R1 R1' u (Function.update uPhi 0 0) uZ from by
      ext w; simp [topInvParam]; ring, deriv_linear_const_add]
  · rw [Fin.mk_one, show (fun w ↦ topInvParam cI cA R1 R1' u (Function.update uPhi 1 w) uZ) =
      fun w ↦ R1' (u 0 * u 1) * (-(cI * Complex.I * uZ 0) + cA * u 3 * u 0) * w +
        topInvParam cI cA R1 R1' u (Function.update uPhi 1 0) uZ from by
      ext w; simp [topInvParam]; ring, deriv_linear_const_add]
  · rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl]; simp [topInvParam]
  · rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl,
      show (fun w ↦ topInvParam cI cA R1 R1' u (Function.update uPhi 3 w) uZ) = fun w ↦
        -R1 (u 0 * u 1) * w + topInvParam cI cA R1 R1' u (Function.update uPhi 3 0) uZ from by
      ext w; simp [topInvParam]; ring, deriv_linear_const_add]

private lemma multiJetPartialZ_topInvParam (cI cA : ℂ) (R1 R1' : ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) (i : Fin 4) :
    multiJetPartialZ (fun _ u uPhi uZ ↦ topInvParam cI cA R1 R1' u uPhi uZ) q u uPhi uZ i =
      match i with
      | 0 => R1' (u 0 * u 1) * (-(cI * Complex.I * uPhi 1) - cA * u 2 * u 1)
      | 1 => R1' (u 0 * u 1) * (cI * Complex.I * uPhi 0 - cA * u 2 * u 0)
      | 2 => R1 (u 0 * u 1) | 3 => 0 := by
  rw [multiJetPartialZ_def]
  fin_cases i <;> dsimp only
  · rw [Fin.zero_eta, show (fun w ↦ topInvParam cI cA R1 R1' u uPhi (Function.update uZ 0 w)) =
      fun w ↦ R1' (u 0 * u 1) * (-(cI * Complex.I * uPhi 1) - cA * u 2 * u 1) * w +
        topInvParam cI cA R1 R1' u uPhi (Function.update uZ 0 0) from by
      ext w; simp [topInvParam]; ring, deriv_linear_const_add]
  · rw [Fin.mk_one, show (fun w ↦ topInvParam cI cA R1 R1' u uPhi (Function.update uZ 1 w)) =
      fun w ↦ R1' (u 0 * u 1) * (cI * Complex.I * uPhi 0 - cA * u 2 * u 0) * w +
        topInvParam cI cA R1 R1' u uPhi (Function.update uZ 1 0) from by
      ext w; simp [topInvParam]; ring, deriv_linear_const_add]
  · rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl,
      show (fun w ↦ topInvParam cI cA R1 R1' u uPhi (Function.update uZ 2 w)) = fun w ↦
        R1 (u 0 * u 1) * w + topInvParam cI cA R1 R1' u uPhi (Function.update uZ 2 0) from by
      ext w; simp [topInvParam]; ring, deriv_linear_const_add]
  · rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl]; simp [topInvParam]

private lemma multiEulerLagrange2D_topInvParam_formula
    (cI cA : ℂ) {R1 R1' : ℂ → ℂ} {R1'' : ℂ} {omega omegaBar APhi AZ : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hR1 : HasDerivAt R1 (R1' (omega p * omegaBar p)) (omega p * omegaBar p))
    (hR1' : HasDerivAt R1' R1'' (omega p * omegaBar p))
    (homega : ContDiffAt ℝ 2 omega p) (homegaBar : ContDiffAt ℝ 2 omegaBar p)
    (hAPhi : DifferentiableAt ℝ APhi p) (hAZ : DifferentiableAt ℝ AZ p) (i : Fin 4) :
    multiEulerLagrange2D (fun _ u uPhi uZ ↦ topInvParam cI cA R1 R1' u uPhi uZ)
      omega omegaBar APhi AZ i p =
    match i with
    | 0 => (1 + cA) * R1' (omega p * omegaBar p) * omegaBar p * (partialZ APhi p - partialPhi AZ p)
    | 1 => (1 + cA) * R1' (omega p * omegaBar p) * omega p * (partialZ APhi p - partialPhi AZ p)
    | 2 => -(1 + cA) * R1' (omega p * omegaBar p) *
        (partialZ omega p * omegaBar p + omega p * partialZ omegaBar p)
    | 3 => (1 + cA) * R1' (omega p * omegaBar p) *
        (partialPhi omega p * omegaBar p + omega p * partialPhi omegaBar p) := by
  have ho1 := homega.differentiableAt (by norm_num)
  have hob1 := homegaBar.differentiableAt (by norm_num)
  have ho_cd := contDiffAt_partialPhi_partialZ homega
  have hob_cd := contDiffAt_partialPhi_partialZ homegaBar
  have hR1'_x := hasDerivAt_R1_comp_real hR1' (diff_fst ho1) (diff_fst hob1)
  have hR1'_y := hasDerivAt_R1_comp_real hR1' (diff_snd ho1) (diff_snd hob1)
  have hR1_x := hasDerivAt_R1_comp_real hR1 (diff_fst ho1) (diff_fst hob1)
  have hR1_y := hasDerivAt_R1_comp_real hR1 (diff_snd ho1) (diff_snd hob1)
  rw [multiEulerLagrange2D_def]
  simp only [multiJetPartialPhi_topInvParam, multiJetPartialZ_topInvParam, fieldTuple4_zero,
    fieldTuple4_one, fieldPhiTuple4_zero, fieldPhiTuple4_one, fieldZTuple4_zero, fieldZTuple4_one]
  fin_cases i <;> dsimp only
  · rw [Fin.zero_eta, multiJetPartialU_def, fieldTuple4_zero]
    have hprod := (hasDerivAt_id (omega p)).mul_const (omegaBar p)
    have hb1 := (((hasDerivAt_id (omega p)).mul_const (partialPhi omegaBar p)).const_add
      (partialPhi omega p * omegaBar p)).const_mul (AZ p)
    have hb2 := (((hasDerivAt_id (omega p)).mul_const (partialZ omegaBar p)).const_add
      (partialZ omega p * omegaBar p)).const_mul (APhi p)
    have htot := (((((hR1'.comp (omega p) hprod).const_mul cI).mul_const Complex.I).mul_const
      (partialPhi omega p * partialZ omegaBar p - partialZ omega p * partialPhi omegaBar p)).add
      (((hR1'.comp (omega p) hprod).const_mul cA).mul (hb1.sub hb2))).add
      ((hR1.comp (omega p) hprod).mul_const (partialZ APhi p - partialPhi AZ p))
    have htot' : HasDerivAt (fun w ↦ topInvParam cI cA R1 R1' (Function.update (fieldTuple4 omega
        omegaBar APhi AZ p) 0 w) (fieldPhiTuple4 omega omegaBar APhi AZ p)
        (fieldZTuple4 omega omegaBar APhi AZ p))
        (cI * (R1'' * (1 * omegaBar p)) * Complex.I *
            (partialPhi omega p * partialZ omegaBar p - partialZ omega p * partialPhi omegaBar p) +
          (cA * (R1'' * (1 * omegaBar p)) *
              (AZ p * (partialPhi omega p * omegaBar p + omega p * partialPhi omegaBar p) -
                APhi p * (partialZ omega p * omegaBar p + omega p * partialZ omegaBar p)) +
            cA * R1' (omega p * omegaBar p) *
              (AZ p * (1 * partialPhi omegaBar p) - APhi p * (1 * partialZ omegaBar p))) +
          R1' (omega p * omegaBar p) * (1 * omegaBar p) * (partialZ APhi p - partialPhi AZ p))
        (omega p) := by
      convert htot using 1
      · ext w; simp [topInvParam]
      · simp
    have hphi_rhs : partialPhi (fun q ↦ R1' (omega q * omegaBar q) *
        (cI * Complex.I * partialZ omegaBar q +
          cA * fieldTuple4 omega omegaBar APhi AZ q 3 * omegaBar q)) p =
        R1'' * (partialPhi omega p * omegaBar p + omega p * partialPhi omegaBar p) *
            (cI * Complex.I * partialZ omegaBar p + cA * AZ p * omegaBar p) +
          R1' (omega p * omegaBar p) *
            (cI * Complex.I * partialPhi (partialZ omegaBar) p +
              cA * (partialPhi AZ p * omegaBar p + AZ p * partialPhi omegaBar p)) := by
      have hp0 := (hR1'_x.fun_mul ((((diff_fst (hob_cd.2.differentiableAt
        one_ne_zero)).hasDerivAt.const_mul (cI * Complex.I))).fun_add
        (((diff_fst hAZ).hasDerivAt.fun_mul (diff_fst hob1).hasDerivAt).const_mul cA))).deriv
      have hfn : (fun s ↦ R1' (omega (s, p.2) * omegaBar (s, p.2)) *
          (cI * Complex.I * partialZ omegaBar (s, p.2) +
            cA * fieldTuple4 omega omegaBar APhi AZ (s, p.2) 3 * omegaBar (s, p.2))) =
          fun s ↦ R1' (omega (s, p.2) * omegaBar (s, p.2)) *
            ((cI * Complex.I * partialZ omegaBar (s, p.2)) +
              cA * (AZ (s, p.2) * omegaBar (s, p.2))) := by
        ext s; simp only [fieldTuple4_three, mul_assoc]
      rw [partialPhi_def, hfn, hp0]; simp only [partialPhi_def]; ring
    have hz_rhs : partialZ (fun q ↦ R1' (omega q * omegaBar q) *
        (-(cI * Complex.I * partialPhi omegaBar q) -
          cA * fieldTuple4 omega omegaBar APhi AZ q 2 * omegaBar q)) p =
        R1'' * (partialZ omega p * omegaBar p + omega p * partialZ omegaBar p) *
            (-(cI * Complex.I * partialPhi omegaBar p) - cA * APhi p * omegaBar p) +
          R1' (omega p * omegaBar p) *
            (-(cI * Complex.I * partialZ (partialPhi omegaBar) p) -
              cA * (partialZ APhi p * omegaBar p + APhi p * partialZ omegaBar p)) := by
      have hz0 := (hR1'_y.fun_mul (((diff_snd (hob_cd.1.differentiableAt
        one_ne_zero)).hasDerivAt.const_mul (-(cI * Complex.I))).fun_sub
        (((diff_snd hAPhi).hasDerivAt.fun_mul (diff_snd hob1).hasDerivAt).const_mul cA))).deriv
      have hfn : (fun s ↦ R1' (omega (p.1, s) * omegaBar (p.1, s)) *
          (-(cI * Complex.I * partialPhi omegaBar (p.1, s)) -
            cA * fieldTuple4 omega omegaBar APhi AZ (p.1, s) 2 * omegaBar (p.1, s))) =
          fun s ↦ R1' (omega (p.1, s) * omegaBar (p.1, s)) *
            (-(cI * Complex.I) * partialPhi omegaBar (p.1, s) -
              cA * (APhi (p.1, s) * omegaBar (p.1, s))) := by
        ext s; simp only [fieldTuple4_two]; ring
      rw [partialZ_def, hfn, hz0]; simp only [partialZ_def]; ring
    have hcl : partialPhi (partialZ omegaBar) p = partialZ (partialPhi omegaBar) p := by
      rw [partialPhi_def, partialZ_def, ← partialFst_def, ← partialSnd_def,
        show partialZ omegaBar = partialSnd omegaBar from
          funext fun q ↦ by rw [partialZ_def, partialSnd_def],
        show partialPhi omegaBar = partialFst omegaBar from
          funext fun q ↦ by rw [partialPhi_def, partialFst_def]]
      exact partialFst_partialSnd_of_contDiffAt homegaBar
    rw [htot'.deriv, hphi_rhs, hz_rhs, hcl]; ring
  · rw [Fin.mk_one, multiJetPartialU_def, fieldTuple4_one]
    have hprod := (hasDerivAt_id (omegaBar p)).const_mul (omega p)
    have hb1 := (((hasDerivAt_id (omegaBar p)).const_mul (partialPhi omega p)).add_const
      (omega p * partialPhi omegaBar p)).const_mul (AZ p)
    have hb2 := (((hasDerivAt_id (omegaBar p)).const_mul (partialZ omega p)).add_const
      (omega p * partialZ omegaBar p)).const_mul (APhi p)
    have htot := (((((hR1'.comp (omegaBar p) hprod).const_mul cI).mul_const Complex.I).mul_const
      (partialPhi omega p * partialZ omegaBar p - partialZ omega p * partialPhi omegaBar p)).add
      (((hR1'.comp (omegaBar p) hprod).const_mul cA).mul (hb1.sub hb2))).add
      ((hR1.comp (omegaBar p) hprod).mul_const (partialZ APhi p - partialPhi AZ p))
    have htot' : HasDerivAt (fun w ↦ topInvParam cI cA R1 R1' (Function.update (fieldTuple4 omega
        omegaBar APhi AZ p) 1 w) (fieldPhiTuple4 omega omegaBar APhi AZ p)
        (fieldZTuple4 omega omegaBar APhi AZ p))
        (cI * (R1'' * (omega p * 1)) * Complex.I *
            (partialPhi omega p * partialZ omegaBar p - partialZ omega p * partialPhi omegaBar p) +
          (cA * (R1'' * (omega p * 1)) *
              (AZ p * (partialPhi omega p * omegaBar p + omega p * partialPhi omegaBar p) -
                APhi p * (partialZ omega p * omegaBar p + omega p * partialZ omegaBar p)) +
            cA * R1' (omega p * omegaBar p) *
              (AZ p * (partialPhi omega p * 1) - APhi p * (partialZ omega p * 1))) +
          R1' (omega p * omegaBar p) * (omega p * 1) * (partialZ APhi p - partialPhi AZ p))
        (omegaBar p) := by
      convert htot using 1
      · ext w; simp [topInvParam]
      · simp
    have hphi_rhs : partialPhi (fun q ↦ R1' (omega q * omegaBar q) *
        (-(cI * Complex.I * partialZ omega q) +
          cA * fieldTuple4 omega omegaBar APhi AZ q 3 * omega q)) p =
        R1'' * (partialPhi omega p * omegaBar p + omega p * partialPhi omegaBar p) *
            (-(cI * Complex.I * partialZ omega p) + cA * AZ p * omega p) +
          R1' (omega p * omegaBar p) *
            (-(cI * Complex.I * partialPhi (partialZ omega) p) +
              cA * (partialPhi AZ p * omega p + AZ p * partialPhi omega p)) := by
      have hp1 := (hR1'_x.fun_mul (((diff_fst (ho_cd.2.differentiableAt
        one_ne_zero)).hasDerivAt.const_mul (-(cI * Complex.I))).fun_add
        (((diff_fst hAZ).hasDerivAt.fun_mul (diff_fst ho1).hasDerivAt).const_mul cA))).deriv
      have hfn : (fun s ↦ R1' (omega (s, p.2) * omegaBar (s, p.2)) *
          (-(cI * Complex.I * partialZ omega (s, p.2)) +
            cA * fieldTuple4 omega omegaBar APhi AZ (s, p.2) 3 * omega (s, p.2))) =
          fun s ↦ R1' (omega (s, p.2) * omegaBar (s, p.2)) *
            (-(cI * Complex.I) * partialZ omega (s, p.2) +
              cA * (AZ (s, p.2) * omega (s, p.2))) := by
        ext s; simp only [fieldTuple4_three]; ring
      rw [partialPhi_def, hfn, hp1]; simp only [partialPhi_def]; ring
    have hz_rhs : partialZ (fun q ↦ R1' (omega q * omegaBar q) *
        (cI * Complex.I * partialPhi omega q -
          cA * fieldTuple4 omega omegaBar APhi AZ q 2 * omega q)) p =
        R1'' * (partialZ omega p * omegaBar p + omega p * partialZ omegaBar p) *
            (cI * Complex.I * partialPhi omega p - cA * APhi p * omega p) +
          R1' (omega p * omegaBar p) *
            (cI * Complex.I * partialZ (partialPhi omega) p -
              cA * (partialZ APhi p * omega p + APhi p * partialZ omega p)) := by
      have hz1 := (hR1'_y.fun_mul (((diff_snd (ho_cd.1.differentiableAt
        one_ne_zero)).hasDerivAt.const_mul (cI * Complex.I)).fun_sub
        (((diff_snd hAPhi).hasDerivAt.fun_mul (diff_snd ho1).hasDerivAt).const_mul cA))).deriv
      have hfn : (fun s ↦ R1' (omega (p.1, s) * omegaBar (p.1, s)) *
          (cI * Complex.I * partialPhi omega (p.1, s) -
            cA * fieldTuple4 omega omegaBar APhi AZ (p.1, s) 2 * omega (p.1, s))) =
          fun s ↦ R1' (omega (p.1, s) * omegaBar (p.1, s)) *
            ((cI * Complex.I * partialPhi omega (p.1, s)) -
              cA * (APhi (p.1, s) * omega (p.1, s))) := by
        ext s; simp only [fieldTuple4_two, mul_assoc]
      rw [partialZ_def, hfn, hz1]; simp only [partialZ_def]; ring
    have hcl : partialPhi (partialZ omega) p = partialZ (partialPhi omega) p := by
      rw [partialPhi_def, partialZ_def, ← partialFst_def, ← partialSnd_def,
        show partialZ omega = partialSnd omega from
          funext fun q ↦ by rw [partialZ_def, partialSnd_def],
        show partialPhi omega = partialFst omega from
          funext fun q ↦ by rw [partialPhi_def, partialFst_def]]
      exact partialFst_partialSnd_of_contDiffAt homega
    rw [htot'.deriv, hphi_rhs, hz_rhs, hcl]; ring
  · rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, multiJetPartialU_def, fieldTuple4_two,
      show (fun w ↦ topInvParam cI cA R1 R1' (Function.update (fieldTuple4 omega omegaBar APhi AZ
      p) 2 w) (fieldPhiTuple4 omega omegaBar APhi AZ p) (fieldZTuple4 omega omegaBar APhi AZ p)) =
      fun w ↦ -(cA * R1' (omega p * omegaBar p) * (partialZ omega p * omegaBar p + omega p *
        partialZ omegaBar p)) * w + topInvParam cI cA R1 R1' (Function.update (fieldTuple4 omega
        omegaBar APhi AZ p) 2 0) (fieldPhiTuple4 omega omegaBar APhi AZ p)
        (fieldZTuple4 omega omegaBar APhi AZ p) from by ext w; simp [topInvParam]; ring]
    rw [deriv_linear_const_add,
      partialPhi_def (fun q ↦ (0 : ℂ)) p, deriv_const',
      partialZ_def (fun q ↦ R1 (omega q * omegaBar q)) p, hR1_y.deriv]
    simp only [← partialZ_def]; ring
  · rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, multiJetPartialU_def, fieldTuple4_three,
      show (fun w ↦ topInvParam cI cA R1 R1' (Function.update (fieldTuple4 omega omegaBar APhi AZ
      p) 3 w) (fieldPhiTuple4 omega omegaBar APhi AZ p) (fieldZTuple4 omega omegaBar APhi AZ p)) =
      fun w ↦ cA * R1' (omega p * omegaBar p) * (partialPhi omega p * omegaBar p + omega p *
        partialPhi omegaBar p) * w + topInvParam cI cA R1 R1' (Function.update (fieldTuple4 omega
        omegaBar APhi AZ p) 3 0) (fieldPhiTuple4 omega omegaBar APhi AZ p)
        (fieldZTuple4 omega omegaBar APhi AZ p) from by ext w; simp [topInvParam]; ring]
    have hneg : deriv (fun x ↦ -R1 (omega (x, p.2) * omegaBar (x, p.2))) p.1 =
        -deriv (fun x ↦ R1 (omega (x, p.2) * omegaBar (x, p.2))) p.1 := deriv.neg
    rw [deriv_linear_const_add, partialPhi_def (fun q ↦ -R1 (omega q * omegaBar q)) p, hneg,
      hR1_x.deriv, partialZ_def (fun q ↦ (0 : ℂ)) p, deriv_const']
    simp only [← partialPhi_def]; ring

private lemma gaugeTopInvariant1_eq_topInvParam (lam : ℂ) (R1 R1' : ℂ → ℂ) :
    (fun (_ : ℝ × ℝ) u uPhi uZ ↦ gaugeTopInvariant1 lam R1 R1' u uPhi uZ) =
      fun _ u uPhi uZ ↦ topInvParam lam lam R1 R1' u uPhi uZ := by
  ext _ u uPhi uZ; simp [gaugeTopInvariant1_apply, topInvParam]; ring

private lemma gaugeTopInvariant1Swapped_eq_topInvParam (lam : ℂ) (R1 R1' : ℂ → ℂ) :
    (fun (_ : ℝ × ℝ) u uPhi uZ ↦ gaugeTopInvariant1Swapped lam R1 R1' u uPhi uZ) =
      fun _ u uPhi uZ ↦ topInvParam lam (-lam) R1 R1' u uPhi uZ := by
  ext _ u uPhi uZ; simp [gaugeTopInvariant1Swapped_def, topInvParam]; ring

private lemma hasDerivAt_deriv_of_contDiff2 {R1 : ℂ → ℂ} {z₀ : ℂ} (hR1 : ContDiffAt ℂ 2 R1 z₀) :
    HasDerivAt R1 (deriv R1 z₀) z₀ ∧ HasDerivAt (deriv R1) (deriv (deriv R1) z₀) z₀ := by
  refine ⟨(hR1.differentiableAt (by norm_num)).hasDerivAt, ?_⟩
  have hcd1 : ContDiffAt ℂ 1 (fun z ↦ fderiv ℂ R1 z 1) z₀ :=
    (hR1.fderiv_right (m := 1) le_rfl).clm_apply (contDiffAt_const (c := (1 : ℂ)))
  have heq : deriv R1 =ᶠ[𝓝 z₀] fun z ↦ fderiv ℂ R1 z 1 := by
    filter_upwards [hR1.eventually (by simp)] with z hz
    have hd := ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z
      (hasDerivAt_id z)).deriv
    simp only [Function.comp_def, id_eq] at hd; exact hd
  exact ((hcd1.congr_of_eventuallyEq heq).differentiableAt one_ne_zero).hasDerivAt

/-- General Euler–Lagrange annihilation for `gaugeTopInvariant1Swapped` at `λ = 1`. -/
theorem multiEulerLagrange2D_gaugeTopInvariant1Swapped_eq_zero
    {R1 R1' : ℂ → ℂ} {R1'' : ℂ} {omega omegaBar APhi AZ : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hR1 : HasDerivAt R1 (R1' (omega p * omegaBar p)) (omega p * omegaBar p))
    (hR1' : HasDerivAt R1' R1'' (omega p * omegaBar p))
    (homega : ContDiffAt ℝ 2 omega p) (homegaBar : ContDiffAt ℝ 2 omegaBar p)
    (hAPhi : DifferentiableAt ℝ APhi p) (hAZ : DifferentiableAt ℝ AZ p) (i : Fin 4) :
    multiEulerLagrange2D (fun _ u uPhi uZ ↦ gaugeTopInvariant1Swapped 1 R1 R1' u uPhi uZ)
      omega omegaBar APhi AZ i p = 0 := by
  rw [gaugeTopInvariant1Swapped_eq_topInvParam,
    multiEulerLagrange2D_topInvParam_formula 1 (-1) hR1 hR1' homega homegaBar hAPhi hAZ i]
  fin_cases i <;> simp

/-- `ContDiffAt ℂ 2` bridge for `multiEulerLagrange2D_gaugeTopInvariant1Swapped_eq_zero`. -/
theorem multiEulerLagrange2D_gaugeTopInvariant1Swapped_of_contDiff
    {R1 : ℂ → ℂ} {omega omegaBar APhi AZ : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hR1 : ContDiffAt ℂ 2 R1 (omega p * omegaBar p))
    (homega : ContDiffAt ℝ 2 omega p) (homegaBar : ContDiffAt ℝ 2 omegaBar p)
    (hAPhi : DifferentiableAt ℝ APhi p) (hAZ : DifferentiableAt ℝ AZ p) (i : Fin 4) :
    multiEulerLagrange2D (fun _ u uPhi uZ ↦ gaugeTopInvariant1Swapped 1 R1 (deriv R1) u uPhi uZ)
      omega omegaBar APhi AZ i p = 0 :=
  let hd := hasDerivAt_deriv_of_contDiff2 hR1
  multiEulerLagrange2D_gaugeTopInvariant1Swapped_eq_zero hd.1 hd.2 homega homegaBar hAPhi hAZ i

/-- General Euler–Lagrange annihilation for `gaugeTopInvariant1` at `λ = -1`. -/
theorem multiEulerLagrange2D_gaugeTopInvariant1_eq_zero
    {R1 R1' : ℂ → ℂ} {R1'' : ℂ} {omega omegaBar APhi AZ : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hR1 : HasDerivAt R1 (R1' (omega p * omegaBar p)) (omega p * omegaBar p))
    (hR1' : HasDerivAt R1' R1'' (omega p * omegaBar p))
    (homega : ContDiffAt ℝ 2 omega p) (homegaBar : ContDiffAt ℝ 2 omegaBar p)
    (hAPhi : DifferentiableAt ℝ APhi p) (hAZ : DifferentiableAt ℝ AZ p) (i : Fin 4) :
    multiEulerLagrange2D (fun _ u uPhi uZ ↦ gaugeTopInvariant1 (-1) R1 R1' u uPhi uZ)
      omega omegaBar APhi AZ i p = 0 := by
  rw [gaugeTopInvariant1_eq_topInvParam,
    multiEulerLagrange2D_topInvParam_formula (-1) (-1) hR1 hR1' homega homegaBar hAPhi hAZ i]
  fin_cases i <;> simp

/-- `ContDiffAt ℂ 2` bridge for `multiEulerLagrange2D_gaugeTopInvariant1_eq_zero`. -/
theorem multiEulerLagrange2D_gaugeTopInvariant1_of_contDiff
    {R1 : ℂ → ℂ} {omega omegaBar APhi AZ : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hR1 : ContDiffAt ℂ 2 R1 (omega p * omegaBar p))
    (homega : ContDiffAt ℝ 2 omega p) (homegaBar : ContDiffAt ℝ 2 omegaBar p)
    (hAPhi : DifferentiableAt ℝ APhi p) (hAZ : DifferentiableAt ℝ AZ p) (i : Fin 4) :
    multiEulerLagrange2D (fun _ u uPhi uZ ↦ gaugeTopInvariant1 (-1) R1 (deriv R1) u uPhi uZ)
      omega omegaBar APhi AZ i p = 0 :=
  let hd := hasDerivAt_deriv_of_contDiff2 hR1
  multiEulerLagrange2D_gaugeTopInvariant1_eq_zero hd.1 hd.2 homega homegaBar hAPhi hAZ i

private lemma topInvParam_nonconst_ne_zero {cI cA : ℂ} (hcA : 1 + cA ≠ 0) (p : ℝ × ℝ) :
    multiEulerLagrange2D (fun _ u uPhi uZ ↦ topInvParam cI cA id (fun _ ↦ 1) u uPhi uZ)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun q ↦ (q.2 : ℂ)) (fun _ ↦ 0) 0 p ≠ 0 := by
  have hAPhi : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (q.2 : ℂ)) p :=
    (Complex.ofRealCLM.differentiable.comp differentiable_snd).differentiableAt
  rw [multiEulerLagrange2D_topInvParam_formula cI cA (hasDerivAt_id _) (hasDerivAt_const _ (1 : ℂ))
    contDiffAt_const contDiffAt_const hAPhi (differentiableAt_const (0 : ℂ)) 0]
  have hZ : partialZ (fun q : ℝ × ℝ ↦ (q.2 : ℂ)) p = 1 := by
    rw [partialZ_def]; exact (hasDerivAt_ofReal_comp (hasDerivAt_id p.2)).deriv
  have hPhi : partialPhi (fun _ : ℝ × ℝ ↦ (0 : ℂ)) p = 0 := by rw [partialPhi_def]; simp
  rw [hZ, hPhi]; simpa using hcA

/-- Sharpness counterexample: for `R₁(z) = z` (`R₁' = 1`), `gaugeTopInvariant1` has nonzero
Euler–Lagrange variation whenever `λ ≠ -1`. -/
theorem multiEulerLagrange2D_gaugeTopInvariant1_nonconst_ne_zero {lam : ℂ} (hlam : lam ≠ -1)
    (p : ℝ × ℝ) :
    multiEulerLagrange2D (fun _ u uPhi uZ ↦ gaugeTopInvariant1 lam id (fun _ ↦ 1) u uPhi uZ)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun q ↦ (q.2 : ℂ)) (fun _ ↦ 0) 0 p ≠ 0 := by
  rw [gaugeTopInvariant1_eq_topInvParam]
  exact topInvParam_nonconst_ne_zero (fun h ↦ hlam (by linear_combination h)) p

/-- Sharpness counterexample for `gaugeTopInvariant1Swapped`: for `R₁(z) = z`, the variation is
nonzero whenever `λ ≠ 1`. -/
theorem multiEulerLagrange2D_gaugeTopInvariant1Swapped_nonconst_ne_zero {lam : ℂ} (hlam : lam ≠ 1)
    (p : ℝ × ℝ) :
    multiEulerLagrange2D
      (fun _ u uPhi uZ ↦ gaugeTopInvariant1Swapped lam id (fun _ ↦ 1) u uPhi uZ)
      (fun _ ↦ 1) (fun _ ↦ 1) (fun q ↦ (q.2 : ℂ)) (fun _ ↦ 0) 0 p ≠ 0 := by
  rw [gaugeTopInvariant1Swapped_eq_topInvParam]
  exact topInvParam_nonconst_ne_zero (fun h ↦ hlam (by linear_combination -h)) p

end Papers.arxiv_2308_09172

end
