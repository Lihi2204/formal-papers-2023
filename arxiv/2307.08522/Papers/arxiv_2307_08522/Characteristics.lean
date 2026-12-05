module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Yongli Song, Yonghui Xia,
   "Constant vorticity two-layer water flows in the \beta-plane approximation with centripetal
   forces", arXiv:2307.08522 (v2), https://arxiv.org/abs/2307.08522. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08522.VorticityPDE

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact

/-!
# Section 3: Characteristic Coordinates and Constant-Vorticity Velocity Structure

Formalization of the Section 3 method-of-characteristics reduction (`arXiv:2307.08522v2`,
lines 158–213): characteristic coordinates $(m, y, n)$ and their explicit inverse, characteristic
invariants along integral curves of $\Lambda_1 \partial_x + (\Lambda_2 + 2\Omega)\partial_y +
(\Lambda_3 + \beta y)\partial_z$, polynomial-in-$y$ coefficient extraction from
$\mathrm{div}\, u = 0$ and $\nabla \times u = \Lambda$, the global connected-layer velocity
representation $u = a(t)$, $v = \frac{2\Omega\Lambda_1}{\beta}$,
$w = b(t) - \Lambda_2 x + \Lambda_1 y$, $\Lambda_3 = 0$, and the flat-bed specialization
$v = w = 0, \Lambda = 0$.

## Main declarations

* `Papers.«arxiv-2307.08522».charCoordM`, `Papers.«arxiv-2307.08522».charCoordN`,
  `Papers.«arxiv-2307.08522».charInvPoint`
* `Papers.«arxiv-2307.08522».charCoordM_charInvPoint`,
  `Papers.«arxiv-2307.08522».charInvPoint_apply_one`,
  `Papers.«arxiv-2307.08522».charCoordN_charInvPoint`,
  `Papers.«arxiv-2307.08522».charInvPoint_charCoord`
* `Papers.«arxiv-2307.08522».local_characteristic_velocity_derivs`
* `Papers.«arxiv-2307.08522».constantVorticity_velocity_structure`
* `Papers.«arxiv-2307.08522».constantVorticity_flatBed_structure`

## Source correspondence

* Section 3, proof of Theorem 3.1 (lines 158–213 of `arXiv:2307.08522v2`):
  - Characteristic coordinates $m = (\Lambda_2 + 2\Omega)x - \Lambda_1 y$ and
    $n = \Lambda_3 y + \frac{\beta}{2}y^2 - (\Lambda_2 + 2\Omega)z$:
    `charCoordM`, `charCoordN`, `charInvPoint`.
  - Local partial derivative and vorticity-component extraction:
    `local_characteristic_velocity_derivs`.
  - Connected-layer velocity structure $u_1 = a(t)$, $v_1 = \frac{2\Omega\Lambda_1}{\beta}$,
    $w_1 = b(t) - \Lambda_2 x + \Lambda_1 y$, $\Lambda_3 = 0$:
    `constantVorticity_velocity_structure`.
  - Flat-bed impermeability specialization ($w_1 = 0$ at $z = -d \implies \Lambda = 0, v = w = 0$):
    `constantVorticity_flatBed_structure`.

## Formalization notes

* In Section 3 (`arXiv:2307.08522v2`, lines 179, 184, 185, 212), the displayed intermediate
  equations contain minor typographical slips ($r_2$ for $\Lambda_2$, $r_3$ for $\Lambda_3$,
  omitted $+\alpha V_{1n}$ in the first curl component, $+\beta y V_{1m}$ for $-\beta y V_{1m}$
  in the second curl component, and $-\Lambda_2$ for $-\Lambda_2 x$ in $w_1$), none of which
  affect the resulting velocity structure. `local_characteristic_velocity_derivs` and
  `constantVorticity_velocity_structure` establish the exact algebraic relations and velocity
  formulas.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_08522

open EuclideanSpace IncompressibleNavierStokes Metric Set TauCeti.PDE
open scoped ContDiff Topology

/-! ### 1. Characteristic coordinates and explicit inverse -/

section CharacteristicCoordinates

/-- First characteristic invariant $m = (\Lambda_2 + 2\Omega) x - \Lambda_1 y$ (with
$\Lambda = (\Lambda_1, \Lambda_2, \Lambda_3) = (\Lambda\,0, \Lambda\,1, \Lambda\,2)$). -/
def charCoordM (Ω _β : ℝ) (Λ : Vec3) (p : Vec3) : ℝ :=
  (Λ 1 + 2 * Ω) * p 0 - Λ 0 * p 1

lemma charCoordM_def (Ω β : ℝ) (Λ : Vec3) (p : Vec3) :
    charCoordM Ω β Λ p = (Λ 1 + 2 * Ω) * p 0 - Λ 0 * p 1 := by
  unfold charCoordM; rfl

/-- Second characteristic invariant
$n = \Lambda_3 y + \frac{\beta}{2} y^2 - (\Lambda_2 + 2\Omega) z$. -/
def charCoordN (Ω β : ℝ) (Λ : Vec3) (p : Vec3) : ℝ :=
  Λ 2 * p 1 + β / 2 * (p 1) ^ 2 - (Λ 1 + 2 * Ω) * p 2

lemma charCoordN_def (Ω β : ℝ) (Λ : Vec3) (p : Vec3) :
    charCoordN Ω β Λ p = Λ 2 * p 1 + β / 2 * (p 1) ^ 2 - (Λ 1 + 2 * Ω) * p 2 := by
  unfold charCoordN; rfl

/-- Explicit inverse map from characteristic coordinates $(m, y, n)$ back to spatial coordinates
$(x, y, z) = \left(\frac{m + \Lambda_1 y}{\Lambda_2 + 2\Omega},\; y,\;
\frac{\Lambda_3 y + \frac{\beta}{2} y^2 - n}{\Lambda_2 + 2\Omega}\right)$. -/
def charInvPoint (Ω β : ℝ) (Λ : Vec3) (m y n : ℝ) : Vec3 :=
  spatialPos ((m + Λ 0 * y) / (Λ 1 + 2 * Ω)) y
    ((Λ 2 * y + β / 2 * y ^ 2 - n) / (Λ 1 + 2 * Ω))

lemma charInvPoint_def (Ω β : ℝ) (Λ : Vec3) (m y n : ℝ) :
    charInvPoint Ω β Λ m y n =
      spatialPos ((m + Λ 0 * y) / (Λ 1 + 2 * Ω)) y
        ((Λ 2 * y + β / 2 * y ^ 2 - n) / (Λ 1 + 2 * Ω)) := by
  unfold charInvPoint; rfl

/-- Recovering $m$ from `charInvPoint Ω β Λ m y n` when $\Lambda_2 + 2\Omega \ne 0$. -/
@[simp] theorem charCoordM_charInvPoint {Ω β : ℝ} {Λ : Vec3} (hα : Λ 1 + 2 * Ω ≠ 0)
    (m y n : ℝ) : charCoordM Ω β Λ (charInvPoint Ω β Λ m y n) = m := by
  simp only [charCoordM_def, charInvPoint_def, spatialPos_apply_zero, spatialPos_apply_one]
  field_simp [hα]; ring

/-- The second spatial coordinate of `charInvPoint Ω β Λ m y n` is $y$. -/
@[simp] theorem charInvPoint_apply_one (Ω β : ℝ) (Λ : Vec3) (m y n : ℝ) :
    charInvPoint Ω β Λ m y n 1 = y := by
  unfold charInvPoint; rfl

/-- Recovering $n$ from `charInvPoint Ω β Λ m y n` when $\Lambda_2 + 2\Omega \ne 0$. -/
@[simp] theorem charCoordN_charInvPoint {Ω β : ℝ} {Λ : Vec3} (hα : Λ 1 + 2 * Ω ≠ 0)
    (m y n : ℝ) : charCoordN Ω β Λ (charInvPoint Ω β Λ m y n) = n := by
  simp only [charCoordN_def, charInvPoint_def, spatialPos_apply_one, spatialPos_apply_two]
  field_simp [hα]; ring

/-- Right inverse property: evaluating `charInvPoint` at `(charCoordM p, p 1, charCoordN p)`
recovers $p$ when $\Lambda_2 + 2\Omega \ne 0$. -/
@[simp] theorem charInvPoint_charCoord {Ω β : ℝ} {Λ : Vec3} (hα : Λ 1 + 2 * Ω ≠ 0)
    (p : Vec3) : charInvPoint Ω β Λ (charCoordM Ω β Λ p) (p 1) (charCoordN Ω β Λ p) = p := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, charInvPoint_def, charCoordM_def,
      spatialPos_apply_zero]
    field_simp [hα]; ring
  · rfl
  · simp only [Fin.reduceFinMk, Fin.isValue, charInvPoint_def, charCoordN_def,
      spatialPos_apply_two]
    field_simp [hα]; ring

end CharacteristicCoordinates

/-! ### Private characteristic-curve calculus and polynomial-extraction helpers -/

private lemma continuous_charCoordM (Ω β : ℝ) (Λ : Vec3) : Continuous (charCoordM Ω β Λ) :=
  (continuous_const.mul (proj (𝕜 := ℝ) (0 : Fin 3)).continuous).sub
    (continuous_const.mul (proj (𝕜 := ℝ) (1 : Fin 3)).continuous)

private lemma continuous_charCoordN (Ω β : ℝ) (Λ : Vec3) : Continuous (charCoordN Ω β Λ) := by
  have hp1 : Continuous fun p : Vec3 ↦ p 1 := (proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  exact ((continuous_const.mul hp1).add (continuous_const.mul (hp1.pow 2))).sub
    (continuous_const.mul (proj (𝕜 := ℝ) (2 : Fin 3)).continuous)

private lemma hasFDerivAt_charCoordM (Ω β : ℝ) (Λ : Vec3) (p : Vec3) :
    HasFDerivAt (charCoordM Ω β Λ)
      ((Λ 1 + 2 * Ω) • (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) -
        Λ 0 • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)) p :=
  ((proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_mul (Λ 1 + 2 * Ω)).sub
    ((proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_mul (Λ 0))

private lemma hasFDerivAt_charCoordN (Ω β : ℝ) (Λ : Vec3) (p : Vec3) :
    HasFDerivAt (charCoordN Ω β Λ)
      ((Λ 2 + β * p 1) • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) -
        (Λ 1 + 2 * Ω) • (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ)) p := by
  have hp1 := (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt (x := p)
  have hsq : HasFDerivAt (fun q : Vec3 ↦ β / 2 * (q 1) ^ 2)
      ((β * p 1) • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)) p := by
    have hfn : (fun q : Vec3 ↦ β / 2 * (q 1) ^ 2) = fun q : Vec3 ↦ β / 2 * (q 1 * q 1) := by
      ext q; ring
    rw [hfn]; convert (hp1.mul hp1).const_mul (β / 2) using 1
    · rfl
    · rw [← two_smul ℝ ((proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) p • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)),
        smul_smul, smul_smul]; congr 1; simp
  have h12 : HasFDerivAt (fun q : Vec3 ↦ Λ 2 * q 1 + β / 2 * (q 1) ^ 2)
      ((Λ 2 + β * p 1) • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)) p := by
    convert (hp1.const_mul (Λ 2)).add hsq using 1
    · rfl
    · exact add_smul _ _ _
  exact h12.sub ((proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_mul (Λ 1 + 2 * Ω))

private lemma continuous_charInvPoint_uncurry (Ω β : ℝ) (Λ : Vec3) :
    Continuous (fun w : (ℝ × ℝ) × ℝ ↦ charInvPoint Ω β Λ w.1.1 w.2 w.1.2) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact ((continuous_fst.comp continuous_fst).add
      (continuous_const.mul continuous_snd)).div_const _
  · exact continuous_snd
  · exact (((continuous_const.mul continuous_snd).add
      (continuous_const.mul (continuous_snd.pow 2))).sub
      (continuous_snd.comp continuous_fst)).div_const _

private lemma differentiable_charInvPoint_mn (Ω β y : ℝ) (Λ : Vec3) :
    Differentiable ℝ (fun mn : ℝ × ℝ ↦ charInvPoint Ω β Λ mn.1 y mn.2) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.differentiable.comp
    (differentiable_pi.mpr fun i ↦ ?_)
  fin_cases i
  · simp [div_eq_mul_inv]
  · exact differentiable_const y
  · simp [div_eq_mul_inv]

private lemma hasDerivAt_charInvPoint (Ω β : ℝ) (Λ : Vec3) (m y n : ℝ) :
    HasDerivAt (fun s ↦ charInvPoint Ω β Λ m s n)
      (spatialPos (Λ 0 / (Λ 1 + 2 * Ω)) 1 ((Λ 2 + β * y) / (Λ 1 + 2 * Ω))) y := by
  have hc0 : HasDerivAt (fun s ↦ (m + Λ 0 * s) / (Λ 1 + 2 * Ω)) (Λ 0 / (Λ 1 + 2 * Ω)) y := by
    simpa [mul_one] using (((hasDerivAt_id y).const_mul (Λ 0)).const_add m).div_const (Λ 1 + 2 * Ω)
  have hc2 : HasDerivAt (fun s ↦ (Λ 2 * s + β / 2 * s ^ 2 - n) / (Λ 1 + 2 * Ω))
      ((Λ 2 + β * y) / (Λ 1 + 2 * Ω)) y := by
    have h1 := (hasDerivAt_id y).const_mul (Λ 2)
    have h2 := ((hasDerivAt_id y).fun_mul (hasDerivAt_id y)).const_mul (β / 2)
    have h3 : HasDerivAt (fun s : ℝ ↦ (Λ 2 * s + β / 2 * (s * s) - n) * (Λ 1 + 2 * Ω)⁻¹)
        ((Λ 2 * 1 + β / 2 * (1 * y + y * 1)) * (Λ 1 + 2 * Ω)⁻¹) y :=
      ((h1.fun_add h2).sub_const n).mul_const (Λ 1 + 2 * Ω)⁻¹
    convert h3 using 1
    · ext s; rw [div_eq_mul_inv]; ring
    · rw [div_eq_mul_inv]; ring
  have hsum := ((hc0.smul_const (single (0 : Fin 3) (1 : ℝ) : Vec3)).add
    ((hasDerivAt_id y).smul_const (single (1 : Fin 3) (1 : ℝ) : Vec3))).add
    (hc2.smul_const (single (2 : Fin 3) (1 : ℝ) : Vec3))
  have hfn : (fun s ↦ charInvPoint Ω β Λ m s n) =
      ((fun s ↦ ((m + Λ 0 * s) / (Λ 1 + 2 * Ω)) • (single (0 : Fin 3) (1 : ℝ) : Vec3)) +
        fun s ↦ s • (single (1 : Fin 3) (1 : ℝ) : Vec3)) +
        fun s ↦ ((Λ 2 * s + β / 2 * s ^ 2 - n) / (Λ 1 + 2 * Ω)) •
          (single (2 : Fin 3) (1 : ℝ) : Vec3) := by
    ext s i; fin_cases i <;> simp [charInvPoint_def, spatialPos_def]
  rw [hfn]; convert hsum using 1
  · rfl
  · ext i; fin_cases i <;> simp [spatialPos_def]

private lemma hasDerivAt_comp_charInvPoint {Ω β : ℝ} {Λ : Vec3} (hα : Λ 1 + 2 * Ω ≠ 0)
    {f : Vec3 → ℝ} {m y n : ℝ} (hf : DifferentiableAt ℝ f (charInvPoint Ω β Λ m y n)) :
    HasDerivAt (fun s ↦ f (charInvPoint Ω β Λ m s n))
      ((Λ 0 * fderiv ℝ f (charInvPoint Ω β Λ m y n) (single 0 1) +
        (2 * Ω + Λ 1) * fderiv ℝ f (charInvPoint Ω β Λ m y n) (single 1 1) +
        (Λ 2 + β * y) * fderiv ℝ f (charInvPoint Ω β Λ m y n) (single 2 1)) /
        (Λ 1 + 2 * Ω)) y := by
  set p := charInvPoint Ω β Λ m y n
  set v := spatialPos (Λ 0 / (Λ 1 + 2 * Ω)) 1 ((Λ 2 + β * y) / (Λ 1 + 2 * Ω))
  have hc := hf.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_charInvPoint Ω β Λ m y n)
  have hv : v = (Λ 0 / (Λ 1 + 2 * Ω)) • single (0 : Fin 3) 1 + (1 : ℝ) • single (1 : Fin 3) 1 +
      ((Λ 2 + β * y) / (Λ 1 + 2 * Ω)) • single (2 : Fin 3) 1 := by
    ext i; fin_cases i <;> simp [v, spatialPos_def]
  convert hc using 1
  · rfl
  · dsimp only [Function.comp_def]
    change (Λ 0 * fderiv ℝ f p (single 0 1) + (2 * Ω + Λ 1) * fderiv ℝ f p (single 1 1) +
        (Λ 2 + β * y) * fderiv ℝ f p (single 2 1)) / (Λ 1 + 2 * Ω) = fderiv ℝ f p v
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp [hα]; ring

private lemma charInvPoint_invariants_on_Icc {Ω β : ℝ} {Λ : Vec3} {U : Set Vec3}
    {u : Vec3 → Vec3} (hopen : IsOpen U) (hα : Λ 1 + 2 * Ω ≠ 0) (hu : ContDiffOn ℝ 2 u U)
    (hpde : ∀ p ∈ U,
      (Λ 0 * fderiv ℝ (fun q ↦ u q 0) p (single 0 1) +
        (2 * Ω + Λ 1) * fderiv ℝ (fun q ↦ u q 0) p (single 1 1) +
        (Λ 2 + β * p 1) * fderiv ℝ (fun q ↦ u q 0) p (single 2 1) = 0) ∧
      (Λ 0 * fderiv ℝ (fun q ↦ u q 1) p (single 0 1) +
        (2 * Ω + Λ 1) * fderiv ℝ (fun q ↦ u q 1) p (single 1 1) +
        (Λ 2 + β * p 1) * fderiv ℝ (fun q ↦ u q 1) p (single 2 1) = 0) ∧
      (Λ 0 * fderiv ℝ (fun q ↦ u q 2) p (single 0 1) +
        (2 * Ω + Λ 1) * fderiv ℝ (fun q ↦ u q 2) p (single 1 1) +
        (Λ 2 + β * p 1) * fderiv ℝ (fun q ↦ u q 2) p (single 2 1) - β * u p 1 = 0))
    {m n a b y₁ y₂ : ℝ} (hcurve : ∀ s ∈ Icc a b, charInvPoint Ω β Λ m s n ∈ U)
    (hy₁ : y₁ ∈ Icc a b) (hy₂ : y₂ ∈ Icc a b) :
    u (charInvPoint Ω β Λ m y₁ n) 0 = u (charInvPoint Ω β Λ m y₂ n) 0 ∧
    u (charInvPoint Ω β Λ m y₁ n) 1 = u (charInvPoint Ω β Λ m y₂ n) 1 ∧
    u (charInvPoint Ω β Λ m y₁ n) 2 -
      β * y₁ / (Λ 1 + 2 * Ω) * u (charInvPoint Ω β Λ m y₁ n) 1 =
    u (charInvPoint Ω β Λ m y₂ n) 2 -
      β * y₂ / (Λ 1 + 2 * Ω) * u (charInvPoint Ω β Λ m y₂ n) 1 := by
  have hdiff_k : ∀ (k : Fin 3) (s : ℝ), s ∈ Icc a b →
      DifferentiableAt ℝ (fun q ↦ u q k) (charInvPoint Ω β Λ m s n) := fun k s hs ↦
    ((proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp _
      ((hu.contDiffAt (hopen.mem_nhds (hcurve s hs))).differentiableAt (by norm_num)))
  have hd0 : ∀ s ∈ Icc a b, HasDerivAt (fun r ↦ u (charInvPoint Ω β Λ m r n) 0) 0 s :=
    fun s hs ↦ by
      have h := hasDerivAt_comp_charInvPoint hα (hdiff_k 0 s hs)
      have hp := (hpde _ (hcurve s hs)).1; simp only [charInvPoint_apply_one] at hp
      rwa [hp, zero_div] at h
  have hd1 : ∀ s ∈ Icc a b, HasDerivAt (fun r ↦ u (charInvPoint Ω β Λ m r n) 1) 0 s :=
    fun s hs ↦ by
      have h := hasDerivAt_comp_charInvPoint hα (hdiff_k 1 s hs)
      have hp := (hpde _ (hcurve s hs)).2.1; simp only [charInvPoint_apply_one] at hp
      rwa [hp, zero_div] at h
  have hd2 : ∀ s ∈ Icc a b, HasDerivAt (fun r ↦ u (charInvPoint Ω β Λ m r n) 2 -
      β * r / (Λ 1 + 2 * Ω) * u (charInvPoint Ω β Λ m r n) 1) 0 s := fun s hs ↦ by
    have hlin : HasDerivAt (fun r ↦ β * r / (Λ 1 + 2 * Ω)) (β / (Λ 1 + 2 * Ω)) s := by
      simpa [mul_one] using ((hasDerivAt_id s).const_mul β).div_const (Λ 1 + 2 * Ω)
    have hsub := (hasDerivAt_comp_charInvPoint hα (hdiff_k 2 s hs)).sub (hlin.mul (hd1 s hs))
    have hp := (hpde _ (hcurve s hs)).2.2; simp only [charInvPoint_apply_one] at hp
    convert hsub using 1; field_simp [hα]; linarith
  have hconst_Icc : ∀ {f : ℝ → ℝ}, (∀ s ∈ Icc a b, HasDerivAt f 0 s) → f y₁ = f y₂ := by
    intro f hd
    have hconst_le : ∀ {x y : ℝ}, x ≤ y → x ∈ Icc a b → y ∈ Icc a b → f x = f y := by
      intro x y hle hx hy
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
        (fun s hs ↦ (hd s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ hd s (hsub (Ioo_subset_Icc_self hs)))
      have hnum : f y - f x = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
      linarith
    rcases le_total y₁ y₂ with hle | hle
    · exact hconst_le hle hy₁ hy₂
    · exact (hconst_le hle hy₂ hy₁).symm
  exact ⟨hconst_Icc hd0, hconst_Icc hd1, hconst_Icc hd2⟩

private lemma fderiv_eq_zero_of_basis {f : Vec3 → ℝ} {p : Vec3}
    (h0 : fderiv ℝ f p (single 0 1) = 0) (h1 : fderiv ℝ f p (single 1 1) = 0)
    (h2 : fderiv ℝ f p (single 2 1) = 0) : fderiv ℝ f p = 0 := by
  ext v
  have hv : v = v 0 • single (0 : Fin 3) 1 + v 1 • single (1 : Fin 3) 1 +
      v 2 • single (2 : Fin 3) 1 := by ext i; fin_cases i <;> simp
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, h0, h1, h2]; simp

private lemma poly2_vanish_three_pts {A B C y₀ δ : ℝ} (hδ : δ ≠ 0)
    (hm : A * (y₀ - δ) ^ 2 + B * (y₀ - δ) + C = 0)
    (hz : A * y₀ ^ 2 + B * y₀ + C = 0)
    (hp : A * (y₀ + δ) ^ 2 + B * (y₀ + δ) + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have hA : A = 0 := (mul_eq_zero.mp (by linarith : 2 * δ ^ 2 * A = 0)).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hδ))
  rw [hA] at hm hz hp
  have hB : B = 0 := (mul_eq_zero.mp (by linarith : 2 * δ * B = 0)).resolve_left
    (mul_ne_zero (by norm_num) hδ)
  rw [hB] at hz; exact ⟨hA, hB, by linarith⟩

private lemma lin_vanish_two_pts {B C y₀ δ : ℝ} (hδ : δ ≠ 0)
    (hm : B * (y₀ - δ) + C = 0) (hp : B * (y₀ + δ) + C = 0) : B = 0 ∧ C = 0 := by
  have hB : B = 0 := (mul_eq_zero.mp (by linarith : 2 * δ * B = 0)).resolve_left
    (mul_ne_zero (by norm_num) hδ)
  rw [hB] at hm; exact ⟨hB, by linarith⟩

/-! ### 2. Local characteristic velocity derivatives and global classification -/

section VelocityClassification

/-- Local partial-derivative and vorticity-component extraction (`arXiv:2307.08522v2`, Section 3):
on any open set $U \subseteq \mathbb{R}^3$ where $u \in C^2(U)$ satisfies $\mathrm{div}\, u = 0$,
$\nabla \times u = \Lambda$, and the linearized vorticity PDE Eq. (2.5) with
$\beta \ne 0$ and $\Lambda_2 + 2\Omega \ne 0$, evaluating the induced polynomial identities along
characteristic curves yields $\Lambda_3 = 0$, $\nabla u_0 = 0$, $\nabla u_1 = 0$,
$u_1 = \frac{2\Omega\Lambda_1}{\beta}$, and $\nabla u_2 = (-\Lambda_2, \Lambda_1, 0)$ at every
$p \in U$. -/
theorem local_characteristic_velocity_derivs {Ω β : ℝ} {Λ : Vec3} {U : Set Vec3}
    {u : Vec3 → Vec3} (hopen : IsOpen U) (hα : Λ 1 + 2 * Ω ≠ 0) (hβ : β ≠ 0)
    (hu : ContDiffOn ℝ 2 u U) (hdiv : ∀ p ∈ U, spatialDiv u p = 0)
    (hvort : ∀ p ∈ U, vecCurl u p = Λ)
    (hpde : ∀ p ∈ U,
      (Λ 0 * fderiv ℝ (fun q ↦ u q 0) p (single 0 1) +
        (2 * Ω + Λ 1) * fderiv ℝ (fun q ↦ u q 0) p (single 1 1) +
        (Λ 2 + β * p 1) * fderiv ℝ (fun q ↦ u q 0) p (single 2 1) = 0) ∧
      (Λ 0 * fderiv ℝ (fun q ↦ u q 1) p (single 0 1) +
        (2 * Ω + Λ 1) * fderiv ℝ (fun q ↦ u q 1) p (single 1 1) +
        (Λ 2 + β * p 1) * fderiv ℝ (fun q ↦ u q 1) p (single 2 1) = 0) ∧
      (Λ 0 * fderiv ℝ (fun q ↦ u q 2) p (single 0 1) +
        (2 * Ω + Λ 1) * fderiv ℝ (fun q ↦ u q 2) p (single 1 1) +
        (Λ 2 + β * p 1) * fderiv ℝ (fun q ↦ u q 2) p (single 2 1) - β * u p 1 = 0))
    {p₀ : Vec3} (hp₀ : p₀ ∈ U) :
    Λ 2 = 0 ∧
    fderiv ℝ (fun q ↦ u q 0) p₀ = 0 ∧
    fderiv ℝ (fun q ↦ u q 1) p₀ = 0 ∧
    u p₀ 1 = 2 * Ω * Λ 0 / β ∧
    fderiv ℝ (fun q ↦ u q 2) p₀ (single 0 1) = -Λ 1 ∧
    fderiv ℝ (fun q ↦ u q 2) p₀ (single 1 1) = Λ 0 ∧
    fderiv ℝ (fun q ↦ u q 2) p₀ (single 2 1) = 0 := by
  set y₀ : ℝ := p₀ 1
  set m₀ : ℝ := charCoordM Ω β Λ p₀
  set n₀ : ℝ := charCoordN Ω β Λ p₀
  let Ψ : Vec3 × ℝ → Vec3 := fun w ↦
    charInvPoint Ω β Λ (charCoordM Ω β Λ w.1) w.2 (charCoordN Ω β Λ w.1)
  have hΨ_cont : Continuous Ψ :=
    (continuous_charInvPoint_uncurry Ω β Λ).comp
      (((continuous_charCoordM Ω β Λ).comp continuous_fst).prodMk
        ((continuous_charCoordN Ω β Λ).comp continuous_fst) |>.prodMk continuous_snd)
  have hΨ_mem₀ : Ψ (p₀, y₀) ∈ U := by
    simpa [Ψ, y₀, charInvPoint_charCoord hα p₀] using hp₀
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp (hopen.preimage hΨ_cont) (p₀, y₀) hΨ_mem₀
  set δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  have hΨ_p₀ : ∀ s ∈ Icc (y₀ - 3 * δ / 2) (y₀ + 3 * δ / 2), Ψ (p₀, s) ∈ U := fun s hs ↦ by
    apply hε_ball
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    dsimp only; rw [abs_lt]
    have hδ_def : δ = ε / 2 := rfl
    constructor <;> linarith [hs.1, hs.2, hδ_def]
  let U₀ : ℝ × ℝ → ℝ := fun mn ↦ u (charInvPoint Ω β Λ mn.1 y₀ mn.2) 0
  let V₀ : ℝ × ℝ → ℝ := fun mn ↦ u (charInvPoint Ω β Λ mn.1 y₀ mn.2) 1
  let W₀ : ℝ × ℝ → ℝ := fun mn ↦
    u (charInvPoint Ω β Λ mn.1 y₀ mn.2) 2 - β * y₀ / (Λ 1 + 2 * Ω) * V₀ mn
  have hγ₀_mem : charInvPoint Ω β Λ m₀ y₀ n₀ ∈ U := by
    simpa [m₀, n₀, y₀, charInvPoint_charCoord hα p₀] using hp₀
  have hcoord_mn : ∀ k : Fin 3, DifferentiableAt ℝ
      (fun mn : ℝ × ℝ ↦ u (charInvPoint Ω β Λ mn.1 y₀ mn.2) k) (m₀, n₀) := fun k ↦ by
    change DifferentiableAt ℝ
      ((fun q ↦ u q k) ∘ fun mn : ℝ × ℝ ↦ charInvPoint Ω β Λ mn.1 y₀ mn.2) (m₀, n₀)
    exact ((proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp _
      ((hu.contDiffAt (hopen.mem_nhds hγ₀_mem)).differentiableAt (by norm_num))).comp
      (m₀, n₀) ((differentiable_charInvPoint_mn Ω β y₀ Λ) (m₀, n₀))
  have hU₀_diff : DifferentiableAt ℝ U₀ (m₀, n₀) := hcoord_mn 0
  have hV₀_diff : DifferentiableAt ℝ V₀ (m₀, n₀) := hcoord_mn 1
  have hW₀_diff : DifferentiableAt ℝ W₀ (m₀, n₀) :=
    (hcoord_mn 2).sub (hV₀_diff.const_mul _)
  set Um : ℝ := fderiv ℝ U₀ (m₀, n₀) (1, 0)
  set Un : ℝ := fderiv ℝ U₀ (m₀, n₀) (0, 1)
  set Vm : ℝ := fderiv ℝ V₀ (m₀, n₀) (1, 0)
  set Vn : ℝ := fderiv ℝ V₀ (m₀, n₀) (0, 1)
  set Wm : ℝ := fderiv ℝ W₀ (m₀, n₀) (1, 0)
  set Wn : ℝ := fderiv ℝ W₀ (m₀, n₀) (0, 1)
  have hslice_deriv : ∀ y ∈ Ioo (y₀ - 3 * δ / 2) (y₀ + 3 * δ / 2),
      let q := charInvPoint Ω β Λ m₀ y n₀
      q ∈ U ∧
      fderiv ℝ (fun r ↦ u r 0) q (single 0 1) = (Λ 1 + 2 * Ω) * Um ∧
      fderiv ℝ (fun r ↦ u r 0) q (single 1 1) = -Λ 0 * Um + (Λ 2 + β * y) * Un ∧
      fderiv ℝ (fun r ↦ u r 0) q (single 2 1) = -(Λ 1 + 2 * Ω) * Un ∧
      fderiv ℝ (fun r ↦ u r 1) q (single 0 1) = (Λ 1 + 2 * Ω) * Vm ∧
      fderiv ℝ (fun r ↦ u r 1) q (single 1 1) = -Λ 0 * Vm + (Λ 2 + β * y) * Vn ∧
      fderiv ℝ (fun r ↦ u r 1) q (single 2 1) = -(Λ 1 + 2 * Ω) * Vn ∧
      fderiv ℝ (fun r ↦ u r 2) q (single 0 1) = (Λ 1 + 2 * Ω) * Wm + β * y * Vm ∧
      fderiv ℝ (fun r ↦ u r 2) q (single 1 1) =
        -Λ 0 * Wm + (Λ 2 + β * y) * Wn + β / (Λ 1 + 2 * Ω) * V₀ (m₀, n₀) +
        β * y / (Λ 1 + 2 * Ω) * (-Λ 0 * Vm + (Λ 2 + β * y) * Vn) ∧
      fderiv ℝ (fun r ↦ u r 2) q (single 2 1) = -(Λ 1 + 2 * Ω) * Wn - β * y * Vn := by
    intro y hy
    dsimp only
    set q := charInvPoint Ω β Λ m₀ y n₀
    have hy₀_Icc : y₀ ∈ Icc (y₀ - 3 * δ / 2) (y₀ + 3 * δ / 2) := ⟨by linarith, by linarith⟩
    have hq_mem : q ∈ U := hΨ_p₀ y (Ioo_subset_Icc_self hy)
    have hq_tube : ∀ s ∈ Icc (y₀ - 3 * δ / 2) (y₀ + 3 * δ / 2), Ψ (q, s) ∈ U := fun s hs ↦ by
      have hΨ_eq : Ψ (q, s) = Ψ (p₀, s) := by
        simp [Ψ, q, m₀, n₀, charCoordM_charInvPoint hα, charCoordN_charInvPoint hα]
      rw [hΨ_eq]; exact hΨ_p₀ s hs
    obtain ⟨Wq, Jq, hWq_open, hJq_open, hq_Wq, hIcc_Jq, htube⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc (hopen.preimage hΨ_cont)
        (by rintro ⟨r, s⟩ ⟨hr, hs⟩; dsimp only at hr hs
            rw [mem_singleton_iff.mp hr]; exact hq_tube s hs)
    have hy_in_Ioo : {r : Vec3 | r 1 ∈ Ioo (y₀ - 3 * δ / 2) (y₀ + 3 * δ / 2)} ∈ 𝓝 q :=
      (isOpen_Ioo.preimage (proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mem_nhds hy
    have hnhds : ∀ᶠ r in 𝓝 q,
        u r 0 = U₀ (charCoordM Ω β Λ r, charCoordN Ω β Λ r) ∧
        u r 1 = V₀ (charCoordM Ω β Λ r, charCoordN Ω β Λ r) ∧
        u r 2 = W₀ (charCoordM Ω β Λ r, charCoordN Ω β Λ r) +
          β * r 1 / (Λ 1 + 2 * Ω) * V₀ (charCoordM Ω β Λ r, charCoordN Ω β Λ r) := by
      filter_upwards [hWq_open.mem_nhds (hq_Wq (mem_singleton q)), hy_in_Ioo] with r hrW hr1
      have hcurve_r : ∀ s ∈ Icc (y₀ - 3 * δ / 2) (y₀ + 3 * δ / 2),
          charInvPoint Ω β Λ (charCoordM Ω β Λ r) s (charCoordN Ω β Λ r) ∈ U := fun s hs ↦ by
        have hmem : Ψ (r, s) ∈ U := htube (mk_mem_prod hrW (hIcc_Jq hs))
        exact hmem
      have hinv := charInvPoint_invariants_on_Icc hopen hα hu hpde
        hcurve_r (Ioo_subset_Icc_self hr1) hy₀_Icc
      rw [charInvPoint_charCoord hα r] at hinv
      refine ⟨hinv.1, hinv.2.1, ?_⟩
      rw [hinv.2.1] at hinv; dsimp only [W₀, V₀]; linarith [hinv.2.2]
    have hmn_q : (charCoordM Ω β Λ q, charCoordN Ω β Λ q) = (m₀, n₀) := by
      simp [q, charCoordM_charInvPoint hα, charCoordN_charInvPoint hα]
    have hmn_fderiv : HasFDerivAt (fun r : Vec3 ↦ (charCoordM Ω β Λ r, charCoordN Ω β Λ r))
        (((Λ 1 + 2 * Ω) • (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) -
          Λ 0 • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)).prod
          ((Λ 2 + β * q 1) • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) -
          (Λ 1 + 2 * Ω) • (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ))) q :=
      (hasFDerivAt_charCoordM Ω β Λ q).prodMk (hasFDerivAt_charCoordN Ω β Λ q)
    have hcomp_diff : ∀ {F : ℝ × ℝ → ℝ}, DifferentiableAt ℝ F (m₀, n₀) →
        DifferentiableAt ℝ (fun r ↦ F (charCoordM Ω β Λ r, charCoordN Ω β Λ r)) q := by
      intro F hF
      have hF_q : DifferentiableAt ℝ F (charCoordM Ω β Λ q, charCoordN Ω β Λ q) := by
        rw [hmn_q]; exact hF
      exact hF_q.comp q hmn_fderiv.differentiableAt
    have hchain : ∀ {F : ℝ × ℝ → ℝ}, DifferentiableAt ℝ F (m₀, n₀) →
        ∀ i : Fin 3,
          fderiv ℝ (fun r ↦ F (charCoordM Ω β Λ r, charCoordN Ω β Λ r)) q (single i 1) =
            fderiv ℝ F (m₀, n₀) (1, 0) *
              (if i = 0 then Λ 1 + 2 * Ω else if i = 1 then -Λ 0 else 0) +
            fderiv ℝ F (m₀, n₀) (0, 1) *
              (if i = 0 then 0 else if i = 1 then Λ 2 + β * y else -(Λ 1 + 2 * Ω)) := by
      intro F hF i
      have hF' : HasFDerivAt F (fderiv ℝ F (charCoordM Ω β Λ q, charCoordN Ω β Λ q))
          (charCoordM Ω β Λ q, charCoordN Ω β Λ q) := by
        rw [hmn_q]; exact hF.hasFDerivAt
      have hc := hF'.comp q hmn_fderiv
      change fderiv ℝ (F ∘ fun r : Vec3 ↦ (charCoordM Ω β Λ r, charCoordN Ω β Λ r)) q
        (single i 1) = _
      rw [hc.fderiv]; dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
      set c₁ : ℝ := ((Λ 1 + 2 * Ω) • (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) -
        Λ 0 • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)) (single i 1)
      set c₂ : ℝ := ((Λ 2 + β * q 1) • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) -
        (Λ 1 + 2 * Ω) • (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ)) (single i 1)
      have hpair : (c₁, c₂) = c₁ • ((1 : ℝ), (0 : ℝ)) + c₂ • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hmn_q]
      have hq1 : q 1 = y := charInvPoint_apply_one Ω β Λ m₀ y n₀
      simp only [c₁, c₂, hq1]; fin_cases i <;> simp <;> ring
    have heq0 : (fun r ↦ u r 0) =ᶠ[𝓝 q]
        fun r ↦ U₀ (charCoordM Ω β Λ r, charCoordN Ω β Λ r) := hnhds.mono fun _ h ↦ h.1
    have heq1 : (fun r ↦ u r 1) =ᶠ[𝓝 q]
        fun r ↦ V₀ (charCoordM Ω β Λ r, charCoordN Ω β Λ r) := hnhds.mono fun _ h ↦ h.2.1
    have hcoeff_diff : DifferentiableAt ℝ (fun r : Vec3 ↦ β * r 1 / (Λ 1 + 2 * Ω)) q := by
      have hfn : (fun r : Vec3 ↦ β * r 1 / (Λ 1 + 2 * Ω)) =
          fun r : Vec3 ↦ (β * r 1) * (Λ 1 + 2 * Ω)⁻¹ := by ext r; rw [div_eq_mul_inv]
      rw [hfn]; exact ((proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiableAt.const_mul β).mul_const _
    have hcoeff_fd : ∀ i : Fin 3,
        fderiv ℝ (fun r : Vec3 ↦ β * r 1 / (Λ 1 + 2 * Ω)) q (single i 1) =
          if i = 1 then β / (Λ 1 + 2 * Ω) else 0 := fun i ↦ by
      have h1 : HasFDerivAt (fun r : Vec3 ↦ β * r 1 / (Λ 1 + 2 * Ω))
          ((β / (Λ 1 + 2 * Ω)) • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)) q := by
        convert ((proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_mul β).mul_const
          (Λ 1 + 2 * Ω)⁻¹ using 1
        · ext r; simp [div_eq_mul_inv]
        · ext v; simp [div_eq_mul_inv]; ring
      rw [h1.fderiv]; fin_cases i <;> simp
    have hdu2 : ∀ i : Fin 3, fderiv ℝ (fun r ↦ u r 2) q (single i 1) =
        fderiv ℝ (fun r ↦ W₀ (charCoordM Ω β Λ r, charCoordN Ω β Λ r)) q (single i 1) +
        (fderiv ℝ (fun r : Vec3 ↦ β * r 1 / (Λ 1 + 2 * Ω)) q (single i 1) *
          V₀ (charCoordM Ω β Λ q, charCoordN Ω β Λ q) + β * q 1 / (Λ 1 + 2 * Ω) *
          fderiv ℝ (fun r ↦ V₀ (charCoordM Ω β Λ r, charCoordN Ω β Λ r)) q (single i 1)) :=
      fun i ↦ by
        have hd := (hcomp_diff hW₀_diff).hasFDerivAt.add
          (hcoeff_diff.hasFDerivAt.mul (hcomp_diff hV₀_diff).hasFDerivAt)
        have heq2' : (fun r ↦ u r 2) =ᶠ[𝓝 q]
            ((fun r ↦ W₀ (charCoordM Ω β Λ r, charCoordN Ω β Λ r)) +
              (fun r ↦ β * r 1 / (Λ 1 + 2 * Ω)) *
                fun r ↦ V₀ (charCoordM Ω β Λ r, charCoordN Ω β Λ r)) :=
          hnhds.mono fun _ h ↦ h.2.2
        rw [heq2'.fderiv_eq, hd.fderiv]; simp [add_apply, smul_apply, smul_eq_mul]; ring
    refine ⟨hq_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [heq0.fderiv_eq, hchain hU₀_diff 0]; simp [Um]; ring
    · rw [heq0.fderiv_eq, hchain hU₀_diff 1]; simp [Um, Un]; ring
    · rw [heq0.fderiv_eq, hchain hU₀_diff 2]; simp [Un]; ring
    · rw [heq1.fderiv_eq, hchain hV₀_diff 0]; simp [Vm]; ring
    · rw [heq1.fderiv_eq, hchain hV₀_diff 1]; simp [Vm, Vn]; ring
    · rw [heq1.fderiv_eq, hchain hV₀_diff 2]; simp [Vn]; ring
    · rw [hdu2 0, hchain hW₀_diff 0, hchain hV₀_diff 0, hcoeff_fd 0]
      simp only [zero_ne_one, ↓reduceIte, mul_zero, add_zero, zero_mul,
        charInvPoint_apply_one, q]; field_simp [hα]; ring
    · rw [hdu2 1, hchain hW₀_diff 1, hchain hV₀_diff 1, hcoeff_fd 1]
      simp only [↓reduceIte, one_ne_zero, hmn_q, charInvPoint_apply_one, q]; ring
    · rw [hdu2 2, hchain hW₀_diff 2, hchain hV₀_diff 2, hcoeff_fd 2]
      simp only [Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, zero_mul,
        charInvPoint_apply_one, q]; field_simp [hα]; ring
  have hpoly_y : ∀ y ∈ Ioo (y₀ - 3 * δ / 2) (y₀ + 3 * δ / 2),
      ((Λ 1 + 2 * Ω) * Um - Λ 0 * Vm + Λ 2 * Vn - (Λ 1 + 2 * Ω) * Wn = 0) ∧
      ((β ^ 2 / (Λ 1 + 2 * Ω) * Vn) * y ^ 2 +
        (β * Wn - Λ 0 * β / (Λ 1 + 2 * Ω) * Vm + β * Λ 2 / (Λ 1 + 2 * Ω) * Vn) * y +
        (-Λ 0 * Wm + Λ 2 * Wn + β / (Λ 1 + 2 * Ω) * V₀ (m₀, n₀) +
          (Λ 1 + 2 * Ω) * Vn - Λ 0) = 0) ∧
      ((-β * Vm) * y + (-(Λ 1 + 2 * Ω) * Un - (Λ 1 + 2 * Ω) * Wm - Λ 1) = 0) ∧
      ((-β * Un) * y + ((Λ 1 + 2 * Ω) * Vm + Λ 0 * Um - Λ 2 * Un - Λ 2) = 0) := by
    intro y hy
    obtain ⟨hqU, du00, du01, du02, du10, du11, du12, du20, du21, du22⟩ := hslice_deriv y hy
    have hd := hdiv _ hqU
    simp only [spatialDiv_apply, Fin.sum_univ_three] at hd
    rw [du00, du11, du22] at hd
    have hc := hvort _ hqU
    have hc0 := congr_arg (fun v : Vec3 ↦ v 0) hc
    have hc1 := congr_arg (fun v : Vec3 ↦ v 1) hc
    have hc2 := congr_arg (fun v : Vec3 ↦ v 2) hc
    simp only [vecCurl_apply, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two]
      at hc0 hc1 hc2
    rw [du21, du12] at hc0; rw [du02, du20] at hc1; rw [du10, du01] at hc2
    refine ⟨by linarith, ?_, by linarith, by linarith⟩
    have h0' : (-Λ 0 * Wm + (Λ 2 + β * y) * Wn + β / (Λ 1 + 2 * Ω) * V₀ (m₀, n₀) +
        β * y / (Λ 1 + 2 * Ω) * (-Λ 0 * Vm + (Λ 2 + β * y) * Vn)) -
        -(Λ 1 + 2 * Ω) * Vn - Λ 0 = 0 := by linarith
    convert h0' using 1; field_simp [hα]; ring
  have hy_m : y₀ - δ ∈ Ioo (y₀ - 3 * δ / 2) (y₀ + 3 * δ / 2) := ⟨by linarith, by linarith⟩
  have hy_z : y₀ ∈ Ioo (y₀ - 3 * δ / 2) (y₀ + 3 * δ / 2) := ⟨by linarith, by linarith⟩
  have hy_p : y₀ + δ ∈ Ioo (y₀ - 3 * δ / 2) (y₀ + 3 * δ / 2) := ⟨by linarith, by linarith⟩
  obtain ⟨hdiv_eq, hc0_m, hc1_m, hc2_m⟩ := hpoly_y (y₀ - δ) hy_m
  obtain ⟨_, hc0_z, _, _⟩ := hpoly_y y₀ hy_z
  obtain ⟨_, hc0_p, hc1_p, hc2_p⟩ := hpoly_y (y₀ + δ) hy_p
  obtain ⟨hUn_b, hΛ2_c⟩ := lin_vanish_two_pts hδ_pos.ne' hc2_m hc2_p
  have hUn : Un = 0 := (mul_eq_zero.mp hUn_b).resolve_left (neg_ne_zero.mpr hβ)
  obtain ⟨hVm_b, hWm_c⟩ := lin_vanish_two_pts hδ_pos.ne' hc1_m hc1_p
  have hVm : Vm = 0 := (mul_eq_zero.mp hVm_b).resolve_left (neg_ne_zero.mpr hβ)
  obtain ⟨hVn_a, hWn_b, hV0_c⟩ := poly2_vanish_three_pts hδ_pos.ne' hc0_m hc0_z hc0_p
  have hVn : Vn = 0 :=
    (mul_eq_zero.mp hVn_a).resolve_left (div_ne_zero (pow_ne_zero 2 hβ) hα)
  have hWn : Wn = 0 := by
    rw [hVm, hVn] at hWn_b
    exact (mul_eq_zero.mp (by linarith : β * Wn = 0)).resolve_left hβ
  have hUm : Um = 0 := by
    rw [hVm, hVn, hWn] at hdiv_eq
    exact (mul_eq_zero.mp (by linarith : (Λ 1 + 2 * Ω) * Um = 0)).resolve_left hα
  have hΛ2 : Λ 2 = 0 := by rw [hVm, hUm, hUn] at hΛ2_c; linarith
  have hWm_eq : (Λ 1 + 2 * Ω) * Wm = -Λ 1 := by rw [hUn] at hWm_c; linarith
  have hV0_eq : V₀ (m₀, n₀) = 2 * Ω * Λ 0 / β := by
    rw [hWn, hVn] at hV0_c
    have hmul : -Λ 0 * ((Λ 1 + 2 * Ω) * Wm) + β * V₀ (m₀, n₀) - (Λ 1 + 2 * Ω) * Λ 0 = 0 := by
      have := congr_arg (fun x ↦ x * (Λ 1 + 2 * Ω)) hV0_c
      dsimp only at this; rw [zero_mul] at this
      convert this using 1; field_simp [hα]; ring
    rw [hWm_eq] at hmul
    field_simp [hβ]; linarith
  obtain ⟨_, du00, du01, du02, du10, du11, du12, du20, du21, du22⟩ := hslice_deriv y₀ hy_z
  have hq_eq_p₀ : charInvPoint Ω β Λ m₀ y₀ n₀ = p₀ := charInvPoint_charCoord hα p₀
  rw [hq_eq_p₀] at du00 du01 du02 du10 du11 du12 du20 du21 du22
  refine ⟨hΛ2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply fderiv_eq_zero_of_basis
    · rw [du00, hUm, mul_zero]
    · rw [du01, hUm, hUn]; ring
    · rw [du02, hUn]; ring
  · apply fderiv_eq_zero_of_basis
    · rw [du10, hVm, mul_zero]
    · rw [du11, hVm, hVn]; ring
    · rw [du12, hVn]; ring
  · have hup1 : u p₀ 1 = V₀ (m₀, n₀) := by simp [V₀, hq_eq_p₀]
    rw [hup1, hV0_eq]
  · rw [du20, hVm, mul_zero, add_zero, hWm_eq]
  · rw [du21, hWn, hVm, hVn, hV0_eq]
    have h1 : -Λ 0 * Wm + (Λ 2 + β * y₀) * 0 + β / (Λ 1 + 2 * Ω) * (2 * Ω * Λ 0 / β) +
        β * y₀ / (Λ 1 + 2 * Ω) * (-Λ 0 * 0 + (Λ 2 + β * y₀) * 0) =
        (-Λ 0 * ((Λ 1 + 2 * Ω) * Wm) + 2 * Ω * Λ 0) / (Λ 1 + 2 * Ω) := by
      field_simp [hα, hβ]; ring
    rw [h1, hWm_eq]; field_simp [hα]
  · rw [du22, hWn, hVn]; ring

/-- Global connected-layer velocity classification (`arXiv:2307.08522v2`, Section 3, line 212):
on any open spacetime domain `layerSpacetime I D` whose spatial slices `D t` are open and connected,
any $C^2$ divergence-free velocity field with constant vorticity $\Lambda$ satisfying the linearized
vorticity PDE Eq. (2.5) ($\beta \ne 0$, $\Lambda_2 + 2\Omega \ne 0$) has $\Lambda_3 = 0$
and takes the exact form
$u(x, y, z, t) = a(t)$, $v(x, y, z, t) = \frac{2\Omega\Lambda_1}{\beta}$,
$w(x, y, z, t) = b(t) - \Lambda_2 x + \Lambda_1 y$, with $a, b$ differentiable on $I$. -/
theorem constantVorticity_velocity_structure {Ω β : ℝ} {Λ : Vec3} {I : Set ℝ}
    {D : ℝ → Set Vec3} {vel : Vec3 → ℝ → Vec3}
    (hopen_st : IsOpen (layerSpacetime I D))
    (hopen : ∀ t ∈ I, IsOpen (D t))
    (hconn : ∀ t ∈ I, IsConnected (D t))
    (hu : ContDiffOn ℝ 2 (Function.uncurry vel) (layerSpacetime I D))
    (hdiv : ∀ t ∈ I, ∀ p ∈ D t, spatialDiv (fun q ↦ vel q t) p = 0)
    (hvort : HasConstantVorticityOn Λ I D vel)
    (hpde : IsLinearizedVorticityPDEOn Ω β Λ I D vel)
    (hβ : β ≠ 0) (hα : Λ 1 + 2 * Ω ≠ 0) :
    ∃ a b : ℝ → ℝ,
      ∀ t ∈ I,
        DifferentiableAt ℝ a t ∧
        DifferentiableAt ℝ b t ∧
        Λ 2 = 0 ∧
        ∀ p ∈ D t,
          vel p t 0 = a t ∧
          vel p t 1 = 2 * Ω * Λ 0 / β ∧
          vel p t 2 = b t - Λ 1 * p 0 + Λ 0 * p 1 := by
  classical
  let a : ℝ → ℝ := fun t ↦ if ht : t ∈ I then vel (hconn t ht).nonempty.some t 0 else 0
  let b : ℝ → ℝ := fun t ↦ if ht : t ∈ I then
    vel (hconn t ht).nonempty.some t 2 +
      Λ 1 * (hconn t ht).nonempty.some 0 - Λ 0 * (hconn t ht).nonempty.some 1 else 0
  have hspatial : ∀ t ∈ I, Λ 2 = 0 ∧ ∀ p ∈ D t,
      vel p t 0 = a t ∧
      vel p t 1 = 2 * Ω * Λ 0 / β ∧
      vel p t 2 = b t - Λ 1 * p 0 + Λ 0 * p 1 := by
    intro t ht
    have hu_t : ContDiffOn ℝ 2 (fun q ↦ vel q t) (D t) :=
      hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hq ↦ ⟨ht, hq⟩
    have hloc (p : Vec3) (hp : p ∈ D t) := local_characteristic_velocity_derivs (hopen t ht)
      hα hβ hu_t (hdiv t ht) (hvort t ht) (hpde t ht) hp
    set p₀ := (hconn t ht).nonempty.some
    have hp₀ : p₀ ∈ D t := (hconn t ht).nonempty.some_mem
    have ha_eq : a t = vel p₀ t 0 := by dsimp only [a]; rw [dite_eq_left]; exact ht
    have hb_eq : b t = vel p₀ t 2 + Λ 1 * p₀ 0 - Λ 0 * p₀ 1 := by
      dsimp only [b]; rw [dite_eq_left]; exact ht
    have hcomp_on : ∀ k : Fin 3, DifferentiableOn ℝ (fun q ↦ vel q t k) (D t) := fun k ↦
      (proj k : Vec3 →L[ℝ] ℝ).differentiable.comp_differentiableOn
        (hu_t.differentiableOn (by norm_num))
    refine ⟨(hloc p₀ hp₀).1, fun p hp ↦ ?_⟩
    have hu0_const : vel p t 0 = vel p₀ t 0 :=
      (hopen t ht).is_const_of_fderiv_eq_zero (hconn t ht).isPreconnected (hcomp_on 0)
        (fun q hq ↦ (hloc q hq).2.1) hp hp₀
    let g : Vec3 → ℝ := fun q ↦ vel q t 2 + Λ 1 * q 0 - Λ 0 * q 1
    have hg_diff : DifferentiableOn ℝ g (D t) :=
      ((hcomp_on 2).add (((proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiable.const_mul
        (Λ 1)).differentiableOn)).sub
        (((proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiable.const_mul (Λ 0)).differentiableOn)
    have hg_fd : ∀ q ∈ D t, fderiv ℝ g q = 0 := fun q hq ↦ by
      have h2 : DifferentiableAt ℝ (fun r ↦ vel r t 2) q :=
        (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiableAt.comp q
          ((hu_t.contDiffAt ((hopen t ht).mem_nhds hq)).differentiableAt (by norm_num))
      have hsum := (h2.hasFDerivAt.add
        ((proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_mul (Λ 1))).sub
        ((proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_mul (Λ 0))
      have hg_eq : g = (((fun r ↦ vel r t 2) + fun y ↦ Λ 1 * (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) y) -
          fun y ↦ Λ 0 * (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) y) := rfl
      apply fderiv_eq_zero_of_basis
      · rw [hg_eq, hsum.fderiv]; simp [(hloc q hq).2.2.2.2.1]
      · rw [hg_eq, hsum.fderiv]; simp [(hloc q hq).2.2.2.2.2.1]
      · rw [hg_eq, hsum.fderiv]; simp [(hloc q hq).2.2.2.2.2.2]
    have hg_const : g p = g p₀ :=
      (hopen t ht).is_const_of_fderiv_eq_zero (hconn t ht).isPreconnected hg_diff hg_fd hp hp₀
    refine ⟨by rw [hu0_const, ha_eq], (hloc p hp).2.2.2.1, ?_⟩
    dsimp only [g] at hg_const; linarith
  refine ⟨a, b, fun t ht ↦ ?_⟩
  obtain ⟨hΛ2, hform⟩ := hspatial t ht
  set p₀ := (hconn t ht).nonempty.some
  have hp₀ : p₀ ∈ D t := (hconn t ht).nonempty.some_mem
  have hnhds : ∀ᶠ s in 𝓝 t, s ∈ I ∧ p₀ ∈ D s :=
    (hopen_st.preimage (continuous_const.prodMk continuous_id)).mem_nhds ⟨ht, hp₀⟩
  have hvel_dt : DifferentiableAt ℝ (fun s ↦ vel p₀ s) t :=
    ((hu.contDiffAt (hopen_st.mem_nhds ⟨ht, hp₀⟩)).differentiableAt (by norm_num)).comp t
      ((differentiableAt_const p₀).prodMk differentiableAt_id)
  have ha_ev : a =ᶠ[𝓝 t] fun s ↦ vel p₀ s 0 :=
    hnhds.mono fun s ⟨hsI, hsp₀⟩ ↦ ((hspatial s hsI).2 p₀ hsp₀).1.symm
  have hb_ev : b =ᶠ[𝓝 t] fun s ↦ vel p₀ s 2 + Λ 1 * p₀ 0 - Λ 0 * p₀ 1 :=
    hnhds.mono fun s ⟨hsI, hsp₀⟩ ↦ by
      have hw := ((hspatial s hsI).2 p₀ hsp₀).2.2; linarith
  have ha_diff : DifferentiableAt ℝ a t :=
    ((proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiableAt.comp t hvel_dt).congr_of_eventuallyEq
      ha_ev
  have hb_diff : DifferentiableAt ℝ b t :=
    ((((proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiableAt.comp t hvel_dt).add_const
      (Λ 1 * p₀ 0)).sub_const (Λ 0 * p₀ 1)).congr_of_eventuallyEq hb_ev
  exact ⟨ha_diff, hb_diff, hΛ2, hform⟩

end VelocityClassification

/-! ### 3. Flat-bed impermeability specialization -/

section FlatBedSpecialization

/-- Flat-bed specialization (`arXiv:2307.08522v2`, Section 3, line 213): when the lower boundary
is a flat bed $z = -d$ with impermeability $w(x, y, -d, t) = 0$ and continuous velocity extension
to the closed strip $\overline{D}(t) = \{(x, y, z) \mid -d \le z \le \eta_1(x, y, t)\}$ over a
nonempty time set $I$, the constant vorticity vanishes ($\Lambda = 0$) and the velocity reduces
to a purely zonal time-dependent stream $u = (a(t), 0, 0)$ throughout $\overline{D}(t)$. -/
theorem constantVorticity_flatBed_structure {Ω β d : ℝ} {Λ : Vec3} {I : Set ℝ}
    {η₁ : ℝ → ℝ → ℝ → ℝ} {vel : Vec3 → ℝ → Vec3}
    (hopen_st : IsOpen (layerSpacetime I (layerDomain (fun _ _ _ ↦ -d) η₁)))
    (hη_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ η₁ q.1 q.2.1 q.2.2))
    (hη_gt : ∀ t ∈ I, ∀ x y : ℝ, -d < η₁ x y t)
    (hu : ContDiffOn ℝ 2 (Function.uncurry vel)
      (layerSpacetime I (layerDomain (fun _ _ _ ↦ -d) η₁)))
    (hu_cont : ∀ t ∈ I, ContinuousOn (fun p ↦ vel p t)
      (layerClosure (fun _ _ _ ↦ -d) η₁ t))
    (hdiv : ∀ t ∈ I, ∀ p ∈ layerDomain (fun _ _ _ ↦ -d) η₁ t,
      spatialDiv (fun q ↦ vel q t) p = 0)
    (hvort : HasConstantVorticityOn Λ I (layerDomain (fun _ _ _ ↦ -d) η₁) vel)
    (hpde : IsLinearizedVorticityPDEOn Ω β Λ I (layerDomain (fun _ _ _ ↦ -d) η₁) vel)
    (hbc : HasFlatBedKinematicBC d I vel)
    (hI : I.Nonempty) (hβ : β ≠ 0) (hα : Λ 1 + 2 * Ω ≠ 0) :
    Λ = 0 ∧
    ∃ a : ℝ → ℝ,
      ∀ t ∈ I,
        DifferentiableAt ℝ a t ∧
        ∀ p ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t,
          vel p t = spatialPos (a t) 0 0 := by
  have hη_slice : ∀ t : ℝ, Continuous fun q : ℝ × ℝ ↦ η₁ q.1 q.2 t := fun t ↦
    hη_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  obtain ⟨a, b, hvel⟩ := constantVorticity_velocity_structure hopen_st
    (fun t _ ↦ isOpen_layerDomain continuous_const (hη_slice t))
    (fun t ht ↦ isConnected_layerDomain continuous_const (hη_slice t) (hη_gt t ht))
    hu hdiv hvort hpde hβ hα
  have hclosure_form : ∀ t ∈ I, ∀ p ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t,
      vel p t 0 = a t ∧
      vel p t 1 = 2 * Ω * Λ 0 / β ∧
      vel p t 2 = b t - Λ 1 * p 0 + Λ 0 * p 1 := by
    intro t ht p hp
    have : (𝓝[layerDomain (fun _ _ _ ↦ -d) η₁ t] p).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (layerClosure_subset_closure_layerDomain (hη_gt t ht) hp)
    have ht_vel : Filter.Tendsto (fun q ↦ vel q t)
        (𝓝[layerDomain (fun _ _ _ ↦ -d) η₁ t] p) (𝓝 (vel p t)) :=
      (hu_cont t ht p hp).mono_left (nhdsWithin_mono p fun _ hq ↦ ⟨hq.1.le, hq.2.le⟩)
    have ht_coord : ∀ k : Fin 3, Filter.Tendsto (fun q ↦ vel q t k)
        (𝓝[layerDomain (fun _ _ _ ↦ -d) η₁ t] p) (𝓝 (vel p t k)) := fun k ↦
      ((proj k : Vec3 →L[ℝ] ℝ).continuous.tendsto _).comp ht_vel
    have haff_cont : Continuous fun q : Vec3 ↦ b t - Λ 1 * q 0 + Λ 0 * q 1 :=
      (continuous_const.sub (continuous_const.mul (proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).add
        (continuous_const.mul (proj (𝕜 := ℝ) (1 : Fin 3)).continuous)
    refine ⟨tendsto_nhds_unique_of_eventuallyEq (ht_coord 0) tendsto_const_nhds
        (eventually_nhdsWithin_of_forall fun q hq ↦ ((hvel t ht).2.2.2 q hq).1),
      tendsto_nhds_unique_of_eventuallyEq (ht_coord 1) tendsto_const_nhds
        (eventually_nhdsWithin_of_forall fun q hq ↦ ((hvel t ht).2.2.2 q hq).2.1),
      tendsto_nhds_unique_of_eventuallyEq (ht_coord 2) haff_cont.continuousWithinAt
        (eventually_nhdsWithin_of_forall fun q hq ↦ ((hvel t ht).2.2.2 q hq).2.2)⟩
  have hbed_vanish : ∀ t ∈ I, b t = 0 ∧ Λ 0 = 0 ∧ Λ 1 = 0 := fun t ht ↦ by
    have hbed : ∀ x y : ℝ, b t - Λ 1 * x + Λ 0 * y = 0 := fun x y ↦ by
      have hw := (hclosure_form t ht (spatialPos x y (-d))
        ⟨le_rfl, (hη_gt t ht x y).le⟩).2.2
      have h0 := hbc t ht x y
      simp only [spatialPos_apply_zero, spatialPos_apply_one] at hw; linarith
    have h00 := hbed 0 0; have h10 := hbed 1 0; have h01 := hbed 0 1
    refine ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨t₀, ht₀⟩ := hI
  obtain ⟨_, hΛ0, hΛ1⟩ := hbed_vanish t₀ ht₀
  have hΛ2 : Λ 2 = 0 := (hvel t₀ ht₀).2.2.1
  refine ⟨by ext i; fin_cases i <;> simp [hΛ0, hΛ1, hΛ2], a, fun t ht ↦ ⟨(hvel t ht).1, ?_⟩⟩
  intro p hp
  obtain ⟨hb0, _, _⟩ := hbed_vanish t ht
  obtain ⟨hc0, hc1, hc2⟩ := hclosure_form t ht p hp
  ext i; fin_cases i <;> simp [hc0, hc1, hc2, hb0, hΛ0, hΛ1]

end FlatBedSpecialization

end Papers.arxiv_2307_08522
end
