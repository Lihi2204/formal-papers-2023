module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "A simple approach to
   nonlinear nonholonomic systems with several examples", arXiv:2305.17136 (v1),
   https://arxiv.org/abs/2305.17136. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Basic
public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Nonlinear
public import Papers.arxiv_2305_17136.AmbientMechanics
public import Papers.arxiv_2305_17136.VirtualDisplacements
public import Papers.arxiv_2305_17136.KineticProjection
public import Papers.arxiv_2305_17136.VoronecEquations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Acceleration-Vector Equations, Gibbs–Appell Function, and Cartesian Reduction

Formalizes Section 3.2 ("The equations of motion via the acceleration vector") of Talamucci's
paper `arXiv:2305.17136v1`: Christoffel-type ambient acceleration coefficients,
repaired acceleration coefficients, second-derivative acceleration equations, the Gibbs–Appell
acceleration energy `S` and equations, and the scleronomic and Cartesian reductions.

## Main declarations

- `Papers.arxiv_2305_17136.accelXi`, `Papers.arxiv_2305_17136.accelEta`,
  `Papers.arxiv_2305_17136.accelZeta`, `Papers.arxiv_2305_17136.accelXi_symm`:
  Christoffel-type ambient acceleration coefficients.
- `Papers.arxiv_2305_17136.accelCoeffC`, `Papers.arxiv_2305_17136.accelCoeffD`,
  `Papers.arxiv_2305_17136.accelCoeffE`, `Papers.arxiv_2305_17136.accelCoeffG`:
  repaired acceleration-vector coefficients.
- `Papers.arxiv_2305_17136.constrainedAccelBase`, `Papers.arxiv_2305_17136.constrainedAccel`,
  `Papers.arxiv_2305_17136.deriv_deriv_param_eq_constrainedAccel`,
  `Papers.arxiv_2305_17136.deriv_momentum_eq_accel`,
  `Papers.arxiv_2305_17136.accelVoronecEquations_of_newton`:
  acceleration-vector equations of motion.
- `Papers.arxiv_2305_17136.gibbsAppellEnergy`,
  `Papers.arxiv_2305_17136.partialDeriv_gibbsAppellEnergy_eq`,
  `Papers.arxiv_2305_17136.gibbsAppellEquations_iff_nncEquations`:
  Gibbs–Appell acceleration energy `S` and equivalence with `(NNC)` equations.
- `Papers.arxiv_2305_17136.accelEta_eq_zero_of_scleronomic`,
  `Papers.arxiv_2305_17136.accelZeta_eq_zero_of_scleronomic`,
  `Papers.arxiv_2305_17136.accelCoeffC_cartesian_diag`,
  `Papers.arxiv_2305_17136.accelCoeffC_cartesian_offDiag`,
  `Papers.arxiv_2305_17136.accelCoeffD_cartesian`,
  `Papers.arxiv_2305_17136.accelCoeffE_cartesian`,
  `Papers.arxiv_2305_17136.accelCoeffG_cartesian`,
  `Papers.arxiv_2305_17136.accelCoeffG_cartesian_scleronomic`:
  scleronomic and Cartesian reductions.

## Source correspondence

`nonolesempi.tex`, Section 3.2 (lines 1628–1757).

## Formalization Notes

- `nonolesempi.tex:1678-1694`: `\label{coeffcdef}` places single-sum terms inside double sums
  `\sum_{\nu,\mu=1}^k` in `C_r^j` and `E_r^j`, and inside `\sum_{\nu,\mu,p=1}^k` in `G_r`,
  over-counting by factors `k` or `k^2` when `k ≥ 2`; repaired in `accelCoeffC`, `accelCoeffE`,
  and `accelCoeffG`.
- `nonolesempi.tex:1752-1755`: `\label{coeffrid}` omits the explicit-time term
  `\sum_{\nu=1}^k M^{(m+\nu)} (\partial_t \alpha_\nu) (\partial_{\dot{q}_r} \alpha_\nu)` in
  `G_r`; the paper's formula holds when `\alpha_\nu` are independent of `t`
  (`accelCoeffG_cartesian_scleronomic`), while `accelCoeffG_cartesian` gives the general form.
-/

public section

namespace Papers.arxiv_2305_17136

open PaperLib.Dynamics
open scoped Topology

section AccelerationCoefficients

variable {D n m κ : ℕ}

/-- Christoffel-type second spatial derivative pairing
`\xi_{a,b,c} = \partial_{q_a} \partial_{q_b} X^{(M)} \cdot \partial_{q_c} X`. -/
noncomputable def accelXi (mMass : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (a b c : Fin n) : ℝ :=
  dotProduct
    (linearMomentum mMass (fun p ↦ partialDeriv a (fun q' ↦ posParamPartial X q' t b p) q))
    (posParamPartial X q t c)

theorem accelXi_def (mMass : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (a b c : Fin n) :
    accelXi mMass X q t a b c = dotProduct
      (linearMomentum mMass (fun p ↦ partialDeriv a (fun q' ↦ posParamPartial X q' t b p) q))
      (posParamPartial X q t c) := by rfl

@[simp] theorem accelXi_apply (mMass : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (a b c : Fin n) :
    accelXi mMass X q t a b c = dotProduct
      (linearMomentum mMass (fun p ↦ partialDeriv a (fun q' ↦ posParamPartial X q' t b p) q))
      (posParamPartial X q t c) := by rfl

/-- Symmetry `\xi_{a,b,c} = \xi_{b,a,c}` when `q' ↦ X q' t` is `C^2` at `q`. -/
theorem accelXi_symm (mMass : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    {q : Fin n → ℝ} {t : ℝ} (hX : ∀ p : Fin D, ContDiffAt ℝ 2 (fun q' ↦ X q' t p) q)
    (a b c : Fin n) : accelXi mMass X q t a b c = accelXi mMass X q t b a c := by
  simp only [accelXi_apply]; congr 1; ext p
  simp only [linearMomentum_apply, posParamPartial_apply]
  exact congrArg (mMass p * ·) (partialDeriv_comm (hX p) a b)

/-- Mixed space-time second derivative pairing
`\eta_{a,b} = \partial_{q_a} \partial_t X^{(M)} \cdot \partial_{q_b} X`. -/
noncomputable def accelEta (mMass : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (a b : Fin n) : ℝ :=
  dotProduct
    (linearMomentum mMass (fun p ↦ partialDeriv a (fun q' ↦ timeParamPartial X q' t p) q))
    (posParamPartial X q t b)

theorem accelEta_def (mMass : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (a b : Fin n) :
    accelEta mMass X q t a b = dotProduct
      (linearMomentum mMass (fun p ↦ partialDeriv a (fun q' ↦ timeParamPartial X q' t p) q))
      (posParamPartial X q t b) := by rfl

@[simp] theorem accelEta_apply (mMass : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (a b : Fin n) :
    accelEta mMass X q t a b = dotProduct
      (linearMomentum mMass (fun p ↦ partialDeriv a (fun q' ↦ timeParamPartial X q' t p) q))
      (posParamPartial X q t b) := by rfl

/-- Pure second time derivative pairing `\zeta_a = \partial_t^2 X^{(M)} \cdot \partial_{q_a} X`.
-/
noncomputable def accelZeta (mMass : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (a : Fin n) : ℝ :=
  dotProduct (linearMomentum mMass (fun p ↦ deriv (fun s ↦ timeParamPartial X q s p) t))
    (posParamPartial X q t a)

theorem accelZeta_def (mMass : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (a : Fin n) :
    accelZeta mMass X q t a =
      dotProduct (linearMomentum mMass (fun p ↦ deriv (fun s ↦ timeParamPartial X q s p) t))
        (posParamPartial X q t a) := by rfl

@[simp] theorem accelZeta_apply (mMass : Fin D → ℝ) (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (q : Fin n → ℝ) (t : ℝ) (a : Fin n) :
    accelZeta mMass X q t a =
      dotProduct (linearMomentum mMass (fun p ↦ deriv (fun s ↦ timeParamPartial X q s p) t))
        (posParamPartial X q t a) := by rfl

private lemma posParamPartial_eventuallyEq_fderiv (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    {q : Fin n → ℝ} {t : ℝ}
    (hX : ∀ p : Fin D, ContDiffAt ℝ 2 (fun u : (Fin n → ℝ) × ℝ ↦ X u.1 u.2 p) (q, t))
    (i : Fin n) (p : Fin D) :
    (fun u : (Fin n → ℝ) × ℝ ↦ posParamPartial X u.1 u.2 i p) =ᶠ[𝓝 (q, t)]
      fun u ↦ fderiv ℝ (fun u' : (Fin n → ℝ) × ℝ ↦ X u'.1 u'.2 p) u (Pi.single i 1, 0) :=
  (((hX p).eventually (by norm_num)).mono fun _ hu ↦
    hu.differentiableAt (by norm_num)).mono fun ⟨q', s'⟩ hu ↦ by
      dsimp only; rw [posParamPartial_apply, partialDeriv_apply]
      simpa [Function.comp_def] using congrArg (fun L ↦ L (Pi.single i (1 : ℝ)))
        (HasFDerivAt.comp (f := fun x : Fin n → ℝ ↦ (x, s')) q' hu.hasFDerivAt
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) q' s')).fderiv

private lemma timeParamPartial_eventuallyEq_fderiv (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    {q : Fin n → ℝ} {t : ℝ}
    (hX : ∀ p : Fin D, ContDiffAt ℝ 2 (fun u : (Fin n → ℝ) × ℝ ↦ X u.1 u.2 p) (q, t))
    (p : Fin D) :
    (fun u : (Fin n → ℝ) × ℝ ↦ timeParamPartial X u.1 u.2 p) =ᶠ[𝓝 (q, t)]
      fun u ↦ fderiv ℝ (fun u' : (Fin n → ℝ) × ℝ ↦ X u'.1 u'.2 p) u (0, 1) :=
  (((hX p).eventually (by norm_num)).mono fun _ hu ↦
    hu.differentiableAt (by norm_num)).mono fun ⟨q', s'⟩ hu ↦ by
      dsimp only; rw [timeParamPartial_apply]
      simpa [Function.comp_def] using (HasFDerivAt.comp (f := fun s : ℝ ↦ (q', s)) s'
        hu.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) q' s')).hasDerivAt.deriv

private lemma snd_fderiv_eval_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) (d e : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y e) x d = fderiv ℝ (fderiv ℝ g) x d e := by
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simpa using congrArg (fun L ↦ L d) (fderiv_clm_apply hg' (differentiableAt_const e))

private lemma partialDeriv_fderiv_left {g : (Fin n → ℝ) × ℝ → ℝ} {q : Fin n → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ 2 g (q, t)) (a : Fin n) (e : (Fin n → ℝ) × ℝ) :
    partialDeriv a (fun q' ↦ fderiv ℝ g (q', t) e) q =
      fderiv ℝ (fderiv ℝ g) (q, t) (Pi.single a 1, 0) e := by
  have hf' : DifferentiableAt ℝ (fun u ↦ fderiv ℝ g u e) (q, t) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  rw [partialDeriv_apply]
  have hc := congrArg (fun L ↦ L (Pi.single a (1 : ℝ)))
    (HasFDerivAt.comp (f := fun q' : Fin n → ℝ ↦ (q', t)) q hf'.hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) q t)).fderiv
  simpa [Function.comp_def] using hc.trans (snd_fderiv_eval_eq hg (Pi.single a 1, 0) e)

private lemma deriv_fderiv_right {g : (Fin n → ℝ) × ℝ → ℝ} {q : Fin n → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ 2 g (q, t)) (e : (Fin n → ℝ) × ℝ) :
    deriv (fun s ↦ fderiv ℝ g (q, s) e) t = fderiv ℝ (fderiv ℝ g) (q, t) (0, 1) e := by
  have hf' : DifferentiableAt ℝ (fun u ↦ fderiv ℝ g u e) (q, t) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hc := (HasFDerivAt.comp (f := fun s : ℝ ↦ (q, s)) t hf'.hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) q t)).hasDerivAt.deriv
  simpa [Function.comp_def] using hc.trans (snd_fderiv_eval_eq hg (0, 1) e)

private lemma partialDeriv_posParamPartial_eq_sndFDeriv (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    {q : Fin n → ℝ} {t : ℝ}
    (hX : ∀ p : Fin D, ContDiffAt ℝ 2 (fun u : (Fin n → ℝ) × ℝ ↦ X u.1 u.2 p) (q, t))
    (a b : Fin n) (p : Fin D) :
    partialDeriv a (fun q' ↦ posParamPartial X q' t b p) q =
      fderiv ℝ (fderiv ℝ (fun u : (Fin n → ℝ) × ℝ ↦ X u.1 u.2 p)) (q, t)
        (Pi.single a 1, 0) (Pi.single b 1, 0) := by
  have hev : (fun q' ↦ posParamPartial X q' t b p) =ᶠ[𝓝 q]
      fun q' ↦ fderiv ℝ (fun u : (Fin n → ℝ) × ℝ ↦ X u.1 u.2 p) (q', t) (Pi.single b 1, 0) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually
      (posParamPartial_eventuallyEq_fderiv X hX b p)
  rw [partialDeriv_apply, hev.fderiv_eq, ← partialDeriv_apply]
  exact partialDeriv_fderiv_left (hX p) a (Pi.single b 1, 0)

private lemma partialDeriv_timeParamPartial_eq_sndFDeriv (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    {q : Fin n → ℝ} {t : ℝ}
    (hX : ∀ p : Fin D, ContDiffAt ℝ 2 (fun u : (Fin n → ℝ) × ℝ ↦ X u.1 u.2 p) (q, t))
    (a : Fin n) (p : Fin D) :
    partialDeriv a (fun q' ↦ timeParamPartial X q' t p) q =
      fderiv ℝ (fderiv ℝ (fun u : (Fin n → ℝ) × ℝ ↦ X u.1 u.2 p)) (q, t)
        (Pi.single a 1, 0) (0, 1) := by
  have hev : (fun q' ↦ timeParamPartial X q' t p) =ᶠ[𝓝 q]
      fun q' ↦ fderiv ℝ (fun u : (Fin n → ℝ) × ℝ ↦ X u.1 u.2 p) (q', t) (0, 1) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually
      (timeParamPartial_eventuallyEq_fderiv X hX p)
  rw [partialDeriv_apply, hev.fderiv_eq, ← partialDeriv_apply]
  exact partialDeriv_fderiv_left (hX p) a (0, 1)

private lemma deriv_timeParamPartial_time_eq_sndFDeriv (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    {q : Fin n → ℝ} {t : ℝ}
    (hX : ∀ p : Fin D, ContDiffAt ℝ 2 (fun u : (Fin n → ℝ) × ℝ ↦ X u.1 u.2 p) (q, t))
    (p : Fin D) :
    deriv (fun s ↦ timeParamPartial X q s p) t =
      fderiv ℝ (fderiv ℝ (fun u : (Fin n → ℝ) × ℝ ↦ X u.1 u.2 p)) (q, t) (0, 1) (0, 1) := by
  have hev : (fun s ↦ timeParamPartial X q s p) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ (fun u : (Fin n → ℝ) × ℝ ↦ X u.1 u.2 p) (q, s) (0, 1) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually
      (timeParamPartial_eventuallyEq_fderiv X hX p)
  rw [hev.deriv_eq]
  exact deriv_fderiv_right (hX p) (0, 1)

/-- Mixed space-time partial derivative symmetry
`\partial_t (\partial_{q_a} X(q, t)) = \partial_{q_a} (\partial_t X(q, t))`. -/
theorem deriv_posParamPartial_time_eq_partialDeriv_timeParamPartial
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) {q : Fin n → ℝ} {t : ℝ}
    (hX : ∀ p : Fin D, ContDiffAt ℝ 2 (fun u : (Fin n → ℝ) × ℝ ↦ X u.1 u.2 p) (q, t))
    (a : Fin n) (p : Fin D) :
    deriv (fun s ↦ posParamPartial X q s a p) t =
      partialDeriv a (fun q' ↦ timeParamPartial X q' t p) q := by
  have hev : (fun s ↦ posParamPartial X q s a p) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ (fun u : (Fin n → ℝ) × ℝ ↦ X u.1 u.2 p) (q, s) (Pi.single a 1, 0) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually
      (posParamPartial_eventuallyEq_fderiv X hX a p)
  rw [hev.deriv_eq, deriv_fderiv_right (hX p) (Pi.single a 1, 0),
    partialDeriv_timeParamPartial_eq_sndFDeriv X hX a p]
  exact ((hX p).isSymmSndFDerivAt (by simp)).eq (0, 1) (Pi.single a 1, 0)

private lemma dot_m_symm (mMass u v : Fin D → ℝ) :
    dotProduct (linearMomentum mMass u) v = dotProduct (linearMomentum mMass v) u := by
  simp only [dotProduct, linearMomentum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dot_m_add (mMass f g w : Fin D → ℝ) :
    dotProduct (linearMomentum mMass (fun p ↦ f p + g p)) w =
      dotProduct (linearMomentum mMass f) w + dotProduct (linearMomentum mMass g) w := by
  simp only [dotProduct, linearMomentum_apply, add_mul, mul_add, Finset.sum_add_distrib]

private lemma dot_m_sum {ι : Type*} (s : Finset ι) (mMass : Fin D → ℝ) (f : ι → Fin D → ℝ)
    (w : Fin D → ℝ) :
    dotProduct (linearMomentum mMass (fun p ↦ ∑ i ∈ s, f i p)) w =
      ∑ i ∈ s, dotProduct (linearMomentum mMass (f i)) w := by
  simp only [dotProduct, linearMomentum_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

private lemma dot_m_mul_left (mMass : Fin D → ℝ) (c : ℝ) (f w : Fin D → ℝ) :
    dotProduct (linearMomentum mMass (fun p ↦ c * f p)) w =
      c * dotProduct (linearMomentum mMass f) w := by
  simp only [dotProduct, linearMomentum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dot_m_mul_right (mMass : Fin D → ℝ) (f : Fin D → ℝ) (c : ℝ) (w : Fin D → ℝ) :
    dotProduct (linearMomentum mMass (fun p ↦ f p * c)) w =
      dotProduct (linearMomentum mMass f) w * c := by
  simp only [dotProduct, linearMomentum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_sub_left (u v w : Fin D → ℝ) :
    dotProduct (u - v) w = dotProduct u w - dotProduct v w := by
  simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma dot_m_nncTangentVec (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r : Fin m) (u : Fin D → ℝ) :
    dotProduct (linearMomentum mMass u) (nncTangentVec X α q v_m t r) =
      dotProduct (linearMomentum mMass u) (posParamPartial X q t (Fin.castAdd κ r)) +
        ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν q w t) v_m *
          dotProduct (linearMomentum mMass u) (posParamPartial X q t (Fin.natAdd m ν)) := by
  simp only [dotProduct, linearMomentum_apply, nncTangentVec_apply, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg (_ + ·) ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Repaired acceleration-vector matrix coefficient `C_r^j`, splitting single-sum terms out of
the double sum over `(\nu, \mu)`. -/
noncomputable def accelCoeffC (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r j : Fin m) : ℝ :=
  metricCoeff mMass X q t (Fin.castAdd κ r) (Fin.castAdd κ j) +
    ∑ ν : Fin κ, (metricCoeff mMass X q t (Fin.castAdd κ r) (Fin.natAdd m ν) *
        partialDeriv j (fun w ↦ α ν q w t) v_m +
      metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.castAdd κ j) *
        partialDeriv r (fun w ↦ α ν q w t) v_m) +
    ∑ ν : Fin κ, ∑ μ : Fin κ, metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) *
      partialDeriv r (fun w ↦ α μ q w t) v_m * partialDeriv j (fun w ↦ α ν q w t) v_m

theorem accelCoeffC_def (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r j : Fin m) :
    accelCoeffC mMass X α q v_m t r j =
      metricCoeff mMass X q t (Fin.castAdd κ r) (Fin.castAdd κ j) +
        ∑ ν : Fin κ, (metricCoeff mMass X q t (Fin.castAdd κ r) (Fin.natAdd m ν) *
            partialDeriv j (fun w ↦ α ν q w t) v_m +
          metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.castAdd κ j) *
            partialDeriv r (fun w ↦ α ν q w t) v_m) +
        ∑ ν : Fin κ, ∑ μ : Fin κ, metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) *
          partialDeriv r (fun w ↦ α μ q w t) v_m * partialDeriv j (fun w ↦ α ν q w t) v_m := by
  rfl

@[simp] theorem accelCoeffC_apply (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r j : Fin m) :
    accelCoeffC mMass X α q v_m t r j =
      metricCoeff mMass X q t (Fin.castAdd κ r) (Fin.castAdd κ j) +
        ∑ ν : Fin κ, (metricCoeff mMass X q t (Fin.castAdd κ r) (Fin.natAdd m ν) *
            partialDeriv j (fun w ↦ α ν q w t) v_m +
          metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.castAdd κ j) *
            partialDeriv r (fun w ↦ α ν q w t) v_m) +
        ∑ ν : Fin κ, ∑ μ : Fin κ, metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) *
          partialDeriv r (fun w ↦ α μ q w t) v_m * partialDeriv j (fun w ↦ α ν q w t) v_m := by
  rfl

/-- Mass-weighted tangent pairing identity for `accelCoeffC`:
`C_r^j = X_r^{(M)} \cdot X_j`. -/
theorem accelCoeffC_eq_dotProduct (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r j : Fin m) :
    accelCoeffC mMass X α q v_m t r j =
      dotProduct (linearMomentum mMass (nncTangentVec X α q v_m t r))
        (nncTangentVec X α q v_m t j) := by
  rw [dot_m_nncTangentVec, dot_m_symm mMass (nncTangentVec X α q v_m t r), dot_m_nncTangentVec]
  have hterm : ∀ ν : Fin κ,
      dotProduct (linearMomentum mMass (nncTangentVec X α q v_m t r))
        (posParamPartial X q t (Fin.natAdd m ν)) =
      metricCoeff mMass X q t (Fin.castAdd κ r) (Fin.natAdd m ν) +
        ∑ μ : Fin κ, partialDeriv r (fun w ↦ α μ q w t) v_m *
          metricCoeff mMass X q t (Fin.natAdd m μ) (Fin.natAdd m ν) := fun ν ↦ by
    rw [dot_m_symm, dot_m_nncTangentVec]; simp only [metricCoeff_apply, dot_m_symm]
  simp only [hterm, mul_add, Finset.sum_add_distrib, Finset.mul_sum, metricCoeff_apply,
    accelCoeffC_apply]
  have h4 : ∀ {a b c d a' b' c' d' : ℝ},
      a = a' → b = b' → c = c' → d = d' → (a + (c + b)) + d = (a' + b') + (c' + d') := by
    rintro a b c d _ _ _ _ rfl rfl rfl rfl; ring
  refine h4 (dot_m_symm _ _ _) ?_ ?_ ?_
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [dot_m_symm]; ring
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [dot_m_symm]; ring

/-- Symmetry `C_r^j = C_j^r`. -/
theorem accelCoeffC_symm (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r j : Fin m) :
    accelCoeffC mMass X α q v_m t r j = accelCoeffC mMass X α q v_m t j r := by
  rw [accelCoeffC_eq_dotProduct, accelCoeffC_eq_dotProduct, dot_m_symm]

/-- Acceleration-vector quadratic velocity coefficient `D_r^{j,s}`. -/
noncomputable def accelCoeffD (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r j s : Fin m) : ℝ :=
  accelXi mMass X q t (Fin.castAdd κ j) (Fin.castAdd κ s) (Fin.castAdd κ r) +
    ∑ ν : Fin κ, accelXi mMass X q t (Fin.castAdd κ j) (Fin.castAdd κ s) (Fin.natAdd m ν) *
      partialDeriv r (fun w ↦ α ν q w t) v_m

theorem accelCoeffD_def (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r j s : Fin m) :
    accelCoeffD mMass X α q v_m t r j s =
      accelXi mMass X q t (Fin.castAdd κ j) (Fin.castAdd κ s) (Fin.castAdd κ r) +
        ∑ ν : Fin κ, accelXi mMass X q t (Fin.castAdd κ j) (Fin.castAdd κ s) (Fin.natAdd m ν) *
          partialDeriv r (fun w ↦ α ν q w t) v_m := by rfl

@[simp] theorem accelCoeffD_apply (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r j s : Fin m) :
    accelCoeffD mMass X α q v_m t r j s =
      accelXi mMass X q t (Fin.castAdd κ j) (Fin.castAdd κ s) (Fin.castAdd κ r) +
        ∑ ν : Fin κ, accelXi mMass X q t (Fin.castAdd κ j) (Fin.castAdd κ s) (Fin.natAdd m ν) *
          partialDeriv r (fun w ↦ α ν q w t) v_m := by rfl

/-- Repaired acceleration-vector linear velocity coefficient `E_r^j`, splitting the
single-sum `\eta_{j, m+\mu}` term out of the double sum over `(\nu, \mu)`. -/
noncomputable def accelCoeffE (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r j : Fin m) : ℝ :=
  ∑ ν : Fin κ, ∑ μ : Fin κ,
    (2 * accelXi mMass X q t (Fin.castAdd κ j) (Fin.natAdd m ν) (Fin.natAdd m μ) * α ν q v_m t +
      metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) *
        partialDeriv (Fin.castAdd κ j) (fun q' ↦ α ν q' v_m t) q) *
      partialDeriv r (fun w ↦ α μ q w t) v_m +
    ∑ μ : Fin κ, 2 * accelEta mMass X q t (Fin.castAdd κ j) (Fin.natAdd m μ) *
      partialDeriv r (fun w ↦ α μ q w t) v_m +
    ∑ ν : Fin κ, (2 * accelXi mMass X q t (Fin.castAdd κ j) (Fin.natAdd m ν) (Fin.castAdd κ r) *
        α ν q v_m t + metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.castAdd κ r) *
        partialDeriv (Fin.castAdd κ j) (fun q' ↦ α ν q' v_m t) q) +
    2 * accelEta mMass X q t (Fin.castAdd κ j) (Fin.castAdd κ r)

theorem accelCoeffE_def (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r j : Fin m) :
    accelCoeffE mMass X α q v_m t r j =
      ∑ ν : Fin κ, ∑ μ : Fin κ, (2 * accelXi mMass X q t (Fin.castAdd κ j) (Fin.natAdd m ν)
          (Fin.natAdd m μ) * α ν q v_m t +
        metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) *
          partialDeriv (Fin.castAdd κ j) (fun q' ↦ α ν q' v_m t) q) *
        partialDeriv r (fun w ↦ α μ q w t) v_m +
      ∑ μ : Fin κ, 2 * accelEta mMass X q t (Fin.castAdd κ j) (Fin.natAdd m μ) *
        partialDeriv r (fun w ↦ α μ q w t) v_m +
      ∑ ν : Fin κ, (2 * accelXi mMass X q t (Fin.castAdd κ j) (Fin.natAdd m ν)
          (Fin.castAdd κ r) * α ν q v_m t + metricCoeff mMass X q t (Fin.natAdd m ν)
          (Fin.castAdd κ r) * partialDeriv (Fin.castAdd κ j) (fun q' ↦ α ν q' v_m t) q) +
      2 * accelEta mMass X q t (Fin.castAdd κ j) (Fin.castAdd κ r) := by rfl

@[simp] theorem accelCoeffE_apply (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r j : Fin m) :
    accelCoeffE mMass X α q v_m t r j =
      ∑ ν : Fin κ, ∑ μ : Fin κ, (2 * accelXi mMass X q t (Fin.castAdd κ j) (Fin.natAdd m ν)
          (Fin.natAdd m μ) * α ν q v_m t +
        metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) *
          partialDeriv (Fin.castAdd κ j) (fun q' ↦ α ν q' v_m t) q) *
        partialDeriv r (fun w ↦ α μ q w t) v_m +
      ∑ μ : Fin κ, 2 * accelEta mMass X q t (Fin.castAdd κ j) (Fin.natAdd m μ) *
        partialDeriv r (fun w ↦ α μ q w t) v_m +
      ∑ ν : Fin κ, (2 * accelXi mMass X q t (Fin.castAdd κ j) (Fin.natAdd m ν)
          (Fin.castAdd κ r) * α ν q v_m t + metricCoeff mMass X q t (Fin.natAdd m ν)
          (Fin.castAdd κ r) * partialDeriv (Fin.castAdd κ j) (fun q' ↦ α ν q' v_m t) q) +
      2 * accelEta mMass X q t (Fin.castAdd κ j) (Fin.castAdd κ r) := by rfl

/-- Repaired acceleration-vector remainder coefficient `G_r`, separating the triple, double,
and single sums over constrained indices. -/
noncomputable def accelCoeffG (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r : Fin m) : ℝ :=
  ∑ ν : Fin κ, ∑ μ : Fin κ, ∑ p : Fin κ, α μ q v_m t *
      (accelXi mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) (Fin.natAdd m p) * α ν q v_m t +
        metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m p) *
          partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) q) *
      partialDeriv r (fun w ↦ α p q w t) v_m +
    ∑ ν : Fin κ, ∑ p : Fin κ,
      (2 * accelEta mMass X q t (Fin.natAdd m ν) (Fin.natAdd m p) * α ν q v_m t +
        metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m p) *
          deriv (fun s ↦ α ν q v_m s) t) * partialDeriv r (fun w ↦ α p q w t) v_m +
    ∑ p : Fin κ, accelZeta mMass X q t (Fin.natAdd m p) * partialDeriv r (fun w ↦ α p q w t) v_m +
    ∑ ν : Fin κ, ∑ μ : Fin κ, α μ q v_m t *
      (accelXi mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) (Fin.castAdd κ r) * α ν q v_m t +
        metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.castAdd κ r) *
          partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) q) +
    ∑ ν : Fin κ, (2 * accelEta mMass X q t (Fin.natAdd m ν) (Fin.castAdd κ r) * α ν q v_m t +
      metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.castAdd κ r) *
        deriv (fun s ↦ α ν q v_m s) t) +
    accelZeta mMass X q t (Fin.castAdd κ r)

theorem accelCoeffG_def (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r : Fin m) :
    accelCoeffG mMass X α q v_m t r =
      ∑ ν : Fin κ, ∑ μ : Fin κ, ∑ p : Fin κ, α μ q v_m t *
          (accelXi mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) (Fin.natAdd m p) * α ν q v_m t +
            metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m p) *
              partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) q) *
          partialDeriv r (fun w ↦ α p q w t) v_m +
        ∑ ν : Fin κ, ∑ p : Fin κ,
          (2 * accelEta mMass X q t (Fin.natAdd m ν) (Fin.natAdd m p) * α ν q v_m t +
            metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m p) *
              deriv (fun s ↦ α ν q v_m s) t) * partialDeriv r (fun w ↦ α p q w t) v_m +
        ∑ p : Fin κ,
          accelZeta mMass X q t (Fin.natAdd m p) * partialDeriv r (fun w ↦ α p q w t) v_m +
        ∑ ν : Fin κ, ∑ μ : Fin κ, α μ q v_m t *
          (accelXi mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) (Fin.castAdd κ r) *
              α ν q v_m t + metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.castAdd κ r) *
              partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) q) +
        ∑ ν : Fin κ, (2 * accelEta mMass X q t (Fin.natAdd m ν) (Fin.castAdd κ r) * α ν q v_m t +
          metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.castAdd κ r) *
            deriv (fun s ↦ α ν q v_m s) t) +
        accelZeta mMass X q t (Fin.castAdd κ r) := by rfl

@[simp] theorem accelCoeffG_apply (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r : Fin m) :
    accelCoeffG mMass X α q v_m t r =
      ∑ ν : Fin κ, ∑ μ : Fin κ, ∑ p : Fin κ, α μ q v_m t *
          (accelXi mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) (Fin.natAdd m p) * α ν q v_m t +
            metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m p) *
              partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) q) *
          partialDeriv r (fun w ↦ α p q w t) v_m +
        ∑ ν : Fin κ, ∑ p : Fin κ,
          (2 * accelEta mMass X q t (Fin.natAdd m ν) (Fin.natAdd m p) * α ν q v_m t +
            metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m p) *
              deriv (fun s ↦ α ν q v_m s) t) * partialDeriv r (fun w ↦ α p q w t) v_m +
        ∑ p : Fin κ,
          accelZeta mMass X q t (Fin.natAdd m p) * partialDeriv r (fun w ↦ α p q w t) v_m +
        ∑ ν : Fin κ, ∑ μ : Fin κ, α μ q v_m t *
          (accelXi mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) (Fin.castAdd κ r) *
              α ν q v_m t + metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.castAdd κ r) *
              partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) q) +
        ∑ ν : Fin κ, (2 * accelEta mMass X q t (Fin.natAdd m ν) (Fin.castAdd κ r) * α ν q v_m t +
          metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.castAdd κ r) *
            deriv (fun s ↦ α ν q v_m s) t) +
        accelZeta mMass X q t (Fin.castAdd κ r) := by rfl

end AccelerationCoefficients

section SecondDerivativeAndVoronec

variable {D m κ : ℕ}

/-- Drift (acceleration-free) part of the constrained ambient acceleration vector. -/
noncomputable def constrainedAccelBase (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) : Fin D → ℝ := fun p ↦
  (∑ j : Fin m, ∑ s : Fin m,
    partialDeriv (Fin.castAdd κ j) (fun q' ↦ posParamPartial X q' t (Fin.castAdd κ s) p) q *
      v_m j * v_m s) +
  (∑ j : Fin m, (∑ ν : Fin κ,
      (2 * partialDeriv (Fin.castAdd κ j) (fun q' ↦ posParamPartial X q' t (Fin.natAdd m ν) p) q *
          α ν q v_m t +
        posParamPartial X q t (Fin.natAdd m ν) p *
          partialDeriv (Fin.castAdd κ j) (fun q' ↦ α ν q' v_m t) q) +
      2 * partialDeriv (Fin.castAdd κ j) (fun q' ↦ timeParamPartial X q' t p) q) * v_m j) +
  (∑ ν : Fin κ, ∑ μ : Fin κ,
    (partialDeriv (Fin.natAdd m ν) (fun q' ↦ posParamPartial X q' t (Fin.natAdd m μ) p) q *
        α ν q v_m t * α μ q v_m t +
      posParamPartial X q t (Fin.natAdd m ν) p *
        partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) q * α μ q v_m t)) +
  (∑ ν : Fin κ,
    (2 * partialDeriv (Fin.natAdd m ν) (fun q' ↦ timeParamPartial X q' t p) q * α ν q v_m t +
      posParamPartial X q t (Fin.natAdd m ν) p * deriv (fun s ↦ α ν q v_m s) t)) +
  deriv (fun s ↦ timeParamPartial X q s p) t

theorem constrainedAccelBase_def (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) :
    constrainedAccelBase X α q v_m t = fun p ↦
      (∑ j : Fin m, ∑ s : Fin m,
        partialDeriv (Fin.castAdd κ j) (fun q' ↦ posParamPartial X q' t (Fin.castAdd κ s) p) q *
          v_m j * v_m s) +
      (∑ j : Fin m, (∑ ν : Fin κ,
          (2 * partialDeriv (Fin.castAdd κ j)
              (fun q' ↦ posParamPartial X q' t (Fin.natAdd m ν) p) q * α ν q v_m t +
            posParamPartial X q t (Fin.natAdd m ν) p *
              partialDeriv (Fin.castAdd κ j) (fun q' ↦ α ν q' v_m t) q) +
          2 * partialDeriv (Fin.castAdd κ j) (fun q' ↦ timeParamPartial X q' t p) q) * v_m j) +
      (∑ ν : Fin κ, ∑ μ : Fin κ,
        (partialDeriv (Fin.natAdd m ν) (fun q' ↦ posParamPartial X q' t (Fin.natAdd m μ) p) q *
            α ν q v_m t * α μ q v_m t +
          posParamPartial X q t (Fin.natAdd m ν) p *
            partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) q * α μ q v_m t)) +
      (∑ ν : Fin κ,
        (2 * partialDeriv (Fin.natAdd m ν) (fun q' ↦ timeParamPartial X q' t p) q * α ν q v_m t +
          posParamPartial X q t (Fin.natAdd m ν) p * deriv (fun s ↦ α ν q v_m s) t)) +
      deriv (fun s ↦ timeParamPartial X q s p) t := by rfl

@[simp] theorem constrainedAccelBase_apply (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (p : Fin D) :
    constrainedAccelBase X α q v_m t p =
      (∑ j : Fin m, ∑ s : Fin m,
        partialDeriv (Fin.castAdd κ j) (fun q' ↦ posParamPartial X q' t (Fin.castAdd κ s) p) q *
          v_m j * v_m s) +
      (∑ j : Fin m, (∑ ν : Fin κ,
          (2 * partialDeriv (Fin.castAdd κ j)
              (fun q' ↦ posParamPartial X q' t (Fin.natAdd m ν) p) q * α ν q v_m t +
            posParamPartial X q t (Fin.natAdd m ν) p *
              partialDeriv (Fin.castAdd κ j) (fun q' ↦ α ν q' v_m t) q) +
          2 * partialDeriv (Fin.castAdd κ j) (fun q' ↦ timeParamPartial X q' t p) q) * v_m j) +
      (∑ ν : Fin κ, ∑ μ : Fin κ,
        (partialDeriv (Fin.natAdd m ν) (fun q' ↦ posParamPartial X q' t (Fin.natAdd m μ) p) q *
            α ν q v_m t * α μ q v_m t +
          posParamPartial X q t (Fin.natAdd m ν) p *
            partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) q * α μ q v_m t)) +
      (∑ ν : Fin κ,
        (2 * partialDeriv (Fin.natAdd m ν) (fun q' ↦ timeParamPartial X q' t p) q * α ν q v_m t +
          posParamPartial X q t (Fin.natAdd m ν) p * deriv (fun s ↦ α ν q v_m s) t)) +
      deriv (fun s ↦ timeParamPartial X q s p) t := by rfl

/-- Constrained ambient acceleration vector `\ddot{X}(q, \dot{q}_m, \ddot{q}_m, t)` expressed
explicitly as an affine function of independent accelerations `a_m`. -/
noncomputable def constrainedAccel (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m a_m : Fin m → ℝ) (t : ℝ) : Fin D → ℝ :=
  constrainedAccelBase X α q v_m t + ∑ j : Fin m, a_m j • nncTangentVec X α q v_m t j

theorem constrainedAccel_def (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m a_m : Fin m → ℝ) (t : ℝ) :
    constrainedAccel X α q v_m a_m t =
      constrainedAccelBase X α q v_m t + ∑ j : Fin m, a_m j • nncTangentVec X α q v_m t j := by
  rfl

@[simp] theorem constrainedAccel_apply (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m a_m : Fin m → ℝ) (t : ℝ) (p : Fin D) :
    constrainedAccel X α q v_m a_m t p =
      constrainedAccelBase X α q v_m t p +
        ∑ j : Fin m, a_m j * nncTangentVec X α q v_m t j p := by
  rw [constrainedAccel_def, Pi.add_apply, Finset.sum_apply]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.smul_apply, smul_eq_mul])

private lemma dot_m_posParamPartial_constrainedAccelBase (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (c : Fin (m + κ)) :
    dotProduct (linearMomentum mMass (constrainedAccelBase X α q v_m t))
        (posParamPartial X q t c) =
      (∑ j : Fin m, ∑ s : Fin m,
        accelXi mMass X q t (Fin.castAdd κ j) (Fin.castAdd κ s) c * v_m j * v_m s) +
      (∑ j : Fin m, (∑ ν : Fin κ,
          (2 * accelXi mMass X q t (Fin.castAdd κ j) (Fin.natAdd m ν) c * α ν q v_m t +
            metricCoeff mMass X q t (Fin.natAdd m ν) c *
              partialDeriv (Fin.castAdd κ j) (fun q' ↦ α ν q' v_m t) q) +
          2 * accelEta mMass X q t (Fin.castAdd κ j) c) * v_m j) +
      (∑ ν : Fin κ, ∑ μ : Fin κ, α μ q v_m t *
        (accelXi mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) c * α ν q v_m t +
          metricCoeff mMass X q t (Fin.natAdd m ν) c *
            partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) q)) +
      (∑ ν : Fin κ, (2 * accelEta mMass X q t (Fin.natAdd m ν) c * α ν q v_m t +
        metricCoeff mMass X q t (Fin.natAdd m ν) c * deriv (fun s ↦ α ν q v_m s) t)) +
      accelZeta mMass X q t c := by
  rw [constrainedAccelBase_def, dot_m_add, dot_m_add, dot_m_add, dot_m_add]
  simp only [dot_m_sum, dot_m_add, dot_m_mul_left, dot_m_mul_right, ← accelXi_apply,
    ← accelEta_apply, ← accelZeta_apply, ← metricCoeff_apply]
  refine congrArg (· + accelZeta mMass X q t c)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl rfl) ?_) rfl)
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pairing `mMass * constrainedAccel` with the `(NNC)` tangent vector `X_r` produces the exact
left-hand side of the acceleration-vector Voronec equation. -/
theorem dotProduct_linearMomentum_constrainedAccel_eq (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m a_m : Fin m → ℝ) (t : ℝ) (r : Fin m) :
    dotProduct (linearMomentum mMass (constrainedAccel X α q v_m a_m t))
        (nncTangentVec X α q v_m t r) =
      ∑ j : Fin m, (accelCoeffC mMass X α q v_m t r j * a_m j +
          ∑ s : Fin m, accelCoeffD mMass X α q v_m t r j s * v_m j * v_m s +
          accelCoeffE mMass X α q v_m t r j * v_m j) +
        accelCoeffG mMass X α q v_m t r := by
  have hsum_vec : constrainedAccel X α q v_m a_m t =
      fun p ↦ constrainedAccelBase X α q v_m t p +
        ∑ j : Fin m, a_m j * nncTangentVec X α q v_m t j p :=
    funext (constrainedAccel_apply X α q v_m a_m t)
  have hc : dotProduct (linearMomentum mMass
        (fun p ↦ ∑ j : Fin m, a_m j * nncTangentVec X α q v_m t j p))
        (nncTangentVec X α q v_m t r) =
      ∑ j : Fin m, accelCoeffC mMass X α q v_m t r j * a_m j := by
    rw [dot_m_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [dot_m_mul_left, ← accelCoeffC_eq_dotProduct, accelCoeffC_symm, mul_comm]
  have hd :
      (∑ j : Fin m, ∑ s : Fin m, accelXi mMass X q t (Fin.castAdd κ j) (Fin.castAdd κ s)
          (Fin.castAdd κ r) * v_m j * v_m s) +
      (∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν q w t) v_m *
        ∑ j : Fin m, ∑ s : Fin m, accelXi mMass X q t (Fin.castAdd κ j) (Fin.castAdd κ s)
            (Fin.natAdd m ν) * v_m j * v_m s) =
      ∑ j : Fin m, ∑ s : Fin m, accelCoeffD mMass X α q v_m t r j s * v_m j * v_m s := by
    have hsw :
        (∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν q w t) v_m *
          ∑ j : Fin m, ∑ s : Fin m, accelXi mMass X q t (Fin.castAdd κ j) (Fin.castAdd κ s)
              (Fin.natAdd m ν) * v_m j * v_m s) =
        ∑ j : Fin m, ∑ s : Fin m, ∑ ν : Fin κ,
          accelXi mMass X q t (Fin.castAdd κ j) (Fin.castAdd κ s) (Fin.natAdd m ν) *
            partialDeriv r (fun w ↦ α ν q w t) v_m * v_m j * v_m s := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by simp only [accelCoeffD_apply, add_mul, Finset.sum_mul]
  have he :
      (∑ j : Fin m, (∑ ν : Fin κ,
        (2 * accelXi mMass X q t (Fin.castAdd κ j) (Fin.natAdd m ν) (Fin.castAdd κ r) *
            α ν q v_m t + metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.castAdd κ r) *
            partialDeriv (Fin.castAdd κ j) (fun q' ↦ α ν q' v_m t) q) +
        2 * accelEta mMass X q t (Fin.castAdd κ j) (Fin.castAdd κ r)) * v_m j) +
      (∑ μ : Fin κ, partialDeriv r (fun w ↦ α μ q w t) v_m *
        ∑ j : Fin m, (∑ ν : Fin κ,
          (2 * accelXi mMass X q t (Fin.castAdd κ j) (Fin.natAdd m ν) (Fin.natAdd m μ) *
              α ν q v_m t + metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) *
              partialDeriv (Fin.castAdd κ j) (fun q' ↦ α ν q' v_m t) q) +
          2 * accelEta mMass X q t (Fin.castAdd κ j) (Fin.natAdd m μ)) * v_m j) =
      ∑ j : Fin m, accelCoeffE mMass X α q v_m t r j * v_m j := by
    have hsw :
        (∑ μ : Fin κ, partialDeriv r (fun w ↦ α μ q w t) v_m *
          ∑ j : Fin m, (∑ ν : Fin κ,
            (2 * accelXi mMass X q t (Fin.castAdd κ j) (Fin.natAdd m ν) (Fin.natAdd m μ) *
                α ν q v_m t + metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) *
                partialDeriv (Fin.castAdd κ j) (fun q' ↦ α ν q' v_m t) q) +
            2 * accelEta mMass X q t (Fin.castAdd κ j) (Fin.natAdd m μ)) * v_m j) =
        ∑ j : Fin m, (∑ ν : Fin κ, ∑ μ : Fin κ,
          (2 * accelXi mMass X q t (Fin.castAdd κ j) (Fin.natAdd m ν) (Fin.natAdd m μ) *
              α ν q v_m t + metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) *
              partialDeriv (Fin.castAdd κ j) (fun q' ↦ α ν q' v_m t) q) *
            partialDeriv r (fun w ↦ α μ q w t) v_m +
          ∑ μ : Fin κ, 2 * accelEta mMass X q t (Fin.castAdd κ j) (Fin.natAdd m μ) *
            partialDeriv r (fun w ↦ α μ q w t) v_m) * v_m j := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_)
          (Finset.sum_congr rfl fun _ _ ↦ by ring) <;>
        (rw [Finset.sum_comm]
         exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hsw, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [accelCoeffE_apply, add_mul]; ring
  have hg1 :
      (∑ p : Fin κ, partialDeriv r (fun w ↦ α p q w t) v_m * ∑ ν : Fin κ, ∑ μ : Fin κ,
        α μ q v_m t * (accelXi mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) (Fin.natAdd m p) *
            α ν q v_m t + metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m p) *
            partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) q)) =
      ∑ ν : Fin κ, ∑ μ : Fin κ, ∑ p : Fin κ, α μ q v_m t *
          (accelXi mMass X q t (Fin.natAdd m ν) (Fin.natAdd m μ) (Fin.natAdd m p) * α ν q v_m t +
            metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m p) *
              partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) q) *
          partialDeriv r (fun w ↦ α p q w t) v_m := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hg2 :
      (∑ p : Fin κ, partialDeriv r (fun w ↦ α p q w t) v_m * ∑ ν : Fin κ,
        (2 * accelEta mMass X q t (Fin.natAdd m ν) (Fin.natAdd m p) * α ν q v_m t +
          metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m p) *
            deriv (fun s ↦ α ν q v_m s) t)) =
      ∑ ν : Fin κ, ∑ p : Fin κ,
        (2 * accelEta mMass X q t (Fin.natAdd m ν) (Fin.natAdd m p) * α ν q v_m t +
          metricCoeff mMass X q t (Fin.natAdd m ν) (Fin.natAdd m p) *
            deriv (fun s ↦ α ν q v_m s) t) * partialDeriv r (fun w ↦ α p q w t) v_m := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hg3 : (∑ p : Fin κ, partialDeriv r (fun w ↦ α p q w t) v_m *
        accelZeta mMass X q t (Fin.natAdd m p)) =
      ∑ p : Fin κ, accelZeta mMass X q t (Fin.natAdd m p) *
        partialDeriv r (fun w ↦ α p q w t) v_m := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hm5 : ∀ (c a1 a2 a3 a4 a5 : ℝ),
      c * (a1 + a2 + a3 + a4 + a5) = c * a1 + c * a2 + c * a3 + c * a4 + c * a5 :=
    fun _ _ _ _ _ _ ↦ by ring
  have hs5 : ∀ (f1 f2 f3 f4 f5 : Fin κ → ℝ),
      (∑ ν : Fin κ, (f1 ν + f2 ν + f3 ν + f4 ν + f5 ν)) =
        (∑ ν, f1 ν) + (∑ ν, f2 ν) + (∑ ν, f3 ν) + (∑ ν, f4 ν) + (∑ ν, f5 ν) :=
    fun _ _ _ _ _ ↦ by simp only [Finset.sum_add_distrib]
  have hs3 : ∀ (f1 f2 f3 : Fin m → ℝ),
      (∑ j : Fin m, (f1 j + f2 j + f3 j)) = (∑ j, f1 j) + (∑ j, f2 j) + (∑ j, f3 j) :=
    fun _ _ _ ↦ by simp only [Finset.sum_add_distrib]
  rw [hsum_vec, dot_m_add, hc, dot_m_nncTangentVec, dot_m_posParamPartial_constrainedAccelBase]
  simp_rw [dot_m_posParamPartial_constrainedAccelBase, hm5, hs5]
  rw [hs3, ← hd, ← he, accelCoeffG_apply, ← hg1, ← hg2, ← hg3]; ring

private lemma curve_fderiv_hasDerivAt {n : ℕ} {g : (Fin n → ℝ) × ℝ → ℝ}
    {q : ℝ → Fin n → ℝ} {t : ℝ} (hg : ContDiffAt ℝ 2 g (q t, t))
    (hq : DifferentiableAt ℝ q t) (e : (Fin n → ℝ) × ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ g (q s, s) e)
      (∑ a : Fin n, fderiv ℝ (fderiv ℝ g) (q t, t) (Pi.single a 1, 0) e * deriv q t a +
        fderiv ℝ (fderiv ℝ g) (q t, t) (0, 1) e) t := by
  have hf' : DifferentiableAt ℝ (fun u ↦ fderiv ℝ g u e) (q t, t) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hc := (hf'.hasFDerivAt.comp (f := fun s : ℝ ↦ (q s, s)) t
    (hq.hasDerivAt.hasFDerivAt.prodMk (hasDerivAt_id t).hasFDerivAt)).hasDerivAt
  have hdecomp : (deriv q t, (1 : ℝ)) =
      (∑ a : Fin n, deriv q t a • ((Pi.single a (1 : ℝ) : Fin n → ℝ), (0 : ℝ))) +
        ((0 : Fin n → ℝ), (1 : ℝ)) := by
    apply Prod.ext
    · ext b; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  have hval : fderiv ℝ (fun u ↦ fderiv ℝ g u e) (q t, t) (deriv q t, 1) =
      ∑ a : Fin n, fderiv ℝ (fderiv ℝ g) (q t, t) (Pi.single a 1, 0) e * deriv q t a +
        fderiv ℝ (fderiv ℝ g) (q t, t) (0, 1) e := by
    rw [snd_fderiv_eval_eq hg (deriv q t, 1) e, hdecomp]
    simp only [map_add, map_sum, map_smul, add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hc1 : HasDerivAt (fun s ↦ fderiv ℝ g (q s, s) e)
      (fderiv ℝ (fun u ↦ fderiv ℝ g u e) (q t, t) (deriv q t, 1)) t := by
    simpa [Function.comp_def] using hc
  rwa [hval] at hc1

private lemma posParamPartial_curve_hasDerivAt (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hX : ∀ p : Fin D, ContDiffAt ℝ 2 (fun u : (Fin (m + κ) → ℝ) × ℝ ↦ X u.1 u.2 p) (q t, t))
    (hq : DifferentiableAt ℝ q t) (i : Fin (m + κ)) (p : Fin D) :
    HasDerivAt (fun s ↦ posParamPartial X (q s) s i p)
      (∑ a : Fin (m + κ), partialDeriv a (fun q' ↦ posParamPartial X q' t i p) (q t) *
          deriv q t a + partialDeriv i (fun q' ↦ timeParamPartial X q' t p) (q t)) t := by
  have hev : (fun s ↦ posParamPartial X (q s) s i p) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ (fun u : (Fin (m + κ) → ℝ) × ℝ ↦ X u.1 u.2 p) (q s, s)
        (Pi.single i 1, 0) :=
    (hq.continuousAt.prodMk continuousAt_id).tendsto.eventually
      (posParamPartial_eventuallyEq_fderiv X hX i p)
  refine ((curve_fderiv_hasDerivAt (hX p) hq (Pi.single i 1, 0)).congr_of_eventuallyEq
    hev).congr_deriv (congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦
      congrArg (· * deriv q t a) (partialDeriv_posParamPartial_eq_sndFDeriv X hX a i p).symm) ?_)
  rw [partialDeriv_timeParamPartial_eq_sndFDeriv X hX i p]
  exact ((hX p).isSymmSndFDerivAt (by simp)).eq (0, 1) (Pi.single i 1, 0)

private lemma timeParamPartial_curve_hasDerivAt (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hX : ∀ p : Fin D, ContDiffAt ℝ 2 (fun u : (Fin (m + κ) → ℝ) × ℝ ↦ X u.1 u.2 p) (q t, t))
    (hq : DifferentiableAt ℝ q t) (p : Fin D) :
    HasDerivAt (fun s ↦ timeParamPartial X (q s) s p)
      (∑ a : Fin (m + κ), partialDeriv a (fun q' ↦ timeParamPartial X q' t p) (q t) *
          deriv q t a + deriv (fun s ↦ timeParamPartial X (q t) s p) t) t := by
  have hev : (fun s ↦ timeParamPartial X (q s) s p) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ (fun u : (Fin (m + κ) → ℝ) × ℝ ↦ X u.1 u.2 p) (q s, s) (0, 1) :=
    (hq.continuousAt.prodMk continuousAt_id).tendsto.eventually
      (timeParamPartial_eventuallyEq_fderiv X hX p)
  exact ((curve_fderiv_hasDerivAt (hX p) hq (0, 1)).congr_of_eventuallyEq hev).congr_deriv
    (congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦
      congrArg (· * deriv q t a) (partialDeriv_timeParamPartial_eq_sndFDeriv X hX a p).symm)
      (deriv_timeParamPartial_time_eq_sndFDeriv X hX p).symm)

private lemma alpha_curve_hasDerivAt (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ} (ν : Fin κ)
    (hα : DifferentiableAt ℝ
      (fun u : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν u.1 u.2.1 u.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    let v_m := projFirst m κ (deriv q t)
    HasDerivAt (fun s ↦ α ν (q s) (projFirst m κ (deriv q s)) s)
      (∑ i : Fin (m + κ), partialDeriv i (fun q' ↦ α ν q' v_m t) (q t) * deriv q t i +
        ∑ r : Fin m, partialDeriv r (fun w ↦ α ν (q t) w t) v_m *
          deriv (fun s ↦ deriv q s (Fin.castAdd κ r)) t +
        deriv (fun s ↦ α ν (q t) v_m s) t) t := by
  intro v_m
  have hvm : DifferentiableAt ℝ (fun s ↦ projFirst m κ (deriv q s)) t :=
    differentiableAt_pi.mpr fun r ↦ by
      simpa [projFirst_apply] using differentiableAt_pi.mp hdq (Fin.castAdd κ r)
  have hc := (hα.hasFDerivAt.comp (f := fun s : ℝ ↦ (q s, projFirst m κ (deriv q s), s)) t
    (hq.hasDerivAt.hasFDerivAt.prodMk
      (hvm.hasDerivAt.hasFDerivAt.prodMk (hasDerivAt_id t).hasFDerivAt))).hasDerivAt
  have hdecomp : (deriv q t, deriv (fun s ↦ projFirst m κ (deriv q s)) t, (1 : ℝ)) =
      (∑ i : Fin (m + κ), deriv q t i • ((Pi.single i (1 : ℝ) : Fin (m + κ) → ℝ),
        (0 : Fin m → ℝ), (0 : ℝ))) +
      (∑ r : Fin m, deriv (fun s ↦ deriv q s (Fin.castAdd κ r)) t •
        ((0 : Fin (m + κ) → ℝ), (Pi.single r (1 : ℝ) : Fin m → ℝ), (0 : ℝ))) +
      ((0 : Fin (m + κ) → ℝ), (0 : Fin m → ℝ), (1 : ℝ)) := by
    apply Prod.ext
    · ext i; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · apply Prod.ext
      · ext r; dsimp only; rw [← deriv_coord_apply hvm r]
        simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
  let gα := fun u : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν u.1 u.2.1 u.2.2
  have hpos_pd : ∀ i : Fin (m + κ),
      fderiv ℝ gα (q t, v_m, t) (Pi.single i 1, 0, 0) =
        partialDeriv i (fun q' ↦ α ν q' v_m t) (q t) := fun i ↦ by
    have hcomp := congrArg (fun L ↦ L (Pi.single i (1 : ℝ)))
      (hα.hasFDerivAt.comp (q t) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q t) (v_m, t))).fderiv
    change fderiv ℝ gα (q t, v_m, t) (Pi.single i 1, (0 : (Fin m → ℝ) × ℝ)) =
      partialDeriv i (fun q' ↦ α ν q' v_m t) (q t)
    simpa [Function.comp_def, partialDeriv_apply, gα] using hcomp.symm
  have hvel_pd : ∀ r : Fin m,
      fderiv ℝ gα (q t, v_m, t) (0, Pi.single r 1, 0) =
        partialDeriv r (fun w ↦ α ν (q t) w t) v_m := fun r ↦ by
    have hcomp := congrArg (fun L ↦ L (Pi.single r (1 : ℝ))) (hα.hasFDerivAt.comp v_m
      ((hasFDerivAt_const (𝕜 := ℝ) (q t) v_m).prodMk
        ((hasFDerivAt_id (𝕜 := ℝ) v_m).prodMk (hasFDerivAt_const (𝕜 := ℝ) t v_m)))).fderiv
    simpa [Function.comp_def, partialDeriv_apply, gα] using hcomp.symm
  have htime_pd : fderiv ℝ gα (q t, v_m, t) (0, 0, 1) = deriv (fun s ↦ α ν (q t) v_m s) t := by
    have harg := (hasFDerivAt_const (𝕜 := ℝ) (q t) t).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) v_m t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t))
    simpa [Function.comp_def, gα] using (hα.hasFDerivAt.comp t harg).hasDerivAt.deriv.symm
  have hc1 : HasDerivAt (fun s ↦ α ν (q s) (projFirst m κ (deriv q s)) s)
      (fderiv ℝ gα (q t, v_m, t)
        (deriv q t, deriv (fun s ↦ projFirst m κ (deriv q s)) t, 1)) t := by
    simpa [Function.comp_def, gα] using hc
  refine hc1.congr_deriv ?_
  rw [hdecomp]; simp only [map_add, map_sum, map_smul, smul_eq_mul, hpos_pd, hvel_pd, htime_pd]
  refine congrArg (· + deriv (fun s ↦ α ν (q t) v_m s) t) (congrArg₂ (· + ·) ?_ ?_) <;>
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma deriv_deriv_param_hasDerivAt (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ) {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hX : ∀ p : Fin D, ContDiffAt ℝ 2 (fun u : (Fin (m + κ) → ℝ) × ℝ ↦ X u.1 u.2 p) (q t, t))
    (hα : ∀ ν : Fin κ, DifferentiableAt ℝ
      (fun u : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν u.1 u.2.1 u.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, explicitConstraint α ν (q s) (deriv q s) s = 0) :
    DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ X (q τ) τ) s) t ∧
      deriv (fun s ↦ deriv (fun τ ↦ X (q τ) τ) s) t =
        constrainedAccel X α (q t) (projFirst m κ (deriv q t))
          (fun j ↦ deriv (fun s ↦ deriv q s (Fin.castAdd κ j)) t) t := by
  let v_m : ℝ → Fin m → ℝ := fun s ↦ projFirst m κ (deriv q s)
  let v₀ : Fin m → ℝ := projFirst m κ (deriv q t)
  let a_m : Fin m → ℝ := fun j ↦ deriv (fun s ↦ deriv q s (Fin.castAdd κ j)) t
  have hX_ev : ∀ᶠ s in 𝓝 t, ∀ p : Fin D,
      DifferentiableAt ℝ (fun u : (Fin (m + κ) → ℝ) × ℝ ↦ X u.1 u.2 p) (q s, s) := by
    rw [Filter.eventually_all]; intro p
    exact (hq.self_of_nhds.continuousAt.prodMk continuousAt_id).tendsto.eventually
      (((hX p).eventually (by norm_num)).mono fun _ hu ↦ hu.differentiableAt (by norm_num))
  have hev_vel :
      (fun s ↦ deriv (fun τ ↦ X (q τ) τ) s) =ᶠ[𝓝 t] fun s ↦ explicitVel X α (q s) (v_m s) s :=
    (hX_ev.and (hq.and hconstr)).mono fun s ⟨hXs, hqs, hcs⟩ ↦ by
      dsimp only
      rw [deriv_param_eq_lagrangianVel X hXs hqs, ← explicitVel_eq_lagrangianVel X α hcs]
  have hq_nat : ∀ μ : Fin κ, deriv q t (Fin.natAdd m μ) = α μ (q t) v₀ t := fun μ ↦ by
    have hc := hconstr.self_of_nhds μ; simp only [explicitConstraint_apply, sub_eq_zero] at hc
    exact hc
  have hv₀_eq : ∀ j : Fin m, v₀ j = deriv q t (Fin.castAdd κ j) :=
    fun j ↦ projFirst_apply m κ (deriv q t) j
  have hcomm_X : ∀ (j : Fin m) (ν : Fin κ) (p : Fin D),
      partialDeriv (Fin.natAdd m ν) (fun q' ↦ posParamPartial X q' t (Fin.castAdd κ j) p) (q t) =
        partialDeriv (Fin.castAdd κ j) (fun q' ↦ posParamPartial X q' t (Fin.natAdd m ν) p)
          (q t) := fun j ν p ↦ by
    simp only [posParamPartial_apply]
    exact partialDeriv_comm ((hX p).comp (q t) (contDiffAt_id.prodMk contDiffAt_const))
      (Fin.natAdd m ν) (Fin.castAdd κ j)
  have hcoord : ∀ p : Fin D,
      HasDerivAt (fun s ↦ explicitVel X α (q s) (v_m s) s p)
        (constrainedAccel X α (q t) v₀ a_m t p) t := fun p ↦ by
    have hfun : (fun s ↦ explicitVel X α (q s) (v_m s) s p) =
        fun s ↦ (∑ j : Fin m, posParamPartial X (q s) s (Fin.castAdd κ j) p * v_m s j) +
          (∑ ν : Fin κ, posParamPartial X (q s) s (Fin.natAdd m ν) p * α ν (q s) (v_m s) s) +
          timeParamPartial X (q s) s p := funext fun s ↦ explicitVel_apply X α (q s) (v_m s) s p
    have hvm_c : ∀ j : Fin m, HasDerivAt (fun s ↦ v_m s j) (a_m j) t := fun j ↦ by
      simp only [v_m, projFirst_apply]
      exact (differentiableAt_pi.mp hdq (Fin.castAdd κ j)).hasDerivAt
    have hsum1 := HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦
      (posParamPartial_curve_hasDerivAt X hX hq.self_of_nhds (Fin.castAdd κ j) p).fun_mul
        (hvm_c j)
    have hsum2 := HasDerivAt.fun_sum (u := Finset.univ) fun ν (_ : ν ∈ Finset.univ) ↦
      (posParamPartial_curve_hasDerivAt X hX hq.self_of_nhds (Fin.natAdd m ν) p).fun_mul
        (alpha_curve_hasDerivAt α ν (hα ν) hq.self_of_nhds hdq)
    have htot := (hsum1.fun_add hsum2).fun_add
      (timeParamPartial_curve_hasDerivAt X hX hq.self_of_nhds p)
    rw [hfun]; refine htot.congr_deriv ?_
    simp only [two_mul, Fin.sum_univ_add, hq_nat, ← hv₀_eq, hcomm_X, constrainedAccel_apply,
      constrainedAccelBase_apply, nncTangentVec_apply, add_mul, mul_add, Finset.sum_mul,
      Finset.mul_sum, Finset.sum_add_distrib]
    have sw_mm : ∀ f : Fin m → Fin m → ℝ, (∑ j, ∑ s, f j s) = ∑ s, ∑ j, f j s :=
      fun _ ↦ Finset.sum_comm
    have sw_kk : ∀ f : Fin κ → Fin κ → ℝ, (∑ ν, ∑ μ, f ν μ) = ∑ μ, ∑ ν, f ν μ :=
      fun _ ↦ Finset.sum_comm
    have sw_km : ∀ (f : Fin κ → Fin m → ℝ) (g : Fin m → Fin κ → ℝ), (∀ ν j, f ν j = g j ν) →
        (∑ ν, ∑ j, f ν j) = ∑ j, ∑ ν, g j ν := fun _ _ h ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ν _ ↦ h ν j
    rw [sw_mm (fun j s ↦ partialDeriv (Fin.castAdd κ s)
        (fun q' ↦ posParamPartial X q' t (Fin.castAdd κ j) p) (q t) * v₀ s * v₀ j)]
    rw [sw_km _ (fun j ν ↦ partialDeriv (Fin.castAdd κ j)
        (fun q' ↦ posParamPartial X q' t (Fin.natAdd m ν) p) (q t) * α ν (q t) v₀ t * v₀ j)
      (fun _ _ ↦ by ring)]
    rw [sw_kk (fun ν μ ↦ partialDeriv (Fin.natAdd m μ)
        (fun q' ↦ posParamPartial X q' t (Fin.natAdd m ν) p) (q t) *
        α μ (q t) v₀ t * α ν (q t) v₀ t)]
    rw [sw_km _ (fun j ν ↦ posParamPartial X (q t) t (Fin.natAdd m ν) p *
        partialDeriv (Fin.castAdd κ j) (fun q' ↦ α ν q' v₀ t) (q t) * v₀ j)
      (fun _ _ ↦ by ring)]
    rw [sw_km _ (fun j ν ↦ a_m j * (partialDeriv j (fun w ↦ α ν (q t) w t) v₀ *
        posParamPartial X (q t) t (Fin.natAdd m ν) p)) (fun _ _ ↦ by ring)]
    have hs6 :
        (∑ ν : Fin κ, ∑ μ : Fin κ, posParamPartial X (q t) t (Fin.natAdd m ν) p *
            (partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v₀ t) (q t) * α μ (q t) v₀ t)) =
        ∑ ν : Fin κ, ∑ μ : Fin κ, posParamPartial X (q t) t (Fin.natAdd m ν) p *
            partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v₀ t) (q t) * α μ (q t) v₀ t :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs7 : (∑ j : Fin m, posParamPartial X (q t) t (Fin.castAdd κ j) p * a_m j) =
        ∑ j : Fin m, a_m j * posParamPartial X (q t) t (Fin.castAdd κ j) p :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hs6, hs7]; ring
  have hdiff_ev : DifferentiableAt ℝ (fun s ↦ explicitVel X α (q s) (v_m s) s) t :=
    differentiableAt_pi.mpr fun p ↦ (hcoord p).differentiableAt
  refine ⟨hdiff_ev.congr_of_eventuallyEq hev_vel, ?_⟩
  ext p; rw [hev_vel.deriv_eq, ← deriv_coord_apply hdiff_ev p, (hcoord p).deriv]

/-- Along a `C^2` constrained trajectory `q`, the ambient acceleration `\ddot{X}(t)` equals
`constrainedAccel` evaluated at `v_m = projFirst m κ (deriv q t)` and
`a_m = fun j ↦ deriv (fun s ↦ deriv q s (Fin.castAdd κ j)) t`. -/
theorem deriv_deriv_param_eq_constrainedAccel (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ) {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hX : ∀ p : Fin D, ContDiffAt ℝ 2 (fun u : (Fin (m + κ) → ℝ) × ℝ ↦ X u.1 u.2 p) (q t, t))
    (hα : ∀ ν : Fin κ, DifferentiableAt ℝ
      (fun u : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν u.1 u.2.1 u.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, explicitConstraint α ν (q s) (deriv q s) s = 0) :
    deriv (fun s ↦ deriv (fun τ ↦ X (q τ) τ) s) t =
      constrainedAccel X α (q t) (projFirst m κ (deriv q t))
        (fun j ↦ deriv (fun s ↦ deriv q s (Fin.castAdd κ j)) t) t :=
  (deriv_deriv_param_hasDerivAt X α hX hα hq hdq hconstr).2

private lemma deriv_linearMomentum_eq {mMass : Fin D → ℝ} {v : ℝ → Fin D → ℝ} {t : ℝ}
    (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ linearMomentum mMass (v s)) t = linearMomentum mMass (deriv v t) := by
  have hfun : ∀ p, (fun s ↦ linearMomentum mMass (v s) p) = fun s ↦ mMass p * v s p := fun p ↦
    funext fun s ↦ linearMomentum_apply mMass (v s) p
  have hmv : DifferentiableAt ℝ (fun s ↦ linearMomentum mMass (v s)) t :=
    differentiableAt_pi.mpr fun p ↦ by
      rw [hfun p]; exact (differentiableAt_pi.mp hv p).const_mul (mMass p)
  ext p; rw [← deriv_coord_apply hmv p, hfun p, deriv_const_mul _ (differentiableAt_pi.mp hv p),
    deriv_coord_apply hv p, linearMomentum_apply]

/-- Projection of `\dot{Q}` along `nncTangentVec` along a `C^2` constrained trajectory equals the
explicit acceleration-coefficient expansion. -/
theorem deriv_momentum_eq_accel (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ) {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hX : ∀ p : Fin D, ContDiffAt ℝ 2 (fun u : (Fin (m + κ) → ℝ) × ℝ ↦ X u.1 u.2 p) (q t, t))
    (hα : ∀ ν : Fin κ, DifferentiableAt ℝ
      (fun u : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν u.1 u.2.1 u.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, explicitConstraint α ν (q s) (deriv q s) s = 0)
    (r : Fin m) :
    let v_m := projFirst m κ (deriv q t)
    dotProduct (deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t)
        (nncTangentVec X α (q t) v_m t r) =
      ∑ j : Fin m,
        (accelCoeffC mMass X α (q t) v_m t r j * deriv (fun s ↦ deriv q s (Fin.castAdd κ j)) t +
          ∑ s : Fin m, accelCoeffD mMass X α (q t) v_m t r j s * v_m j * v_m s +
          accelCoeffE mMass X α (q t) v_m t r j * v_m j) +
        accelCoeffG mMass X α (q t) v_m t r := by
  have hacc := deriv_deriv_param_hasDerivAt X α hX hα hq hdq hconstr
  rw [deriv_linearMomentum_eq hacc.1, hacc.2]
  exact dotProduct_linearMomentum_constrainedAccel_eq mMass X α (q t) (projFirst m κ (deriv q t))
    (fun j ↦ deriv (fun s ↦ deriv q s (Fin.castAdd κ j)) t) t r

private lemma dotProduct_nncTangentVec_eq_generalizedForce (F : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r : Fin m) :
    dotProduct F (nncTangentVec X α q v_m t r) =
      generalizedForce F X q t (Fin.castAdd κ r) +
        ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν q w t) v_m *
          generalizedForce F X q t (Fin.natAdd m ν) := by
  simp only [dotProduct, nncTangentVec_apply, generalizedForce_apply, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Acceleration-vector equations of motion** derived from Newton's equation and ideal
`(NNC)` virtual displacements. -/
theorem accelVoronecEquations_of_newton (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F Φ : ℝ → Fin D → ℝ) (t : ℝ)
    (hX : ∀ p : Fin D, ContDiffAt ℝ 2 (fun u : (Fin (m + κ) → ℝ) × ℝ ↦ X u.1 u.2 p) (q t, t))
    (hα : ∀ ν : Fin κ, DifferentiableAt ℝ
      (fun u : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν u.1 u.2.1 u.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, explicitConstraint α ν (q s) (deriv q s) s = 0)
    (hnewton : SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ t)
    (hideal : ∀ w : Fin m → ℝ,
      dotProduct (Φ t) (nncVirtualDisp X α (q t) (projFirst m κ (deriv q t)) t w) = 0)
    (r : Fin m) :
    let v_m := projFirst m κ (deriv q t)
    ∑ j : Fin m,
        (accelCoeffC mMass X α (q t) v_m t r j * deriv (fun s ↦ deriv q s (Fin.castAdd κ j)) t +
          ∑ s : Fin m, accelCoeffD mMass X α (q t) v_m t r j s * v_m j * v_m s +
          accelCoeffE mMass X α (q t) v_m t r j * v_m j) +
        accelCoeffG mMass X α (q t) v_m t r =
      generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
        ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν (q t) w t) v_m *
          generalizedForce (F t) X (q t) t (Fin.natAdd m ν) := by
  have hm := deriv_momentum_eq_accel mMass X α hX hα hq hdq hconstr r
  have hnnc := nncEquationsOfMotion_of_newton mMass X α q F Φ t hnewton hideal r
  have hF := dotProduct_nncTangentVec_eq_generalizedForce (F t) X α (q t)
    (projFirst m κ (deriv q t)) t r
  rw [dotProduct_sub_left] at hnnc; linarith [hm, hnnc, hF]

end SecondDerivativeAndVoronec

section GibbsAppell

variable {D m κ : ℕ}

/-- Gibbs–Appell acceleration energy `S = \frac{1}{2} \dot{Q} \cdot \ddot{X}` evaluated on
`constrainedAccel X α q v_m a_m t`. -/
noncomputable def gibbsAppellEnergy (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m a_m : Fin m → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (linearMomentum mMass (constrainedAccel X α q v_m a_m t))
    (constrainedAccel X α q v_m a_m t)

theorem gibbsAppellEnergy_def (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m a_m : Fin m → ℝ) (t : ℝ) :
    gibbsAppellEnergy mMass X α q v_m a_m t =
      (1 / 2 : ℝ) * dotProduct (linearMomentum mMass (constrainedAccel X α q v_m a_m t))
        (constrainedAccel X α q v_m a_m t) := by rfl

@[simp] theorem gibbsAppellEnergy_apply (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m a_m : Fin m → ℝ) (t : ℝ) :
    gibbsAppellEnergy mMass X α q v_m a_m t =
      (1 / 2 : ℝ) * ∑ p : Fin D, mMass p * (constrainedAccel X α q v_m a_m t p) ^ 2 := by
  simp only [gibbsAppellEnergy_def, dotProduct, linearMomentum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Acceleration derivative of `constrainedAccel` equals `nncTangentVec`. -/
theorem partialDeriv_constrainedAccel_eq_nncTangentVec (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m a_m : Fin m → ℝ) (t : ℝ) (r : Fin m) (p : Fin D) :
    partialDeriv r (fun a' ↦ constrainedAccel X α q v_m a' t p) a_m =
      nncTangentVec X α q v_m t r p := by
  have hfun : (fun a' ↦ constrainedAccel X α q v_m a' t p) = fun a' ↦
      constrainedAccelBase X α q v_m t p + ∑ j : Fin m, a' j * nncTangentVec X α q v_m t j p :=
    funext fun a' ↦ constrainedAccel_apply X α q v_m a' t p
  have hterm : ∀ j : Fin m,
      DifferentiableAt ℝ (fun a' : Fin m → ℝ ↦ a' j * nncTangentVec X α q v_m t j p) a_m :=
    fun j ↦ (differentiableAt_pi.mp differentiableAt_id j).mul_const _
  have hmul : ∀ k : Fin m, (fun a' : Fin m → ℝ ↦ a' k * nncTangentVec X α q v_m t k p) =
      fun a' ↦ nncTangentVec X α q v_m t k p * a' k := fun _ ↦ funext fun _ ↦ mul_comm _ _
  rw [hfun,
    partialDeriv_add r (differentiableAt_const _) (DifferentiableAt.fun_sum fun j _ ↦ hterm j),
    partialDeriv_const, zero_add, partialDeriv_finset_sum Finset.univ r fun j _ ↦ hterm j,
    Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
  · rw [hmul r, partialDeriv_const_mul, partialDeriv_coord_self, mul_one]
  · intro j _ hjr
    rw [hmul j, partialDeriv_const_mul, partialDeriv_coord_of_ne hjr.symm, mul_zero]

/-- Partial derivative of the Gibbs–Appell function with respect to independent acceleration
`\ddot{q}_r`: `\partial_{\ddot{q}_r} S = \dot{Q} \cdot X_r`. -/
theorem partialDeriv_gibbsAppellEnergy_eq (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m a_m : Fin m → ℝ) (t : ℝ) (r : Fin m) :
    partialDeriv r (fun a' ↦ gibbsAppellEnergy mMass X α q v_m a' t) a_m =
      dotProduct (linearMomentum mMass (constrainedAccel X α q v_m a_m t))
        (nncTangentVec X α q v_m t r) := by
  have hfun : (fun a' ↦ gibbsAppellEnergy mMass X α q v_m a' t) = fun a' ↦ (1 / 2 : ℝ) *
      ∑ p : Fin D, mMass p * (constrainedAccel X α q v_m a' t p *
        constrainedAccel X α q v_m a' t p) := by
    ext a'; rw [gibbsAppellEnergy_apply]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [sq])
  have hacc_diff : ∀ p : Fin D,
      DifferentiableAt ℝ (fun a' ↦ constrainedAccel X α q v_m a' t p) a_m := fun p ↦ by
    rw [show (fun a' ↦ constrainedAccel X α q v_m a' t p) = fun a' ↦
        constrainedAccelBase X α q v_m t p + ∑ j : Fin m, a' j * nncTangentVec X α q v_m t j p
      from funext fun a' ↦ constrainedAccel_apply X α q v_m a' t p]
    exact (differentiableAt_const _).add (DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_pi.mp differentiableAt_id j).mul_const _)
  have hterm : ∀ p : Fin D, DifferentiableAt ℝ (fun a' ↦
      mMass p * (constrainedAccel X α q v_m a' t p * constrainedAccel X α q v_m a' t p)) a_m :=
    fun p ↦ ((hacc_diff p).mul (hacc_diff p)).const_mul _
  rw [hfun, partialDeriv_const_mul, partialDeriv_finset_sum Finset.univ r fun p _ ↦ hterm p,
    dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [partialDeriv_const_mul, partialDeriv_mul r (hacc_diff p) (hacc_diff p),
    partialDeriv_constrainedAccel_eq_nncTangentVec, linearMomentum_apply]; ring

/-- Along a `C^2` constrained trajectory `q`, `\partial_{\ddot{q}_r} S` equals the d'Alembert
projection `\dot{Q} \cdot X_r`. -/
theorem partialDeriv_gibbsAppellEnergy_along_eq (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ) {q : ℝ → Fin (m + κ) → ℝ} {t : ℝ}
    (hX : ∀ p : Fin D, ContDiffAt ℝ 2 (fun u : (Fin (m + κ) → ℝ) × ℝ ↦ X u.1 u.2 p) (q t, t))
    (hα : ∀ ν : Fin κ, DifferentiableAt ℝ
      (fun u : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν u.1 u.2.1 u.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, explicitConstraint α ν (q s) (deriv q s) s = 0)
    (r : Fin m) :
    let v_m := projFirst m κ (deriv q t)
    let a_m := fun j : Fin m ↦ deriv (fun s ↦ deriv q s (Fin.castAdd κ j)) t
    partialDeriv r (fun a' ↦ gibbsAppellEnergy mMass X α (q t) v_m a' t) a_m =
      dotProduct (deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t)
        (nncTangentVec X α (q t) v_m t r) := by
  intro v_m a_m
  have hacc := deriv_deriv_param_hasDerivAt X α hX hα hq hdq hconstr
  rw [partialDeriv_gibbsAppellEnergy_eq, deriv_linearMomentum_eq hacc.1, hacc.2]

/-- Equivalence between the Gibbs–Appell equations and the projected `(NNC)` d'Alembert
equations. -/
theorem gibbsAppellEquations_iff_nncEquations (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ)
    (hX : ∀ p : Fin D, ContDiffAt ℝ 2 (fun u : (Fin (m + κ) → ℝ) × ℝ ↦ X u.1 u.2 p) (q t, t))
    (hα : ∀ ν : Fin κ, DifferentiableAt ℝ
      (fun u : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν u.1 u.2.1 u.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, explicitConstraint α ν (q s) (deriv q s) s = 0)
    (r : Fin m) :
    let v_m := projFirst m κ (deriv q t)
    let a_m := fun j : Fin m ↦ deriv (fun s ↦ deriv q s (Fin.castAdd κ j)) t
    (partialDeriv r (fun a' ↦ gibbsAppellEnergy mMass X α (q t) v_m a' t) a_m =
      generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
        ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν (q t) w t) v_m *
          generalizedForce (F t) X (q t) t (Fin.natAdd m ν)) ↔
      dotProduct (deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t - F t)
        (nncTangentVec X α (q t) v_m t r) = 0 := by
  intro v_m a_m
  have hga := partialDeriv_gibbsAppellEnergy_along_eq mMass X α hX hα hq hdq hconstr r
  have hF := dotProduct_nncTangentVec_eq_generalizedForce (F t) X α (q t) v_m t r
  dsimp only at hga
  rw [hga, ← hF, dotProduct_sub_left, sub_eq_zero]

/-- Equivalence between the Gibbs–Appell equations and the acceleration-vector equations. -/
theorem gibbsAppellEquations_iff_accelVoronec (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ) (r : Fin m) :
    let v_m := projFirst m κ (deriv q t)
    let a_m := fun j : Fin m ↦ deriv (fun s ↦ deriv q s (Fin.castAdd κ j)) t
    (partialDeriv r (fun a' ↦ gibbsAppellEnergy mMass X α (q t) v_m a' t) a_m =
      generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
        ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν (q t) w t) v_m *
          generalizedForce (F t) X (q t) t (Fin.natAdd m ν)) ↔
      (∑ j : Fin m, (accelCoeffC mMass X α (q t) v_m t r j * a_m j +
          ∑ s : Fin m, accelCoeffD mMass X α (q t) v_m t r j s * v_m j * v_m s +
          accelCoeffE mMass X α (q t) v_m t r j * v_m j) +
        accelCoeffG mMass X α (q t) v_m t r =
      generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
        ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν (q t) w t) v_m *
          generalizedForce (F t) X (q t) t (Fin.natAdd m ν)) := by
  intro v_m a_m
  rw [partialDeriv_gibbsAppellEnergy_eq, dotProduct_linearMomentum_constrainedAccel_eq]

/-- Gibbs–Appell equations of motion from Newton's law and ideal `(NNC)` constraints. -/
theorem gibbsAppellEquations_of_newton (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F Φ : ℝ → Fin D → ℝ) (t : ℝ)
    (hX : ∀ p : Fin D, ContDiffAt ℝ 2 (fun u : (Fin (m + κ) → ℝ) × ℝ ↦ X u.1 u.2 p) (q t, t))
    (hα : ∀ ν : Fin κ, DifferentiableAt ℝ
      (fun u : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν u.1 u.2.1 u.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, explicitConstraint α ν (q s) (deriv q s) s = 0)
    (hnewton : SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ t)
    (hideal : ∀ w : Fin m → ℝ,
      dotProduct (Φ t) (nncVirtualDisp X α (q t) (projFirst m κ (deriv q t)) t w) = 0)
    (r : Fin m) :
    let v_m := projFirst m κ (deriv q t)
    let a_m := fun j : Fin m ↦ deriv (fun s ↦ deriv q s (Fin.castAdd κ j)) t
    partialDeriv r (fun a' ↦ gibbsAppellEnergy mMass X α (q t) v_m a' t) a_m =
      generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
        ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν (q t) w t) v_m *
          generalizedForce (F t) X (q t) t (Fin.natAdd m ν) :=
  (gibbsAppellEquations_iff_nncEquations mMass X α q F t hX hα hq hdq hconstr r).mpr
    (nncEquationsOfMotion_of_newton mMass X α q F Φ t hnewton hideal r)

end GibbsAppell

section ScleronomicAndCartesian

variable {D n m κ : ℕ}

/-- In a scleronomic parameterization `X q' s = X q' 0`, `\partial_t X = 0`. -/
theorem timeParamPartial_eq_zero_of_scleronomic (X : (Fin n → ℝ) → ℝ → Fin D → ℝ)
    (hX : ∀ q' s, X q' s = X q' 0) (q : Fin n → ℝ) (t : ℝ) :
    timeParamPartial X q t = 0 := by
  ext p; rw [timeParamPartial_apply, Pi.zero_apply,
    show (fun s ↦ X q s p) = fun _ ↦ X q 0 p from funext fun s ↦ congrFun (hX q s) p, deriv_const]

/-- For scleronomic holonomic constraints, `\eta_{a,b} = 0`. -/
theorem accelEta_eq_zero_of_scleronomic (mMass : Fin D → ℝ)
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) (hX : ∀ q' s, X q' s = X q' 0)
    (q : Fin n → ℝ) (t : ℝ) (a b : Fin n) : accelEta mMass X q t a b = 0 := by
  have hpd : ∀ p : Fin D, partialDeriv a (fun q' ↦ timeParamPartial X q' t p) q = 0 := fun p ↦ by
    simp only [fun q' ↦ congrFun (timeParamPartial_eq_zero_of_scleronomic X hX q' t) p,
      Pi.zero_apply, partialDeriv_const]
  simp only [accelEta_apply, hpd, dotProduct, linearMomentum_apply, mul_zero, zero_mul,
    Finset.sum_const_zero]

/-- For scleronomic holonomic constraints, `\zeta_a = 0`. -/
theorem accelZeta_eq_zero_of_scleronomic (mMass : Fin D → ℝ)
    (X : (Fin n → ℝ) → ℝ → Fin D → ℝ) (hX : ∀ q' s, X q' s = X q' 0)
    (q : Fin n → ℝ) (t : ℝ) (a : Fin n) : accelZeta mMass X q t a = 0 := by
  have hd : ∀ p : Fin D, deriv (fun s ↦ timeParamPartial X q s p) t = 0 := fun p ↦ by
    simp only [fun s ↦ congrFun (timeParamPartial_eq_zero_of_scleronomic X hX q s) p,
      Pi.zero_apply, deriv_const]
  simp only [accelZeta_apply, hd, dotProduct, linearMomentum_apply, mul_zero, zero_mul,
    Finset.sum_const_zero]

/-- Spatial partial derivative for Cartesian coordinates `X(q, t) = q`. -/
theorem posParamPartial_cartesian (q : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    posParamPartial (fun q' (_ : ℝ) ↦ q') q t i = Pi.single i (1 : ℝ) := by
  ext p; rw [posParamPartial_apply, partialDeriv_coord, Pi.single_apply]
  by_cases h : i = p <;> simp [h, Ne.symm]

/-- Mass-metric matrix for Cartesian coordinates `X(q, t) = q` is diagonal with entries `M^{(i)}`.
-/
theorem metricCoeff_cartesian (mMass : Fin n → ℝ) (q : Fin n → ℝ) (t : ℝ) (i j : Fin n) :
    metricCoeff mMass (fun q' (_ : ℝ) ↦ q') q t i j = if i = j then mMass i else 0 := by
  rw [metricCoeff_apply, posParamPartial_cartesian, posParamPartial_cartesian, dotProduct]
  simp only [linearMomentum_apply, Pi.single_apply]
  split_ifs with hij
  · subst hij; rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro p _ hpi; simp [hpi]
  · refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases h : i = p
    · subst h; simp [hij]
    · simp [Ne.symm h]

/-- Christoffel coefficients `\xi_{a,b,c}` vanish identically for Cartesian coordinates. -/
theorem accelXi_cartesian (mMass : Fin n → ℝ) (q : Fin n → ℝ) (t : ℝ) (a b c : Fin n) :
    accelXi mMass (fun q' (_ : ℝ) ↦ q') q t a b c = 0 := by
  have hpd : ∀ p : Fin n,
      partialDeriv a (fun q' ↦ posParamPartial (fun q'' (_ : ℝ) ↦ q'') q' t b p) q = 0 :=
    fun p ↦ by
      rw [show (fun q' ↦ posParamPartial (fun q'' (_ : ℝ) ↦ q'') q' t b p) =
          fun _ ↦ (Pi.single b (1 : ℝ) : Fin n → ℝ) p from
        funext fun q' ↦ congrFun (posParamPartial_cartesian q' t b) p, partialDeriv_const]
  simp only [accelXi_apply, hpd, dotProduct, linearMomentum_apply, mul_zero, zero_mul,
    Finset.sum_const_zero]

/-- Space-time coefficients `\eta_{a,b}` vanish identically for Cartesian coordinates. -/
theorem accelEta_cartesian (mMass : Fin n → ℝ) (q : Fin n → ℝ) (t : ℝ) (a b : Fin n) :
    accelEta mMass (fun q' (_ : ℝ) ↦ q') q t a b = 0 :=
  accelEta_eq_zero_of_scleronomic mMass (fun q' (_ : ℝ) ↦ q') (fun _ _ ↦ rfl) q t a b

/-- Second time coefficients `\zeta_a` vanish identically for Cartesian coordinates. -/
theorem accelZeta_cartesian (mMass : Fin n → ℝ) (q : Fin n → ℝ) (t : ℝ) (a : Fin n) :
    accelZeta mMass (fun q' (_ : ℝ) ↦ q') q t a = 0 :=
  accelZeta_eq_zero_of_scleronomic mMass (fun q' (_ : ℝ) ↦ q') (fun _ _ ↦ rfl) q t a

private lemma castAdd_ne_natAdd_self (r : Fin m) (ν : Fin κ) :
    Fin.castAdd κ r ≠ Fin.natAdd m ν := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega

private lemma natAdd_ne_castAdd_self (ν : Fin κ) (r : Fin m) :
    Fin.natAdd m ν ≠ Fin.castAdd κ r := (castAdd_ne_natAdd_self r ν).symm

private lemma natAdd_ne_natAdd {ν μ : Fin κ} (h : μ ≠ ν) : Fin.natAdd m ν ≠ Fin.natAdd m μ :=
  fun h' ↦ h.symm (Fin.ext (by simpa [Fin.val_natAdd] using congrArg Fin.val h'))

/-- Diagonal `C_r^r` coefficient in Cartesian coordinates. -/
theorem accelCoeffC_cartesian_diag (mMass : Fin (m + κ) → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r : Fin m) :
    accelCoeffC mMass (fun q' (_ : ℝ) ↦ q') α q v_m t r r = mMass (Fin.castAdd κ r) +
      ∑ ν : Fin κ, mMass (Fin.natAdd m ν) * (partialDeriv r (fun w ↦ α ν q w t) v_m) ^ 2 := by
  rw [accelCoeffC_apply]; simp only [metricCoeff_cartesian, ↓reduceIte, castAdd_ne_natAdd_self,
    natAdd_ne_castAdd_self, zero_mul, add_zero, Finset.sum_const_zero]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun ν _ ↦ ?_)
  rw [Finset.sum_eq_single_of_mem ν (Finset.mem_univ ν)]
  · simp only [↓reduceIte]; ring
  · intro μ _ hμν; simp [natAdd_ne_natAdd hμν]

/-- Off-diagonal `C_r^j` (`r ≠ j`) coefficient in Cartesian coordinates. -/
theorem accelCoeffC_cartesian_offDiag (mMass : Fin (m + κ) → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) {r j : Fin m} (hrj : r ≠ j) :
    accelCoeffC mMass (fun q' (_ : ℝ) ↦ q') α q v_m t r j = ∑ ν : Fin κ, mMass (Fin.natAdd m ν) *
      partialDeriv r (fun w ↦ α ν q w t) v_m * partialDeriv j (fun w ↦ α ν q w t) v_m := by
  have hcast : Fin.castAdd κ r ≠ Fin.castAdd κ j := fun h ↦
    hrj (Fin.ext (by simpa [Fin.val_castAdd] using congrArg Fin.val h))
  rw [accelCoeffC_apply]; simp only [metricCoeff_cartesian, hcast, ↓reduceIte,
    castAdd_ne_natAdd_self, natAdd_ne_castAdd_self, zero_mul, add_zero, Finset.sum_const_zero,
    zero_add]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem ν (Finset.mem_univ ν)]
  · simp only [↓reduceIte]
  · intro μ _ hμν; simp [natAdd_ne_natAdd hμν]

/-- Quadratic velocity coefficient `D_r^{j,s}` vanishes in Cartesian coordinates. -/
theorem accelCoeffD_cartesian (mMass : Fin (m + κ) → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r j s : Fin m) :
    accelCoeffD mMass (fun q' (_ : ℝ) ↦ q') α q v_m t r j s = 0 := by
  simp only [accelCoeffD_apply, accelXi_cartesian, zero_mul, Finset.sum_const_zero, add_zero]

/-- Linear velocity coefficient `E_r^j` in Cartesian coordinates. -/
theorem accelCoeffE_cartesian (mMass : Fin (m + κ) → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r j : Fin m) :
    accelCoeffE mMass (fun q' (_ : ℝ) ↦ q') α q v_m t r j =
      ∑ ν : Fin κ, mMass (Fin.natAdd m ν) *
        partialDeriv (Fin.castAdd κ j) (fun q' ↦ α ν q' v_m t) q *
        partialDeriv r (fun w ↦ α ν q w t) v_m := by
  rw [accelCoeffE_apply]; simp only [accelXi_cartesian, accelEta_cartesian, metricCoeff_cartesian,
    natAdd_ne_castAdd_self, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
    Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem ν (Finset.mem_univ ν)]
  · simp only [↓reduceIte]
  · intro μ _ hμν; simp [natAdd_ne_natAdd hμν]

/-- General remainder coefficient `G_r` in Cartesian coordinates. -/
theorem accelCoeffG_cartesian (mMass : Fin (m + κ) → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r : Fin m) :
    accelCoeffG mMass (fun q' (_ : ℝ) ↦ q') α q v_m t r =
      ∑ ν : Fin κ, mMass (Fin.natAdd m ν) *
        (∑ μ : Fin κ, α μ q v_m t * partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) q +
          deriv (fun s ↦ α ν q v_m s) t) *
        partialDeriv r (fun w ↦ α ν q w t) v_m := by
  rw [accelCoeffG_apply]; simp only [accelXi_cartesian, accelEta_cartesian, accelZeta_cartesian,
    metricCoeff_cartesian, natAdd_ne_castAdd_self, ↓reduceIte, mul_zero, zero_mul, add_zero,
    zero_add, Finset.sum_const_zero]
  have hs1 :
      (∑ ν : Fin κ, ∑ μ : Fin κ, ∑ p : Fin κ, α μ q v_m t *
          ((if Fin.natAdd m ν = Fin.natAdd m p then mMass (Fin.natAdd m ν) else 0) *
            partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) q) *
          partialDeriv r (fun w ↦ α p q w t) v_m) =
      ∑ ν : Fin κ, (∑ μ : Fin κ, mMass (Fin.natAdd m ν) * α μ q v_m t *
          partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) q) *
        partialDeriv r (fun w ↦ α ν q w t) v_m := by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem ν (Finset.mem_univ ν)]
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [↓reduceIte]; ring
    · intro p _ hpν; exact Finset.sum_eq_zero fun _ _ ↦ by simp [natAdd_ne_natAdd hpν]
  have hs2 :
      (∑ ν : Fin κ, ∑ p : Fin κ,
        (if Fin.natAdd m ν = Fin.natAdd m p then mMass (Fin.natAdd m ν) else 0) *
          deriv (fun s ↦ α ν q v_m s) t * partialDeriv r (fun w ↦ α p q w t) v_m) =
      ∑ ν : Fin κ, mMass (Fin.natAdd m ν) * deriv (fun s ↦ α ν q v_m s) t *
        partialDeriv r (fun w ↦ α ν q w t) v_m := by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem ν (Finset.mem_univ ν)]
    · simp only [↓reduceIte]
    · intro p _ hpν; simp [natAdd_ne_natAdd hpν]
  rw [hs1, hs2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  refine congrArg (· + mMass (Fin.natAdd m ν) * deriv (fun s ↦ α ν q v_m s) t *
      partialDeriv r (fun w ↦ α ν q w t) v_m) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Scleronomic-constraint specialization of `accelCoeffG_cartesian`: when
`\partial_t \alpha_\nu = 0` for all `\nu`, the explicit-time term vanishes. -/
theorem accelCoeffG_cartesian_scleronomic (mMass : Fin (m + κ) → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) (r : Fin m)
    (hα_t : ∀ ν : Fin κ, deriv (fun s ↦ α ν q v_m s) t = 0) :
    accelCoeffG mMass (fun q' (_ : ℝ) ↦ q') α q v_m t r =
      ∑ ν : Fin κ, ∑ μ : Fin κ, mMass (Fin.natAdd m ν) * α μ q v_m t *
        partialDeriv (Fin.natAdd m μ) (fun q' ↦ α ν q' v_m t) q *
        partialDeriv r (fun w ↦ α ν q w t) v_m := by
  rw [accelCoeffG_cartesian]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hα_t ν, add_zero, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end ScleronomicAndCartesian

end Papers.arxiv_2305_17136
