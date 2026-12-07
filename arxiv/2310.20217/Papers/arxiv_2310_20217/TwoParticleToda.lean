module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriyo Ghosh, Pijush K. Ghosh, "Quantum
   Integrability and Chaos in periodic Toda Lattice with Balanced Loss-Gain", arXiv:2310.20217
   (v1), https://arxiv.org/abs/2310.20217. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Particle Periodic Toda Lattice with Balanced Loss and Gain

This module formalizes Section II of Supriyo Ghosh and Pijush K. Ghosh,
*Quantum Integrability and Chaos in periodic Toda Lattice with Balanced Loss-Gain*:
1. Classical two-particle periodic Toda Hamiltonian with balanced loss and gain (BLG),
   $\mathcal{PT}$-invariance, and the coupled harmonic-oscillator limit $b \to 0$ with
   $ab = \omega^2$.
2. Center-of-mass and relative coordinate transformation, $\mathcal{PT}$-symmetry in relative
   coordinates, and non-positive-definiteness of the classical Hamiltonian.
3. Quantized Hamiltonian $\widehat{H}$ and conserved momentum-like operator
   $\widehat{\Pi} = -2i\partial_x + \gamma y$, with exact commutativity
   $[\widehat{H}, \widehat{\Pi}] = 0$ on $C^3$ wavefunctions.
4. Simultaneous eigenfunction ansatz $\psi(x, y) = \exp(\frac{i}{2}x(k - \gamma y))\phi(y)$ and
   exact reduction to the one-dimensional Schrödinger eigenvalue problem.
5. Effective one-dimensional potential $V(y) = \beta(1 - \cosh(y + y_0)) - \lambda y^2$:
   coercivity for $\beta < 0$, unboundedness below for $\beta \ge 0$, full single-well and
   (symmetric and asymmetric) double-well classification for arbitrary shift $y_0 \in \mathbb{R}$,
   and counterexamples to the unqualified parameter-region claims for $\beta \ge 0$ and large $y_0$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2310_20217

open Filter Topology

public section

/-! ### 1. Classical Two-Particle Hamiltonian and Harmonic Limit -/

/-- Classical two-particle periodic Toda lattice Hamiltonian with balanced loss and gain,
parameterized by interaction strengths `a`, `b` and loss-gain strength `γ`. -/
@[expose] noncomputable def twoParticleHam (a b γ x₁ x₂ p₁ p₂ : ℝ) : ℝ :=
  2 * (p₁ + (γ / 2) * x₂) * (p₂ - (γ / 2) * x₁) +
    (a / b) * (Real.exp (b * (x₁ - x₂)) + Real.exp (b * (x₂ - x₁)) - 2)

@[simp]
theorem twoParticleHam_apply (a b γ x₁ x₂ p₁ p₂ : ℝ) :
    twoParticleHam a b γ x₁ x₂ p₁ p₂ =
      2 * (p₁ + (γ / 2) * x₂) * (p₂ - (γ / 2) * x₁) +
        (a / b) * (Real.exp (b * (x₁ - x₂)) + Real.exp (b * (x₂ - x₁)) - 2) := rfl

/-- Invariance of the classical two-particle Toda Hamiltonian under combined parity
$\mathcal{P} : (x_1, x_2, p_1, p_2) \mapsto (x_2, x_1, p_2, p_1)$ and time reversal
$\mathcal{T} : (x_1, x_2, p_1, p_2) \mapsto (x_1, x_2, -p_1, -p_2)$. -/
theorem twoParticleHam_pt_invariant (a b γ x₁ x₂ p₁ p₂ : ℝ) :
    twoParticleHam a b γ x₂ x₁ (-p₂) (-p₁) = twoParticleHam a b γ x₁ x₂ p₁ p₂ := by
  simp only [twoParticleHam_apply]
  ring

private lemma hasDerivAt_exp_half_diff (d : ℝ) :
    HasDerivAt (fun b ↦ Real.exp (b * d / 2) - Real.exp (-(b * d / 2))) d 0 := by
  have h1 : HasDerivAt (fun b ↦ b * d / 2) (d / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).div_const 2
  have h2 : HasDerivAt (fun b ↦ -(b * d / 2)) (-(d / 2)) 0 := h1.neg
  have he1 : HasDerivAt (fun b ↦ Real.exp (b * d / 2)) (Real.exp (0 * d / 2) * (d / 2)) 0 :=
    (Real.hasDerivAt_exp _).comp 0 h1
  have he2 :
      HasDerivAt (fun b ↦ Real.exp (-(b * d / 2))) (Real.exp (-(0 * d / 2)) * (-(d / 2))) 0 :=
    (Real.hasDerivAt_exp _).comp 0 h2
  exact (he1.sub he2).congr_deriv (by simp only [zero_mul, zero_div, neg_zero, Real.exp_zero]; ring)

private lemma potential_ratio_eq_sq (b d : ℝ) :
    (Real.exp (b * d) + Real.exp (b * (-d)) - 2) / b ^ 2 =
      ((Real.exp (b * d / 2) - Real.exp (-(b * d / 2))) / b) ^ 2 := by
  have hexp : Real.exp (b * d / 2) * Real.exp (-(b * d / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 : Real.exp (b * d / 2) ^ 2 = Real.exp (b * d) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have h2 : Real.exp (-(b * d / 2)) ^ 2 = Real.exp (b * (-d)) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [div_pow, sub_sq, h1, h2, mul_assoc, hexp, mul_one]
  ring

/-- Harmonic-oscillator potential limit as $b \to 0$ ($b \ne 0$) with $a = \omega^2 / b$. -/
theorem twoParticlePotential_harmonic_limit (ω x₁ x₂ : ℝ) :
    Tendsto
      (fun b ↦ ((ω ^ 2 / b) / b) *
        (Real.exp (b * (x₁ - x₂)) + Real.exp (b * (x₂ - x₁)) - 2))
      (𝓝[≠] 0) (𝓝 (ω ^ 2 * (x₁ - x₂) ^ 2)) := by
  set d := x₁ - x₂
  have hslope :
      Tendsto (fun b ↦ (Real.exp (b * d / 2) - Real.exp (-(b * d / 2))) / b)
        (𝓝[≠] 0) (𝓝 d) := by
    simpa [sub_zero, smul_eq_mul, div_eq_inv_mul] using
      (hasDerivAt_exp_half_diff d).tendsto_slope_zero
  have hsq :
      Tendsto (fun b ↦ ((Real.exp (b * d / 2) - Real.exp (-(b * d / 2))) / b) ^ 2)
        (𝓝[≠] 0) (𝓝 (d ^ 2)) :=
    hslope.pow 2
  have hmul :
      Tendsto (fun b ↦ ω ^ 2 * ((Real.exp (b * d / 2) - Real.exp (-(b * d / 2))) / b) ^ 2)
        (𝓝[≠] 0) (𝓝 (ω ^ 2 * d ^ 2)) :=
    tendsto_const_nhds.mul hsq
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb0 : b ≠ 0 := hb
  have hd : x₂ - x₁ = -d := by simp [d]
  rw [hd, ← potential_ratio_eq_sq b d]
  field_simp [hb0]

/-- Full coupled harmonic-oscillator limit of the two-particle BLG Toda Hamiltonian as
$b \to 0$ ($b \ne 0$) along $a = \omega^2 / b$. -/
theorem twoParticleHam_harmonic_limit (ω γ x₁ x₂ p₁ p₂ : ℝ) :
    Tendsto (fun b ↦ twoParticleHam (ω ^ 2 / b) b γ x₁ x₂ p₁ p₂)
      (𝓝[≠] 0)
      (𝓝 (2 * (p₁ + (γ / 2) * x₂) * (p₂ - (γ / 2) * x₁) + ω ^ 2 * (x₁ - x₂) ^ 2)) := by
  simpa only [twoParticleHam_apply] using
    tendsto_const_nhds.add (twoParticlePotential_harmonic_limit ω x₁ x₂)

/-! ### 2. Center-of-Mass and Relative Canonical Transformation -/

/-- Orthogonal coordinate transformation from center-of-mass and relative coordinates `(x, y)` to
particle coordinates `(x₁, x₂)`. -/
@[expose] noncomputable def comToParticleCoords (x y : ℝ) : ℝ × ℝ :=
  ((x + y) / Real.sqrt 2, (x - y) / Real.sqrt 2)

@[simp]
theorem comToParticleCoords_apply (x y : ℝ) :
    comToParticleCoords x y = ((x + y) / Real.sqrt 2, (x - y) / Real.sqrt 2) := rfl

/-- Two-particle BLG periodic Toda Hamiltonian expressed in center-of-mass coordinate `x`,
relative coordinate `y`, and conjugate momenta `px`, `py`. -/
@[expose] noncomputable def twoParticleHamRel (a b γ x y px py : ℝ) : ℝ :=
  px ^ 2 - py ^ 2 - γ * (x * py + y * px) - (γ ^ 2 / 4) * (x ^ 2 - y ^ 2) +
    (a / b) * (Real.exp (b * Real.sqrt 2 * y) + Real.exp (-b * Real.sqrt 2 * y) - 2)

@[simp]
theorem twoParticleHamRel_apply (a b γ x y px py : ℝ) :
    twoParticleHamRel a b γ x y px py =
      px ^ 2 - py ^ 2 - γ * (x * py + y * px) - (γ ^ 2 / 4) * (x ^ 2 - y ^ 2) +
        (a / b) * (Real.exp (b * Real.sqrt 2 * y) + Real.exp (-b * Real.sqrt 2 * y) - 2) := rfl

/-- Exact transformation of the classical Hamiltonian into center-of-mass and relative
coordinates. -/
theorem twoParticleHam_com_rel (a b γ x y px py : ℝ) :
    twoParticleHam a b γ
      ((x + y) / Real.sqrt 2) ((x - y) / Real.sqrt 2)
      ((px + py) / Real.sqrt 2) ((px - py) / Real.sqrt 2) =
    twoParticleHamRel a b γ x y px py := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hd1 : b * ((x + y) / Real.sqrt 2 - (x - y) / Real.sqrt 2) = b * Real.sqrt 2 * y := by
    field_simp [hne]
    rw [hsq]
    ring
  have hd2 : b * ((x - y) / Real.sqrt 2 - (x + y) / Real.sqrt 2) = -b * Real.sqrt 2 * y := by
    field_simp [hne]
    rw [hsq]
    ring
  simp only [twoParticleHam_apply, twoParticleHamRel_apply, hd1, hd2]
  field_simp [hne]
  rw [hsq]
  ring

/-- Combined $\mathcal{PT}$-symmetry $(x, y, p_x, p_y) \mapsto (x, -y, -p_x, p_y)$ in
center-of-mass and relative coordinates. -/
theorem twoParticleHamRel_pt_invariant (a b γ x y px py : ℝ) :
    twoParticleHamRel a b γ x (-y) (-px) py = twoParticleHamRel a b γ x y px py := by
  simp only [twoParticleHamRel_apply]
  have he1 : b * Real.sqrt 2 * (-y) = -b * Real.sqrt 2 * y := by ring
  have he2 : -b * Real.sqrt 2 * (-y) = b * Real.sqrt 2 * y := by ring
  rw [he1, he2]
  ring

/-- The classical two-particle BLG Toda Hamiltonian is not positive-definite for any choice of
parameters. -/
theorem twoParticleHamRel_not_nonneg (a b γ : ℝ) :
    ∃ x y px py, twoParticleHamRel a b γ x y px py < 0 := by
  refine ⟨0, 0, 0, 1, ?_⟩
  simp only [twoParticleHamRel_apply]
  norm_num

/-! ### 3. Quantum Differential Operators and Exact Commutativity -/

/-- Partial derivative with respect to the first coordinate `x` for `ψ : ℝ × ℝ → ℂ`. -/
@[expose] noncomputable def partialX (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun u ↦ ψ (u, p.2)) p.1

@[simp]
theorem partialX_apply (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialX ψ p = deriv (fun u ↦ ψ (u, p.2)) p.1 := rfl

/-- Partial derivative with respect to the second coordinate `y` for `ψ : ℝ × ℝ → ℂ`. -/
@[expose] noncomputable def partialY (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun v ↦ ψ (p.1, v)) p.2

@[simp]
theorem partialY_apply (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partialY ψ p = deriv (fun v ↦ ψ (p.1, v)) p.2 := rfl

/-- Quantized two-particle BLG periodic Toda Hamiltonian in center-of-mass and relative
coordinates. -/
@[expose] noncomputable def quantumTwoParticleHam (a b γ : ℝ) (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -(partialX (partialX ψ) p - partialY (partialY ψ) p) +
    Complex.I * (γ : ℂ) * ((p.1 : ℂ) * partialY ψ p + (p.2 : ℂ) * partialX ψ p) -
    ((γ ^ 2 / 4 : ℝ) : ℂ) * ((p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ) * ψ p +
    (((a / b) * (Real.exp (b * Real.sqrt 2 * p.2) +
      Real.exp (-b * Real.sqrt 2 * p.2) - 2) : ℝ) : ℂ) * ψ p

@[simp]
theorem quantumTwoParticleHam_apply (a b γ : ℝ) (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    quantumTwoParticleHam a b γ ψ p =
      -(partialX (partialX ψ) p - partialY (partialY ψ) p) +
        Complex.I * (γ : ℂ) * ((p.1 : ℂ) * partialY ψ p + (p.2 : ℂ) * partialX ψ p) -
        ((γ ^ 2 / 4 : ℝ) : ℂ) * ((p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ) * ψ p +
        (((a / b) * (Real.exp (b * Real.sqrt 2 * p.2) +
          Real.exp (-b * Real.sqrt 2 * p.2) - 2) : ℝ) : ℂ) * ψ p := rfl

/-- Conserved quantum momentum-like operator $\widehat{\Pi} = -2i\partial_x + \gamma y$. -/
@[expose] noncomputable def quantumTwoParticleMomentum (γ : ℝ) (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -2 * Complex.I * partialX ψ p + ((γ * p.2 : ℝ) : ℂ) * ψ p

@[simp]
theorem quantumTwoParticleMomentum_apply (γ : ℝ) (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    quantumTwoParticleMomentum γ ψ p =
      -2 * Complex.I * partialX ψ p + ((γ * p.2 : ℝ) : ℂ) * ψ p := rfl

private lemma hasFDerivAt_inl_pair (p : ℝ × ℝ) :
    HasFDerivAt (fun u : ℝ ↦ (u, p.2)) (ContinuousLinearMap.inl ℝ ℝ ℝ) p.1 :=
  (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)

private lemma hasFDerivAt_inr_pair (p : ℝ × ℝ) :
    HasFDerivAt (fun v : ℝ ↦ (p.1, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) p.2 :=
  (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)

private lemma partialX_eq_fderiv {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialX f p = fderiv ℝ f p (1, 0) := by
  have hcomp : HasFDerivAt (fun u : ℝ ↦ f (u, p.2))
      ((fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) p.1 :=
    hf.hasFDerivAt.comp p.1 (hasFDerivAt_inl_pair p)
  simpa [partialX_apply, ContinuousLinearMap.inl_apply] using hcomp.hasDerivAt.deriv

private lemma partialY_eq_fderiv {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialY f p = fderiv ℝ f p (0, 1) := by
  have hcomp : HasFDerivAt (fun v : ℝ ↦ f (p.1, v))
      ((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) p.2 :=
    hf.hasFDerivAt.comp p.2 (hasFDerivAt_inr_pair p)
  simpa [partialY_apply, ContinuousLinearMap.inr_apply] using hcomp.hasDerivAt.deriv

private lemma contDiff_partialX {n : ℕ} {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (partialX f) := by
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ fderiv ℝ f p (1, 0)) :=
    (hf.fderiv_right le_rfl).clm_apply contDiff_const
  have hfun : partialX f = fun p : ℝ × ℝ ↦ fderiv ℝ f p (1, 0) :=
    funext fun p ↦ partialX_eq_fderiv (hf.differentiable (by norm_num) p)
  rwa [hfun]

private lemma contDiff_partialY {n : ℕ} {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (partialY f) := by
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1)) :=
    (hf.fderiv_right le_rfl).clm_apply contDiff_const
  have hfun : partialY f = fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1) :=
    funext fun p ↦ partialY_eq_fderiv (hf.differentiable (by norm_num) p)
  rwa [hfun]

private lemma partialX_partialY_eq {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) :
    partialX (partialY f) p = partialY (partialX f) p := by
  have hdiff : ∀ q, DifferentiableAt ℝ f q := fun q ↦ hf.differentiable (by norm_num) q
  have hpy : partialY f = fun q ↦ fderiv ℝ f q (0, 1) := funext fun q ↦ partialY_eq_fderiv (hdiff q)
  have hpx : partialX f = fun q ↦ fderiv ℝ f q (1, 0) := funext fun q ↦ partialX_eq_fderiv (hdiff q)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (by norm_num)).differentiable one_ne_zero p
  have hx :=
    (hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) p)).comp p.1 (hasFDerivAt_inl_pair p)
  have hy :=
    (hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) p)).comp p.2 (hasFDerivAt_inr_pair p)
  have hsymm : IsSymmSndFDerivAt ℝ f p := (hf.contDiffAt).isSymmSndFDerivAt (by norm_num)
  have hdx : deriv (fun u : ℝ ↦ (fun q ↦ fderiv ℝ f q (0, 1)) (u, p.2)) p.1 = _ :=
    hx.hasDerivAt.deriv
  have hdy : deriv (fun v : ℝ ↦ (fun q ↦ fderiv ℝ f q (1, 0)) (p.1, v)) p.2 = _ :=
    hy.hasDerivAt.deriv
  rw [partialX_apply, hpy, hdx, partialY_apply, hpx, hdy]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, add_apply, zero_apply,
    ContinuousLinearMap.flip_apply, map_zero, zero_add]
  exact hsymm.eq (1, 0) (0, 1)

private lemma partialX_partialY_partialY_eq {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 3 f) (p : ℝ × ℝ) :
    partialX (partialY (partialY f)) p = partialY (partialY (partialX f)) p := by
  have h2 : ContDiff ℝ 2 (partialY f) := contDiff_partialY hf
  have h1 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  rw [partialX_partialY_eq h2 p]
  congr 1
  exact funext fun q ↦ partialX_partialY_eq h1 q

private lemma hasDerivAt_ofReal_mul_X {g : ℝ → ℝ} {g' : ℝ} {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hg : HasDerivAt g g' p.1) (hf : DifferentiableAt ℝ (fun u ↦ f (u, p.2)) p.1) :
    HasDerivAt (fun u ↦ ((g u : ℝ) : ℂ) * f (u, p.2))
      ((g' : ℂ) * f p + ((g p.1 : ℝ) : ℂ) * partialX f p) p.1 := by
  have hgc : HasDerivAt (fun u ↦ ((g u : ℝ) : ℂ)) (g' : ℂ) p.1 := hg.ofReal_comp
  exact (hgc.mul hf.hasDerivAt).congr_deriv (by simp [partialX_apply])

private lemma hasDerivAt_ofReal_mul_Y {g : ℝ → ℝ} {g' : ℝ} {f : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hg : HasDerivAt g g' p.2) (hf : DifferentiableAt ℝ (fun v ↦ f (p.1, v)) p.2) :
    HasDerivAt (fun v ↦ ((g v : ℝ) : ℂ) * f (p.1, v))
      ((g' : ℂ) * f p + ((g p.2 : ℝ) : ℂ) * partialY f p) p.2 := by
  have hgc : HasDerivAt (fun v ↦ ((g v : ℝ) : ℂ)) (g' : ℂ) p.2 := hg.ofReal_comp
  exact (hgc.mul hf.hasDerivAt).congr_deriv (by simp [partialY_apply])

private lemma differentiableAt_X {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun u ↦ f (u, p.2)) p.1 :=
  (hf.differentiable one_ne_zero p).comp p.1 (hasFDerivAt_inl_pair p).differentiableAt

private lemma differentiableAt_Y {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun v ↦ f (p.1, v)) p.2 :=
  (hf.differentiable one_ne_zero p).comp p.2 (hasFDerivAt_inr_pair p).differentiableAt

/-- Exact quantum integrability: the quantized two-particle BLG Toda Hamiltonian and the
momentum-like operator $\widehat{\Pi} = -2i\partial_x + \gamma y$ commute on all $C^3$
wavefunctions. -/
theorem quantumTwoParticle_commute (a b γ : ℝ) {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ)
    (p : ℝ × ℝ) :
    quantumTwoParticleHam a b γ (quantumTwoParticleMomentum γ ψ) p =
      quantumTwoParticleMomentum γ (quantumTwoParticleHam a b γ ψ) p := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hpx2 : ContDiff ℝ 2 (partialX ψ) := contDiff_partialX hψ
  have hpy2 : ContDiff ℝ 2 (partialY ψ) := contDiff_partialY hψ
  have hpx1 : ContDiff ℝ 1 (partialX ψ) := hpx2.of_le (by norm_num)
  have hpy1 : ContDiff ℝ 1 (partialY ψ) := hpy2.of_le (by norm_num)
  have hpxx1 : ContDiff ℝ 1 (partialX (partialX ψ)) := contDiff_partialX hpx2
  have hpxy1 : ContDiff ℝ 1 (partialX (partialY ψ)) := contDiff_partialX hpy2
  have hpyy1 : ContDiff ℝ 1 (partialY (partialY ψ)) := contDiff_partialY hpy2
  -- Derivatives of `Π ψ`
  have hPi_X : ∀ q, partialX (quantumTwoParticleMomentum γ ψ) q =
      -2 * Complex.I * partialX (partialX ψ) q + ((γ * q.2 : ℝ) : ℂ) * partialX ψ q := by
    intro q
    have h1 : HasDerivAt (fun u ↦ (-2 * Complex.I) * partialX ψ (u, q.2))
        ((-2 * Complex.I) * partialX (partialX ψ) q) q.1 :=
      (differentiableAt_X hpx1 q).hasDerivAt.const_mul (-2 * Complex.I)
    have h2 : HasDerivAt (fun u ↦ ((γ * q.2 : ℝ) : ℂ) * ψ (u, q.2))
        (((γ * q.2 : ℝ) : ℂ) * partialX ψ q) q.1 :=
      (differentiableAt_X hψ1 q).hasDerivAt.const_mul ((γ * q.2 : ℝ) : ℂ)
    exact (h1.add h2).deriv
  have hPi_XX : partialX (partialX (quantumTwoParticleMomentum γ ψ)) p =
      -2 * Complex.I * partialX (partialX (partialX ψ)) p +
        ((γ * p.2 : ℝ) : ℂ) * partialX (partialX ψ) p := by
    rw [partialX_apply]
    simp_rw [hPi_X]
    have h1 : HasDerivAt (fun u ↦ (-2 * Complex.I) * partialX (partialX ψ) (u, p.2))
        ((-2 * Complex.I) * partialX (partialX (partialX ψ)) p) p.1 :=
      (differentiableAt_X hpxx1 p).hasDerivAt.const_mul (-2 * Complex.I)
    have h2 : HasDerivAt (fun u ↦ ((γ * p.2 : ℝ) : ℂ) * partialX ψ (u, p.2))
        (((γ * p.2 : ℝ) : ℂ) * partialX (partialX ψ) p) p.1 :=
      (differentiableAt_X hpx1 p).hasDerivAt.const_mul ((γ * p.2 : ℝ) : ℂ)
    exact (h1.add h2).deriv
  have hPi_Y : ∀ q, partialY (quantumTwoParticleMomentum γ ψ) q =
      -2 * Complex.I * partialY (partialX ψ) q +
        (γ : ℂ) * ψ q + ((γ * q.2 : ℝ) : ℂ) * partialY ψ q := by
    intro q
    have h1 : HasDerivAt (fun v ↦ (-2 * Complex.I) * partialX ψ (q.1, v))
        ((-2 * Complex.I) * partialY (partialX ψ) q) q.2 :=
      (differentiableAt_Y hpx1 q).hasDerivAt.const_mul (-2 * Complex.I)
    have h2 := hasDerivAt_ofReal_mul_Y (g := fun v ↦ γ * v) (g' := γ)
      (by simpa using (hasDerivAt_id q.2).const_mul γ) (differentiableAt_Y hψ1 q)
    exact ((h1.add h2).congr_deriv (by ring)).deriv
  have hPi_YY : partialY (partialY (quantumTwoParticleMomentum γ ψ)) p =
      -2 * Complex.I * partialY (partialY (partialX ψ)) p +
        2 * (γ : ℂ) * partialY ψ p + ((γ * p.2 : ℝ) : ℂ) * partialY (partialY ψ) p := by
    rw [partialY_apply]
    simp_rw [hPi_Y]
    have h1 : HasDerivAt (fun v ↦ (-2 * Complex.I) * partialY (partialX ψ) (p.1, v))
        ((-2 * Complex.I) * partialY (partialY (partialX ψ)) p) p.2 :=
      (differentiableAt_Y (contDiff_partialY hpx2) p).hasDerivAt.const_mul (-2 * Complex.I)
    have h2 : HasDerivAt (fun v ↦ (γ : ℂ) * ψ (p.1, v)) ((γ : ℂ) * partialY ψ p) p.2 :=
      (differentiableAt_Y hψ1 p).hasDerivAt.const_mul (γ : ℂ)
    have h3 := hasDerivAt_ofReal_mul_Y (g := fun v ↦ γ * v) (g' := γ)
      (by simpa using (hasDerivAt_id p.2).const_mul γ) (differentiableAt_Y hpy1 p)
    exact (((h1.add h2).add h3).congr_deriv (by ring)).deriv
  -- `x`-derivative of `H ψ`
  have hH_X : partialX (quantumTwoParticleHam a b γ ψ) p =
      -(partialX (partialX (partialX ψ)) p - partialX (partialY (partialY ψ)) p) +
        Complex.I * (γ : ℂ) *
          (partialY ψ p + (p.1 : ℂ) * partialX (partialY ψ) p +
            (p.2 : ℂ) * partialX (partialX ψ) p) -
        ((γ ^ 2 / 4 : ℝ) : ℂ) * ((2 * p.1 : ℝ) : ℂ) * ψ p -
        ((γ ^ 2 / 4 : ℝ) : ℂ) * ((p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ) * partialX ψ p +
        (((a / b) * (Real.exp (b * Real.sqrt 2 * p.2) +
          Real.exp (-b * Real.sqrt 2 * p.2) - 2) : ℝ) : ℂ) * partialX ψ p := by
    have hkin : HasDerivAt
        (fun u ↦ -(partialX (partialX ψ) (u, p.2) - partialY (partialY ψ) (u, p.2)))
        (-(partialX (partialX (partialX ψ)) p - partialX (partialY (partialY ψ)) p)) p.1 :=
      ((differentiableAt_X hpxx1 p).hasDerivAt.sub (differentiableAt_X hpyy1 p).hasDerivAt).neg
    have hmag1 := hasDerivAt_ofReal_mul_X (g := fun u : ℝ ↦ u) (g' := 1)
      (hasDerivAt_id p.1) (differentiableAt_X hpy1 p)
    have hmag2 : HasDerivAt (fun u : ℝ ↦ (p.2 : ℂ) * partialX ψ (u, p.2))
        ((p.2 : ℂ) * partialX (partialX ψ) p) p.1 :=
      (differentiableAt_X hpx1 p).hasDerivAt.const_mul (p.2 : ℂ)
    have hmag : HasDerivAt
        (fun u : ℝ ↦ Complex.I * (γ : ℂ) *
          (((u : ℝ) : ℂ) * partialY ψ (u, p.2) + (p.2 : ℂ) * partialX ψ (u, p.2)))
        (Complex.I * (γ : ℂ) *
          (((1 : ℝ) : ℂ) * partialY ψ p + (p.1 : ℂ) * partialX (partialY ψ) p +
            (p.2 : ℂ) * partialX (partialX ψ) p)) p.1 := by
      simpa [add_assoc] using (hmag1.add hmag2).const_mul (Complex.I * (γ : ℂ))
    have hquad0 := hasDerivAt_ofReal_mul_X (g := fun u ↦ u ^ 2 - p.2 ^ 2) (g' := 2 * p.1)
      (by simpa using ((hasDerivAt_id p.1).pow 2).sub_const (p.2 ^ 2)) (differentiableAt_X hψ1 p)
    have hquad : HasDerivAt
        (fun u ↦ ((γ ^ 2 / 4 : ℝ) : ℂ) * ((u ^ 2 - p.2 ^ 2 : ℝ) : ℂ) * ψ (u, p.2))
        (((γ ^ 2 / 4 : ℝ) : ℂ) *
          (((2 * p.1 : ℝ) : ℂ) * ψ p + ((p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ) * partialX ψ p)) p.1 := by
      convert hquad0.const_mul ((γ ^ 2 / 4 : ℝ) : ℂ) using 1
      ext u
      ring
    have htoda : HasDerivAt
        (fun u ↦ (((a / b) * (Real.exp (b * Real.sqrt 2 * p.2) +
          Real.exp (-b * Real.sqrt 2 * p.2) - 2) : ℝ) : ℂ) * ψ (u, p.2))
        ((((a / b) * (Real.exp (b * Real.sqrt 2 * p.2) +
          Real.exp (-b * Real.sqrt 2 * p.2) - 2) : ℝ) : ℂ) * partialX ψ p) p.1 :=
      (differentiableAt_X hψ1 p).hasDerivAt.const_mul _
    have htot : HasDerivAt (fun u ↦ quantumTwoParticleHam a b γ ψ (u, p.2))
        (-(partialX (partialX (partialX ψ)) p - partialX (partialY (partialY ψ)) p) +
          Complex.I * (γ : ℂ) *
            (partialY ψ p + (p.1 : ℂ) * partialX (partialY ψ) p +
              (p.2 : ℂ) * partialX (partialX ψ) p) -
          ((γ ^ 2 / 4 : ℝ) : ℂ) * ((2 * p.1 : ℝ) : ℂ) * ψ p -
          ((γ ^ 2 / 4 : ℝ) : ℂ) * ((p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ) * partialX ψ p +
          (((a / b) * (Real.exp (b * Real.sqrt 2 * p.2) +
            Real.exp (-b * Real.sqrt 2 * p.2) - 2) : ℝ) : ℂ) * partialX ψ p) p.1 :=
      (((hkin.add hmag).sub hquad).add htoda).congr_deriv
        (by simp only [Complex.ofReal_one, one_mul]; ring)
    exact htot.deriv
  have hmix1 : partialX (partialY ψ) p = partialY (partialX ψ) p := partialX_partialY_eq hψ2 p
  have hmix2 : partialX (partialY (partialY ψ)) p = partialY (partialY (partialX ψ)) p :=
    partialX_partialY_partialY_eq hψ p
  simp only [quantumTwoParticleHam_apply, quantumTwoParticleMomentum_apply,
    hPi_X p, hPi_Y p, hPi_XX, hPi_YY, hH_X, hmix1, hmix2]
  push_cast
  linear_combination (2 * (γ : ℂ) * partialY ψ p) * Complex.I_sq

/-! ### 4. Simultaneous Eigenfunction Reduction to 1D Schrödinger Equation -/

/-- Simultaneous eigenfunction ansatz $\psi(x, y) = \exp(\frac{i}{2} x (k - \gamma y))\phi(y)$. -/
@[expose] noncomputable def twoParticleAnsatz (γ k : ℝ) (φ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * ((p.1 * (k - γ * p.2) / 2 : ℝ) : ℂ)) * φ p.2

@[simp]
theorem twoParticleAnsatz_apply (γ k : ℝ) (φ : ℝ → ℂ) (p : ℝ × ℝ) :
    twoParticleAnsatz γ k φ p =
      Complex.exp (Complex.I * ((p.1 * (k - γ * p.2) / 2 : ℝ) : ℂ)) * φ p.2 := rfl

private lemma hasDerivAt_ansatz_X (γ k : ℝ) (φ : ℝ → ℂ) (p : ℝ × ℝ) :
    HasDerivAt (fun u ↦ twoParticleAnsatz γ k φ (u, p.2))
      (Complex.I * (((k - γ * p.2) / 2 : ℝ) : ℂ) * twoParticleAnsatz γ k φ p) p.1 := by
  have harg : HasDerivAt (fun u ↦ Complex.I * ((u * (k - γ * p.2) / 2 : ℝ) : ℂ))
      (Complex.I * (((k - γ * p.2) / 2 : ℝ) : ℂ)) p.1 := by
    have h1 : HasDerivAt (fun u ↦ u * (k - γ * p.2) / 2) ((k - γ * p.2) / 2) p.1 := by
      simpa using ((hasDerivAt_id p.1).mul_const (k - γ * p.2)).div_const 2
    simpa using h1.ofReal_comp.const_mul Complex.I
  have hexp := (Complex.hasDerivAt_exp _).comp p.1 harg
  exact (hexp.mul_const (φ p.2)).congr_deriv (by simp only [twoParticleAnsatz_apply]; ring)

private lemma partialX_ansatz (γ k : ℝ) (φ : ℝ → ℂ) (p : ℝ × ℝ) :
    partialX (twoParticleAnsatz γ k φ) p =
      Complex.I * (((k - γ * p.2) / 2 : ℝ) : ℂ) * twoParticleAnsatz γ k φ p :=
  (hasDerivAt_ansatz_X γ k φ p).deriv

private lemma partialX_partialX_ansatz (γ k : ℝ) (φ : ℝ → ℂ) (p : ℝ × ℝ) :
    partialX (partialX (twoParticleAnsatz γ k φ)) p =
      -((((k - γ * p.2) / 2) ^ 2 : ℝ) : ℂ) * twoParticleAnsatz γ k φ p := by
  rw [partialX_apply]
  simp_rw [partialX_ansatz]
  have hd := (hasDerivAt_ansatz_X γ k φ p).const_mul
    (Complex.I * (((k - γ * p.2) / 2 : ℝ) : ℂ))
  rw [hd.deriv]
  simp only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  linear_combination
    ((((k : ℂ) - (γ : ℂ) * (p.2 : ℂ)) / 2) ^ 2 * twoParticleAnsatz γ k φ p) * Complex.I_sq

private lemma hasDerivAt_ansatz_Y (γ k : ℝ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (p : ℝ × ℝ) :
    HasDerivAt (fun v ↦ twoParticleAnsatz γ k φ (p.1, v))
      (Complex.exp (Complex.I * ((p.1 * (k - γ * p.2) / 2 : ℝ) : ℂ)) *
        (-Complex.I * ((γ * p.1 / 2 : ℝ) : ℂ) * φ p.2 + deriv φ p.2)) p.2 := by
  have harg : HasDerivAt (fun v ↦ Complex.I * ((p.1 * (k - γ * v) / 2 : ℝ) : ℂ))
      (Complex.I * ((-(γ * p.1 / 2) : ℝ) : ℂ)) p.2 := by
    have h1 : HasDerivAt (fun v ↦ p.1 * (k - γ * v) / 2) (-(γ * p.1 / 2)) p.2 := by
      have hsub : HasDerivAt (fun v ↦ k - γ * v) (-γ) p.2 := by
        simpa using ((hasDerivAt_id p.2).const_mul γ).const_sub k
      exact ((hsub.const_mul p.1).div_const 2).congr_deriv (by ring)
    simpa using h1.ofReal_comp.const_mul Complex.I
  have hexp := (Complex.hasDerivAt_exp _).comp p.2 harg
  have hφd : HasDerivAt φ (deriv φ p.2) p.2 :=
    (hφ.differentiable (by norm_num) p.2).hasDerivAt
  exact (hexp.mul hφd).congr_deriv (by simp only [Function.comp_apply]; push_cast; ring)

private lemma partialY_ansatz (γ k : ℝ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (p : ℝ × ℝ) :
    partialY (twoParticleAnsatz γ k φ) p =
      Complex.exp (Complex.I * ((p.1 * (k - γ * p.2) / 2 : ℝ) : ℂ)) *
        (-Complex.I * ((γ * p.1 / 2 : ℝ) : ℂ) * φ p.2 + deriv φ p.2) :=
  (hasDerivAt_ansatz_Y γ k hφ p).deriv

private lemma partialY_partialY_ansatz (γ k : ℝ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (p : ℝ × ℝ) :
    partialY (partialY (twoParticleAnsatz γ k φ)) p =
      Complex.exp (Complex.I * ((p.1 * (k - γ * p.2) / 2 : ℝ) : ℂ)) *
        (-(((γ * p.1 / 2) ^ 2 : ℝ) : ℂ) * φ p.2 -
          Complex.I * ((γ * p.1 : ℝ) : ℂ) * deriv φ p.2 + deriv (deriv φ) p.2) := by
  rw [partialY_apply]
  simp_rw [partialY_ansatz γ k hφ]
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφ' : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hφd : HasDerivAt φ (deriv φ p.2) p.2 :=
    (hφ1.differentiable one_ne_zero p.2).hasDerivAt
  have hφ''d : HasDerivAt (deriv φ) (deriv (deriv φ) p.2) p.2 :=
    (hφ'.differentiable one_ne_zero p.2).hasDerivAt
  have hbr : HasDerivAt
      (fun v ↦ -Complex.I * ((γ * p.1 / 2 : ℝ) : ℂ) * φ v + deriv φ v)
      (-Complex.I * ((γ * p.1 / 2 : ℝ) : ℂ) * deriv φ p.2 + deriv (deriv φ) p.2) p.2 :=
    (hφd.const_mul _).add hφ''d
  have harg : HasDerivAt (fun v ↦ Complex.I * ((p.1 * (k - γ * v) / 2 : ℝ) : ℂ))
      (Complex.I * ((-(γ * p.1 / 2) : ℝ) : ℂ)) p.2 := by
    have h1 : HasDerivAt (fun v ↦ p.1 * (k - γ * v) / 2) (-(γ * p.1 / 2)) p.2 := by
      have hsub : HasDerivAt (fun v ↦ k - γ * v) (-γ) p.2 := by
        simpa using ((hasDerivAt_id p.2).const_mul γ).const_sub k
      exact ((hsub.const_mul p.1).div_const 2).congr_deriv (by ring)
    simpa using h1.ofReal_comp.const_mul Complex.I
  have hexp := (Complex.hasDerivAt_exp _).comp p.2 harg
  have hmul : HasDerivAt
      (fun v ↦ Complex.exp (Complex.I * ((p.1 * (k - γ * v) / 2 : ℝ) : ℂ)) *
        (-Complex.I * ((γ * p.1 / 2 : ℝ) : ℂ) * φ v + deriv φ v))
      (Complex.exp (Complex.I * ((p.1 * (k - γ * p.2) / 2 : ℝ) : ℂ)) *
        (-(((γ * p.1 / 2) ^ 2 : ℝ) : ℂ) * φ p.2 -
          Complex.I * ((γ * p.1 : ℝ) : ℂ) * deriv φ p.2 + deriv (deriv φ) p.2)) p.2 :=
    (hexp.mul hbr).congr_deriv (by
      simp only [Function.comp_apply]
      push_cast
      linear_combination
        (Complex.exp (Complex.I * ((p.1 : ℂ) * ((k : ℂ) - (γ : ℂ) * (p.2 : ℂ)) / 2)) *
          (((γ : ℂ) * (p.1 : ℂ) / 2) ^ 2 * φ p.2)) * Complex.I_sq)
  exact hmul.deriv

/-- The simultaneous ansatz $\psi(x, y) = \exp(\frac{i}{2}x(k - \gamma y))\phi(y)$ is an
eigenfunction of the conserved operator $\widehat{\Pi}$ with eigenvalue `k`. -/
theorem quantumTwoParticleMomentum_ansatz (γ k : ℝ) (φ : ℝ → ℂ) (p : ℝ × ℝ) :
    quantumTwoParticleMomentum γ (twoParticleAnsatz γ k φ) p =
      (k : ℂ) * twoParticleAnsatz γ k φ p := by
  simp only [quantumTwoParticleMomentum_apply, partialX_ansatz]
  push_cast
  linear_combination
    -((((k : ℂ) - (γ : ℂ) * (p.2 : ℂ)) * twoParticleAnsatz γ k φ p)) * Complex.I_sq

/-- Action of the quantized two-particle BLG Toda Hamiltonian on the simultaneous eigenfunction
ansatz, reducing the two-dimensional PDE to an ordinary differential operator in `y`. -/
theorem quantumTwoParticleHam_ansatz (a b γ k : ℝ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (p : ℝ × ℝ) :
    quantumTwoParticleHam a b γ (twoParticleAnsatz γ k φ) p =
      twoParticleAnsatz γ k
        (fun y ↦ deriv (deriv φ) y +
          (((γ ^ 2 * y ^ 2 + (k / 4) * (k - 4 * γ * y) +
            (2 * a / b) * (Real.cosh (Real.sqrt 2 * b * y) - 1) : ℝ) : ℂ) * φ y)) p := by
  have hcosh :
      Real.exp (b * Real.sqrt 2 * p.2) + Real.exp (-b * Real.sqrt 2 * p.2) - 2 =
        2 * (Real.cosh (Real.sqrt 2 * b * p.2) - 1) := by
    rw [Real.cosh_eq]
    have h1 : b * Real.sqrt 2 * p.2 = Real.sqrt 2 * b * p.2 := by ring
    have h2 : -b * Real.sqrt 2 * p.2 = -(Real.sqrt 2 * b * p.2) := by ring
    rw [h1, h2]
    ring
  simp only [quantumTwoParticleHam_apply, partialX_ansatz, partialX_partialX_ansatz,
    partialY_ansatz γ k hφ, partialY_partialY_ansatz γ k hφ, twoParticleAnsatz_apply, hcosh]
  set E := Complex.exp (Complex.I * ((p.1 * (k - γ * p.2) / 2 : ℝ) : ℂ))
  push_cast
  linear_combination
    (((k : ℂ) * (γ : ℂ) * (p.2 : ℂ) / 2 - (γ : ℂ) ^ 2 * (p.2 : ℂ) ^ 2 / 2 -
      (γ : ℂ) ^ 2 * (p.1 : ℂ) ^ 2 / 2) * E * φ p.2) * Complex.I_sq

/-- Counterexample showing that the linear `k * γ * y` coefficient in the separated ODE of
`arXiv:2310.20217v1` Eq. (7) is `(k / 4) * (k - 4 * γ * y)` rather than
`(k / 4) * (k - 2 * γ * y)` (evaluated at `a = 1, b = 1, γ = 1, k = 1, φ ≡ 1, (x, y) = (0, 1)`).
-/
theorem twoParticle_eq7_shift_erratum_counterexample :
    quantumTwoParticleHam 1 1 1 (twoParticleAnsatz 1 1 (fun _ ↦ 1)) (0, 1) ≠
      twoParticleAnsatz 1 1
        (fun y ↦ deriv (deriv (fun _ : ℝ ↦ (1 : ℂ))) y +
          (((1 ^ 2 * y ^ 2 + (1 / 4) * (1 - 2 * 1 * y) +
            (2 * 1 / 1) * (Real.cosh (Real.sqrt 2 * 1 * y) - 1) : ℝ) : ℂ) * 1)) (0, 1) := by
  have hconst : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℂ)) := contDiff_const
  rw [quantumTwoParticleHam_ansatz 1 1 1 1 hconst (0, 1)]
  simp only [twoParticleAnsatz_apply, deriv_const', deriv_const, zero_mul,
    zero_add, mul_one]
  norm_num

/-- Reduction of the two-particle quantum eigenvalue problem $\widehat{H}\psi = \tilde{E}\psi$
via $\phi(y) = \Phi(\sqrt{2}b(y - k/(2\gamma)))$ to the one-dimensional Schrödinger equation
$-\Phi''(z) + (-\lambda z^2 - \beta(\cosh(z + y_0) - 1))\Phi(z) = E\Phi(z)$. -/
theorem twoParticle_reduced_schrodinger (a b γ k E : ℝ) (hγ : γ ≠ 0) (hb : b ≠ 0)
    {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ 2 Φ)
    (hODE : ∀ z : ℝ,
      -deriv (deriv Φ) z +
        (((-(γ ^ 2 / (4 * b ^ 4)) * z ^ 2 -
          (a / b ^ 3) * (Real.cosh (z + b * k / (Real.sqrt 2 * γ)) - 1) : ℝ) : ℂ)) * Φ z =
        (E : ℂ) * Φ z)
    (p : ℝ × ℝ) :
    quantumTwoParticleHam a b γ
      (twoParticleAnsatz γ k (fun y ↦ Φ (Real.sqrt 2 * b * (y - k / (2 * γ))))) p =
      ((-2 * b ^ 2 * E : ℝ) : ℂ) *
        twoParticleAnsatz γ k (fun y ↦ Φ (Real.sqrt 2 * b * (y - k / (2 * γ)))) p := by
  set c := Real.sqrt 2 * b
  set shift := k / (2 * γ)
  set φ : ℝ → ℂ := fun y ↦ Φ (c * (y - shift))
  have haff : ContDiff ℝ 2 (fun y : ℝ ↦ c * (y - shift)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hφ : ContDiff ℝ 2 φ := hΦ.comp haff
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have hΦ' : ContDiff ℝ 1 (deriv Φ) := hΦ.deriv'
  have hd1 : ∀ y : ℝ, deriv φ y = (c : ℂ) * deriv Φ (c * (y - shift)) := by
    intro y
    have hlin : HasDerivAt (fun t ↦ c * (t - shift)) c y := by
      simpa using ((hasDerivAt_id y).sub_const shift).const_mul c
    have hcomp := (hΦ1.differentiable one_ne_zero (c * (y - shift))).hasDerivAt.scomp y hlin
    exact (hcomp.congr_deriv (by simp [Complex.real_smul])).deriv
  have hd2 : ∀ y : ℝ,
      deriv (deriv φ) y = ((c ^ 2 : ℝ) : ℂ) * deriv (deriv Φ) (c * (y - shift)) := by
    intro y
    have hlin : HasDerivAt (fun t ↦ c * (t - shift)) c y := by
      simpa using ((hasDerivAt_id y).sub_const shift).const_mul c
    have hcomp :=
      ((hΦ'.differentiable one_ne_zero (c * (y - shift))).hasDerivAt.scomp y hlin).const_mul
        (c : ℂ)
    have hfun : deriv φ = fun t ↦ (c : ℂ) * deriv Φ (c * (t - shift)) := funext hd1
    rw [hfun]
    simpa [Complex.real_smul, sq, mul_assoc] using hcomp.deriv
  rw [quantumTwoParticleHam_ansatz a b γ k hφ p]
  simp only [twoParticleAnsatz_apply]
  set z := c * (p.2 - shift)
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hc2 : c ^ 2 = 2 * b ^ 2 := by
    dsimp [c]
    nlinarith [hsqrt2]
  have harg : Real.sqrt 2 * b * p.2 = z + b * k / (Real.sqrt 2 * γ) := by
    dsimp [z, c, shift]
    field_simp [hγ, hsqrt2_ne]
    rw [hsqrt2]
    ring
  have hpot :
      γ ^ 2 * p.2 ^ 2 + (k / 4) * (k - 4 * γ * p.2) +
        (2 * a / b) * (Real.cosh (Real.sqrt 2 * b * p.2) - 1) =
      2 * b ^ 2 *
        ((γ ^ 2 / (4 * b ^ 4)) * z ^ 2 +
          (a / b ^ 3) * (Real.cosh (z + b * k / (Real.sqrt 2 * γ)) - 1)) := by
    rw [harg]
    dsimp [z, c, shift]
    field_simp [hb, hγ]
    rw [hsqrt2]
    ring
  have hval :
      deriv (deriv φ) p.2 +
        (((γ ^ 2 * p.2 ^ 2 + (k / 4) * (k - 4 * γ * p.2) +
          (2 * a / b) * (Real.cosh (Real.sqrt 2 * b * p.2) - 1) : ℝ) : ℂ) * φ p.2) =
      ((-2 * b ^ 2 * E : ℝ) : ℂ) * Φ z := by
    have h0 := hODE z
    have h0' :
        ((2 * b ^ 2 : ℝ) : ℂ) * deriv (deriv Φ) z +
          ((2 * b ^ 2 : ℝ) : ℂ) *
            (((γ ^ 2 / (4 * b ^ 4)) * z ^ 2 +
              (a / b ^ 3) * (Real.cosh (z + b * k / (Real.sqrt 2 * γ)) - 1) : ℝ) : ℂ) * Φ z =
          ((-2 * b ^ 2 * E : ℝ) : ℂ) * Φ z := by
      have := congrArg (fun w ↦ ((-2 * b ^ 2 : ℝ) : ℂ) * w) h0
      push_cast at this ⊢
      linear_combination this
    rw [hd2 p.2, hc2, hpot]
    dsimp [φ]
    push_cast at h0' ⊢
    exact h0'
  rw [hval]
  dsimp [φ]
  ring

/-! ### 5. Effective 1D Potential Classification and Counterexamples -/

/-- Effective one-dimensional potential $V(y) = \beta(1 - \cosh(y + y_0)) - \lambda y^2$. -/
@[expose] noncomputable def twoParticlePotential (lam beta y₀ y : ℝ) : ℝ :=
  beta * (1 - Real.cosh (y + y₀)) - lam * y ^ 2

@[simp]
theorem twoParticlePotential_apply (lam beta y₀ y : ℝ) :
    twoParticlePotential lam beta y₀ y =
      beta * (1 - Real.cosh (y + y₀)) - lam * y ^ 2 := rfl

/-- When $y_0 = 0$, the effective potential is an even function of `y`. -/
theorem twoParticlePotential_even_of_zero_shift (lam beta y : ℝ) :
    twoParticlePotential lam beta 0 (-y) = twoParticlePotential lam beta 0 y := by
  simp [twoParticlePotential_apply, Real.cosh_neg]

/-- First derivative of the effective one-dimensional potential. -/
theorem hasDerivAt_twoParticlePotential (lam beta y₀ y : ℝ) :
    HasDerivAt (twoParticlePotential lam beta y₀) (-beta * Real.sinh (y + y₀) - 2 * lam * y) y := by
  have hadd : HasDerivAt (fun t : ℝ ↦ t + y₀) 1 y := by
    simpa using (hasDerivAt_id y).add_const y₀
  have h1 : HasDerivAt (fun t ↦ beta * (1 - Real.cosh (t + y₀)))
      (-beta * Real.sinh (y + y₀)) y := by
    have hc0 : HasDerivAt (Real.cosh ∘ fun t : ℝ ↦ t + y₀) (Real.sinh (y + y₀) * 1) y :=
      (Real.hasDerivAt_cosh (y + y₀)).comp y hadd
    have hc : HasDerivAt (fun t ↦ Real.cosh (t + y₀)) (Real.sinh (y + y₀)) y :=
      hc0.congr_deriv (by ring)
    exact ((hc.const_sub 1).const_mul beta).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t ↦ lam * t ^ 2) (2 * lam * y) y := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_id y).pow 2).const_mul lam
  exact h1.sub h2

/-- Pointwise `deriv` formula for the effective one-dimensional potential. -/
theorem deriv_twoParticlePotential (lam beta y₀ y : ℝ) :
    deriv (twoParticlePotential lam beta y₀) y = -beta * Real.sinh (y + y₀) - 2 * lam * y :=
  (hasDerivAt_twoParticlePotential lam beta y₀ y).deriv

/-- Second derivative of the effective one-dimensional potential. -/
theorem hasDerivAt_deriv_twoParticlePotential (lam beta y₀ y : ℝ) :
    HasDerivAt (deriv (twoParticlePotential lam beta y₀))
      (-beta * Real.cosh (y + y₀) - 2 * lam) y := by
  have hfun : deriv (twoParticlePotential lam beta y₀) =
      fun t ↦ -beta * Real.sinh (t + y₀) - 2 * lam * t :=
    funext (deriv_twoParticlePotential lam beta y₀)
  rw [hfun]
  have hadd : HasDerivAt (fun t : ℝ ↦ t + y₀) 1 y := by
    simpa using (hasDerivAt_id y).add_const y₀
  have h1 : HasDerivAt (fun t ↦ -beta * Real.sinh (t + y₀)) (-beta * Real.cosh (y + y₀)) y := by
    have hs0 : HasDerivAt (Real.sinh ∘ fun t : ℝ ↦ t + y₀) (Real.cosh (y + y₀) * 1) y :=
      (Real.hasDerivAt_sinh (y + y₀)).comp y hadd
    have hs : HasDerivAt (fun t ↦ Real.sinh (t + y₀)) (Real.cosh (y + y₀)) y :=
      hs0.congr_deriv (by ring)
    simpa using hs.const_mul (-beta)
  have h2 : HasDerivAt (fun t ↦ 2 * lam * t) (2 * lam) y := by
    simpa using (hasDerivAt_id y).const_mul (2 * lam)
  exact h1.sub h2

/-- Pointwise second `deriv` formula for the effective one-dimensional potential. -/
theorem deriv_deriv_twoParticlePotential (lam beta y₀ y : ℝ) :
    deriv (deriv (twoParticlePotential lam beta y₀)) y = -beta * Real.cosh (y + y₀) - 2 * lam :=
  (hasDerivAt_deriv_twoParticlePotential lam beta y₀ y).deriv

private lemma cosh_ge_cubic (t : ℝ) : |t| ^ 3 / 12 ≤ Real.cosh t := by
  have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg t) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at hsum
  have h3 : |t| ^ 3 / 6 ≤ Real.exp |t| := by
    have hnonneg : 0 ≤ 1 + |t| + |t| ^ 2 / 2 := by positivity
    have hfact3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [hfact3] at hsum
    linarith
  have hcosh : Real.exp |t| / 2 ≤ Real.cosh t := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, Real.cosh_eq]
      have : 0 < Real.exp (-t) := Real.exp_pos _
      linarith
    · rw [abs_of_nonpos ht, Real.cosh_eq]
      have : 0 < Real.exp t := Real.exp_pos _
      linarith
  linarith

/-- For $\beta < 0$, the effective potential is coercive as $y \to +\infty$ (allowing quantum
bound states). -/
theorem twoParticlePotential_tendsto_atTop_of_beta_neg (lam beta y₀ : ℝ) (hbeta : beta < 0) :
    Tendsto (twoParticlePotential lam beta y₀) atTop atTop := by
  set μ := -beta
  have hμ : 0 < μ := neg_pos.mpr hbeta
  have hcub : Tendsto (fun y : ℝ ↦ (μ / 12) * (y + y₀) ^ 3 - lam * y ^ 2 + beta) atTop atTop := by
    have hlead : Tendsto (fun y : ℝ ↦
        y ^ 3 * ((μ / 12) * (1 + y₀ / y) ^ 3 - lam / y + beta / y ^ 3)) atTop atTop := by
      have h1 : Tendsto (fun y : ℝ ↦ 1 + y₀ / y) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      have h2 : Tendsto (fun y : ℝ ↦ (μ / 12) * (1 + y₀ / y) ^ 3 - lam / y + beta / y ^ 3)
          atTop (𝓝 (μ / 12)) := by
        have h1' : Tendsto (fun y : ℝ ↦ (μ / 12) * (1 + y₀ / y) ^ 3) atTop (𝓝 (μ / 12)) := by
          simpa using tendsto_const_nhds.mul (h1.pow 3)
        have hlam : Tendsto (fun y : ℝ ↦ lam / y) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hbet : Tendsto (fun y : ℝ ↦ beta / y ^ 3) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
        simpa using (h1'.sub hlam).add hbet
      exact (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).atTop_mul_pos (by positivity) h2
    refine hlead.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hy0 : y ≠ 0 := hy.ne'
    field_simp [hy0]
  refine tendsto_atTop_mono' atTop ?_ hcub
  filter_upwards [eventually_ge_atTop (-y₀)] with y hy
  have hnonneg : 0 ≤ y + y₀ := by linarith
  have hc := cosh_ge_cubic (y + y₀)
  rw [abs_of_nonneg hnonneg] at hc
  simp only [twoParticlePotential_apply]
  have hmul : μ * ((y + y₀) ^ 3 / 12) ≤ μ * Real.cosh (y + y₀) :=
    mul_le_mul_of_nonneg_left hc hμ.le
  dsimp [μ] at hmul
  linarith

/-- For $\beta < 0$, the effective potential is coercive as $y \to -\infty$. -/
theorem twoParticlePotential_tendsto_atBot_of_beta_neg (lam beta y₀ : ℝ) (hbeta : beta < 0) :
    Tendsto (twoParticlePotential lam beta y₀) atBot atTop := by
  have h := twoParticlePotential_tendsto_atTop_of_beta_neg lam beta (-y₀) hbeta
  have hcomp : Tendsto (fun y : ℝ ↦ twoParticlePotential lam beta (-y₀) (-y)) atBot atTop :=
    h.comp tendsto_neg_atBot_atTop
  refine hcomp.congr fun y ↦ ?_
  simp only [twoParticlePotential_apply]
  have : -y + -y₀ = -(y + y₀) := by ring
  rw [this, Real.cosh_neg]
  ring

/-- For $\beta \ge 0$ and $\lambda > 0$, the effective potential is unbounded below as
$y \to +\infty$. -/
theorem twoParticlePotential_tendsto_atBot_of_beta_nonneg (lam beta y₀ : ℝ)
    (hlam : 0 < lam) (hbeta : 0 ≤ beta) :
    Tendsto (twoParticlePotential lam beta y₀) atTop atBot := by
  have hquad : Tendsto (fun y : ℝ ↦ -lam * y ^ 2) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  refine tendsto_atBot_mono (fun y ↦ ?_) hquad
  simp only [twoParticlePotential_apply]
  have h1 : 1 - Real.cosh (y + y₀) ≤ 0 := by linarith [Real.one_le_cosh (y + y₀)]
  have h2 : beta * (1 - Real.cosh (y + y₀)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbeta h1
  linarith

/-- Single-well regime ($y_0 = 0, \lambda > 0, \beta \le -2\lambda$): $y = 0$ is the unique
critical point and strict global minimum of the effective potential. -/
theorem twoParticlePotential_single_well (lam beta : ℝ) (hlam : 0 < lam)
    (hbeta : beta ≤ -2 * lam) :
    (∀ y : ℝ, deriv (twoParticlePotential lam beta 0) y = 0 ↔ y = 0) ∧
      (∀ y : ℝ, y ≠ 0 → twoParticlePotential lam beta 0 0 < twoParticlePotential lam beta 0 y) := by
  set μ := -beta
  have hμ : 2 * lam ≤ μ := by linarith
  have hμ_pos : 0 < μ := by linarith
  have hV''_pos : ∀ y : ℝ, y ≠ 0 → 0 < deriv (deriv (twoParticlePotential lam beta 0)) y := by
    intro y hy
    rw [deriv_deriv_twoParticlePotential, add_zero]
    have hc : 1 < Real.cosh y := Real.one_lt_cosh.mpr hy
    have h1 : 2 * lam < μ * Real.cosh y := by nlinarith
    dsimp [μ] at h1
    linarith
  have hd_diff : Differentiable ℝ (deriv (twoParticlePotential lam beta 0)) := fun y ↦
    (hasDerivAt_deriv_twoParticlePotential lam beta 0 y).differentiableAt
  have hd_mono_nonneg : StrictMonoOn (deriv (twoParticlePotential lam beta 0)) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hd_diff.continuous.continuousOn fun y hy ↦ by
      rw [interior_Ici] at hy
      exact hV''_pos y hy.ne'
  have hd_mono_nonpos : StrictMonoOn (deriv (twoParticlePotential lam beta 0)) (Set.Iic 0) :=
    strictMonoOn_of_deriv_neg_or_pos_aux (lam := lam) (beta := beta) hV''_pos hd_diff
  have hd0 : deriv (twoParticlePotential lam beta 0) 0 = 0 := by
    simp [deriv_twoParticlePotential]
  have hd_sign : ∀ y : ℝ, (y < 0 → deriv (twoParticlePotential lam beta 0) y < 0) ∧
      (0 < y → 0 < deriv (twoParticlePotential lam beta 0) y) := by
    intro y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · calc deriv (twoParticlePotential lam beta 0) y
        _ < deriv (twoParticlePotential lam beta 0) 0 := hd_mono_nonpos hy.le le_rfl hy
        _ = 0 := hd0
    · calc 0
        _ = deriv (twoParticlePotential lam beta 0) 0 := hd0.symm
        _ < deriv (twoParticlePotential lam beta 0) y := hd_mono_nonneg le_rfl hy.le hy
  have hV_diff : Differentiable ℝ (twoParticlePotential lam beta 0) := fun y ↦
    (hasDerivAt_twoParticlePotential lam beta 0 y).differentiableAt
  have hV_inc : StrictMonoOn (twoParticlePotential lam beta 0) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hV_diff.continuous.continuousOn fun y hy ↦ by
      rw [interior_Ici] at hy
      exact (hd_sign y).2 hy
  have hV_dec : StrictAntiOn (twoParticlePotential lam beta 0) (Set.Iic 0) :=
    strictAntiOn_of_deriv_neg (convex_Iic 0) hV_diff.continuous.continuousOn fun y hy ↦ by
      rw [interior_Iic] at hy
      exact (hd_sign y).1 hy
  refine ⟨fun y ↦ ⟨fun hy0 ↦ ?_, fun hy0 ↦ hy0 ▸ hd0⟩, fun y hy ↦ ?_⟩
  · rcases lt_trichotomy y 0 with hlt | rfl | hgt
    · exact False.elim ((hd_sign y).1 hlt |>.ne hy0)
    · rfl
    · exact False.elim ((hd_sign y).2 hgt |>.ne' hy0)
  · rcases lt_or_gt_of_ne hy with hlt | hgt
    · exact hV_dec hlt.le le_rfl hlt
    · exact hV_inc le_rfl hgt.le hgt
where
  strictMonoOn_of_deriv_neg_or_pos_aux {lam beta : ℝ}
      (hV''_pos : ∀ y : ℝ, y ≠ 0 → 0 < deriv (deriv (twoParticlePotential lam beta 0)) y)
      (hd_diff : Differentiable ℝ (deriv (twoParticlePotential lam beta 0))) :
      StrictMonoOn (deriv (twoParticlePotential lam beta 0)) (Set.Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0) hd_diff.continuous.continuousOn fun y hy ↦ by
      rw [interior_Iic] at hy
      exact hV''_pos y hy.ne

private lemma sinh_over_id_strictMonoOn :
    StrictMonoOn (fun y : ℝ ↦ Real.sinh y / y) (Set.Ioi 0) := by
  have hdiff : DifferentiableOn ℝ (fun y : ℝ ↦ Real.sinh y / y) (Set.Ioi 0) := fun y hy ↦
    ((Real.hasDerivAt_sinh y).differentiableAt.div
      differentiableAt_id hy.ne').differentiableWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hdiff.continuousOn fun y hy ↦ ?_
  rw [interior_Ioi] at hy
  have hy0 : y ≠ 0 := hy.ne'
  have hd : HasDerivAt (fun t ↦ Real.sinh t / t)
      ((Real.cosh y * y - Real.sinh y * 1) / y ^ 2) y :=
    (Real.hasDerivAt_sinh y).div (hasDerivAt_id y) hy0
  rw [hd.deriv]
  refine div_pos ?_ (sq_pos_of_ne_zero hy0)
  have haux : StrictMonoOn (fun t : ℝ ↦ t * Real.cosh t - Real.sinh t) (Set.Ici 0) := by
    have hd2 : Differentiable ℝ (fun t : ℝ ↦ t * Real.cosh t - Real.sinh t) :=
      (differentiable_id.mul Real.differentiable_cosh).sub Real.differentiable_sinh
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hd2.continuous.continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hdt : HasDerivAt (fun s ↦ s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t := by
      have h1 : HasDerivAt (fun s ↦ s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
      convert h1.sub (Real.hasDerivAt_sinh t) using 1
      ring
    rw [hdt.deriv]
    exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  have h0 := haux le_rfl hy.le hy
  simp only [zero_mul, Real.cosh_zero, Real.sinh_zero, sub_self] at h0
  linarith

/-- Symmetric double-well regime ($y_0 = 0, \lambda > 0, -2\lambda < \beta < 0$): $y = 0$ is a
local maximum, and there exists a unique $y_* > 0$ ($\sinh y_* / y_* = 2\lambda / (-\beta)$) such
that $\pm y_*$ are the unique nonzero critical points and strict global minima of the effective
potential. -/
theorem twoParticlePotential_double_well (lam beta : ℝ) (hlam : 0 < lam)
    (hbeta_low : -2 * lam < beta) (hbeta_high : beta < 0) :
    ∃! ystar : ℝ, 0 < ystar ∧
      Real.sinh ystar / ystar = 2 * lam / (-beta) ∧
      (∀ y : ℝ, deriv (twoParticlePotential lam beta 0) y = 0 ↔
        y = 0 ∨ y = ystar ∨ y = -ystar) ∧
      (∀ y : ℝ, y ≠ ystar → y ≠ -ystar →
        twoParticlePotential lam beta 0 ystar < twoParticlePotential lam beta 0 y) := by
  set μ := -beta
  have hμ_pos : 0 < μ := neg_pos.mpr hbeta_high
  have hμ_lt : μ < 2 * lam := by linarith
  set r := 2 * lam / μ
  have hr_gt : 1 < r := (one_lt_div hμ_pos).mpr hμ_lt
  set q : ℝ → ℝ := fun y ↦ Real.sinh y / y
  have hq_cont : ContinuousOn q (Set.Ioi 0) :=
    Real.continuous_sinh.continuousOn.div continuous_id.continuousOn fun y hy ↦ hy.ne'
  have hq_tendsto0 : Tendsto q (𝓝[>] 0) (𝓝 1) := by
    have hs : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
    have h0' : Tendsto q (𝓝[≠] 0) (𝓝 1) := by
      simpa [q, smul_eq_mul, div_eq_inv_mul] using hs.tendsto_slope_zero
    exact h0'.mono_left (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Set.Ioi 0) ↦ hx.ne')
  obtain ⟨a, ha_pos, ha_lt⟩ : ∃ a : ℝ, 0 < a ∧ q a < r := by
    have hev := (hq_tendsto0.eventually (Iio_mem_nhds hr_gt)).and self_mem_nhdsWithin
    obtain ⟨a, hqa, ha0⟩ := hev.exists
    exact ⟨a, ha0, hqa⟩
  have hsinh_cub : ∀ y : ℝ, 0 ≤ y → y ^ 3 / 12 ≤ Real.sinh y := by
    intro y hy
    have hsum := Real.sum_le_exp_of_nonneg hy 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at hsum
    have hfact3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [hfact3] at hsum
    have hexp_neg : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
    have hnonneg : 0 ≤ y + y ^ 2 / 2 := by positivity
    rw [Real.sinh_eq]
    linarith
  set b := max (a + 1) (Real.sqrt (12 * r) + 1)
  have hb_gt_a : a < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hb_pos : 0 < b := lt_trans ha_pos hb_gt_a
  have hqb_gt : r < q b := by
    have hb2 : Real.sqrt (12 * r) < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h12r : 12 * r < b ^ 2 := by
      have hsq : Real.sqrt (12 * r) ^ 2 = 12 * r := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (12 * r)]
    have hs := hsinh_cub b hb_pos.le
    have hqb_ge : b ^ 2 / 12 ≤ q b := by
      dsimp [q]
      rw [le_div_iff₀ hb_pos]
      linarith
    linarith
  obtain ⟨ystar, hystar_mem, hystar_eq⟩ := intermediate_value_Ioo hb_gt_a.le
    (hq_cont.mono (fun x hx ↦ lt_of_lt_of_le ha_pos hx.1)) ⟨ha_lt, hqb_gt⟩
  have hystar_pos : 0 < ystar := lt_trans ha_pos hystar_mem.1
  have hystar_ne : ystar ≠ 0 := hystar_pos.ne'
  have hsinh_ystar : Real.sinh ystar = r * ystar := (div_eq_iff hystar_ne).mp hystar_eq
  have hq_inj : ∀ y : ℝ, 0 < y → q y = r → y = ystar := by
    intro y hy hqy
    rcases lt_trichotomy y ystar with hlt | rfl | hgt
    · exact False.elim ((sinh_over_id_strictMonoOn hy hystar_pos hlt).ne (hqy.trans hystar_eq.symm))
    · rfl
    · exact False.elim ((sinh_over_id_strictMonoOn hystar_pos hy hgt).ne (hystar_eq.trans hqy.symm))
  have hd_pos_region : ∀ y : ℝ, 0 < y →
      (y < ystar → deriv (twoParticlePotential lam beta 0) y < 0) ∧
      (ystar < y → 0 < deriv (twoParticlePotential lam beta 0) y) := by
    intro y hy
    have hd_eq : deriv (twoParticlePotential lam beta 0) y = μ * y * (q y - r) := by
      rw [deriv_twoParticlePotential, add_zero]
      dsimp [q, r]
      field_simp [hy.ne', hμ_pos.ne']
      dsimp [μ]
      ring
    rw [hd_eq]
    refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · have hqlt : q y < r := by
        rw [← hystar_eq]
        exact sinh_over_id_strictMonoOn hy hystar_pos hlt
      exact mul_neg_of_pos_of_neg (mul_pos hμ_pos hy) (sub_neg.mpr hqlt)
    · have hqgt : r < q y := by
        rw [← hystar_eq]
        exact sinh_over_id_strictMonoOn hystar_pos hy hgt
      exact mul_pos (mul_pos hμ_pos hy) (sub_pos.mpr hqgt)
  have hV_diff : Differentiable ℝ (twoParticlePotential lam beta 0) := fun y ↦
    (hasDerivAt_twoParticlePotential lam beta 0 y).differentiableAt
  have hV_dec : StrictAntiOn (twoParticlePotential lam beta 0) (Set.Icc 0 ystar) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 ystar) hV_diff.continuous.continuousOn fun y hy ↦ by
      rw [interior_Icc] at hy
      exact (hd_pos_region y hy.1).1 hy.2
  have hV_inc : StrictMonoOn (twoParticlePotential lam beta 0) (Set.Ici ystar) :=
    strictMonoOn_of_deriv_pos (convex_Ici ystar) hV_diff.continuous.continuousOn fun y hy ↦ by
      rw [interior_Ici] at hy
      exact (hd_pos_region y (lt_trans hystar_pos hy)).2 hy
  have hmin_nonneg : ∀ y : ℝ, 0 ≤ y → y ≠ ystar →
      twoParticlePotential lam beta 0 ystar < twoParticlePotential lam beta 0 y := by
    intro y hy hy_ne
    rcases lt_or_gt_of_ne hy_ne with hlt | hgt
    · exact hV_dec ⟨hy, hlt.le⟩ ⟨hystar_pos.le, le_rfl⟩ hlt
    · exact hV_inc le_rfl hgt.le hgt
  refine ⟨ystar, ⟨hystar_pos, hystar_eq, ?_, ?_⟩, ?_⟩
  · intro y
    have hd_odd : deriv (twoParticlePotential lam beta 0) (-y) =
        -deriv (twoParticlePotential lam beta 0) y := by
      simp [deriv_twoParticlePotential, Real.sinh_neg]
      ring
    rcases lt_trichotomy y 0 with hneg | rfl | hpos
    · constructor
      · intro hdy
        have hpos' : 0 < -y := neg_pos.mpr hneg
        have hdy' : deriv (twoParticlePotential lam beta 0) (-y) = 0 := by simp [hd_odd, hdy]
        have hq' : q (-y) = r := by
          rw [deriv_twoParticlePotential, add_zero] at hdy'
          dsimp [q, r] at hdy' ⊢
          field_simp [hneg.ne, hμ_pos.ne'] at hdy' ⊢
          dsimp [μ] at hdy' ⊢
          linarith
        have hneg_eq : -y = ystar := hq_inj (-y) hpos' hq'
        right; right; linarith
      · rintro (rfl | hy_eq | hy_eq)
        · exact False.elim (lt_irrefl 0 hneg)
        · exact False.elim (not_lt_of_gt hystar_pos (by linarith : ystar < 0))
        · have hodd_y : deriv (twoParticlePotential lam beta 0) ystar =
              -deriv (twoParticlePotential lam beta 0) y := by
            have h := hd_odd
            nth_rw 1 [hy_eq] at h
            rwa [neg_neg] at h
          rw [deriv_twoParticlePotential, add_zero] at hodd_y
          have h1 : Real.sinh ystar * μ = 2 * lam * ystar := by
            have h2 : Real.sinh ystar = (2 * lam * ystar) / μ := by
              simpa [r, div_mul_eq_mul_div] using hsinh_ystar
            exact ((div_eq_iff hμ_pos.ne').mp h2.symm).symm
          dsimp [μ] at h1
          linarith
    · simp [deriv_twoParticlePotential]
    · constructor
      · intro hdy
        have hqy : q y = r := by
          rw [deriv_twoParticlePotential, add_zero] at hdy
          dsimp [q, r] at hdy ⊢
          field_simp [hpos.ne', hμ_pos.ne'] at hdy ⊢
          dsimp [μ] at hdy ⊢
          linarith
        right; left; exact hq_inj y hpos hqy
      · rintro (rfl | hy_eq | hy_eq)
        · exact False.elim (lt_irrefl 0 hpos)
        · rw [hy_eq, deriv_twoParticlePotential, add_zero]
          have h1 : Real.sinh ystar * μ = 2 * lam * ystar := by
            have h2 : Real.sinh ystar = (2 * lam * ystar) / μ := by
              simpa [r, div_mul_eq_mul_div] using hsinh_ystar
            exact ((div_eq_iff hμ_pos.ne').mp h2.symm).symm
          dsimp [μ] at h1
          linarith
        · exact False.elim (not_lt_of_gt hystar_pos (by linarith : ystar < 0))
  · intro y hy1 hy2
    rcases le_total 0 y with hnonneg | hnonpos
    · exact hmin_nonneg y hnonneg hy1
    · rw [← twoParticlePotential_even_of_zero_shift lam beta y]
      exact hmin_nonneg (-y) (neg_nonneg.mpr hnonpos) (fun h ↦ hy2 (by linarith))
  · rintro y' ⟨hy'pos, hy'eq, _, _⟩
    exact hq_inj y' hy'pos hy'eq

/-- Counterexample in the $\beta \ge 0$ parameter region (`λ = 1, β = 1, y₀ = 0`): instead of
having a single minimum at $y = 0$, the effective potential attains its strict global maximum at
$y = 0$. -/
theorem twoParticlePotential_beta_pos_max_at_zero (y : ℝ) (hy : y ≠ 0) :
    twoParticlePotential 1 1 0 y < twoParticlePotential 1 1 0 0 := by
  simp only [twoParticlePotential_apply, add_zero, Real.cosh_zero, sub_self, mul_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hc : 1 < Real.cosh y := Real.one_lt_cosh.mpr hy
  have hsq : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  linarith

/-- Counterexample in the $-2\lambda < \beta < 0$ parameter region with large shift
(`λ = 1, β = -1, y₀ = 3`): despite satisfying $-2\lambda < \beta < 0$, the effective potential has
a unique critical point $y_*$, is strictly decreasing on $(-\infty, y_*]$ and strictly increasing
on $[y_*, +\infty)$, and admits $y_*$ as its unique local and strict global minimum rather than
two localized minima. -/
theorem twoParticlePotential_large_shift_single_min :
    ∃! ystar : ℝ,
      (∀ y : ℝ, deriv (twoParticlePotential 1 (-1) 3) y = 0 ↔ y = ystar) ∧
      StrictAntiOn (twoParticlePotential 1 (-1) 3) (Set.Iic ystar) ∧
      StrictMonoOn (twoParticlePotential 1 (-1) 3) (Set.Ici ystar) ∧
      (∀ y : ℝ, y ≠ ystar →
        twoParticlePotential 1 (-1) 3 ystar < twoParticlePotential 1 (-1) 3 y) ∧
      (∀ y : ℝ, IsLocalMin (twoParticlePotential 1 (-1) 3) y → y = ystar) := by
  have he_gt : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.719 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsinh3_gt : (10 : ℝ) < Real.sinh 3 := by
    have he3 : (20.08 : ℝ) < Real.exp 3 := by
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hp : (2.71828 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      rw [this]
      linarith
    have hem3 : Real.exp (-3) < (0.06 : ℝ) := by
      have hprod : Real.exp (-3) * Real.exp 3 = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-3)]
    rw [Real.sinh_eq]
    linarith
  have hcosh2_gt : (3 : ℝ) < Real.cosh 2 := by
    have he2 : (7.38 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      nlinarith
    have hem2 : 0 < Real.exp (-2) := Real.exp_pos _
    rw [Real.cosh_eq]
    linarith
  have hsinh2_lt : Real.sinh 2 < (4 : ℝ) := by
    have he2 : Real.exp 2 < (7.4 : ℝ) := by
      have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      nlinarith
    have hem2 : 0 < Real.exp (-2) := Real.exp_pos _
    rw [Real.sinh_eq]
    linarith
  have hd_eq : ∀ y : ℝ, deriv (twoParticlePotential 1 (-1) 3) y = Real.sinh (y + 3) - 2 * y := by
    intro y; rw [deriv_twoParticlePotential]; ring
  have hdd_eq : ∀ y : ℝ,
      deriv (deriv (twoParticlePotential 1 (-1) 3)) y = Real.cosh (y + 3) - 2 := by
    intro y; rw [deriv_deriv_twoParticlePotential]; ring
  have hd_pos_ge_neg5 : ∀ y : ℝ, -5 ≤ y → 0 < deriv (twoParticlePotential 1 (-1) 3) y := by
    intro y hy
    rcases le_or_gt y (-3) with hy3 | hy3
    · rw [hd_eq]
      have hs : -Real.sinh 2 ≤ Real.sinh (y + 3) := by
        rw [← Real.sinh_neg]
        exact Real.sinh_le_sinh.mpr (by linarith)
      linarith
    · rcases le_or_gt y 0 with hy0 | hy0
      · rw [hd_eq]
        have hs : 0 < Real.sinh (y + 3) := Real.sinh_pos_iff.mpr (by linarith)
        linarith
      · rcases le_or_gt y 5 with hy5 | hy5
        · rw [hd_eq]
          have hs : Real.sinh 3 < Real.sinh (y + 3) := Real.sinh_lt_sinh.mpr (by linarith)
          linarith
        · have hdd_pos : ∀ t ∈ interior (Set.Icc (5 : ℝ) y),
              0 < deriv (deriv (twoParticlePotential 1 (-1) 3)) t := by
            intro t ht
            rw [interior_Icc] at ht
            rw [hdd_eq]
            have hct : Real.cosh 2 < Real.cosh (t + 3) := by
              refine Real.cosh_lt_cosh.mpr ?_
              rw [abs_of_pos (by norm_num), abs_of_pos (by linarith [ht.1])]
              linarith [ht.1]
            linarith
          have hd_diff : Differentiable ℝ (deriv (twoParticlePotential 1 (-1) 3)) := fun t ↦
            (hasDerivAt_deriv_twoParticlePotential 1 (-1) 3 t).differentiableAt
          have hmono := strictMonoOn_of_deriv_pos (convex_Icc 5 y) hd_diff.continuous.continuousOn
            hdd_pos
          have h5 : 0 < deriv (twoParticlePotential 1 (-1) 3) 5 := by
            rw [hd_eq]
            have : Real.sinh 3 < Real.sinh (5 + 3) := Real.sinh_lt_sinh.mpr (by norm_num)
            linarith
          exact lt_trans h5 (hmono ⟨le_rfl, hy5.le⟩ ⟨hy5.le, le_rfl⟩ hy5)
  have hd_diff : Differentiable ℝ (deriv (twoParticlePotential 1 (-1) 3)) := fun t ↦
    (hasDerivAt_deriv_twoParticlePotential 1 (-1) 3 t).differentiableAt
  have hd_mono_left : StrictMonoOn (deriv (twoParticlePotential 1 (-1) 3)) (Set.Iic (-5)) :=
    strictMonoOn_of_deriv_pos (convex_Iic (-5)) hd_diff.continuous.continuousOn fun t ht ↦ by
      rw [interior_Iic, Set.mem_Iio] at ht
      rw [hdd_eq]
      have hct : Real.cosh 2 < Real.cosh (t + 3) := by
        refine Real.cosh_lt_cosh.mpr ?_
        rw [abs_of_pos (by norm_num), abs_of_neg (by linarith)]
        linarith
      linarith
  have hlim_neg : Tendsto (fun u : ℝ ↦ deriv (twoParticlePotential 1 (-1) 3) (-u)) atTop atBot := by
    have hfun : (fun u : ℝ ↦ deriv (twoParticlePotential 1 (-1) 3) (-u)) =
        fun u ↦ -Real.sinh (u - 3) + 2 * u := by
      ext u
      rw [hd_eq, ← Real.sinh_neg]
      have : -(u - 3) = -u + 3 := by ring
      rw [this]
      ring
    rw [hfun]
    have hcub : Tendsto (fun u : ℝ ↦ -(u - 3) ^ 3 / 12 + 2 * u) atTop atBot := by
      have hlead : Tendsto (fun u : ℝ ↦
          u ^ 3 * (-(1 - 3 / u) ^ 3 / 12 + 2 / u ^ 2)) atTop atBot := by
        have h1 : Tendsto (fun u : ℝ ↦ 1 - 3 / u) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
        have h2 : Tendsto (fun u : ℝ ↦ -(1 - 3 / u) ^ 3 / 12 + 2 / u ^ 2)
            atTop (𝓝 (-1 / 12)) := by
          have h1' : Tendsto (fun u : ℝ ↦ -(1 - 3 / u) ^ 3 / 12) atTop (𝓝 (-1 / 12)) := by
            convert ((h1.pow 3).neg).div_const 12 using 2
            norm_num
          have h2' : Tendsto (fun u : ℝ ↦ 2 / u ^ 2) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          simpa using h1'.add h2'
        exact (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).atTop_mul_neg (by norm_num) h2
      refine hlead.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hu0 : u ≠ 0 := hu.ne'
      field_simp [hu0]
    refine tendsto_atBot_mono' atTop ?_ hcub
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with u hu
    have hu3 : 0 ≤ u - 3 := by linarith
    have hsum := Real.sum_le_exp_of_nonneg hu3 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at hsum
    have hfact3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [hfact3] at hsum
    have hexp_neg : Real.exp (-(u - 3)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu3)
    have hnonneg : 0 ≤ (u - 3) + (u - 3) ^ 2 / 2 := by positivity
    have hsinh_ge : (u - 3) ^ 3 / 12 ≤ Real.sinh (u - 3) := by
      rw [Real.sinh_eq]
      linarith
    linarith
  obtain ⟨L, hL_lt, hL_neg⟩ : ∃ L : ℝ, L < -5 ∧ deriv (twoParticlePotential 1 (-1) 3) L < 0 := by
    have hev :=
      (hlim_neg.eventually (eventually_lt_atBot (0 : ℝ))).and (eventually_gt_atTop (5 : ℝ))
    obtain ⟨U, h1, h2⟩ := hev.exists
    exact ⟨-U, by linarith, h1⟩
  obtain ⟨ystar, hystar_mem, hystar_eq⟩ := intermediate_value_Ioo hL_lt.le
    hd_diff.continuous.continuousOn ⟨hL_neg, hd_pos_ge_neg5 (-5) le_rfl⟩
  have hystar_le : ystar ≤ -5 := hystar_mem.2.le
  have hd_sign : ∀ y : ℝ, (y < ystar → deriv (twoParticlePotential 1 (-1) 3) y < 0) ∧
      (ystar < y → 0 < deriv (twoParticlePotential 1 (-1) 3) y) := by
    intro y
    refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · rw [← hystar_eq]
      exact hd_mono_left (le_trans hlt.le hystar_le) hystar_le hlt
    · rcases le_or_gt y (-5) with hy5 | hy5
      · rw [← hystar_eq]
        exact hd_mono_left hystar_le hy5 hgt
      · exact hd_pos_ge_neg5 y hy5.le
  have hV_diff : Differentiable ℝ (twoParticlePotential 1 (-1) 3) := fun y ↦
    (hasDerivAt_twoParticlePotential 1 (-1) 3 y).differentiableAt
  have hV_dec : StrictAntiOn (twoParticlePotential 1 (-1) 3) (Set.Iic ystar) :=
    strictAntiOn_of_deriv_neg (convex_Iic ystar) hV_diff.continuous.continuousOn fun y hy ↦ by
      rw [interior_Iic] at hy
      exact (hd_sign y).1 hy
  have hV_inc : StrictMonoOn (twoParticlePotential 1 (-1) 3) (Set.Ici ystar) :=
    strictMonoOn_of_deriv_pos (convex_Ici ystar) hV_diff.continuous.continuousOn fun y hy ↦ by
      rw [interior_Ici] at hy
      exact (hd_sign y).2 hy
  have hcrit : ∀ y : ℝ, deriv (twoParticlePotential 1 (-1) 3) y = 0 ↔ y = ystar := by
    intro y
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hystar_eq⟩
    rcases lt_trichotomy y ystar with hlt | rfl | hgt
    · exact False.elim ((hd_sign y).1 hlt |>.ne hy)
    · rfl
    · exact False.elim ((hd_sign y).2 hgt |>.ne' hy)
  refine ⟨ystar, ⟨hcrit, hV_dec, hV_inc, fun y hy ↦ ?_, fun y hmin ↦ ?_⟩,
    fun y' ⟨hy'crit, _⟩ ↦ (hcrit y').mp ((hy'crit y').mpr rfl)⟩
  · rcases lt_or_gt_of_ne hy with hlt | hgt
    · exact hV_dec hlt.le le_rfl hlt
    · exact hV_inc le_rfl hgt.le hgt
  · exact (hcrit y).mp (hmin.deriv_eq_zero)

end

end Papers.arxiv_2310_20217
