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
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2310_20217.ThreeParticleToda

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Particle Toda Lattice: Effective 2D Magnetic Reduction and Landau Gauge

Formalization of the simultaneous eigenfunction ansatz (Eq. 17), reduction to the effective
two-dimensional magnetic Hamiltonian $H_{\mathrm{eff}}$ (Eq. 18), Landau-gauge unitary
equivalence (Eq. 19), and lower boundedness of the effective potential $V_{\mathrm{eff}}$ for
$a / b > 0$ (`toda.tex:411-456`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_20217

private theorem sqrt_six_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem contDiff_fderiv_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → ℂ} (hf : ContDiff ℝ (m + 1) f) (v : E) :
    ContDiff ℝ m (fun x ↦ fderiv ℝ f x v) :=
  (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp (hf.fderiv_right le_rfl)

/-! ### 4. Reduction to 2D Effective Magnetic Hamiltonian and Landau Gauge (Eqs. 17–19) -/

/-- Partial derivative $\partial_{Q_1} \varphi(Q_1, Q_2)$ on 2D wavefunctions. -/
def partial2D1 (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun x ↦ φ (x, p.2)) p.1

/-- Definitional unfolding of `partial2D1`. -/
theorem partial2D1_def (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partial2D1 φ p = deriv (fun x ↦ φ (x, p.2)) p.1 := by
  dsimp [partial2D1]

/-- Partial derivative $\partial_{Q_2} \varphi(Q_1, Q_2)$ on 2D wavefunctions. -/
def partial2D2 (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun y ↦ φ (p.1, y)) p.2

/-- Definitional unfolding of `partial2D2`. -/
theorem partial2D2_def (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    partial2D2 φ p = deriv (fun y ↦ φ (p.1, y)) p.2 := by
  dsimp [partial2D2]

/-- Simultaneous eigenfunction ansatz (Eq. 17):
$\psi(Q_1, Q_2, Q_3) = \exp\left(\frac{i}{2\sqrt{3}} Q_3 \left(k - \frac{\gamma}{\sqrt{2}}
(Q_1 + \sqrt{3} Q_2)\right)\right) \phi(Q_1, Q_2)$. -/
def threeParticleAnsatz (γ k : ℝ) (φ : ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I *
      ((q.2.2 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) :
        ℝ) : ℂ)) * φ (q.1, q.2.1)

/-- Definitional unfolding of `threeParticleAnsatz`. -/
theorem threeParticleAnsatz_def (γ k : ℝ) (φ : ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    threeParticleAnsatz γ k φ q =
      Complex.exp (Complex.I *
          ((q.2.2 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) :
            ℝ) : ℂ)) * φ (q.1, q.2.1) := by
  dsimp [threeParticleAnsatz]

private theorem partialQ3_ansatz (γ k : ℝ) (φ : ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    partialQ3 (threeParticleAnsatz γ k φ) q =
      Complex.I *
        ((1 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) :
          ℝ) : ℂ) * threeParticleAnsatz γ k φ q := by
  have hphase : HasDerivAt
      (fun z ↦ Complex.I *
        ((z / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) :
          ℝ) : ℂ))
      (Complex.I *
        ((1 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) :
          ℝ) : ℂ)) q.2.2 := by
    have hr : HasDerivAt
        (fun z ↦ z / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)))
        (1 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1))) q.2.2 :=
      ((hasDerivAt_id q.2.2).div_const (2 * Real.sqrt 3)).mul_const _
    exact hr.ofReal_comp.const_mul Complex.I
  have hd : HasDerivAt (fun z ↦ threeParticleAnsatz γ k φ (q.1, q.2.1, z))
      ((Complex.exp (Complex.I *
        ((q.2.2 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) :
          ℝ) : ℂ)) *
        (Complex.I *
          ((1 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) :
            ℝ) : ℂ))) * φ (q.1, q.2.1)) q.2.2 := by
    dsimp only [threeParticleAnsatz]
    exact ((Complex.hasDerivAt_exp _).comp q.2.2 hphase).mul_const (φ (q.1, q.2.1))
  rw [partialQ3_def, hd.deriv, threeParticleAnsatz_def]; ring

/-- **Eigenvalue Equation for $\widehat{\Pi}$ (Eq. 17)**: For any 2D wavefunction $\phi$,
`threeParticleAnsatz γ k φ` is an eigenfunction of $\widehat{\Pi}$ with eigenvalue $k$. -/
theorem quantumThreeParticleMomentum_ansatz (γ k : ℝ) (φ : ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    quantumThreeParticleMomentum γ (threeParticleAnsatz γ k φ) q =
      (k : ℂ) * threeParticleAnsatz γ k φ q := by
  rw [quantumThreeParticleMomentum_def, partialQ3_ansatz]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hreal : 2 * Real.sqrt 3 *
      (1 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1))) +
      γ / Real.sqrt 2 * (q.1 + Real.sqrt 3 * q.2.1) = k := by
    field_simp [hs3]; ring
  have hcomplex : (2 * (Real.sqrt 3 : ℂ)) *
      ((1 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) : ℝ) : ℂ) +
      ((γ / Real.sqrt 2 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) = (k : ℂ) := by
    exact_mod_cast hreal
  have hmul : -2 * (Real.sqrt 3 : ℂ) * Complex.I *
      (Complex.I *
        ((1 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) : ℝ) : ℂ) *
        threeParticleAnsatz γ k φ q) =
      (2 * (Real.sqrt 3 : ℂ)) *
        ((1 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) :
          ℝ) : ℂ) *
        threeParticleAnsatz γ k φ q := by
    calc -2 * (Real.sqrt 3 : ℂ) * Complex.I *
          (Complex.I *
            ((1 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) :
              ℝ) : ℂ) * threeParticleAnsatz γ k φ q)
        = -(2 * (Real.sqrt 3 : ℂ) *
            ((1 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) :
              ℝ) : ℂ) * threeParticleAnsatz γ k φ q) * (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [hmul, ← add_mul, hcomplex]

/-- Effective 2D potential $V_{\mathrm{eff}}(Q_1, Q_2)$ in the reduced $(Q_1, Q_2)$ plane
(Eq. 18, written in expanded form so it remains well-defined at $\gamma = 0$). -/
def effectivePotential2D (a b γ k Q₁ Q₂ : ℝ) : ℝ :=
  -(γ ^ 2 / 6) * (Q₁ + Real.sqrt 3 * Q₂) ^ 2 +
    (γ * k / (3 * Real.sqrt 2)) * (Q₁ + Real.sqrt 3 * Q₂) - k ^ 2 / 12 +
    (a / b) * (Real.exp (-b * Real.sqrt 2 * Q₁) +
      Real.exp ((b / Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂)) +
      Real.exp ((b / Real.sqrt 2) * (Q₁ - Real.sqrt 3 * Q₂)))

/-- Definitional unfolding of `effectivePotential2D`. -/
theorem effectivePotential2D_def (a b γ k Q₁ Q₂ : ℝ) :
    effectivePotential2D a b γ k Q₁ Q₂ =
      -(γ ^ 2 / 6) * (Q₁ + Real.sqrt 3 * Q₂) ^ 2 +
        (γ * k / (3 * Real.sqrt 2)) * (Q₁ + Real.sqrt 3 * Q₂) - k ^ 2 / 12 +
        (a / b) * (Real.exp (-b * Real.sqrt 2 * Q₁) +
          Real.exp ((b / Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂)) +
          Real.exp ((b / Real.sqrt 2) * (Q₁ - Real.sqrt 3 * Q₂))) := by
  dsimp [effectivePotential2D]

/-- For $\gamma \ne 0$, `effectivePotential2D` equals the completed-square form of Eq. (18). -/
theorem effectivePotential2D_eq_completed_square (a b γ k Q₁ Q₂ : ℝ) (hγ : γ ≠ 0) :
    effectivePotential2D a b γ k Q₁ Q₂ =
      -(γ ^ 2 / 6) * (Q₁ + Real.sqrt 3 * Q₂ - k / (Real.sqrt 2 * γ)) ^ 2 +
        (a / b) * (Real.exp (-b * Real.sqrt 2 * Q₁) +
          Real.exp ((b / Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂)) +
          Real.exp ((b / Real.sqrt 2) * (Q₁ - Real.sqrt 3 * Q₂))) := by
  rw [effectivePotential2D_def]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hquad : -(γ ^ 2 / 6) * (Q₁ + Real.sqrt 3 * Q₂) ^ 2 +
      (γ * k / (3 * Real.sqrt 2)) * (Q₁ + Real.sqrt 3 * Q₂) - k ^ 2 / 12 =
      -(γ ^ 2 / 6) * (Q₁ + Real.sqrt 3 * Q₂ - k / (Real.sqrt 2 * γ)) ^ 2 := by
    field_simp [hγ, hs2]; ring_nf; simp only [hsq2]; ring
  linarith

/-- Symmetric-gauge kinetic momentum operator
$\Pi_{1,\mathrm{sym}} = P_1 + \frac{\gamma}{4\sqrt{3}} Q_2 = -i\partial_{Q_1} +
\frac{\gamma}{4\sqrt{3}} Q_2$ (Eq. 18). -/
def symGaugeMom1 (γ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -Complex.I * partial2D1 φ p + ((γ / (4 * Real.sqrt 3) * p.2 : ℝ) : ℂ) * φ p

/-- Definitional unfolding of `symGaugeMom1`. -/
theorem symGaugeMom1_def (γ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    symGaugeMom1 γ φ p =
      -Complex.I * partial2D1 φ p + ((γ / (4 * Real.sqrt 3) * p.2 : ℝ) : ℂ) * φ p := by
  dsimp [symGaugeMom1]

/-- Symmetric-gauge kinetic momentum operator
$\Pi_{2,\mathrm{sym}} = P_2 - \frac{\gamma}{4\sqrt{3}} Q_1 = -i\partial_{Q_2} -
\frac{\gamma}{4\sqrt{3}} Q_1$ (Eq. 18). -/
def symGaugeMom2 (γ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -Complex.I * partial2D2 φ p - ((γ / (4 * Real.sqrt 3) * p.1 : ℝ) : ℂ) * φ p

/-- Definitional unfolding of `symGaugeMom2`. -/
theorem symGaugeMom2_def (γ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    symGaugeMom2 γ φ p =
      -Complex.I * partial2D2 φ p - ((γ / (4 * Real.sqrt 3) * p.1 : ℝ) : ℂ) * φ p := by
  dsimp [symGaugeMom2]

/-- Effective 2D magnetic Hamiltonian $H_{\mathrm{eff}}$ in the symmetric gauge (Eq. 18). -/
def effectiveMagneticHam (a b γ k : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  symGaugeMom1 γ (symGaugeMom1 γ φ) p / 2 +
    symGaugeMom2 γ (symGaugeMom2 γ φ) p / 2 +
    ((effectivePotential2D a b γ k p.1 p.2 : ℝ) : ℂ) * φ p

/-- Definitional unfolding of `effectiveMagneticHam`. -/
theorem effectiveMagneticHam_def (a b γ k : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    effectiveMagneticHam a b γ k φ p =
      symGaugeMom1 γ (symGaugeMom1 γ φ) p / 2 +
        symGaugeMom2 γ (symGaugeMom2 γ φ) p / 2 +
        ((effectivePotential2D a b γ k p.1 p.2 : ℝ) : ℂ) * φ p := by
  dsimp [effectiveMagneticHam]

private theorem partial2D1_eq_fderiv {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ) (p : ℝ × ℝ) :
    partial2D1 φ p = fderiv ℝ φ p (1, 0) :=
  ((hφ p).hasFDerivAt.comp_hasDerivAt p.1
    (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv

private theorem partial2D2_eq_fderiv {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ) (p : ℝ × ℝ) :
    partial2D2 φ p = fderiv ℝ φ p (0, 1) :=
  ((hφ p).hasFDerivAt.comp_hasDerivAt p.2
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv

private theorem hasDerivAt_partial2D1 {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ) (p : ℝ × ℝ) :
    HasDerivAt (fun x ↦ φ (x, p.2)) (partial2D1 φ p) p.1 :=
  partial2D1_eq_fderiv hφ p ▸ (hφ p).hasFDerivAt.comp_hasDerivAt p.1
    (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))

private theorem hasDerivAt_partial2D2 {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ) (p : ℝ × ℝ) :
    HasDerivAt (fun y ↦ φ (p.1, y)) (partial2D2 φ p) p.2 :=
  partial2D2_eq_fderiv hφ p ▸ (hφ p).hasFDerivAt.comp_hasDerivAt p.2
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))

private theorem contDiff_partial2D1 {m : ℕ} {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ (m + 1) φ) :
    ContDiff ℝ m (partial2D1 φ) :=
  (funext (partial2D1_eq_fderiv (hφ.differentiable (by positivity))) ▸
    contDiff_fderiv_eval hφ _ : ContDiff ℝ m (partial2D1 φ))

private theorem contDiff_partial2D2 {m : ℕ} {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ (m + 1) φ) :
    ContDiff ℝ m (partial2D2 φ) :=
  (funext (partial2D2_eq_fderiv (hφ.differentiable (by positivity))) ▸
    contDiff_fderiv_eval hφ _ : ContDiff ℝ m (partial2D2 φ))

private theorem contDiff_symGaugeMom1 (γ : ℝ) {m : ℕ} {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ (m + 1) φ) :
    ContDiff ℝ m (symGaugeMom1 γ φ) := by
  have heq : symGaugeMom1 γ φ = fun p ↦
      -Complex.I * partial2D1 φ p + Complex.ofRealCLM (γ / (4 * Real.sqrt 3) * p.2) * φ p :=
    funext fun _ ↦ rfl
  rw [heq]
  exact (contDiff_const.mul (contDiff_partial2D1 hφ)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul (hφ.of_le (by simp)))

private theorem contDiff_symGaugeMom2 (γ : ℝ) {m : ℕ} {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ (m + 1) φ) :
    ContDiff ℝ m (symGaugeMom2 γ φ) := by
  have heq : symGaugeMom2 γ φ = fun p ↦
      -Complex.I * partial2D2 φ p - Complex.ofRealCLM (γ / (4 * Real.sqrt 3) * p.1) * φ p :=
    funext fun _ ↦ rfl
  rw [heq]
  exact (contDiff_const.mul (contDiff_partial2D2 hφ)).sub
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul (hφ.of_le (by simp)))

private theorem opPiTilde1_ansatz (γ k : ℝ) {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ)
    (q : ℝ × ℝ × ℝ) :
    opPiTilde1 γ (threeParticleAnsatz γ k φ) q =
      -threeParticleAnsatz γ k (symGaugeMom1 γ φ) q := by
  have hr : HasDerivAt
      (fun x ↦ q.2.2 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (x + Real.sqrt 3 * q.2.1)))
      (-(q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2))) q.1 :=
    (((hasDerivAt_const q.1 _).sub (((hasDerivAt_id q.1).add
      (hasDerivAt_const q.1 _)).const_mul _)).const_mul _).congr_deriv (by ring)
  have hphase := hr.ofReal_comp.const_mul Complex.I
  have hφ_x : HasDerivAt (fun x ↦ φ (x, q.2.1)) (partial2D1 φ (q.1, q.2.1)) q.1 := by
    simpa using hasDerivAt_partial2D1 hφ (q.1, q.2.1)
  have hd : HasDerivAt (fun x ↦ threeParticleAnsatz γ k φ (x, q.2.1, q.2.2))
      ((Complex.exp (Complex.I *
        ((q.2.2 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) :
          ℝ) : ℂ)) *
        (Complex.I * ((-(q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2)) : ℝ) : ℂ))) *
        φ (q.1, q.2.1) +
        Complex.exp (Complex.I *
          ((q.2.2 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) :
            ℝ) : ℂ)) * partial2D1 φ (q.1, q.2.1)) q.1 := by
    dsimp only [threeParticleAnsatz]
    exact ((Complex.hasDerivAt_exp _).comp q.1 hphase).mul hφ_x
  rw [opPiTilde1_def, partialQ1_def, hd.deriv, threeParticleAnsatz_def, threeParticleAnsatz_def,
    symGaugeMom1_def]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hreal : q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2) -
      γ / (4 * Real.sqrt 3) * (q.2.1 + Real.sqrt 2 * q.2.2) = -(γ / (4 * Real.sqrt 3) * q.2.1) := by
    field_simp [hs2, hs3]; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hcomplex :
      ((q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2) : ℝ) : ℂ) -
        ((γ / (4 * Real.sqrt 3) * (q.2.1 + Real.sqrt 2 * q.2.2) : ℝ) : ℂ) =
      -((γ / (4 * Real.sqrt 3) * q.2.1 : ℝ) : ℂ) := by exact_mod_cast hreal
  have hI : Complex.I * (Complex.I *
      ((-(q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2)) : ℝ) : ℂ)) =
      ((q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2) : ℝ) : ℂ) := by
    calc Complex.I * (Complex.I *
          ((-(q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2)) : ℝ) : ℂ))
        = (Complex.I * Complex.I) *
            ((-(q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2)) : ℝ) : ℂ) := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
  set E := Complex.exp (Complex.I *
    ((q.2.2 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) :
      ℝ) : ℂ))
  calc Complex.I * (E * (Complex.I *
          ((-(q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2)) : ℝ) : ℂ)) * φ (q.1, q.2.1) +
          E * partial2D1 φ (q.1, q.2.1)) -
        ((γ / (4 * Real.sqrt 3) * (q.2.1 + Real.sqrt 2 * q.2.2) : ℝ) : ℂ) * (E * φ (q.1, q.2.1))
      = E * φ (q.1, q.2.1) * (Complex.I * (Complex.I *
          ((-(q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2)) : ℝ) : ℂ)) -
          ((γ / (4 * Real.sqrt 3) * (q.2.1 + Real.sqrt 2 * q.2.2) : ℝ) : ℂ)) +
          E * (Complex.I * partial2D1 φ (q.1, q.2.1)) := by ring
    _ = E * φ (q.1, q.2.1) * (-((γ / (4 * Real.sqrt 3) * q.2.1 : ℝ) : ℂ)) +
          E * (Complex.I * partial2D1 φ (q.1, q.2.1)) := by rw [hI, hcomplex]
    _ = -(E * (-Complex.I * partial2D1 φ (q.1, q.2.1) +
          ((γ / (4 * Real.sqrt 3) * q.2.1 : ℝ) : ℂ) * φ (q.1, q.2.1))) := by ring

private theorem opPiTilde2_ansatz (γ k : ℝ) {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ)
    (q : ℝ × ℝ × ℝ) :
    opPiTilde2 γ (threeParticleAnsatz γ k φ) q =
      -threeParticleAnsatz γ k (symGaugeMom2 γ φ) q := by
  have hr : HasDerivAt
      (fun y ↦ q.2.2 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * y)))
      (-(q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2 * Real.sqrt 3))) q.2.1 :=
    (((hasDerivAt_const q.2.1 _).sub (((hasDerivAt_const q.2.1 _).add
      ((hasDerivAt_id q.2.1).const_mul _)).const_mul _)).const_mul _).congr_deriv (by ring)
  have hphase := hr.ofReal_comp.const_mul Complex.I
  have hφ_y : HasDerivAt (fun y ↦ φ (q.1, y)) (partial2D2 φ (q.1, q.2.1)) q.2.1 := by
    simpa using hasDerivAt_partial2D2 hφ (q.1, q.2.1)
  have hd : HasDerivAt (fun y ↦ threeParticleAnsatz γ k φ (q.1, y, q.2.2))
      ((Complex.exp (Complex.I *
        ((q.2.2 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) :
          ℝ) : ℂ)) *
        (Complex.I *
          ((-(q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2 * Real.sqrt 3)) : ℝ) : ℂ))) *
        φ (q.1, q.2.1) +
        Complex.exp (Complex.I *
          ((q.2.2 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) :
            ℝ) : ℂ)) * partial2D2 φ (q.1, q.2.1)) q.2.1 := by
    dsimp only [threeParticleAnsatz]
    exact ((Complex.hasDerivAt_exp _).comp q.2.1 hphase).mul hφ_y
  rw [opPiTilde2_def, partialQ2_def, hd.deriv, threeParticleAnsatz_def, threeParticleAnsatz_def,
    symGaugeMom2_def]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hreal : q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2 * Real.sqrt 3) +
      γ / (4 * Real.sqrt 3) * (q.1 - Real.sqrt 6 * q.2.2) = γ / (4 * Real.sqrt 3) * q.1 := by
    rw [sqrt_six_eq]; field_simp [hs2, hs3]; ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hcomplex :
      ((q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2 * Real.sqrt 3) : ℝ) : ℂ) +
        ((γ / (4 * Real.sqrt 3) * (q.1 - Real.sqrt 6 * q.2.2) : ℝ) : ℂ) =
      ((γ / (4 * Real.sqrt 3) * q.1 : ℝ) : ℂ) := by exact_mod_cast hreal
  have hI : Complex.I * (Complex.I *
      ((-(q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2 * Real.sqrt 3)) : ℝ) : ℂ)) =
      ((q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2 * Real.sqrt 3) : ℝ) : ℂ) := by
    calc Complex.I * (Complex.I *
          ((-(q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2 * Real.sqrt 3)) : ℝ) : ℂ))
        = (Complex.I * Complex.I) *
            ((-(q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2 * Real.sqrt 3)) : ℝ) : ℂ) := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
  set E := Complex.exp (Complex.I *
    ((q.2.2 / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) :
      ℝ) : ℂ))
  calc Complex.I * (E * (Complex.I *
          ((-(q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2 * Real.sqrt 3)) : ℝ) : ℂ)) *
          φ (q.1, q.2.1) + E * partial2D2 φ (q.1, q.2.1)) +
        ((γ / (4 * Real.sqrt 3) * (q.1 - Real.sqrt 6 * q.2.2) : ℝ) : ℂ) * (E * φ (q.1, q.2.1))
      = E * φ (q.1, q.2.1) * (Complex.I * (Complex.I *
          ((-(q.2.2 / (2 * Real.sqrt 3) * (γ / Real.sqrt 2 * Real.sqrt 3)) : ℝ) : ℂ)) +
          ((γ / (4 * Real.sqrt 3) * (q.1 - Real.sqrt 6 * q.2.2) : ℝ) : ℂ)) +
          E * (Complex.I * partial2D2 φ (q.1, q.2.1)) := by ring
    _ = E * φ (q.1, q.2.1) * ((γ / (4 * Real.sqrt 3) * q.1 : ℝ) : ℂ) +
          E * (Complex.I * partial2D2 φ (q.1, q.2.1)) := by rw [hI, hcomplex]
    _ = -(E * (-Complex.I * partial2D2 φ (q.1, q.2.1) -
          ((γ / (4 * Real.sqrt 3) * q.1 : ℝ) : ℂ) * φ (q.1, q.2.1))) := by ring

private theorem opPiTilde3_ansatz (γ k : ℝ) (φ : ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    opPiTilde3 γ (threeParticleAnsatz γ k φ) q =
      ((k / Real.sqrt 3 - 2 * γ / Real.sqrt 6 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) *
        threeParticleAnsatz γ k φ q := by
  rw [opPiTilde3_def, partialQ3_ansatz]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hreal : 2 * (1 / (2 * Real.sqrt 3) *
      (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1))) -
      γ / Real.sqrt 6 * (q.1 + Real.sqrt 3 * q.2.1) =
      k / Real.sqrt 3 - 2 * γ / Real.sqrt 6 * (q.1 + Real.sqrt 3 * q.2.1) := by
    rw [sqrt_six_eq]; field_simp [hs2, hs3]; ring
  have hcomplex :
      2 * ((1 / (2 * Real.sqrt 3) *
        (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) : ℝ) : ℂ) -
        ((γ / Real.sqrt 6 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) =
      ((k / Real.sqrt 3 - 2 * γ / Real.sqrt 6 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) := by
    exact_mod_cast hreal
  have hI : -2 * Complex.I * (Complex.I * ((1 / (2 * Real.sqrt 3) *
        (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) : ℝ) : ℂ) *
        threeParticleAnsatz γ k φ q) =
      2 * ((1 / (2 * Real.sqrt 3) *
        (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) : ℝ) : ℂ) *
        threeParticleAnsatz γ k φ q := by
    calc -2 * Complex.I * (Complex.I * ((1 / (2 * Real.sqrt 3) *
          (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) : ℝ) : ℂ) *
          threeParticleAnsatz γ k φ q)
        = -(2 * ((1 / (2 * Real.sqrt 3) *
          (k - (γ / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) : ℝ) : ℂ) *
          threeParticleAnsatz γ k φ q) * (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [hI, ← sub_mul, hcomplex]

/-- **Reduction to 2D Effective Magnetic Hamiltonian (Eq. 18)**: Substituting the simultaneous
eigenfunction ansatz $\psi = \text{threeParticleAnsatz}\ \gamma\ k\ \phi$ into $\widehat{H}\psi$
yields $\widehat{H}\psi = e^{i\Theta}\left(\frac{a}{b}\phi - H_{\mathrm{eff}}\phi\right)$. -/
theorem quantumThreeParticleHam_ansatz (a b γ k : ℝ) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (Q₁ Q₂ Q₃ : ℝ) :
    quantumThreeParticleHam a b γ (threeParticleAnsatz γ k φ) (Q₁, Q₂, Q₃) =
      Complex.exp (Complex.I *
          ((Q₃ / (2 * Real.sqrt 3) * (k - (γ / Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂)) :
            ℝ) : ℂ)) *
        (((a / b : ℝ) : ℂ) * φ (Q₁, Q₂) - effectiveMagneticHam a b γ k φ (Q₁, Q₂)) := by
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by positivity)
  have h1 : opPiTilde1 γ (opPiTilde1 γ (threeParticleAnsatz γ k φ)) (Q₁, Q₂, Q₃) =
      threeParticleAnsatz γ k (symGaugeMom1 γ (symGaugeMom1 γ φ)) (Q₁, Q₂, Q₃) := by
    rw [show opPiTilde1 γ (threeParticleAnsatz γ k φ) = -threeParticleAnsatz γ k (symGaugeMom1 γ φ)
      from funext (opPiTilde1_ansatz γ k hφ1)]
    have hneg : opPiTilde1 γ (-threeParticleAnsatz γ k (symGaugeMom1 γ φ)) (Q₁, Q₂, Q₃) =
        -opPiTilde1 γ (threeParticleAnsatz γ k (symGaugeMom1 γ φ)) (Q₁, Q₂, Q₃) := by
      rw [opPiTilde1_def, opPiTilde1_def, partialQ1_def, partialQ1_def]
      have hderiv : deriv (fun x ↦ (-threeParticleAnsatz γ k (symGaugeMom1 γ φ)) (x, Q₂, Q₃)) Q₁ =
          -deriv (fun x ↦ threeParticleAnsatz γ k (symGaugeMom1 γ φ) (x, Q₂, Q₃)) Q₁ :=
        deriv.neg
      rw [hderiv]; simp only [Pi.neg_apply]; ring
    rw [hneg, opPiTilde1_ansatz γ k ((contDiff_symGaugeMom1 γ hφ).differentiable (by positivity))]
    ring
  have h2 : opPiTilde2 γ (opPiTilde2 γ (threeParticleAnsatz γ k φ)) (Q₁, Q₂, Q₃) =
      threeParticleAnsatz γ k (symGaugeMom2 γ (symGaugeMom2 γ φ)) (Q₁, Q₂, Q₃) := by
    rw [show opPiTilde2 γ (threeParticleAnsatz γ k φ) = -threeParticleAnsatz γ k (symGaugeMom2 γ φ)
      from funext (opPiTilde2_ansatz γ k hφ1)]
    have hneg : opPiTilde2 γ (-threeParticleAnsatz γ k (symGaugeMom2 γ φ)) (Q₁, Q₂, Q₃) =
        -opPiTilde2 γ (threeParticleAnsatz γ k (symGaugeMom2 γ φ)) (Q₁, Q₂, Q₃) := by
      rw [opPiTilde2_def, opPiTilde2_def, partialQ2_def, partialQ2_def]
      have hderiv : deriv (fun y ↦ (-threeParticleAnsatz γ k (symGaugeMom2 γ φ)) (Q₁, y, Q₃)) Q₂ =
          -deriv (fun y ↦ threeParticleAnsatz γ k (symGaugeMom2 γ φ) (Q₁, y, Q₃)) Q₂ :=
        deriv.neg
      rw [hderiv]; simp only [Pi.neg_apply]; ring
    rw [hneg, opPiTilde2_ansatz γ k ((contDiff_symGaugeMom2 γ hφ).differentiable (by positivity))]
    ring
  have h3 : opPiTilde3 γ (opPiTilde3 γ (threeParticleAnsatz γ k φ)) (Q₁, Q₂, Q₃) =
      ((k / Real.sqrt 3 - 2 * γ / Real.sqrt 6 * (Q₁ + Real.sqrt 3 * Q₂) : ℝ) : ℂ) ^ 2 *
        threeParticleAnsatz γ k φ (Q₁, Q₂, Q₃) := by
    rw [show opPiTilde3 γ (threeParticleAnsatz γ k φ) = fun q ↦
        ((k / Real.sqrt 3 - 2 * γ / Real.sqrt 6 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) *
          threeParticleAnsatz γ k φ q from funext (opPiTilde3_ansatz γ k φ),
      opPiTilde3_def, partialQ3_def]
    have hderiv : deriv (fun z ↦
        ((k / Real.sqrt 3 - 2 * γ / Real.sqrt 6 * (Q₁ + Real.sqrt 3 * Q₂) : ℝ) : ℂ) *
          threeParticleAnsatz γ k φ (Q₁, Q₂, z)) Q₃ =
        ((k / Real.sqrt 3 - 2 * γ / Real.sqrt 6 * (Q₁ + Real.sqrt 3 * Q₂) : ℝ) : ℂ) *
          partialQ3 (threeParticleAnsatz γ k φ) (Q₁, Q₂, Q₃) := by
      rw [partialQ3_def]; exact deriv_const_mul_field _
    rw [hderiv]
    have hinner :
        -2 * Complex.I *
          (((k / Real.sqrt 3 - 2 * γ / Real.sqrt 6 * (Q₁ + Real.sqrt 3 * Q₂) : ℝ) : ℂ) *
            partialQ3 (threeParticleAnsatz γ k φ) (Q₁, Q₂, Q₃)) -
          ((γ / Real.sqrt 6 * (Q₁ + Real.sqrt 3 * Q₂) : ℝ) : ℂ) *
            (((k / Real.sqrt 3 - 2 * γ / Real.sqrt 6 * (Q₁ + Real.sqrt 3 * Q₂) : ℝ) : ℂ) *
              threeParticleAnsatz γ k φ (Q₁, Q₂, Q₃)) =
        ((k / Real.sqrt 3 - 2 * γ / Real.sqrt 6 * (Q₁ + Real.sqrt 3 * Q₂) : ℝ) : ℂ) *
          opPiTilde3 γ (threeParticleAnsatz γ k φ) (Q₁, Q₂, Q₃) := by
      rw [opPiTilde3_def]; ring
    rw [hinner, opPiTilde3_ansatz]; ring
  rw [quantumThreeParticleHam_def, h1, h2, h3, effectiveMagneticHam_def,
    threeParticleAnsatz_def, threeParticleAnsatz_def, threeParticleAnsatz_def,
    effectivePotential2D_def]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hreal : (k / Real.sqrt 3 - 2 * γ / Real.sqrt 6 * (Q₁ + Real.sqrt 3 * Q₂)) ^ 2 / 4 =
      (γ ^ 2 / 6) * (Q₁ + Real.sqrt 3 * Q₂) ^ 2 -
        (γ * k / (3 * Real.sqrt 2)) * (Q₁ + Real.sqrt 3 * Q₂) + k ^ 2 / 12 := by
    have hsq3' : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
        _ = 3 * Real.sqrt 3 := by rw [hsq3]
    have hsq3_4 : Real.sqrt 3 ^ 4 = 9 := by
      calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = 9 := by rw [hsq3]; norm_num
    rw [sqrt_six_eq]; field_simp [hs2, hs3]; ring_nf; simp only [hsq2, hsq3, hsq3', hsq3_4]; ring
  have hcomplex :
      ((k / Real.sqrt 3 - 2 * γ / Real.sqrt 6 * (Q₁ + Real.sqrt 3 * Q₂) : ℝ) : ℂ) ^ 2 / 4 =
      ((γ ^ 2 / 6 * (Q₁ + Real.sqrt 3 * Q₂) ^ 2 -
        γ * k / (3 * Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂) + k ^ 2 / 12 : ℝ) : ℂ) := by
    exact_mod_cast hreal
  set E := Complex.exp (Complex.I * ((Q₃ / (2 * Real.sqrt 3) *
    (k - (γ / Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂)) : ℝ) : ℂ))
  have hsplit :
      ((-(γ ^ 2 / 6) * (Q₁ + Real.sqrt 3 * Q₂) ^ 2 +
        γ * k / (3 * Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂) - k ^ 2 / 12 +
        a / b * (Real.exp (-b * Real.sqrt 2 * Q₁) +
          Real.exp (b / Real.sqrt 2 * (Q₁ + Real.sqrt 3 * Q₂)) +
          Real.exp (b / Real.sqrt 2 * (Q₁ - Real.sqrt 3 * Q₂))) : ℝ) : ℂ) =
      -((γ ^ 2 / 6 * (Q₁ + Real.sqrt 3 * Q₂) ^ 2 -
        γ * k / (3 * Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂) + k ^ 2 / 12 : ℝ) : ℂ) +
        ((a / b * (Real.exp (-b * Real.sqrt 2 * Q₁) +
          Real.exp (b / Real.sqrt 2 * (Q₁ + Real.sqrt 3 * Q₂)) +
          Real.exp (b / Real.sqrt 2 * (Q₁ - Real.sqrt 3 * Q₂))) : ℝ) : ℂ) := by
    push_cast; ring
  have hpot :
      ((a / b * (Real.exp (-b * Real.sqrt 2 * Q₁) +
        Real.exp (b / Real.sqrt 2 * (Q₁ + Real.sqrt 3 * Q₂)) +
        Real.exp (b / Real.sqrt 2 * (Q₁ - Real.sqrt 3 * Q₂)) - 1) : ℝ) : ℂ) =
      ((a / b * (Real.exp (-b * Real.sqrt 2 * Q₁) +
        Real.exp (b / Real.sqrt 2 * (Q₁ + Real.sqrt 3 * Q₂)) +
        Real.exp (b / Real.sqrt 2 * (Q₁ - Real.sqrt 3 * Q₂))) : ℝ) : ℂ) - ((a / b : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsplit, hpot]
  have hterm3 : ((k / Real.sqrt 3 - 2 * γ / Real.sqrt 6 * (Q₁ + Real.sqrt 3 * Q₂) : ℝ) : ℂ) ^ 2 *
      (E * φ (Q₁, Q₂)) / 4 =
      ((γ ^ 2 / 6 * (Q₁ + Real.sqrt 3 * Q₂) ^ 2 -
        γ * k / (3 * Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂) + k ^ 2 / 12 : ℝ) : ℂ) *
      (E * φ (Q₁, Q₂)) := by
    calc _ = (((k / Real.sqrt 3 - 2 * γ / Real.sqrt 6 *
              (Q₁ + Real.sqrt 3 * Q₂) : ℝ) : ℂ) ^ 2 / 4) * (E * φ (Q₁, Q₂)) := by ring
      _ = _ := by rw [hcomplex]
  rw [hterm3]; ring

/-- **Eigenvalue Correspondence (`toda.tex:419`)**: Under the ansatz $\psi =
\text{threeParticleAnsatz}\ \gamma\ k\ \phi$, $\widehat{H}\psi = \epsilon\psi$ holds everywhere
if and only if $H_{\mathrm{eff}}\phi = E\phi$ holds everywhere with $E = -(\epsilon - a/b)$. -/
theorem quantumThreeParticleHam_eigen_iff (a b γ k E : ℝ) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) :
    (∀ q : ℝ × ℝ × ℝ, quantumThreeParticleHam a b γ (threeParticleAnsatz γ k φ) q =
        ((a / b - E : ℝ) : ℂ) * threeParticleAnsatz γ k φ q) ↔
      (∀ p : ℝ × ℝ, effectiveMagneticHam a b γ k φ p = (E : ℂ) * φ p) := by
  constructor
  · intro h p
    have hq := h (p.1, p.2, 0)
    rw [quantumThreeParticleHam_ansatz a b γ k hφ p.1 p.2 0, threeParticleAnsatz_def] at hq
    simp only [zero_div, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      Complex.ofReal_sub] at hq
    linear_combination -hq
  · intro h ⟨Q₁, Q₂, Q₃⟩
    rw [quantumThreeParticleHam_ansatz a b γ k hφ Q₁ Q₂ Q₃, h (Q₁, Q₂), threeParticleAnsatz_def]
    push_cast; ring

/-- Unitary gauge transformation $U_L(\gamma)\varphi(Q_1, Q_2) =
\exp\left(\frac{i\gamma}{4\sqrt{3}} Q_1 Q_2\right) \varphi(Q_1, Q_2)$ connecting the symmetric
gauge to the Landau gauge (Eq. 19). -/
def landauGaugeTransform (γ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) * φ p

/-- Definitional unfolding of `landauGaugeTransform`. -/
theorem landauGaugeTransform_def (γ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    landauGaugeTransform γ φ p =
      Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) * φ p := by
  dsimp [landauGaugeTransform]

/-- Landau-gauge kinetic momentum operator
$\Pi_{1,L} = P_1 + \frac{\gamma}{2\sqrt{3}} Q_2 = -i\partial_{Q_1} +
\frac{\gamma}{2\sqrt{3}} Q_2$ (Eq. 19). -/
def landauGaugeMom1 (γ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -Complex.I * partial2D1 φ p + ((γ / (2 * Real.sqrt 3) * p.2 : ℝ) : ℂ) * φ p

/-- Definitional unfolding of `landauGaugeMom1`. -/
theorem landauGaugeMom1_def (γ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    landauGaugeMom1 γ φ p =
      -Complex.I * partial2D1 φ p + ((γ / (2 * Real.sqrt 3) * p.2 : ℝ) : ℂ) * φ p := by
  dsimp [landauGaugeMom1]

/-- Effective 2D magnetic Hamiltonian $H_L$ in the Landau gauge (Eq. 19). -/
def landauMagneticHam (a b γ k : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  landauGaugeMom1 γ (landauGaugeMom1 γ φ) p / 2 +
    (-Complex.I * partial2D2 (fun r ↦ -Complex.I * partial2D2 φ r) p) / 2 +
    ((effectivePotential2D a b γ k p.1 p.2 : ℝ) : ℂ) * φ p

/-- Definitional unfolding of `landauMagneticHam`. -/
theorem landauMagneticHam_def (a b γ k : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    landauMagneticHam a b γ k φ p =
      landauGaugeMom1 γ (landauGaugeMom1 γ φ) p / 2 +
        (-Complex.I * partial2D2 (fun r ↦ -Complex.I * partial2D2 φ r) p) / 2 +
        ((effectivePotential2D a b γ k p.1 p.2 : ℝ) : ℂ) * φ p := by
  dsimp [landauMagneticHam]

private theorem contDiff_landauGaugeMom1 (γ : ℝ) {m : ℕ} {φ : ℝ × ℝ → ℂ}
    (hφ : ContDiff ℝ (m + 1) φ) :
    ContDiff ℝ m (landauGaugeMom1 γ φ) := by
  have heq : landauGaugeMom1 γ φ = fun p ↦
      -Complex.I * partial2D1 φ p + Complex.ofRealCLM (γ / (2 * Real.sqrt 3) * p.2) * φ p :=
    funext fun _ ↦ rfl
  rw [heq]
  refine (contDiff_const.mul (contDiff_partial2D1 hφ)).add (ContDiff.mul ?_ (hφ.of_le (by simp)))
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)

private theorem symGaugeMom1_landau (γ : ℝ) {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ)
    (p : ℝ × ℝ) :
    symGaugeMom1 γ (landauGaugeTransform γ φ) p =
      landauGaugeTransform γ (landauGaugeMom1 γ φ) p := by
  have hr : HasDerivAt (fun x ↦ γ / (4 * Real.sqrt 3) * x * p.2)
      (γ / (4 * Real.sqrt 3) * p.2) p.1 :=
    (((hasDerivAt_id p.1).const_mul (γ / (4 * Real.sqrt 3))).mul_const p.2).congr_deriv (by ring)
  have hphase := hr.ofReal_comp.const_mul Complex.I
  have hφ_x : HasDerivAt (fun x ↦ φ (x, p.2)) (partial2D1 φ p) p.1 := by
    simpa using hasDerivAt_partial2D1 hφ p
  have hd : HasDerivAt (fun x ↦ landauGaugeTransform γ φ (x, p.2))
      ((Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
        (Complex.I * ((γ / (4 * Real.sqrt 3) * p.2 : ℝ) : ℂ))) * φ p +
        Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
          partial2D1 φ p) p.1 := by
    dsimp only [landauGaugeTransform]
    exact ((Complex.hasDerivAt_exp _).comp p.1 hphase).mul hφ_x
  rw [symGaugeMom1_def, partial2D1_def, hd.deriv,
    landauGaugeTransform_def, landauGaugeTransform_def, landauGaugeMom1_def]
  have htwice : ((γ / (2 * Real.sqrt 3) * p.2 : ℝ) : ℂ) =
      2 * ((γ / (4 * Real.sqrt 3) * p.2 : ℝ) : ℂ) := by push_cast; ring
  have hI : -Complex.I * (Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
      (Complex.I * ((γ / (4 * Real.sqrt 3) * p.2 : ℝ) : ℂ)) * φ p) =
      Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
        ((γ / (4 * Real.sqrt 3) * p.2 : ℝ) : ℂ) * φ p := by
    calc _ = -(Complex.I * Complex.I) *
          (Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
            ((γ / (4 * Real.sqrt 3) * p.2 : ℝ) : ℂ) * φ p) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  calc -Complex.I * (Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
          (Complex.I * ((γ / (4 * Real.sqrt 3) * p.2 : ℝ) : ℂ)) * φ p +
          Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
            partial2D1 φ p) +
        ((γ / (4 * Real.sqrt 3) * p.2 : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) * φ p)
      = -Complex.I * (Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
          (Complex.I * ((γ / (4 * Real.sqrt 3) * p.2 : ℝ) : ℂ)) * φ p) +
          Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
            (-Complex.I * partial2D1 φ p + ((γ / (4 * Real.sqrt 3) * p.2 : ℝ) : ℂ) * φ p) := by
        ring
    _ = Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
          (-Complex.I * partial2D1 φ p +
            2 * ((γ / (4 * Real.sqrt 3) * p.2 : ℝ) : ℂ) * φ p) := by rw [hI]; ring
    _ = _ := by rw [htwice]

private theorem symGaugeMom2_landau (γ : ℝ) {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ)
    (p : ℝ × ℝ) :
    symGaugeMom2 γ (landauGaugeTransform γ φ) p =
      landauGaugeTransform γ (fun r ↦ -Complex.I * partial2D2 φ r) p := by
  have hr : HasDerivAt (fun y ↦ γ / (4 * Real.sqrt 3) * p.1 * y)
      (γ / (4 * Real.sqrt 3) * p.1) p.2 :=
    ((hasDerivAt_id p.2).const_mul (γ / (4 * Real.sqrt 3) * p.1)).congr_deriv (by ring)
  have hphase := hr.ofReal_comp.const_mul Complex.I
  have hφ_y : HasDerivAt (fun y ↦ φ (p.1, y)) (partial2D2 φ p) p.2 := by
    simpa using hasDerivAt_partial2D2 hφ p
  have hd : HasDerivAt (fun y ↦ landauGaugeTransform γ φ (p.1, y))
      ((Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
        (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 : ℝ) : ℂ))) * φ p +
        Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
          partial2D2 φ p) p.2 := by
    dsimp only [landauGaugeTransform]
    exact ((Complex.hasDerivAt_exp _).comp p.2 hphase).mul hφ_y
  rw [symGaugeMom2_def, partial2D2_def, hd.deriv,
    landauGaugeTransform_def, landauGaugeTransform_def]
  have hI : -Complex.I * (Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
      (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 : ℝ) : ℂ)) * φ p) =
      Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
        ((γ / (4 * Real.sqrt 3) * p.1 : ℝ) : ℂ) * φ p := by
    calc _ = -(Complex.I * Complex.I) *
          (Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
            ((γ / (4 * Real.sqrt 3) * p.1 : ℝ) : ℂ) * φ p) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  calc -Complex.I * (Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
          (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 : ℝ) : ℂ)) * φ p +
          Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
            partial2D2 φ p) -
        ((γ / (4 * Real.sqrt 3) * p.1 : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) * φ p)
      = -Complex.I * (Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
          (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 : ℝ) : ℂ)) * φ p) -
          ((γ / (4 * Real.sqrt 3) * p.1 : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) * φ p) +
          Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
            (-Complex.I * partial2D2 φ p) := by ring
    _ = _ := by rw [hI]; ring

/-- **Landau Gauge Unitary Equivalence (Eq. 19)**: Conjugating the symmetric-gauge effective
Hamiltonian $H_{\mathrm{eff}}$ by $\exp\left(\frac{i\gamma}{4\sqrt{3}} Q_1 Q_2\right)$ yields
the Landau-gauge Hamiltonian $H_L$ with uniform perpendicular magnetic field
$B = -\frac{\gamma}{2\sqrt{3}}$. -/
theorem landau_gauge_equivalence (a b γ k : ℝ) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (p : ℝ × ℝ) :
    landauGaugeTransform (-γ) (effectiveMagneticHam a b γ k (landauGaugeTransform γ φ)) p =
      landauMagneticHam a b γ k φ p := by
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by positivity)
  have h1 : symGaugeMom1 γ (symGaugeMom1 γ (landauGaugeTransform γ φ)) p =
      landauGaugeTransform γ (landauGaugeMom1 γ (landauGaugeMom1 γ φ)) p := by
    rw [show symGaugeMom1 γ (landauGaugeTransform γ φ) =
        landauGaugeTransform γ (landauGaugeMom1 γ φ) from
      funext (symGaugeMom1_landau γ hφ1)]
    exact symGaugeMom1_landau γ ((contDiff_landauGaugeMom1 γ hφ).differentiable (by positivity)) p
  have h2 : symGaugeMom2 γ (symGaugeMom2 γ (landauGaugeTransform γ φ)) p =
      landauGaugeTransform γ
        (fun r ↦ -Complex.I * partial2D2 (fun s ↦ -Complex.I * partial2D2 φ s) r) p := by
    rw [show symGaugeMom2 γ (landauGaugeTransform γ φ) =
        landauGaugeTransform γ (fun r ↦ -Complex.I * partial2D2 φ r) from
      funext (symGaugeMom2_landau γ hφ1)]
    exact symGaugeMom2_landau γ
      ((contDiff_const.mul (contDiff_partial2D2 hφ)).differentiable (by positivity)) p
  rw [landauGaugeTransform_def, effectiveMagneticHam_def, h1, h2,
    landauGaugeTransform_def, landauGaugeTransform_def, landauGaugeTransform_def,
    landauMagneticHam_def]
  have hexp_inv :
      Complex.exp (Complex.I * ((-γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have hzero : Complex.I * ((-γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ) +
        Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [hzero, Complex.exp_zero]
  set E_neg := Complex.exp (Complex.I * ((-γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ))
  set E_pos := Complex.exp (Complex.I * ((γ / (4 * Real.sqrt 3) * p.1 * p.2 : ℝ) : ℂ))
  calc E_neg * (E_pos * landauGaugeMom1 γ (landauGaugeMom1 γ φ) p / 2 +
          E_pos * (-Complex.I * partial2D2 (fun r ↦ -Complex.I * partial2D2 φ r) p) / 2 +
          ((effectivePotential2D a b γ k p.1 p.2 : ℝ) : ℂ) * (E_pos * φ p))
      = (E_neg * E_pos) * (landauGaugeMom1 γ (landauGaugeMom1 γ φ) p / 2 +
          (-Complex.I * partial2D2 (fun r ↦ -Complex.I * partial2D2 φ r) p) / 2 +
          ((effectivePotential2D a b γ k p.1 p.2 : ℝ) : ℂ) * φ p) := by ring
    _ = _ := by rw [hexp_inv, one_mul]

/-- **Lower Boundedness of Effective Potential (`toda.tex:454`)**: Whenever $a / b > 0$ and
$b \ne 0$, the three Toda exponential terms dominate the anisotropic harmonic confinement in
all directions of the $(Q_1, Q_2)$ plane, so $V_{\mathrm{eff}}$ is bounded below. -/
theorem effectivePotential2D_bddBelow (a b γ k : ℝ) (hab : 0 < a / b) (hb : b ≠ 0) :
    BddBelow (Set.range fun p : ℝ × ℝ ↦ effectivePotential2D a b γ k p.1 p.2) := by
  let c : ℝ := a / b
  let C : ℝ := 8 * γ ^ 2 / b ^ 2
  have hc : 0 < c := hab
  have hC : 0 ≤ C := by positivity
  refine ⟨-C * (27 * C / c) ^ 2 - k ^ 2 / 6, ?_⟩
  rintro _ ⟨⟨Q₁, Q₂⟩, rfl⟩
  dsimp only
  rw [effectivePotential2D_def]
  let l₁ : ℝ := -b * Real.sqrt 2 * Q₁
  let l₂ : ℝ := (b / Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂)
  let l₃ : ℝ := (b / Real.sqrt 2) * (Q₁ - Real.sqrt 3 * Q₂)
  let M : ℝ := max l₁ (max l₂ l₃)
  have h1 : l₁ ≤ M := le_max_left _ _
  have h2 : l₂ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : l₃ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsum_l : l₁ + l₂ + l₃ = 0 := by
    dsimp only [l₁, l₂, l₃]; field_simp [hs2]; rw [hsq2]; ring
  have hM_nonneg : 0 ≤ M := by linarith
  have hl1_sq : l₁ ^ 2 ≤ 4 * M ^ 2 := by nlinarith
  have hl2_sq : l₂ ^ 2 ≤ 4 * M ^ 2 := by nlinarith
  have hl3_sq : l₃ ^ 2 ≤ 4 * M ^ 2 := by nlinarith
  have hsum_sq : l₁ ^ 2 + l₂ ^ 2 + l₃ ^ 2 = 3 * b ^ 2 * (Q₁ ^ 2 + Q₂ ^ 2) := by
    dsimp only [l₁, l₂, l₃]
    have h4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith [hsq2]
    field_simp [hs2]; ring_nf; simp only [hsq2, h4, hsq3]; ring
  have hQ_sq : b ^ 2 * (Q₁ ^ 2 + Q₂ ^ 2) ≤ 4 * M ^ 2 := by linarith
  have hquad_bound :
      -(γ ^ 2 / 6) * (Q₁ + Real.sqrt 3 * Q₂) ^ 2 +
        (γ * k / (3 * Real.sqrt 2)) * (Q₁ + Real.sqrt 3 * Q₂) - k ^ 2 / 12 ≥
      -C * M ^ 2 - k ^ 2 / 6 := by
    have hcs : (Q₁ + Real.sqrt 3 * Q₂) ^ 2 ≤ 4 * (Q₁ ^ 2 + Q₂ ^ 2) := by
      nlinarith [sq_nonneg (Real.sqrt 3 * Q₁ - Q₂), hsq3]
    have hC_rel : 2 * γ ^ 2 * (Q₁ ^ 2 + Q₂ ^ 2) ≤ C * M ^ 2 := by
      dsimp only [C]
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_ne_zero hb)]
      nlinarith [sq_nonneg γ]
    have hcross : -(γ * k / (3 * Real.sqrt 2)) * (Q₁ + Real.sqrt 3 * Q₂) ≤
        (γ ^ 2 / 6) * (Q₁ + Real.sqrt 3 * Q₂) ^ 2 + k ^ 2 / 12 := by
      have hdiv : 0 ≤ (γ * (Q₁ + Real.sqrt 3 * Q₂) * Real.sqrt 2 + k) ^ 2 / 12 := by positivity
      have heq : (γ * (Q₁ + Real.sqrt 3 * Q₂) * Real.sqrt 2 + k) ^ 2 / 12 =
          (γ ^ 2 / 6) * (Q₁ + Real.sqrt 3 * Q₂) ^ 2 +
            (γ * k / (3 * Real.sqrt 2)) * (Q₁ + Real.sqrt 3 * Q₂) + k ^ 2 / 12 := by
        have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
          calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
            _ = _ := by rw [hsq2]
        field_simp [hs2]; ring_nf; rw [hsq2, h3]; ring
      linarith
    nlinarith [sq_nonneg γ]
  have hexp_ge : Real.exp M ≤ Real.exp l₁ + Real.exp l₂ + Real.exp l₃ := by
    have hpos1 := Real.exp_pos l₁
    have hpos2 := Real.exp_pos l₂
    have hpos3 := Real.exp_pos l₃
    rcases le_total l₂ l₃ with h23 | h32
    · rcases le_total l₁ l₃ with h13 | h31
      · rw [show M = l₃ by simp [M, max_eq_right h23, max_eq_right h13]]; linarith
      · rw [show M = l₁ by simp [M, max_eq_right h23, max_eq_left h31]]; linarith
    · rcases le_total l₁ l₂ with h12 | h21
      · rw [show M = l₂ by simp [M, max_eq_left h32, max_eq_right h12]]; linarith
      · rw [show M = l₁ by simp [M, max_eq_left h32, max_eq_left h21]]; linarith
  have hexp_cube : M ^ 3 / 27 ≤ Real.exp M := by
    have h1' : M / 3 + 1 ≤ Real.exp (M / 3) := Real.add_one_le_exp (M / 3)
    have h0 : 0 ≤ M / 3 := by linarith
    have hpow : (M / 3) ^ 3 ≤ Real.exp (M / 3) ^ 3 := by gcongr; linarith
    rw [← Real.exp_nat_mul, show (3 : ℕ) * (M / 3) = M by push_cast; ring] at hpow
    linarith [show (M / 3) ^ 3 = M ^ 3 / 27 by ring]
  have hpoly : -C * (27 * C / c) ^ 2 ≤ c * (M ^ 3 / 27) - C * M ^ 2 := by
    by_cases hM_large : 27 * C / c ≤ M
    · rw [div_le_iff₀ hc] at hM_large
      have hpos : 0 ≤ M ^ 2 * (c * M - 27 * C) := mul_nonneg (sq_nonneg M) (by linarith)
      have hpos2 : 0 ≤ C * (27 * C / c) ^ 2 := mul_nonneg hC (sq_nonneg _)
      linarith
    · push Not at hM_large
      have hM_le : M ^ 2 ≤ (27 * C / c) ^ 2 := by nlinarith
      have hpos : 0 ≤ c * (M ^ 3 / 27) := by positivity
      nlinarith
  have hcomb : c * (M ^ 3 / 27) ≤
      (a / b) * (Real.exp (-b * Real.sqrt 2 * Q₁) +
        Real.exp ((b / Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂)) +
        Real.exp ((b / Real.sqrt 2) * (Q₁ - Real.sqrt 3 * Q₂))) :=
    le_trans (mul_le_mul_of_nonneg_left hexp_cube (le_of_lt hc))
      (mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hc))
  linarith

/-- Literal completed-square formula printed in `toda.tex:432-437` with $+k/(\sqrt{2}\gamma)$
instead of $-k/(\sqrt{2}\gamma)$. -/
def paperLiteralEffectivePotential2D (a b γ k Q₁ Q₂ : ℝ) : ℝ :=
  -(γ ^ 2 / 6) * (Q₁ + Real.sqrt 3 * Q₂ + k / (Real.sqrt 2 * γ)) ^ 2 +
    (a / b) * (Real.exp (-b * Real.sqrt 2 * Q₁) +
      Real.exp ((b / Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂)) +
      Real.exp ((b / Real.sqrt 2) * (Q₁ - Real.sqrt 3 * Q₂)))

/-- Concrete counterexample showing that the $+k/(\sqrt{2}\gamma)$ sign printed in Eq. (18) of
`toda.tex:432-437` disagrees with the true reduced effective potential `effectivePotential2D`
arising from Eq. (17) (evaluated at $a = 1, b = 1, \gamma = 1, k = 1, Q_1 = 1, Q_2 = 0$). -/
theorem effectivePotential2D_eq18_sign_erratum_counterexample :
    paperLiteralEffectivePotential2D 1 1 1 1 1 0 ≠ effectivePotential2D 1 1 1 1 1 0 := by
  rw [paperLiteralEffectivePotential2D,
    effectivePotential2D_eq_completed_square 1 1 1 1 1 0 (by norm_num)]
  intro h
  have hs2 : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  ring_nf at h
  linarith

end Papers.arxiv_2310_20217

end
