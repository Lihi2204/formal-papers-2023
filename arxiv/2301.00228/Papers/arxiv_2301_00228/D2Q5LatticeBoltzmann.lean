module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Schlüter, Henning Müller, Sikang Yan, Erik Faust, Ralf Müller, "A Lattice Boltzmann
Method for Elastic Solids Under Plane Strain Deformation", arXiv:2301.00228 (v1),
https://arxiv.org/abs/2301.00228v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_00228.Defs

/-!
# D2Q5 Lattice Boltzmann Scheme for Coupled Dilatational and Rotational Wave Equations

Formalization of the Chopard–Luthi–Marconi D2Q5 Lattice Boltzmann Method (LBM) and coupled
two-wave-speed parameterization for plane strain elastodynamics from Section 3
(`templateArxiv.tex:201-276`) and Section 4 (`templateArxiv.tex:518`) of Schlüter, Müller, Yan,
Faust, and Müller (`arXiv:2301.00228v1`), bridging core D2Q5 lattice, equilibrium, BGK collision,
and discrete wave-equation identities from `NumericalAnalysis.LatticeBoltzmann` (`D2Q5Wave`) and
proving the coupled wave-speed, admissibility, CFL stability, and benchmark parameter theorems.
-/

public section

namespace Papers.arxiv_2301_00228

open PaperLib.NumericalAnalysis.LatticeBoltzmann InnerProductSpace

/-! ### 1. D2Q5 Lattice Directions, Velocities, and Moment Identities -/

section D2Q5Geometry

/-- The opposite-direction map `d2q5Opp` is an involution. -/
@[grind =]
theorem d2q5Opp_d2q5Opp (α : D2Q5Dir) : d2q5Opp (d2q5Opp α) = α :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.d2q5Opp_d2q5Opp α

/-- Opposite direction negates the integer lattice shift. -/
@[grind =]
theorem d2q5Shift_opp (α : D2Q5Dir) :
    d2q5Shift (d2q5Opp α) = (-(d2q5Shift α).1, -(d2q5Shift α).2) :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.d2q5Shift_opp α

/-- Definitional unfolding of `d2q5Vel`. -/
theorem d2q5Vel_def (c : ℝ) (α : D2Q5Dir) :
    d2q5Vel c α = WithLp.toLp 2 ![c * ((d2q5Shift α).1 : ℝ), c * ((d2q5Shift α).2 : ℝ)] :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.d2q5Vel_def c α

/-- Coordinate evaluation of `d2q5Vel c α` in the $x$-direction (`0`). -/
@[simp, grind =]
theorem d2q5Vel_zero_coord (c : ℝ) (α : D2Q5Dir) :
    d2q5Vel c α 0 = c * ((d2q5Shift α).1 : ℝ) :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.d2q5Vel_zero_coord c α

/-- Coordinate evaluation of `d2q5Vel c α` in the $y$-direction (`1`). -/
@[simp, grind =]
theorem d2q5Vel_one_coord (c : ℝ) (α : D2Q5Dir) :
    d2q5Vel c α 1 = c * ((d2q5Shift α).2 : ℝ) :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.d2q5Vel_one_coord c α

/-- Opposite direction negates the physical velocity vector. -/
@[grind =]
theorem d2q5Vel_opp (c : ℝ) (α : D2Q5Dir) : d2q5Vel c (d2q5Opp α) = -d2q5Vel c α :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.d2q5Vel_opp c α

/-- Explicit inner product of `d2q5Vel c α` with any planar vector `v`. -/
theorem inner_d2q5Vel (c : ℝ) (α : D2Q5Dir) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪d2q5Vel c α, v⟫_ℝ =
      c * ((d2q5Shift α).1 : ℝ) * v 0 + c * ((d2q5Shift α).2 : ℝ) * v 1 :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.inner_d2q5Vel c α v

/-- First-moment symmetry: the sum of all five D2Q5 velocity vectors vanishes. -/
theorem sum_d2q5Vel (c : ℝ) : ∑ α : D2Q5Dir, d2q5Vel c α = 0 :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_d2q5Vel c

/-- Sum of `⟪d2q5Vel c α, v⟫` over all five D2Q5 directions vanishes. -/
theorem sum_inner_d2q5Vel (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ∑ α : D2Q5Dir, ⟪d2q5Vel c α, v⟫_ℝ = 0 :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_inner_d2q5Vel c v

/-- Second-moment isotropy $\sum_{\alpha=0}^4 c^\alpha_i c^\alpha_j = 2 c^2 \delta_{ij}$. -/
theorem sum_d2q5Vel_mul_d2q5Vel (c : ℝ) (i j : Fin 2) :
    ∑ α : D2Q5Dir, d2q5Vel c α i * d2q5Vel c α j =
      if i = j then 2 * c ^ 2 else 0 :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_d2q5Vel_mul_d2q5Vel c i j

/-- Vector-valued second-moment isotropy:
$\sum_{\alpha=0}^4 \langle \mathbf{c}^\alpha, \mathbf{v}\rangle \, \mathbf{c}^\alpha
= 2 c^2 \mathbf{v}$. -/
theorem sum_inner_d2q5Vel_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ∑ α : D2Q5Dir, ⟪d2q5Vel c α, v⟫_ℝ • d2q5Vel c α = (2 * c ^ 2) • v :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_inner_d2q5Vel_smul c v

end D2Q5Geometry

/-! ### 2. Macroscopic Moments, Equilibrium Distribution, and Admissibility -/

section EquilibriumAndBGK

/-- Definitional unfolding of `macroMoment`. -/
theorem macroMoment_def (f : D2Q5Dir → ℝ) :
    macroMoment f = ∑ α : D2Q5Dir, f α := rfl

/-- Explicit $x$-component of `macroFlux`: $J_x = c (f^1 - f^3)$. -/
@[simp, grind =]
theorem macroFlux_zero_coord (c : ℝ) (f : D2Q5Dir → ℝ) :
    macroFlux c f 0 = c * (f 1 - f 3) :=
  macroVelocity_d2q5WaveStencil_zero 0 0 c f

/-- Explicit $y$-component of `macroFlux`: $J_y = c (f^2 - f^4)$. -/
@[simp, grind =]
theorem macroFlux_one_coord (c : ℝ) (f : D2Q5Dir → ℝ) :
    macroFlux c f 1 = c * (f 2 - f 4) :=
  macroVelocity_d2q5WaveStencil_one 0 0 c f

/-- Definitional unfolding of `macroFlux`. -/
theorem macroFlux_def (c : ℝ) (f : D2Q5Dir → ℝ) :
    macroFlux c f = ∑ α : D2Q5Dir, f α • d2q5Vel c α := by
  ext i
  fin_cases i <;>
    simp [macroFlux_zero_coord, macroFlux_one_coord, Fin.sum_univ_five, d2q5Shift_def] <;>
    ring

private lemma macroFlux_eq_macroVelocity_stencil (a₀ a c : ℝ) (f : D2Q5Dir → ℝ) :
    macroFlux c f = macroVelocity (d2q5WaveStencil a₀ a c) f := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_five, d2q5Shift_def] <;> ring

/-- Definitional unfolding of `eqDist`. -/
theorem eqDist_def (a₀ a b c u : ℝ) (J : EuclideanSpace ℝ (Fin 2)) (α : D2Q5Dir) :
    eqDist a₀ a b c u J α =
      if α = 0 then a₀ * u else a * u + b * (⟪d2q5Vel c α, J⟫_ℝ / (2 * c ^ 2)) :=
  waveEqDist_def a₀ a b c u J α

/-- Evaluation of `eqDist` at the rest direction `α = 0`. -/
@[grind =]
theorem eqDist_zero (a₀ a b c u : ℝ) (J : EuclideanSpace ℝ (Fin 2)) :
    eqDist a₀ a b c u J 0 = a₀ * u :=
  waveEqDist_zero a₀ a b c u J

/-- Evaluation of `eqDist` at a moving direction `α ≠ 0`. -/
theorem eqDist_of_ne_zero {α : D2Q5Dir} (hα : α ≠ 0) (a₀ a b c u : ℝ)
    (J : EuclideanSpace ℝ (Fin 2)) :
    eqDist a₀ a b c u J α = a * u + b * (⟪d2q5Vel c α, J⟫_ℝ / (2 * c ^ 2)) :=
  waveEqDist_of_ne_zero hα a₀ a b c u J

/-- Definitional unfolding of `eqDistOf`. -/
theorem eqDistOf_def (a₀ a b c : ℝ) (f : D2Q5Dir → ℝ) :
    eqDistOf a₀ a b c f = eqDist a₀ a b c (macroMoment f) (macroFlux c f) := by
  change waveEqDistOf a₀ a b c f = _
  rw [waveEqDistOf_def, macroFlux_eq_macroVelocity_stencil a₀ a c f]

/-- Exact zeroth moment of `eqDist`: $\sum_\alpha f^{\mathrm{eq},\alpha} = (a_0 + 4a) u$. -/
theorem macroMoment_eqDist (a₀ a b c u : ℝ) (J : EuclideanSpace ℝ (Fin 2)) :
    macroMoment (eqDist a₀ a b c u J) = (a₀ + 4 * a) * u :=
  macroDensity_waveEqDist a₀ a b c u J

/-- Macroscopic scalar conservation holds for all $(u, \mathbf{J})$ iff $a_0 + 4a = 1$. -/
theorem macroMoment_eqDist_forall_iff (a₀ a b c : ℝ) :
    (∀ u J, macroMoment (eqDist a₀ a b c u J) = u) ↔ a₀ + 4 * a = 1 :=
  macroDensity_waveEqDist_forall_iff a₀ a b c

/-- Exact first moment of `eqDist` for $c \ne 0$:
$\sum_\alpha \mathbf{c}^\alpha f^{\mathrm{eq},\alpha} = b \, \mathbf{J}$. -/
theorem macroFlux_eqDist {c : ℝ} (hc : c ≠ 0) (a₀ a b u : ℝ) (J : EuclideanSpace ℝ (Fin 2)) :
    macroFlux c (eqDist a₀ a b c u J) = b • J := by
  rw [macroFlux_eq_macroVelocity_stencil a₀ a c]
  exact macroVelocity_waveEqDist a₀ a b hc u J

/-- Macroscopic flux conservation holds for all $(u, \mathbf{J})$ ($c \ne 0$) iff $b = 1$. -/
theorem macroFlux_eqDist_forall_iff {c : ℝ} (hc : c ≠ 0) (a₀ a b : ℝ) :
    (∀ u J, macroFlux c (eqDist a₀ a b c u J) = J) ↔ b = 1 := by
  simp_rw [macroFlux_eq_macroVelocity_stencil a₀ a c]
  exact macroVelocity_waveEqDist_forall_iff a₀ a b hc

/-- Exact second moment tensor
$\sum_\alpha c^\alpha_i c^\alpha_j f^{\mathrm{eq},\alpha}(u, \mathbf{J}) =
  2 a c^2 u \delta_{ij}$. -/
theorem secondMoment_eqDist (a₀ a b c u : ℝ) (J : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    ∑ α : D2Q5Dir, d2q5Vel c α i * d2q5Vel c α j * eqDist a₀ a b c u J α =
      if i = j then 2 * a * c ^ 2 * u else 0 :=
  secondMoment_waveEqDist a₀ a b c u J i j

/-- Characterization of `IsAdmissibleD2Q5Params` as a conjunction of its four conditions. -/
theorem isAdmissibleD2Q5Params_iff (a₀ a b : ℝ) :
    IsAdmissibleD2Q5Params a₀ a b ↔ b = 1 ∧ a₀ + 4 * a = 1 ∧ 0 ≤ a₀ ∧ 0 ≤ a :=
  isWaveEqAdmissible_iff a₀ a b

/-- Under `IsAdmissibleD2Q5Params`, the rest weight satisfies $0 \le a_0$. -/
theorem IsAdmissibleD2Q5Params.a₀_nonneg {a₀ a b : ℝ} (h : IsAdmissibleD2Q5Params a₀ a b) :
    0 ≤ a₀ :=
  IsWaveEqAdmissible.a₀_nonneg h

/-- Under `IsAdmissibleD2Q5Params`, the moving weight satisfies $a \le 1/4$. -/
theorem IsAdmissibleD2Q5Params.a_le_quarter {a₀ a b : ℝ} (h : IsAdmissibleD2Q5Params a₀ a b) :
    a ≤ (1 : ℝ) / 4 :=
  IsWaveEqAdmissible.a_le_quarter h

/-- Under `IsAdmissibleD2Q5Params`, the rest weight satisfies $a_0 = 1 - 4 a$. -/
theorem IsAdmissibleD2Q5Params.a₀_eq_one_sub_four_mul {a₀ a b : ℝ}
    (h : IsAdmissibleD2Q5Params a₀ a b) : a₀ = 1 - 4 * a :=
  IsWaveEqAdmissible.a₀_eq_one_sub_four_mul h

/-- Definitional unfolding of `bgkCollision`. -/
theorem bgkCollision_def (dt tau a₀ a b c : ℝ) (f : D2Q5Dir → ℝ) (α : D2Q5Dir) :
    bgkCollision dt tau a₀ a b c f α = f α - (dt / tau) * (f α - eqDistOf a₀ a b c f α) :=
  waveBgkCollision_def dt tau a₀ a b c f α

/-- At $\tau = \Delta t / 2$ ($\Delta t \ne 0$), BGK collision reduces to
$2 f^{\mathrm{eq},\alpha} - f^\alpha$. -/
theorem bgkCollision_chopard {dt : ℝ} (hdt : dt ≠ 0) (a₀ a b c : ℝ) (f : D2Q5Dir → ℝ)
    (α : D2Q5Dir) :
    bgkCollision dt (dt / 2) a₀ a b c f α = 2 * eqDistOf a₀ a b c f α - f α :=
  waveBgkCollision_chopard hdt a₀ a b c f α

/-- BGK collision conserves the macroscopic scalar moment whenever $a_0 + 4 a = 1$. -/
theorem macroMoment_bgkCollision {a₀ a : ℝ} (hsum : a₀ + 4 * a = 1) (dt tau b c : ℝ)
    (f : D2Q5Dir → ℝ) :
    macroMoment (bgkCollision dt tau a₀ a b c f) = macroMoment f := by
  rw [macroMoment_def]
  simp only [bgkCollision_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change macroMoment f - (dt / tau) * (macroMoment f - macroMoment (eqDistOf a₀ a b c f)) = _
  rw [eqDistOf_def, macroMoment_eqDist, hsum, one_mul, sub_self, mul_zero, sub_zero]

/-- BGK collision conserves the macroscopic flux whenever $b = 1$ and $c \ne 0$. -/
theorem macroFlux_bgkCollision {c : ℝ} (hc : c ≠ 0) (dt tau a₀ a : ℝ) (f : D2Q5Dir → ℝ) :
    macroFlux c (bgkCollision dt tau a₀ a 1 c f) = macroFlux c f := by
  have heq : macroFlux c (eqDistOf a₀ a 1 c f) = macroFlux c f := by
    rw [eqDistOf_def, macroFlux_eqDist hc, one_smul]
  ext i
  have hi : (∑ α : D2Q5Dir, eqDistOf a₀ a 1 c f α • d2q5Vel c α) i =
      (∑ α : D2Q5Dir, f α • d2q5Vel c α) i := by
    simpa only [macroFlux_def] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) heq
  simp only [macroFlux_def, bgkCollision_def, Fin.sum_univ_five, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hi ⊢
  linear_combination (dt / tau) * hi

/-- Closed-form evaluation of `eqDistOf` for $b = 1$, $c \ne 0$, and $\alpha \ne 0$. -/
theorem eqDistOf_of_ne_zero {c : ℝ} (hc : c ≠ 0) {α : D2Q5Dir} (hα : α ≠ 0) (a₀ a : ℝ)
    (f : D2Q5Dir → ℝ) :
    eqDistOf a₀ a 1 c f α = a * macroMoment f + (f α - f (d2q5Opp α)) / 2 := by
  simpa using waveEqDistOf_of_ne_zero hα a₀ a 1 hc f

/-- At $\tau = \Delta t / 2$ with $b = 1$, $c \ne 0$, and $\alpha \ne 0$,
$f^{\star,\alpha} = 2 a u - f^{\bar\alpha}$. -/
theorem bgkCollision_chopard_of_ne_zero {dt c : ℝ} (hdt : dt ≠ 0) (hc : c ≠ 0)
    {α : D2Q5Dir} (hα : α ≠ 0) (a₀ a : ℝ) (f : D2Q5Dir → ℝ) :
    bgkCollision dt (dt / 2) a₀ a 1 c f α = 2 * a * macroMoment f - f (d2q5Opp α) := by
  rw [bgkCollision_chopard hdt, eqDistOf_of_ne_zero hc hα]
  ring

/-- At $\tau = \Delta t / 2$ with $a_0 + 4 a = 1$ and $b = 1$, BGK collision is an involution. -/
theorem bgkCollision_chopard_involutive {dt c : ℝ} (hdt : dt ≠ 0) (hc : c ≠ 0)
    {a₀ a : ℝ} (hsum : a₀ + 4 * a = 1) (f : D2Q5Dir → ℝ) (α : D2Q5Dir) :
    bgkCollision dt (dt / 2) a₀ a 1 c (bgkCollision dt (dt / 2) a₀ a 1 c f) α = f α := by
  rw [bgkCollision_chopard hdt, eqDistOf_def,
    macroMoment_bgkCollision hsum, macroFlux_bgkCollision hc, ← eqDistOf_def,
    bgkCollision_chopard hdt]
  ring

end EquilibriumAndBGK

/-! ### 3. Exact Lattice Streaming and Chopard Discrete Wave Equation -/

section DiscreteWaveEquation

/-- Characterization of `IsLBMSolution` by its pointwise streaming-and-collision recurrence. -/
theorem isLBMSolution_iff (dt tau a₀ a b c : ℝ) (F : ℕ → ℤ × ℤ → D2Q5Dir → ℝ) :
    IsLBMSolution dt tau a₀ a b c F ↔
      ∀ (n : ℕ) (x : ℤ × ℤ) (α : D2Q5Dir),
        F (n + 1) (x.1 + (d2q5Shift α).1, x.2 + (d2q5Shift α).2) α =
          bgkCollision dt tau a₀ a b c (F n x) α :=
  isD2Q5WaveSolution_iff dt tau a₀ a b c F

/-- Definitional unfolding of `discreteLaplacian2D`. -/
theorem discreteLaplacian2D_def (u : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    discreteLaplacian2D u x =
      u (x.1 + 1, x.2) + u (x.1 - 1, x.2) + u (x.1, x.2 + 1) + u (x.1, x.2 - 1) - 4 * u x :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.discreteLaplacian2D_def u x

private lemma lbm_pull_step {dt tau a₀ a b c : ℝ} {F : ℕ → ℤ × ℤ → D2Q5Dir → ℝ}
    (hF : IsLBMSolution dt tau a₀ a b c F) (n : ℕ) (x : ℤ × ℤ) (α : D2Q5Dir) :
    F (n + 1) x α =
      bgkCollision dt tau a₀ a b c
        (F n (x.1 - (d2q5Shift α).1, x.2 - (d2q5Shift α).2)) α := by
  simpa only [sub_add_cancel] using hF n (x.1 - (d2q5Shift α).1, x.2 - (d2q5Shift α).2) α

private lemma lbm_backtrack_step {dt tau a₀ a b c : ℝ} {F : ℕ → ℤ × ℤ → D2Q5Dir → ℝ}
    (hF : IsLBMSolution dt tau a₀ a b c F) (n : ℕ) (x : ℤ × ℤ) (α : D2Q5Dir) :
    F (n + 1) (x.1 - (d2q5Shift α).1, x.2 - (d2q5Shift α).2) (d2q5Opp α) =
      bgkCollision dt tau a₀ a b c (F n x) (d2q5Opp α) := by
  have h := hF n x (d2q5Opp α)
  have hpt : (x.1 + (d2q5Shift (d2q5Opp α)).1, x.2 + (d2q5Shift (d2q5Opp α)).2) =
      (x.1 - (d2q5Shift α).1, x.2 - (d2q5Shift α).2) := by
    simp [sub_eq_add_neg]
  rwa [hpt] at h

/-- Chopard's discrete wave equation in lattice units at $\tau = \Delta t / 2$. -/
theorem chopard_discrete_wave_equation {dt c a₀ a : ℝ} (hdt : dt ≠ 0) (hc : c ≠ 0)
    (hsum : a₀ + 4 * a = 1) {F : ℕ → ℤ × ℤ → D2Q5Dir → ℝ}
    (hF : IsLBMSolution dt (dt / 2) a₀ a 1 c F) (n : ℕ) (x : ℤ × ℤ) :
    macroMoment (F (n + 2) x) - 2 * macroMoment (F (n + 1) x) + macroMoment (F n x) =
      2 * a * discreteLaplacian2D (fun y ↦ macroMoment (F (n + 1) y)) x := by
  set u : ℕ → ℤ × ℤ → ℝ := fun m y ↦ macroMoment (F m y)
  have h0 : F (n + 2) x 0 = 2 * a₀ * u (n + 1) x - F (n + 1) x 0 := by
    rw [lbm_pull_step hF (n + 1) x 0, bgkCollision_chopard hdt]
    simp only [u, eqDistOf_def, eqDist_zero, d2q5Shift_def, Matrix.cons_val_zero, sub_zero]
    ring
  have hne : ∀ {α : D2Q5Dir}, α ≠ 0 →
      F (n + 2) x α =
        2 * a * u (n + 1) (x.1 - (d2q5Shift α).1, x.2 - (d2q5Shift α).2) -
          F (n + 1) (x.1 - (d2q5Shift α).1, x.2 - (d2q5Shift α).2) (d2q5Opp α) := fun {α} hα ↦ by
    rw [lbm_pull_step hF (n + 1) x α, bgkCollision_chopard_of_ne_zero hdt hc hα]
  have hback_sum :
      (∑ α : D2Q5Dir, F (n + 1) (x.1 - (d2q5Shift α).1, x.2 - (d2q5Shift α).2) (d2q5Opp α)) =
        u n x := by
    simp_rw [lbm_backtrack_step hF n x]
    change (∑ α : D2Q5Dir, bgkCollision dt (dt / 2) a₀ a 1 c (F n x) (d2q5OppEquiv α)) = u n x
    rw [d2q5OppEquiv.sum_comp (fun β ↦ bgkCollision dt (dt / 2) a₀ a 1 c (F n x) β)]
    exact macroMoment_bgkCollision hsum dt (dt / 2) 1 c (F n x)
  have hun : u n x =
      F (n + 1) x 0 +
        (F (n + 1) (x.1 - 1, x.2) 3 + F (n + 1) (x.1, x.2 - 1) 4 +
          F (n + 1) (x.1 + 1, x.2) 1 + F (n + 1) (x.1, x.2 + 1) 2) := by
    rw [← hback_sum]
    simp [Fin.sum_univ_five, d2q5Shift_def, d2q5Opp_def, sub_eq_add_neg]
    ring
  have hu2 : u (n + 2) x =
      F (n + 2) x 0 + (F (n + 2) x 1 + F (n + 2) x 2 + F (n + 2) x 3 + F (n + 2) x 4) := by
    simp [u, macroMoment_def, Fin.sum_univ_five]
    ring
  change u (n + 2) x - 2 * u (n + 1) x + u n x =
    2 * a * discreteLaplacian2D (fun y ↦ u (n + 1) y) x
  rw [hu2, h0, hne (by decide : (1 : D2Q5Dir) ≠ 0), hne (by decide : (2 : D2Q5Dir) ≠ 0),
    hne (by decide : (3 : D2Q5Dir) ≠ 0), hne (by decide : (4 : D2Q5Dir) ≠ 0), hun]
  simp only [d2q5Shift_def, d2q5Opp_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, sub_zero, sub_neg_eq_add]
  have ha0 : a₀ = 1 - 4 * a := by linarith
  rw [ha0, discreteLaplacian2D_def]
  ring

/-- Definitional unfolding of `waveSpeedFromParam`. -/
theorem waveSpeedFromParam_def (dh dt a : ℝ) :
    waveSpeedFromParam dh dt a = (dh / dt) * Real.sqrt (2 * a) := rfl

/-- Divided-difference form of `chopard_discrete_wave_equation` in physical units. -/
theorem chopard_discrete_wave_equation_scaled {dh dt a₀ a : ℝ} (hdh : dh ≠ 0) (hdt : dt ≠ 0)
    (ha : 0 ≤ a) (hsum : a₀ + 4 * a = 1) {F : ℕ → ℤ × ℤ → D2Q5Dir → ℝ}
    (hF : IsLBMSolution dt (dt / 2) a₀ a 1 (dh / dt) F) (n : ℕ) (x : ℤ × ℤ) :
    (macroMoment (F (n + 2) x) - 2 * macroMoment (F (n + 1) x) + macroMoment (F n x)) / dt ^ 2 =
      waveSpeedFromParam dh dt a ^ 2 *
        (discreteLaplacian2D (fun y ↦ macroMoment (F (n + 1) y)) x / dh ^ 2) := by
  have hwave := chopard_discrete_wave_equation hdt (div_ne_zero hdh hdt) hsum hF n x
  rw [hwave, waveSpeedFromParam_def, mul_pow, Real.sq_sqrt (by linarith)]
  field_simp [hdh, hdt]

/-- Constructive existence of admissible parameters and a nontrivial D2Q5 wave solution. -/
theorem exists_nontrivial_isLBMSolution {dt dh : ℝ} (hdt : dt ≠ 0) (hdh : dh ≠ 0) :
    ∃ (a₀ a : ℝ) (F : ℕ → ℤ × ℤ → D2Q5Dir → ℝ),
      IsAdmissibleD2Q5Params a₀ a 1 ∧
      IsLBMSolution dt (dt / 2) a₀ a 1 (dh / dt) F ∧
      macroMoment (F 0 (0, 0)) ≠ 0 ∧
      macroMoment (F 0 (0, 0)) ≠ macroMoment (F 0 (1, 0)) ∧
      ∀ (n : ℕ) (x : ℤ × ℤ),
        (macroMoment (F (n + 2) x) - 2 * macroMoment (F (n + 1) x) + macroMoment (F n x)) /
            dt ^ 2 =
          waveSpeedFromParam dh dt a ^ 2 *
            (discreteLaplacian2D (fun y ↦ macroMoment (F (n + 1) y)) x / dh ^ 2) :=
  PaperLib.NumericalAnalysis.LatticeBoltzmann.exists_nontrivial_isD2Q5WaveSolution hdt hdh

end DiscreteWaveEquation

/-! ### 4. Coupled Two-Wave-Speed Plane-Strain Parameterization and CFL Stability -/

section CoupledParameters

/-- Parameter consistency, equilibrium admissibility, and CFL bound for coupled plane-strain
D2Q5 wave speeds. -/
theorem conditions_parameters_cfl_and_admissible (cDil cShear dh aPhi : ℝ)
    (hcShear : 0 < cShear) (hlt : cShear < cDil) (hdh : 0 < dh)
    (haPhi0 : 0 ≤ aPhi) (haPhi : aPhi ≤ (1 : ℝ) / 4) :
    let aPsi : ℝ := (cShear ^ 2 / cDil ^ 2) * aPhi
    let dt : ℝ := (dh / cDil) * Real.sqrt (2 * aPhi)
    dt = (dh / cShear) * Real.sqrt (2 * aPsi) ∧
      IsAdmissibleD2Q5Params (1 - 4 * aPhi) aPhi 1 ∧
      IsAdmissibleD2Q5Params (1 - 4 * aPsi) aPsi 1 ∧
      cDil * dt / dh ≤ 1 := by
  intro aPsi dt
  have hcDil : 0 < cDil := lt_trans hcShear hlt
  have hratio_lt : cShear ^ 2 / cDil ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hcDil)]
    exact sq_lt_sq' (by linarith) hlt
  have haPsi0 : 0 ≤ aPsi := mul_nonneg (by positivity) haPhi0
  have haPsi_le_aPhi : aPsi ≤ aPhi := by dsimp only [aPsi]; nlinarith
  refine ⟨?_, ⟨rfl, by ring, by linarith, haPhi0⟩,
    ⟨rfl, by ring, by linarith [le_trans haPsi_le_aPhi haPhi], haPsi0⟩, ?_⟩
  · dsimp only [dt, aPsi]
    have hmul : 2 * ((cShear ^ 2 / cDil ^ 2) * aPhi) = (cShear / cDil) ^ 2 * (2 * aPhi) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hcShear.le hcDil.le)]
    field_simp [hcShear.ne', hcDil.ne']
  · have hcfl : cDil * dt / dh = Real.sqrt (2 * aPhi) := by
      dsimp only [dt]; field_simp [hcDil.ne', hdh.ne']
    rw [hcfl]
    exact Real.sqrt_le_one.mpr (by linarith)

/-- Time-step non-degeneracy characterization for Eq. (24) (`templateArxiv.tex:265-267`):
for `0 < c_d`, `0 < Δh`, and `0 ≤ a_φ`, the shared time step `Δt = (Δh / c_d) √(2 a_φ)` is
strictly positive iff `0 < a_φ` (and equals `0` when `a_φ = 0`). -/
theorem conditions_parameters_dt_pos_iff {cDil dh aPhi : ℝ}
    (hcDil : 0 < cDil) (hdh : 0 < dh) (haPhi0 : 0 ≤ aPhi) :
    0 < (dh / cDil) * Real.sqrt (2 * aPhi) ↔ 0 < aPhi := by
  have hfac : 0 < dh / cDil := div_pos hdh hcDil
  constructor
  · intro hdt
    have hsqrt : 0 < Real.sqrt (2 * aPhi) :=
      pos_of_mul_pos_right hdt hfac.le
    exact lt_of_le_of_ne haPhi0 fun h0 ↦ by
      rw [← h0, mul_zero, Real.sqrt_zero] at hsqrt
      exact lt_irrefl 0 hsqrt
  · intro haPos
    exact mul_pos hfac (Real.sqrt_pos.mpr (by linarith))

namespace PlaneStrainLBMParams

/-- Positive dilatational wave speed $c_d > 0$. -/
theorem cDil_pos (P : PlaneStrainLBMParams) : 0 < P.cDil :=
  lt_trans P.cShear_pos P.cShear_lt_cDil

/-- Rotation moving weight $a_\psi = (c_s^2 / c_d^2) a_\phi$. -/
noncomputable def aPsi (P : PlaneStrainLBMParams) : ℝ :=
  (P.cShear ^ 2 / P.cDil ^ 2) * P.aPhi

/-- Definitional unfolding of `aPsi`. -/
theorem aPsi_def (P : PlaneStrainLBMParams) :
    P.aPsi = (P.cShear ^ 2 / P.cDil ^ 2) * P.aPhi := by rfl

/-- Dilatation rest weight $a_{0,\phi} = 1 - 4 a_\phi$. -/
noncomputable def a0Phi (P : PlaneStrainLBMParams) : ℝ := 1 - 4 * P.aPhi

/-- Definitional unfolding of `a0Phi`. -/
theorem a0Phi_def (P : PlaneStrainLBMParams) : P.a0Phi = 1 - 4 * P.aPhi := by rfl

/-- Rotation rest weight $a_{0,\psi} = 1 - 4 a_\psi$. -/
noncomputable def a0Psi (P : PlaneStrainLBMParams) : ℝ := 1 - 4 * P.aPsi

/-- Definitional unfolding of `a0Psi`. -/
theorem a0Psi_def (P : PlaneStrainLBMParams) : P.a0Psi = 1 - 4 * P.aPsi := by rfl

/-- Shared time step $\Delta t = (\Delta h / c_d)\sqrt{2 a_\phi}$. -/
noncomputable def dt (P : PlaneStrainLBMParams) : ℝ :=
  (P.dh / P.cDil) * Real.sqrt (2 * P.aPhi)

/-- Definitional unfolding of `dt`. -/
theorem dt_def (P : PlaneStrainLBMParams) :
    P.dt = (P.dh / P.cDil) * Real.sqrt (2 * P.aPhi) := by rfl

/-- Lattice information speed $c = \Delta h / \Delta t$. -/
@[expose] noncomputable def latticeSpeed (P : PlaneStrainLBMParams) : ℝ := P.dh / P.dt

/-- Definitional unfolding of `latticeSpeed`. -/
theorem latticeSpeed_def (P : PlaneStrainLBMParams) : P.latticeSpeed = P.dh / P.dt := rfl

/-- Strict positivity $0 < a_\psi$. -/
theorem aPsi_pos (P : PlaneStrainLBMParams) : 0 < P.aPsi := by
  have := P.cDil_pos; have := P.cShear_pos; have := P.aPhi_pos; rw [aPsi_def]; positivity

/-- Strict ordering $a_\psi < a_\phi$ when $c_s < c_d$. -/
theorem aPsi_lt_aPhi (P : PlaneStrainLBMParams) : P.aPsi < P.aPhi := by
  rw [aPsi_def]
  have hratio : P.cShear ^ 2 / P.cDil ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos P.cDil_pos)]
    exact sq_lt_sq' (by linarith [P.cShear_pos, P.cDil_pos]) P.cShear_lt_cDil
  nlinarith [P.aPhi_pos]

/-- Upper bound $a_\psi \le 1/4$. -/
theorem aPsi_le_quarter (P : PlaneStrainLBMParams) : P.aPsi ≤ (1 : ℝ) / 4 :=
  le_trans P.aPsi_lt_aPhi.le P.aPhi_le_quarter

/-- Strict positivity of the shared time step $\Delta t > 0$. -/
theorem dt_pos (P : PlaneStrainLBMParams) : 0 < P.dt := by
  have := P.cDil_pos; have := P.dh_pos; have := P.aPhi_pos; rw [dt_def]; positivity

/-- Strict positivity of the lattice speed $c = \Delta h / \Delta t > 0$. -/
theorem latticeSpeed_pos (P : PlaneStrainLBMParams) : 0 < P.latticeSpeed :=
  div_pos P.dh_pos P.dt_pos

/-- Admissibility of the dilatational equilibrium weights. -/
theorem isAdmissible_phi (P : PlaneStrainLBMParams) :
    IsAdmissibleD2Q5Params P.a0Phi P.aPhi 1 :=
  ⟨rfl, by rw [a0Phi_def]; ring, by rw [a0Phi_def]; linarith [P.aPhi_le_quarter], P.aPhi_pos.le⟩

/-- Admissibility of the rotational equilibrium weights. -/
theorem isAdmissible_psi (P : PlaneStrainLBMParams) :
    IsAdmissibleD2Q5Params P.a0Psi P.aPsi 1 :=
  ⟨rfl, by rw [a0Psi_def]; ring, by rw [a0Psi_def]; linarith [P.aPsi_le_quarter], P.aPsi_pos.le⟩

/-- Consistency of the shared time step $\Delta t = (\Delta h / c_s)\sqrt{2 a_\psi}$. -/
theorem dt_eq_psi_formula (P : PlaneStrainLBMParams) :
    P.dt = (P.dh / P.cShear) * Real.sqrt (2 * P.aPsi) := by
  rw [dt_def, aPsi_def]
  exact (conditions_parameters_cfl_and_admissible
    P.cDil P.cShear P.dh P.aPhi
    P.cShear_pos P.cShear_lt_cDil P.dh_pos P.aPhi_pos.le P.aPhi_le_quarter).1

/-- Exact recovery of the dilatational wave speed $c_d = (\Delta h / \Delta t)\sqrt{2 a_\phi}$. -/
theorem waveSpeed_phi_eq (P : PlaneStrainLBMParams) :
    waveSpeedFromParam P.dh P.dt P.aPhi = P.cDil := by
  rw [waveSpeedFromParam_def, dt_def]
  have hs : Real.sqrt (2 * P.aPhi) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [P.aPhi_pos])).ne'
  field_simp [P.cDil_pos.ne', P.dh_pos.ne', hs]

/-- Exact recovery of the rotational wave speed $c_s = (\Delta h / \Delta t)\sqrt{2 a_\psi}$. -/
theorem waveSpeed_psi_eq (P : PlaneStrainLBMParams) :
    waveSpeedFromParam P.dh P.dt P.aPsi = P.cShear := by
  rw [waveSpeedFromParam_def, P.dt_eq_psi_formula]
  have hs : Real.sqrt (2 * P.aPsi) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [P.aPsi_pos])).ne'
  field_simp [P.cShear_pos.ne', P.dh_pos.ne', hs]

/-- Exact Courant number for the dilatational wave: $c_d \Delta t / \Delta h = \sqrt{2 a_\phi}$. -/
theorem cfl_dilatation_eq (P : PlaneStrainLBMParams) :
    P.cDil * P.dt / P.dh = Real.sqrt (2 * P.aPhi) := by
  rw [dt_def]; field_simp [P.cDil_pos.ne', P.dh_pos.ne']

/-- Sharp Courant number upper bound $c_d \Delta t / \Delta h \le \sqrt{1/2}$. -/
theorem cfl_dilatation_le_sqrt_half (P : PlaneStrainLBMParams) :
    P.cDil * P.dt / P.dh ≤ Real.sqrt ((1 : ℝ) / 2) := by
  rw [P.cfl_dilatation_eq]; exact Real.sqrt_le_sqrt (by linarith [P.aPhi_le_quarter])

/-- CFL stability condition $c_d \Delta t / \Delta h \le 1$. -/
theorem cfl_dilatation_le_one (P : PlaneStrainLBMParams) :
    P.cDil * P.dt / P.dh ≤ 1 :=
  le_trans P.cfl_dilatation_le_sqrt_half (Real.sqrt_le_one.mpr (by norm_num))

/-- CFL stability condition for the rotational wave speed: $c_s \Delta t / \Delta h < 1$. -/
theorem cfl_rotation_lt_one (P : PlaneStrainLBMParams) :
    P.cShear * P.dt / P.dh < 1 :=
  lt_of_lt_of_le
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right P.cShear_lt_cDil P.dt_pos) P.dh_pos)
    P.cfl_dilatation_le_one

/-- Concrete plane-strain benchmark parameter instance with Poisson ratio $\nu = 1/4$
($c_s / c_d = 1/\sqrt{3}$) and $a_{0,\phi} = 9999 / 10000$ ($a_\phi = 1 / 40000$). -/
@[expose] noncomputable def paperBenchmarkParams (cShear dh : ℝ)
    (hcShear : 0 < cShear) (hdh : 0 < dh) : PlaneStrainLBMParams where
  cDil := Real.sqrt 3 * cShear
  cShear := cShear
  dh := dh
  aPhi := (1 : ℝ) / 40000
  cShear_pos := hcShear
  cShear_lt_cDil := by
    have h1 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  dh_pos := hdh
  aPhi_pos := by norm_num
  aPhi_le_quarter := by norm_num

/-- Dilatational wave speed of `paperBenchmarkParams`. -/
@[simp]
theorem paperBenchmarkParams_cDil (cShear dh : ℝ) (hcShear : 0 < cShear) (hdh : 0 < dh) :
    (paperBenchmarkParams cShear dh hcShear hdh).cDil = Real.sqrt 3 * cShear := rfl

/-- Shear wave speed of `paperBenchmarkParams`. -/
@[simp]
theorem paperBenchmarkParams_cShear (cShear dh : ℝ) (hcShear : 0 < cShear) (hdh : 0 < dh) :
    (paperBenchmarkParams cShear dh hcShear hdh).cShear = cShear := rfl

/-- Lattice spacing of `paperBenchmarkParams`. -/
@[simp]
theorem paperBenchmarkParams_dh (cShear dh : ℝ) (hcShear : 0 < cShear) (hdh : 0 < dh) :
    (paperBenchmarkParams cShear dh hcShear hdh).dh = dh := rfl

/-- Dilatational equilibrium weight $a_\phi$ of `paperBenchmarkParams`. -/
@[simp]
theorem paperBenchmarkParams_aPhi (cShear dh : ℝ) (hcShear : 0 < cShear) (hdh : 0 < dh) :
    (paperBenchmarkParams cShear dh hcShear hdh).aPhi = (1 : ℝ) / 40000 := rfl

/-- Equilibrium weights of `paperBenchmarkParams`: $a_{0,\phi} = 9999 / 10000$,
$a_\psi = 1 / 120000$, and $a_{0,\psi} = 29999 / 30000$. -/
theorem paperBenchmarkParams_weights (cShear dh : ℝ) (hcShear : 0 < cShear) (hdh : 0 < dh) :
    (paperBenchmarkParams cShear dh hcShear hdh).a0Phi = (9999 : ℝ) / 10000 ∧
      (paperBenchmarkParams cShear dh hcShear hdh).aPsi = (1 : ℝ) / 120000 ∧
      (paperBenchmarkParams cShear dh hcShear hdh).a0Psi = (29999 : ℝ) / 30000 := by
  have ha0Phi : (paperBenchmarkParams cShear dh hcShear hdh).a0Phi = (9999 : ℝ) / 10000 := by
    rw [a0Phi_def]; simp only [paperBenchmarkParams]; norm_num
  have haPsi : (paperBenchmarkParams cShear dh hcShear hdh).aPsi = (1 : ℝ) / 120000 := by
    rw [aPsi_def]
    simp only [paperBenchmarkParams, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hcs2 : cShear ^ 2 ≠ 0 := (sq_pos_of_pos hcShear).ne'
    field_simp [hcs2]; norm_num
  refine ⟨ha0Phi, haPsi, ?_⟩
  rw [a0Psi_def, haPsi]; norm_num

end PlaneStrainLBMParams

end CoupledParameters

end Papers.arxiv_2301_00228
