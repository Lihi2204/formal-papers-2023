module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Shavit, Oliver Bühler, Jalal Shatah,
   "The role of sign indefinite invariants in shaping turbulent cascades", arXiv:2311.04183
   (v1), https://arxiv.org/abs/2311.04183, DOI: https://doi.org/10.1103/PhysRevLett.133.014001.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2311_04183.WaveModeExpansion
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Three-Wave Modal Interaction Coefficients, Triad Conservation, and Resonant Reduction

Formalizes the three-wave interaction coefficients `V_α^{βγ}` of the two-dimensional Boussinesq
equations directly from the non-canonical Poisson operator `boussinesqNonlinearPoissonOp` and the
normalized linear wave eigenvectors `boussinesqEigenvector` (`main.tex` lines 291–302, 328–353):
- Two-dimensional wavevector cross product `k_β × k_γ = k_{βx} k_{γz} - k_{βz} k_{γx}` and exact
  spatial Jacobian bracket identity on real/complex Fourier modes on `[0, L]²`.
- Explicit Fourier interaction integral `boussinesqModalInteraction` (including the factor of `2`
  from `δE / δ(D φ) = 2 φ` in `eq:e general eqn` relative to the unscaled inner product
  `boussinesqModalInteractionPrinted` on `main.tex` line 295) and its exact closed-form evaluation
  as `(1 / L) * boussinesqVertex N α β γ` on `k_α + k_β + k_γ = 0`.
- Exact **non-resonant** triad conservation of energy and horizontal pseudomomentum
  (`eq:constraints`, `main.tex` lines 331–332) for all wavevectors satisfying
  `k_α + k_β + k_γ = 0`, without assuming frequency resonance `ω_α + ω_β + ω_γ = 0`.
- Exact resonant-manifold reduction `V_α^{βγ} = Γ_{αβγ} ω_α` (`eq:23` and repaired `eq:gamma`),
  total permutation symmetry and degree-`1` homogeneity of `boussinesqGammaRepaired`, and a
  machine-checked mixed-branch resonant triad counterexample to the printed `eq:gamma` formula
  (`main.tex` line 352).

## Main declarations
- `Papers.arxiv_2311_04183.wavevectorCross`: `2D` cross product `k_1 0 * k_2 1 - k_1 1 * k_2 0`.
- `Papers.arxiv_2311_04183.boussinesqFourierNonlinearOp`,
  `Papers.arxiv_2311_04183.boussinesqModalInteractionPrinted`,
  `Papers.arxiv_2311_04183.boussinesqModalInteraction`,
  `Papers.arxiv_2311_04183.boussinesqVertex`: Fourier action of `J_nl`, modal interaction inner
  products on `[0, L]²`, and closed-form continuum vertex `V_α^{βγ}`.
- `Papers.arxiv_2311_04183.boussinesqModalInteraction_eq_vertex`: proves that
  `boussinesqModalInteraction` is purely real and equals `(1 / L) * boussinesqVertex` on
  `k_α + k_β + k_γ = 0`.
- `Papers.arxiv_2311_04183.boussinesqVertex_triad_energy_conserved`,
  `Papers.arxiv_2311_04183.boussinesqVertex_triad_pseudomomentum_conserved`: exact non-resonant
  triad conservation laws (`eq:constraints`).
- `Papers.arxiv_2311_04183.boussinesqGammaRepaired`,
  `Papers.arxiv_2311_04183.boussinesqVertex_eq_gammaRepaired_mul_dispersion`: exact resonant
  collinearity `V_α^{βγ} = Γ_{αβγ} ω_α` with totally symmetric degree-`1` `Γ_{αβγ}`.
- `Papers.arxiv_2311_04183.boussinesqGammaPrinted`,
  `Papers.arxiv_2311_04183.boussinesqGammaPrinted_resonant_counterexample`: counterexample on a
  genuine mixed-branch resonant triad (`σ = (+1, -1, +1)`) showing the printed `eq:gamma`
  (`main.tex` line 352) disagrees with `V_α^{βγ} / ω_α`.

## Source correspondence
- `main.tex` (`arXiv:2311.04183v1`), lines 291–298, 328–335,
  346–353, and 377.
-/

public section

namespace Papers.arxiv_2311_04183

open Complex

/-- Two-dimensional scalar cross product `k₁ × k₂ = k_{1x} k_{2z} - k_{1z} k_{2x}` on
`EuclideanSpace ℝ (Fin 2)`. -/
def wavevectorCross (k₁ k₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  k₁ 0 * k₂ 1 - k₁ 1 * k₂ 0

lemma wavevectorCross_def (k₁ k₂ : EuclideanSpace ℝ (Fin 2)) :
    wavevectorCross k₁ k₂ = k₁ 0 * k₂ 1 - k₁ 1 * k₂ 0 := by
  unfold wavevectorCross; rfl

@[simp]
lemma wavevectorCross_self (k : EuclideanSpace ℝ (Fin 2)) :
    wavevectorCross k k = 0 := by
  unfold wavevectorCross; ring

lemma wavevectorCross_skew (k₁ k₂ : EuclideanSpace ℝ (Fin 2)) :
    wavevectorCross k₁ k₂ = -wavevectorCross k₂ k₁ := by
  unfold wavevectorCross; ring

lemma wavevectorCross_smul (lam : ℝ) (k₁ k₂ : EuclideanSpace ℝ (Fin 2)) :
    wavevectorCross (lam • k₁) (lam • k₂) = lam ^ 2 * wavevectorCross k₁ k₂ := by
  unfold wavevectorCross
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private lemma hasDerivAt_neg_phase_x (k : EuclideanSpace ℝ (Fin 2)) (x z : ℝ) :
    HasDerivAt (fun t ↦ -(k 0 * t + k 1 * z)) (-k 0) x := by
  have h : HasDerivAt (fun t ↦ k 0 * t + k 1 * z) (k 0) x := by
    simpa using ((hasDerivAt_id x).const_mul (k 0)).add_const (k 1 * z)
  exact h.neg

private lemma hasDerivAt_neg_phase_z (k : EuclideanSpace ℝ (Fin 2)) (x z : ℝ) :
    HasDerivAt (fun t ↦ -(k 0 * x + k 1 * t)) (-k 1) z := by
  have h : HasDerivAt (fun t ↦ k 0 * x + k 1 * t) (k 1) z := by
    simpa using ((hasDerivAt_id z).const_mul (k 1)).const_add (k 0 * x)
  exact h.neg

/-- Pointwise spatial Jacobian bracket identity for conjugate Fourier modes `exp(-i k · x)`:
writing `exp(-i k · x) = cos(-k · x) + i sin(-k · x)`, the real and imaginary parts of the
bilinear Jacobian bracket `{exp(-i k_γ · x), exp(-i k_β · x)}` equal `(k_β × k_γ)` times
`exp(-i (k_β + k_γ) · x)` (`main.tex` lines 234, 294–298). -/
theorem poissonBracket_conjFourier_modes (k_g k_b : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    let cg : ℝ × ℝ → ℝ := fun q ↦ Real.cos (-(k_g 0 * q.1 + k_g 1 * q.2))
    let sg : ℝ × ℝ → ℝ := fun q ↦ Real.sin (-(k_g 0 * q.1 + k_g 1 * q.2))
    let cb : ℝ × ℝ → ℝ := fun q ↦ Real.cos (-(k_b 0 * q.1 + k_b 1 * q.2))
    let sb : ℝ × ℝ → ℝ := fun q ↦ Real.sin (-(k_b 0 * q.1 + k_b 1 * q.2))
    (poissonBracket cg cb p - poissonBracket sg sb p =
      wavevectorCross k_b k_g * Real.cos (-((k_b + k_g) 0 * p.1 + (k_b + k_g) 1 * p.2))) ∧
    (poissonBracket cg sb p + poissonBracket sg cb p =
      wavevectorCross k_b k_g * Real.sin (-((k_b + k_g) 0 * p.1 + (k_b + k_g) 1 * p.2))) := by
  dsimp only
  have dcg_x : partialX (fun q : ℝ × ℝ ↦ Real.cos (-(k_g 0 * q.1 + k_g 1 * q.2))) p =
      Real.sin (-(k_g 0 * p.1 + k_g 1 * p.2)) * k_g 0 := by
    rw [partialX_def, ((hasDerivAt_neg_phase_x k_g p.1 p.2).cos).deriv]; ring
  have dcg_z : partialZ (fun q : ℝ × ℝ ↦ Real.cos (-(k_g 0 * q.1 + k_g 1 * q.2))) p =
      Real.sin (-(k_g 0 * p.1 + k_g 1 * p.2)) * k_g 1 := by
    rw [partialZ_def, ((hasDerivAt_neg_phase_z k_g p.1 p.2).cos).deriv]; ring
  have dsg_x : partialX (fun q : ℝ × ℝ ↦ Real.sin (-(k_g 0 * q.1 + k_g 1 * q.2))) p =
      -Real.cos (-(k_g 0 * p.1 + k_g 1 * p.2)) * k_g 0 := by
    rw [partialX_def, ((hasDerivAt_neg_phase_x k_g p.1 p.2).sin).deriv]; ring
  have dsg_z : partialZ (fun q : ℝ × ℝ ↦ Real.sin (-(k_g 0 * q.1 + k_g 1 * q.2))) p =
      -Real.cos (-(k_g 0 * p.1 + k_g 1 * p.2)) * k_g 1 := by
    rw [partialZ_def, ((hasDerivAt_neg_phase_z k_g p.1 p.2).sin).deriv]; ring
  have dcb_x : partialX (fun q : ℝ × ℝ ↦ Real.cos (-(k_b 0 * q.1 + k_b 1 * q.2))) p =
      Real.sin (-(k_b 0 * p.1 + k_b 1 * p.2)) * k_b 0 := by
    rw [partialX_def, ((hasDerivAt_neg_phase_x k_b p.1 p.2).cos).deriv]; ring
  have dcb_z : partialZ (fun q : ℝ × ℝ ↦ Real.cos (-(k_b 0 * q.1 + k_b 1 * q.2))) p =
      Real.sin (-(k_b 0 * p.1 + k_b 1 * p.2)) * k_b 1 := by
    rw [partialZ_def, ((hasDerivAt_neg_phase_z k_b p.1 p.2).cos).deriv]; ring
  have dsb_x : partialX (fun q : ℝ × ℝ ↦ Real.sin (-(k_b 0 * q.1 + k_b 1 * q.2))) p =
      -Real.cos (-(k_b 0 * p.1 + k_b 1 * p.2)) * k_b 0 := by
    rw [partialX_def, ((hasDerivAt_neg_phase_x k_b p.1 p.2).sin).deriv]; ring
  have dsb_z : partialZ (fun q : ℝ × ℝ ↦ Real.sin (-(k_b 0 * q.1 + k_b 1 * q.2))) p =
      -Real.cos (-(k_b 0 * p.1 + k_b 1 * p.2)) * k_b 1 := by
    rw [partialZ_def, ((hasDerivAt_neg_phase_z k_b p.1 p.2).sin).deriv]; ring
  simp only [poissonBracket_def, dcg_x, dcg_z, dsg_x, dsg_z, dcb_x, dcb_z, dsb_x, dsb_z,
    wavevectorCross_def, PiLp.add_apply]
  set θg := -(k_g 0 * p.1 + k_g 1 * p.2)
  set θb := -(k_b 0 * p.1 + k_b 1 * p.2)
  have hsum : -((k_b 0 + k_g 0) * p.1 + (k_b 1 + k_g 1) * p.2) = θb + θg := by
    dsimp only [θg, θb]; ring
  rw [hsum, Real.cos_add, Real.sin_add]
  constructor <;> ring

/-- Fourier amplitude of the nonlinear Poisson operator `J_nl(e_γ^*(x)) e_β^*(x)` on `[0, L]²`
(`eq:J`, `main.tex` lines 240–242, 294–295), where `e_α(x) = (1 / L) e_α exp(i k_α · x)` has
unit box norm `∫_{[0, L]²} e_α^*(x) D e_α(x) dx = 1`:
because `-Δ (e_{γ,ψ}^* exp(-i k_γ · x)) = K_γ² e_{γ,ψ}^* exp(-i k_γ · x)` and
`{exp(-i k_γ · x), exp(-i k_β · x)} = (k_β × k_γ) exp(-i (k_β + k_γ) · x)`, the resulting
`exp(-i (k_β + k_γ) · x)` vector amplitude is `(1 / (2 L²)) (k_β × k_γ)` times
`(K_γ² e_{γ,ψ}^* e_{β,ψ}^* + N² e_{γ,η}^* e_{β,η}^*, N² e_{γ,η}^* e_{β,ψ}^*)`. -/
noncomputable def boussinesqFourierNonlinearOp (L N : ℝ) (γ β : WaveMode2D) : ℂ × ℂ :=
  let eg := boussinesqEigenvector N γ
  let eb := boussinesqEigenvector N β
  let pref : ℂ := (((wavevectorCross β.k γ.k / (2 * L ^ 2)) : ℝ) : ℂ)
  let Kg2 : ℂ := ((γ.wavenumber ^ 2 : ℝ) : ℂ)
  let N2 : ℂ := ((N ^ 2 : ℝ) : ℂ)
  (pref * (Kg2 * star eg.1 * star eb.1 + N2 * star eg.2 * star eb.2),
   pref * (N2 * star eg.2 * star eb.1))

/-- Unscaled interaction inner product printed on `main.tex` line 295:
`⟨e_α^*(x) | J_nl(e_γ^*(x)) e_β^*(x) + J_nl(e_β^*(x)) e_γ^*(x)⟩_{[0, L]²}`, supported on
`k_α + k_β + k_γ = 0` (where `∫_{[0, L]²} (e_α^*(x))^* exp(-i (k_β + k_γ) · x) dx = L e_α`). -/
noncomputable def boussinesqModalInteractionPrinted (L N : ℝ) (α β γ : WaveMode2D) : ℂ :=
  if α.k + β.k + γ.k = 0 then
    let ea := boussinesqEigenvector N α
    let j1 := boussinesqFourierNonlinearOp L N γ β
    let j2 := boussinesqFourierNonlinearOp L N β γ
    (L : ℂ) * (ea.1 * (j1.1 + j2.1) + ea.2 * (j1.2 + j2.2))
  else 0

/-- Exact three-wave modal interaction coefficient on `[0, L]²` governing `eq:z`
(`Z_{α,t} + i ω_α Z_α = ∑_{β,γ} (1/2) V_α^{βγ} Z_β^* Z_γ^*`): equals `2` times
`boussinesqModalInteractionPrinted` because `∂_t (D φ) = J(φ) (δE / δ(D φ))` in `eq:e general eqn`
has `δE / δ(D φ) = 2 φ` (`boussinesq_hamiltonian_iff`). -/
noncomputable def boussinesqModalInteraction (L N : ℝ) (α β γ : WaveMode2D) : ℂ :=
  2 * boussinesqModalInteractionPrinted L N α β γ

/-- Closed-form continuum (`L = 1`) three-wave interaction coefficient `V_α^{βγ}` for the 2D
Boussinesq system:
`-(k_β × k_γ) / (√8 K_α K_β K_γ) * ((K_β² - K_γ²) - N² s_α (s_γ - s_β))`. -/
noncomputable def boussinesqVertex (N : ℝ) (α β γ : WaveMode2D) : ℝ :=
  -(wavevectorCross β.k γ.k / (Real.sqrt 8 * α.wavenumber * β.wavenumber * γ.wavenumber)) *
    ((β.wavenumber ^ 2 - γ.wavenumber ^ 2) -
      N ^ 2 * horizontalSlowness N α * (horizontalSlowness N γ - horizontalSlowness N β))

lemma boussinesqVertex_def (N : ℝ) (α β γ : WaveMode2D) :
    boussinesqVertex N α β γ =
      -(wavevectorCross β.k γ.k / (Real.sqrt 8 * α.wavenumber * β.wavenumber * γ.wavenumber)) *
        ((β.wavenumber ^ 2 - γ.wavenumber ^ 2) -
          N ^ 2 * horizontalSlowness N α * (horizontalSlowness N γ - horizontalSlowness N β)) := by
  unfold boussinesqVertex; rfl

private lemma sqrt_eight_eq_two_mul_sqrt_two :
    Real.sqrt 8 = 2 * Real.sqrt 2 := by
  have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
  rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Exact derivation of the closed-form Boussinesq interaction vertex from the `2 × 2` Poisson
operator `J_nl` and linear eigenvectors `boussinesqEigenvector` (`main.tex` lines 294–298):
for `L ≠ 0`, `N ≠ 0`, nonzero wavevectors and horizontal wavenumbers on `k_α + k_β + k_γ = 0`,
`boussinesqModalInteraction L N α β γ` is purely real and equals
`((1 / L) * boussinesqVertex N α β γ : ℂ)`. -/
theorem boussinesqModalInteraction_eq_vertex {L N : ℝ} (hL : L ≠ 0) (hN : N ≠ 0)
    {α β γ : WaveMode2D}
    (hkα : α.k ≠ 0) (hkβ : β.k ≠ 0) (hkγ : γ.k ≠ 0)
    (hkxα : α.kx ≠ 0) (hkxβ : β.kx ≠ 0) (hkxγ : γ.kx ≠ 0)
    (hres_k : α.k + β.k + γ.k = 0) :
    boussinesqModalInteraction L N α β γ = (((1 / L) * boussinesqVertex N α β γ : ℝ) : ℂ) := by
  have hKα : α.wavenumber ≠ 0 := (α.wavenumber_pos hkα).ne'
  have hKβ : β.wavenumber ≠ 0 := (β.wavenumber_pos hkβ).ne'
  have hKγ : γ.wavenumber ≠ 0 := (γ.wavenumber_pos hkγ).ne'
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsα := horizontalSlowness_eq hN hkα hkxα
  have hsβ := horizontalSlowness_eq hN hkβ hkxβ
  have hsγ := horizontalSlowness_eq hN hkγ hkxγ
  have hcross_skew : wavevectorCross γ.k β.k = -wavevectorCross β.k γ.k :=
    wavevectorCross_skew γ.k β.k
  unfold boussinesqModalInteraction boussinesqModalInteractionPrinted
    boussinesqFourierNonlinearOp boussinesqVertex
  simp only [boussinesqEigenvector_def, hres_k, ↓reduceIte, Complex.star_def,
    Complex.conj_ofReal, hcross_skew, hsα, hsβ, hsγ, sqrt_eight_eq_two_mul_sqrt_two]
  suffices hreal_eq :
      (2 : ℝ) * (L *
        (1 / (Real.sqrt 2 * α.wavenumber) *
          (wavevectorCross β.k γ.k / (2 * L ^ 2) *
            (γ.wavenumber ^ 2 * (1 / (Real.sqrt 2 * γ.wavenumber)) *
              (1 / (Real.sqrt 2 * β.wavenumber)) +
              N ^ 2 * -(γ.branch.sign / (Real.sqrt 2 * N)) *
                -(β.branch.sign / (Real.sqrt 2 * N))) +
            -wavevectorCross β.k γ.k / (2 * L ^ 2) *
              (β.wavenumber ^ 2 * (1 / (Real.sqrt 2 * β.wavenumber)) *
                (1 / (Real.sqrt 2 * γ.wavenumber)) +
                N ^ 2 * -(β.branch.sign / (Real.sqrt 2 * N)) *
                  -(γ.branch.sign / (Real.sqrt 2 * N)))) +
        -(α.branch.sign / (Real.sqrt 2 * N)) *
          (wavevectorCross β.k γ.k / (2 * L ^ 2) *
            (N ^ 2 * -(γ.branch.sign / (Real.sqrt 2 * N)) *
              (1 / (Real.sqrt 2 * β.wavenumber))) +
            -wavevectorCross β.k γ.k / (2 * L ^ 2) *
              (N ^ 2 * -(β.branch.sign / (Real.sqrt 2 * N)) *
                (1 / (Real.sqrt 2 * γ.wavenumber)))))) =
      (1 / L) *
        (-(wavevectorCross β.k γ.k /
            (2 * Real.sqrt 2 * α.wavenumber * β.wavenumber * γ.wavenumber)) *
          (β.wavenumber ^ 2 - γ.wavenumber ^ 2 -
            N ^ 2 * (α.branch.sign * α.wavenumber / N) *
              (γ.branch.sign * γ.wavenumber / N - β.branch.sign * β.wavenumber / N))) by
    exact_mod_cast hreal_eq
  field_simp [hL, hN, hKα, hKβ, hKγ, hsqrt2]
  rw [hsq2]
  ring

/-- Corollary: `boussinesqModalInteraction` is purely real (`im = 0`) and vanishes outside the
triad manifold `k_α + k_β + k_γ = 0` (`main.tex` lines 297–298). -/
theorem boussinesqModalInteraction_im_and_support {L N : ℝ} (hL : L ≠ 0) (hN : N ≠ 0)
    {α β γ : WaveMode2D}
    (hkα : α.k ≠ 0) (hkβ : β.k ≠ 0) (hkγ : γ.k ≠ 0)
    (hkxα : α.kx ≠ 0) (hkxβ : β.kx ≠ 0) (hkxγ : γ.kx ≠ 0) :
    (boussinesqModalInteraction L N α β γ).im = 0 ∧
    (α.k + β.k + γ.k ≠ 0 → boussinesqModalInteraction L N α β γ = 0) := by
  constructor
  · by_cases hres : α.k + β.k + γ.k = 0
    · rw [boussinesqModalInteraction_eq_vertex hL hN hkα hkβ hkγ hkxα hkxβ hkxγ hres]
      exact Complex.ofReal_im _
    · unfold boussinesqModalInteraction boussinesqModalInteractionPrinted
      simp [hres]
  · intro hne
    unfold boussinesqModalInteraction boussinesqModalInteractionPrinted
    simp [hne]

/-- Symmetry of `boussinesqVertex` in its upper indices (`main.tex` line 297):
`V_α^{βγ} = V_α^{γβ}` for all wave modes `α, β, γ`. -/
theorem boussinesqVertex_symm (N : ℝ) (α β γ : WaveMode2D) :
    boussinesqVertex N α β γ = boussinesqVertex N α γ β := by
  unfold boussinesqVertex
  rw [wavevectorCross_skew γ.k β.k]
  have hden : Real.sqrt 8 * α.wavenumber * γ.wavenumber * β.wavenumber =
      Real.sqrt 8 * α.wavenumber * β.wavenumber * γ.wavenumber := by ring
  rw [hden]
  ring

/-- Non-degenerate triad witness for the factor-of-`2` discrepancy between
`boussinesqModalInteraction` (`eq:e general eqn` + `eq:z`) and the unscaled inner product
`boussinesqModalInteractionPrinted` printed on `main.tex` line 295. -/
theorem boussinesqModalInteraction_printed_discrepancy :
    ∃ (L N : ℝ) (α β γ : WaveMode2D),
      0 < L ∧ 0 < N ∧
      IsPeriodicWavevector L α.k ∧ IsPeriodicWavevector L β.k ∧ IsPeriodicWavevector L γ.k ∧
      α.k ≠ 0 ∧ β.k ≠ 0 ∧ γ.k ≠ 0 ∧
      α.kx ≠ 0 ∧ β.kx ≠ 0 ∧ γ.kx ≠ 0 ∧
      α.k + β.k + γ.k = 0 ∧
      boussinesqModalInteraction L N α β γ ≠ 0 ∧
      boussinesqModalInteractionPrinted L N α β γ ≠ boussinesqModalInteraction L N α β γ := by
  let L : ℝ := 2 * Real.pi
  have hL_pos : 0 < L := Real.two_pi_pos
  have hL : L ≠ 0 := hL_pos.ne'
  let α : WaveMode2D := ⟨.plus, !₂[3, 4]⟩
  let β : WaveMode2D := ⟨.plus, !₂[1, -2]⟩
  let γ : WaveMode2D := ⟨.plus, !₂[-4, -2]⟩
  have hper_α : IsPeriodicWavevector L α.k := by
    rw [IsPeriodicWavevector_def]
    refine ⟨3, 4, ?_, ?_⟩ <;> simp [α, L]
  have hper_β : IsPeriodicWavevector L β.k := by
    rw [IsPeriodicWavevector_def]
    refine ⟨1, -2, ?_, ?_⟩
    · simp [β, L]
    · simp [β, L]; field_simp [Real.pi_ne_zero]
  have hper_γ : IsPeriodicWavevector L γ.k := by
    rw [IsPeriodicWavevector_def]
    refine ⟨-4, -2, ?_, ?_⟩ <;> { simp [γ, L]; field_simp [Real.pi_ne_zero] }
  have hkxα : α.kx ≠ 0 := by simp [WaveMode2D.kx_def, α]
  have hkxβ : β.kx ≠ 0 := by simp [WaveMode2D.kx_def, β]
  have hkxγ : γ.kx ≠ 0 := by simp [WaveMode2D.kx_def, γ]
  have hkα : α.k ≠ 0 := fun h ↦ hkxα (by simp [WaveMode2D.kx_def, h])
  have hkβ : β.k ≠ 0 := fun h ↦ hkxβ (by simp [WaveMode2D.kx_def, h])
  have hkγ : γ.k ≠ 0 := fun h ↦ hkxγ (by simp [WaveMode2D.kx_def, h])
  have hres : α.k + β.k + γ.k = 0 := by
    ext i; fin_cases i <;> simp [α, β, γ] <;> norm_num
  have hKα : α.wavenumber = 5 := by
    have hsq : α.wavenumber ^ 2 = 25 := by
      rw [α.wavenumber_sq]; simp [WaveMode2D.kx_def, WaveMode2D.kz_def, α]; norm_num
    nlinarith [α.wavenumber_nonneg]
  have hKβ_pos : 0 < β.wavenumber := β.wavenumber_pos hkβ
  have hKγ_pos : 0 < γ.wavenumber := γ.wavenumber_pos hkγ
  have hKβ_sq : β.wavenumber ^ 2 = 5 := by
    rw [β.wavenumber_sq]; simp [WaveMode2D.kx_def, WaveMode2D.kz_def, β]; norm_num
  have hKγ_sq : γ.wavenumber ^ 2 = 20 := by
    rw [γ.wavenumber_sq]; simp [WaveMode2D.kx_def, WaveMode2D.kz_def, γ]; norm_num
  have hKγ_eq : γ.wavenumber = 2 * β.wavenumber := by
    have hsq : γ.wavenumber ^ 2 = (2 * β.wavenumber) ^ 2 := by nlinarith
    nlinarith
  have hV_ne : boussinesqVertex 1 α β γ ≠ 0 := by
    have hsα := horizontalSlowness_eq (N := 1) one_ne_zero hkα hkxα
    have hsβ := horizontalSlowness_eq (N := 1) one_ne_zero hkβ hkxβ
    have hsγ := horizontalSlowness_eq (N := 1) one_ne_zero hkγ hkxγ
    unfold boussinesqVertex
    rw [hsα, hsβ, hsγ]
    have hcr : wavevectorCross β.k γ.k = -10 := by
      unfold wavevectorCross; simp [β, γ]; norm_num
    rw [hcr, hKα, hKγ_eq]
    dsimp only [α, β, γ]
    simp only [WaveBranch.sign_plus, one_mul, div_one, one_pow]
    have hfac2 : β.wavenumber ^ 2 - (2 * β.wavenumber) ^ 2 - 5 * (2 * β.wavenumber - β.wavenumber) =
        -15 - 5 * β.wavenumber := by nlinarith [hKβ_sq]
    rw [hfac2]
    have hden_pos : 0 < Real.sqrt 8 * 5 * β.wavenumber * (2 * β.wavenumber) := by positivity
    have h1 : -(-10 / (Real.sqrt 8 * 5 * β.wavenumber * (2 * β.wavenumber))) ≠ 0 := by
      apply neg_ne_zero.mpr
      exact div_ne_zero (by norm_num) hden_pos.ne'
    have h2 : -15 - 5 * β.wavenumber < 0 := by linarith
    exact mul_ne_zero h1 h2.ne
  have hmod_eq :=
    boussinesqModalInteraction_eq_vertex hL one_ne_zero hkα hkβ hkγ hkxα hkxβ hkxγ hres
  have hmod_ne : boussinesqModalInteraction L 1 α β γ ≠ 0 := by
    rw [hmod_eq, ne_eq, Complex.ofReal_eq_zero]
    exact mul_ne_zero (one_div_ne_zero hL) hV_ne
  refine ⟨L, 1, α, β, γ, hL_pos, zero_lt_one, hper_α, hper_β, hper_γ,
    hkα, hkβ, hkγ, hkxα, hkxβ, hkxγ, hres, hmod_ne, ?_⟩
  intro heq
  apply hmod_ne
  have hp0 : boussinesqModalInteractionPrinted L 1 α β γ = 0 := by
    unfold boussinesqModalInteraction at heq
    linear_combination -heq
  unfold boussinesqModalInteraction
  rw [hp0, mul_zero]

/-- Exact **non-resonant** triad energy conservation (`eq:constraints`, `main.tex` line 331):
for **any** wave modes `α, β, γ` with `k_α + k_β + k_γ = 0` (`N ≠ 0`, `k_i ≠ 0`, `k_{ix} ≠ 0`,
with **no** frequency-resonance requirement),
`boussinesqVertex N α β γ + boussinesqVertex N β α γ + boussinesqVertex N γ β α = 0`. -/
theorem boussinesqVertex_triad_energy_conserved {N : ℝ} (hN : N ≠ 0)
    {α β γ : WaveMode2D}
    (hkα : α.k ≠ 0) (hkβ : β.k ≠ 0) (hkγ : γ.k ≠ 0)
    (hkxα : α.kx ≠ 0) (hkxβ : β.kx ≠ 0) (hkxγ : γ.kx ≠ 0)
    (hres_k : α.k + β.k + γ.k = 0) :
    boussinesqVertex N α β γ + boussinesqVertex N β α γ + boussinesqVertex N γ β α = 0 := by
  have hKα : α.wavenumber ≠ 0 := (α.wavenumber_pos hkα).ne'
  have hKβ : β.wavenumber ≠ 0 := (β.wavenumber_pos hkβ).ne'
  have hKγ : γ.wavenumber ≠ 0 := (γ.wavenumber_pos hkγ).ne'
  have hs8 : Real.sqrt 8 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hkx_sum : α.k 0 + β.k 0 + γ.k 0 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hres_k
  have hkz_sum : α.k 1 + β.k 1 + γ.k 1 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hres_k
  have hcr1 : wavevectorCross α.k γ.k = -wavevectorCross β.k γ.k := by
    unfold wavevectorCross
    have h0 : α.k 0 = -(β.k 0 + γ.k 0) := by linarith
    have h1 : α.k 1 = -(β.k 1 + γ.k 1) := by linarith
    rw [h0, h1]; ring
  have hcr2 : wavevectorCross β.k α.k = -wavevectorCross β.k γ.k := by
    unfold wavevectorCross
    have h0 : α.k 0 = -(β.k 0 + γ.k 0) := by linarith
    have h1 : α.k 1 = -(β.k 1 + γ.k 1) := by linarith
    rw [h0, h1]; ring
  have hsα := horizontalSlowness_eq hN hkα hkxα
  have hsβ := horizontalSlowness_eq hN hkβ hkxβ
  have hsγ := horizontalSlowness_eq hN hkγ hkxγ
  unfold boussinesqVertex
  rw [hcr1, hcr2, hsα, hsβ, hsγ]
  field_simp [hN, hKα, hKβ, hKγ, hs8]
  ring

/-- Exact **non-resonant** triad horizontal pseudomomentum conservation (`eq:constraints`,
`main.tex` line 332): for **any** wave modes `α, β, γ` with `k_α + k_β + k_γ = 0` (`N ≠ 0`,
`k_i ≠ 0`, `k_{ix} ≠ 0`, with **no** frequency-resonance requirement),
`s_α V_α^{βγ} + s_β V_β^{αγ} + s_γ V_γ^{βα} = 0`. -/
theorem boussinesqVertex_triad_pseudomomentum_conserved {N : ℝ} (hN : N ≠ 0)
    {α β γ : WaveMode2D}
    (hkα : α.k ≠ 0) (hkβ : β.k ≠ 0) (hkγ : γ.k ≠ 0)
    (hkxα : α.kx ≠ 0) (hkxβ : β.kx ≠ 0) (hkxγ : γ.kx ≠ 0)
    (hres_k : α.k + β.k + γ.k = 0) :
    horizontalSlowness N α * boussinesqVertex N α β γ +
    horizontalSlowness N β * boussinesqVertex N β α γ +
    horizontalSlowness N γ * boussinesqVertex N γ β α = 0 := by
  have hKα : α.wavenumber ≠ 0 := (α.wavenumber_pos hkα).ne'
  have hKβ : β.wavenumber ≠ 0 := (β.wavenumber_pos hkβ).ne'
  have hKγ : γ.wavenumber ≠ 0 := (γ.wavenumber_pos hkγ).ne'
  have hs8 : Real.sqrt 8 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hkx_sum : α.k 0 + β.k 0 + γ.k 0 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hres_k
  have hkz_sum : α.k 1 + β.k 1 + γ.k 1 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hres_k
  have hcr1 : wavevectorCross α.k γ.k = -wavevectorCross β.k γ.k := by
    unfold wavevectorCross
    have h0 : α.k 0 = -(β.k 0 + γ.k 0) := by linarith
    have h1 : α.k 1 = -(β.k 1 + γ.k 1) := by linarith
    rw [h0, h1]; ring
  have hcr2 : wavevectorCross β.k α.k = -wavevectorCross β.k γ.k := by
    unfold wavevectorCross
    have h0 : α.k 0 = -(β.k 0 + γ.k 0) := by linarith
    have h1 : α.k 1 = -(β.k 1 + γ.k 1) := by linarith
    rw [h0, h1]; ring
  have hsα := horizontalSlowness_eq hN hkα hkxα
  have hsβ := horizontalSlowness_eq hN hkβ hkxβ
  have hsγ := horizontalSlowness_eq hN hkγ hkxγ
  have hq1 : (β.wavenumber ^ 2 - γ.wavenumber ^ 2) -
      N ^ 2 * horizontalSlowness N α * (horizontalSlowness N γ - horizontalSlowness N β) =
      (β.branch.sign * β.wavenumber - γ.branch.sign * γ.wavenumber) *
        (α.branch.sign * α.wavenumber + β.branch.sign * β.wavenumber +
          γ.branch.sign * γ.wavenumber) := by
    rw [hsα, hsβ, hsγ]
    have h1 : N ^ 2 * (α.branch.sign * α.wavenumber / N) *
        (γ.branch.sign * γ.wavenumber / N - β.branch.sign * β.wavenumber / N) =
        α.branch.sign * α.wavenumber *
          (γ.branch.sign * γ.wavenumber - β.branch.sign * β.wavenumber) := by field_simp [hN]
    rw [h1]
    linear_combination -β.wavenumber ^ 2 * β.branch.sign_sq + γ.wavenumber ^ 2 * γ.branch.sign_sq
  have hq2 : (α.wavenumber ^ 2 - γ.wavenumber ^ 2) -
      N ^ 2 * horizontalSlowness N β * (horizontalSlowness N γ - horizontalSlowness N α) =
      (α.branch.sign * α.wavenumber - γ.branch.sign * γ.wavenumber) *
        (α.branch.sign * α.wavenumber + β.branch.sign * β.wavenumber +
          γ.branch.sign * γ.wavenumber) := by
    rw [hsα, hsβ, hsγ]
    have h1 : N ^ 2 * (β.branch.sign * β.wavenumber / N) *
        (γ.branch.sign * γ.wavenumber / N - α.branch.sign * α.wavenumber / N) =
        β.branch.sign * β.wavenumber *
          (γ.branch.sign * γ.wavenumber - α.branch.sign * α.wavenumber) := by field_simp [hN]
    rw [h1]
    linear_combination -α.wavenumber ^ 2 * α.branch.sign_sq + γ.wavenumber ^ 2 * γ.branch.sign_sq
  have hq3 : (β.wavenumber ^ 2 - α.wavenumber ^ 2) -
      N ^ 2 * horizontalSlowness N γ * (horizontalSlowness N α - horizontalSlowness N β) =
      (β.branch.sign * β.wavenumber - α.branch.sign * α.wavenumber) *
        (α.branch.sign * α.wavenumber + β.branch.sign * β.wavenumber +
          γ.branch.sign * γ.wavenumber) := by
    rw [hsα, hsβ, hsγ]
    have h1 : N ^ 2 * (γ.branch.sign * γ.wavenumber / N) *
        (α.branch.sign * α.wavenumber / N - β.branch.sign * β.wavenumber / N) =
        γ.branch.sign * γ.wavenumber *
          (α.branch.sign * α.wavenumber - β.branch.sign * β.wavenumber) := by field_simp [hN]
    rw [h1]
    linear_combination -β.wavenumber ^ 2 * β.branch.sign_sq + α.wavenumber ^ 2 * α.branch.sign_sq
  unfold boussinesqVertex
  rw [hq1, hq2, hq3, hcr1, hcr2, hsα, hsβ, hsγ]
  field_simp [hN, hKα, hKβ, hKγ, hs8]
  ring

/-- Totally symmetric resonant interaction factor `Γ_{αβγ}` repaired from `main.tex` line 352
(`eq:gamma`) so that `V_α^{βγ} = Γ_{αβγ} ω_α` holds identically on **all** resonant triads
(including mixed-branch triads `σ = (+1, -1, +1)` and general buoyancy frequency `N ≠ 0`):
`Γ_{αβγ} = (σ_α σ_β σ_γ / (N √8)) (σ_α sin θ_α + σ_β sin θ_β + σ_γ sin θ_γ)
  (σ_α K_α + σ_β K_β + σ_γ K_γ)`. -/
noncomputable def boussinesqGammaRepaired (N : ℝ) (α β γ : WaveMode2D) : ℝ :=
  (α.branch.sign * β.branch.sign * γ.branch.sign / (N * Real.sqrt 8)) *
    (α.branch.sign * α.sinAngle + β.branch.sign * β.sinAngle + γ.branch.sign * γ.sinAngle) *
    (α.branch.sign * α.wavenumber + β.branch.sign * β.wavenumber + γ.branch.sign * γ.wavenumber)

/-- Printed formula for `Γ_{αβγ}` on `main.tex` line 352 (`eq:gamma`):
`((sin θ_α + sin θ_β + sin θ_γ) / √8) (σ_α K_α + σ_β K_β + σ_γ K_γ)`. -/
noncomputable def boussinesqGammaPrinted (α β γ : WaveMode2D) : ℝ :=
  ((α.sinAngle + β.sinAngle + γ.sinAngle) / Real.sqrt 8) *
    (α.branch.sign * α.wavenumber + β.branch.sign * β.wavenumber + γ.branch.sign * γ.wavenumber)

/-- Total symmetry of `boussinesqGammaRepaired` under swapping the first two indices. -/
theorem boussinesqGammaRepaired_symm_12 (N : ℝ) (α β γ : WaveMode2D) :
    boussinesqGammaRepaired N α β γ = boussinesqGammaRepaired N β α γ := by
  unfold boussinesqGammaRepaired
  ring

/-- Total symmetry of `boussinesqGammaRepaired` under swapping the last two indices. -/
theorem boussinesqGammaRepaired_symm_23 (N : ℝ) (α β γ : WaveMode2D) :
    boussinesqGammaRepaired N α β γ = boussinesqGammaRepaired N α γ β := by
  unfold boussinesqGammaRepaired
  ring

/-- Degree-`1` homogeneity of `boussinesqGammaRepaired` under positive wavenumber scaling
`k ↦ λ k` (`λ > 0`). -/
theorem boussinesqGammaRepaired_homogeneous (N : ℝ) (α β γ : WaveMode2D) {lam : ℝ}
    (hlam : 0 < lam) :
    boussinesqGammaRepaired N ⟨α.branch, lam • α.k⟩ ⟨β.branch, lam • β.k⟩ ⟨γ.branch, lam • γ.k⟩ =
      lam * boussinesqGammaRepaired N α β γ := by
  have hsin : ∀ m : WaveMode2D, (⟨m.branch, lam • m.k⟩ : WaveMode2D).sinAngle = m.sinAngle := by
    intro m
    simp only [WaveMode2D.sinAngle_def, WaveMode2D.kz_def, WaveMode2D.wavenumber_def]
    rw [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hlam.le,
      mul_div_mul_left _ _ hlam.ne']
  have hw : ∀ m : WaveMode2D,
      (⟨m.branch, lam • m.k⟩ : WaveMode2D).wavenumber = lam * m.wavenumber := by
    intro m
    simp only [WaveMode2D.wavenumber_def]
    rw [norm_smul, Real.norm_of_nonneg hlam.le]
  unfold boussinesqGammaRepaired
  rw [hsin α, hsin β, hsin γ, hw α, hw β, hw γ]
  ring

/-- Exact resonant-manifold reduction (`eq:23` and repaired `eq:gamma`, `main.tex` lines 348–352):
on **every** resonant triad `k_α + k_β + k_γ = 0` and `ω_α + ω_β + ω_γ = 0` (`N ≠ 0`, `k_i ≠ 0`,
`k_{ix} ≠ 0`, across all `8` branch combinations `(σ_α, σ_β, σ_γ)`),
`boussinesqVertex N α β γ = boussinesqGammaRepaired N α β γ * boussinesqDispersion N α`. -/
theorem boussinesqVertex_eq_gammaRepaired_mul_dispersion {N : ℝ} (hN : N ≠ 0)
    {α β γ : WaveMode2D}
    (hkα : α.k ≠ 0) (hkβ : β.k ≠ 0) (hkγ : γ.k ≠ 0)
    (hkxα : α.kx ≠ 0) (hkxβ : β.kx ≠ 0) (hkxγ : γ.kx ≠ 0)
    (hres_k : α.k + β.k + γ.k = 0)
    (hres_ω : boussinesqDispersion N α + boussinesqDispersion N β + boussinesqDispersion N γ = 0) :
    boussinesqVertex N α β γ = boussinesqGammaRepaired N α β γ * boussinesqDispersion N α := by
  have hKα : α.wavenumber ≠ 0 := (α.wavenumber_pos hkα).ne'
  have hKβ : β.wavenumber ≠ 0 := (β.wavenumber_pos hkβ).ne'
  have hKγ : γ.wavenumber ≠ 0 := (γ.wavenumber_pos hkγ).ne'
  have hs8 : Real.sqrt 8 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  let c₁ := α.branch.sign * α.cosAngle
  let c₂ := β.branch.sign * β.cosAngle
  let c₃ := γ.branch.sign * γ.cosAngle
  let s₁ := α.branch.sign * α.sinAngle
  let s₂ := β.branch.sign * β.sinAngle
  let s₃ := γ.branch.sign * γ.sinAngle
  let u₁ := α.branch.sign * α.wavenumber
  let u₂ := β.branch.sign * β.wavenumber
  let u₃ := γ.branch.sign * γ.wavenumber
  have hc_sum : c₁ + c₂ + c₃ = 0 := by
    have hω : N * (c₁ + c₂ + c₃) = 0 := by
      dsimp only [c₁, c₂, c₃]
      simp only [boussinesqDispersion_def] at hres_ω
      linarith
    exact (mul_eq_zero.mp hω).resolve_left hN
  have hnorm1 : c₁ ^ 2 + s₁ ^ 2 = 1 := by
    dsimp only [c₁, s₁]
    calc (α.branch.sign * α.cosAngle) ^ 2 + (α.branch.sign * α.sinAngle) ^ 2
        = α.branch.sign ^ 2 * (α.cosAngle ^ 2 + α.sinAngle ^ 2) := by ring
      _ = 1 := by rw [α.branch.sign_sq, α.cosAngle_sq_add_sinAngle_sq hkα, one_mul]
  have hnorm2 : c₂ ^ 2 + s₂ ^ 2 = 1 := by
    dsimp only [c₂, s₂]
    calc (β.branch.sign * β.cosAngle) ^ 2 + (β.branch.sign * β.sinAngle) ^ 2
        = β.branch.sign ^ 2 * (β.cosAngle ^ 2 + β.sinAngle ^ 2) := by ring
      _ = 1 := by rw [β.branch.sign_sq, β.cosAngle_sq_add_sinAngle_sq hkβ, one_mul]
  have hnorm3 : c₃ ^ 2 + s₃ ^ 2 = 1 := by
    dsimp only [c₃, s₃]
    calc (γ.branch.sign * γ.cosAngle) ^ 2 + (γ.branch.sign * γ.sinAngle) ^ 2
        = γ.branch.sign ^ 2 * (γ.cosAngle ^ 2 + γ.sinAngle ^ 2) := by ring
      _ = 1 := by rw [γ.branch.sign_sq, γ.cosAngle_sq_add_sinAngle_sq hkγ, one_mul]
  have hkx_rel : ∀ m : WaveMode2D, m.k ≠ 0 →
      m.k 0 = (m.branch.sign * m.wavenumber) * (m.branch.sign * m.cosAngle) := by
    intro m hm
    have hKm : m.wavenumber ≠ 0 := (m.wavenumber_pos hm).ne'
    rw [WaveMode2D.cosAngle_def, WaveMode2D.kx_def]
    calc m.k 0 = m.wavenumber * (m.k 0 / m.wavenumber) := (mul_div_cancel₀ _ hKm).symm
      _ = m.branch.sign ^ 2 * m.wavenumber * (m.k 0 / m.wavenumber) := by
          rw [m.branch.sign_sq, one_mul]
      _ = (m.branch.sign * m.wavenumber) * (m.branch.sign * (m.k 0 / m.wavenumber)) := by ring
  have hkz_rel : ∀ m : WaveMode2D, m.k ≠ 0 →
      m.k 1 = (m.branch.sign * m.wavenumber) * (m.branch.sign * m.sinAngle) := by
    intro m hm
    have hKm : m.wavenumber ≠ 0 := (m.wavenumber_pos hm).ne'
    rw [WaveMode2D.sinAngle_def, WaveMode2D.kz_def]
    calc m.k 1 = m.wavenumber * (m.k 1 / m.wavenumber) := (mul_div_cancel₀ _ hKm).symm
      _ = m.branch.sign ^ 2 * m.wavenumber * (m.k 1 / m.wavenumber) := by
          rw [m.branch.sign_sq, one_mul]
      _ = (m.branch.sign * m.wavenumber) * (m.branch.sign * (m.k 1 / m.wavenumber)) := by ring
  have hu_c : u₁ * c₁ + u₂ * c₂ + u₃ * c₃ = 0 := by
    have h0 : α.k 0 + β.k 0 + γ.k 0 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hres_k
    rw [hkx_rel α hkα, hkx_rel β hkβ, hkx_rel γ hkγ] at h0
    exact h0
  have hu_s : u₁ * s₁ + u₂ * s₂ + u₃ * s₃ = 0 := by
    have h1 : α.k 1 + β.k 1 + γ.k 1 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hres_k
    rw [hkz_rel α hkα, hkz_rel β hkβ, hkz_rel γ hkγ] at h1
    exact h1
  have hu2_rel : u₁ * (c₃ * s₁ - s₃ * c₁) = u₂ * (c₂ * s₃ - s₂ * c₃) := by
    linear_combination -s₃ * hu_c + c₃ * hu_s
  have hu3_rel : u₁ * (c₁ * s₂ - s₁ * c₂) = u₃ * (c₂ * s₃ - s₂ * c₃) := by
    linear_combination s₂ * hu_c - c₂ * hu_s
  have htrig_key : -(c₂ * s₃ - s₂ * c₃) * (u₂ - u₃) = u₁ * c₁ * (s₁ + s₂ + s₃) := by
    have hdiff_u : (c₂ * s₃ - s₂ * c₃) * (u₂ - u₃) =
        u₁ * ((c₃ * s₁ - s₃ * c₁) - (c₁ * s₂ - s₁ * c₂)) := by
      linear_combination -hu2_rel + hu3_rel
    have hunit_id : -((c₃ * s₁ - s₃ * c₁) - (c₁ * s₂ - s₁ * c₂)) = c₁ * (s₁ + s₂ + s₃) := by
      have hc3 : c₃ = -(c₁ + c₂) := by linarith
      rw [hc3]
      ring
    calc -(c₂ * s₃ - s₂ * c₃) * (u₂ - u₃)
        = -((c₂ * s₃ - s₂ * c₃) * (u₂ - u₃)) := by ring
      _ = -(u₁ * ((c₃ * s₁ - s₃ * c₁) - (c₁ * s₂ - s₁ * c₂))) := by rw [hdiff_u]
      _ = u₁ * (-((c₃ * s₁ - s₃ * c₁) - (c₁ * s₂ - s₁ * c₂))) := by ring
      _ = u₁ * (c₁ * (s₁ + s₂ + s₃)) := by rw [hunit_id]
      _ = u₁ * c₁ * (s₁ + s₂ + s₃) := by ring
  have hcross_eq : wavevectorCross β.k γ.k = u₂ * u₃ * (c₂ * s₃ - s₂ * c₃) := by
    unfold wavevectorCross
    rw [hkx_rel β hkβ, hkz_rel β hkβ, hkx_rel γ hkγ, hkz_rel γ hkγ]
    dsimp only [u₂, u₃, c₂, s₂, c₃, s₃]
    ring
  have hsα := horizontalSlowness_eq hN hkα hkxα
  have hsβ := horizontalSlowness_eq hN hkβ hkxβ
  have hsγ := horizontalSlowness_eq hN hkγ hkxγ
  have hquad :
      (β.wavenumber ^ 2 - γ.wavenumber ^ 2) -
        N ^ 2 * horizontalSlowness N α * (horizontalSlowness N γ - horizontalSlowness N β) =
      (u₂ - u₃) * (u₁ + u₂ + u₃) := by
    rw [hsα, hsβ, hsγ]
    dsimp only [u₁, u₂, u₃]
    have h1 : N ^ 2 * (α.branch.sign * α.wavenumber / N) *
        (γ.branch.sign * γ.wavenumber / N - β.branch.sign * β.wavenumber / N) =
        α.branch.sign * α.wavenumber *
          (γ.branch.sign * γ.wavenumber - β.branch.sign * β.wavenumber) := by
      field_simp [hN]
    rw [h1]
    linear_combination -β.wavenumber ^ 2 * β.branch.sign_sq + γ.wavenumber ^ 2 * γ.branch.sign_sq
  have hu1_ne : u₁ ≠ 0 := mul_ne_zero α.branch.sign_ne_zero hKα
  have hu2_ne : u₂ ≠ 0 := mul_ne_zero β.branch.sign_ne_zero hKβ
  have hu3_ne : u₃ ≠ 0 := mul_ne_zero γ.branch.sign_ne_zero hKγ
  have hprod_K : α.wavenumber * β.wavenumber * γ.wavenumber =
      α.branch.sign * β.branch.sign * γ.branch.sign * u₁ * u₂ * u₃ := by
    dsimp only [u₁, u₂, u₃]
    calc α.wavenumber * β.wavenumber * γ.wavenumber
        = α.branch.sign ^ 2 * β.branch.sign ^ 2 * γ.branch.sign ^ 2 *
            α.wavenumber * β.wavenumber * γ.wavenumber := by
          rw [α.branch.sign_sq, β.branch.sign_sq, γ.branch.sign_sq]; ring
      _ = α.branch.sign * β.branch.sign * γ.branch.sign *
            (α.branch.sign * α.wavenumber) * (β.branch.sign * β.wavenumber) *
            (γ.branch.sign * γ.wavenumber) := by ring
  let S_br := α.branch.sign * β.branch.sign * γ.branch.sign
  have hs_prod_ne : S_br ≠ 0 :=
    mul_ne_zero (mul_ne_zero α.branch.sign_ne_zero β.branch.sign_ne_zero) γ.branch.sign_ne_zero
  have hsq_all : S_br ^ 2 = 1 := by
    dsimp only [S_br]
    calc (α.branch.sign * β.branch.sign * γ.branch.sign) ^ 2
        = α.branch.sign ^ 2 * β.branch.sign ^ 2 * γ.branch.sign ^ 2 := by ring
      _ = 1 := by rw [α.branch.sign_sq, β.branch.sign_sq, γ.branch.sign_sq]; ring
  unfold boussinesqVertex boussinesqGammaRepaired
  rw [boussinesqDispersion_def, hcross_eq, hquad]
  have hden : Real.sqrt 8 * α.wavenumber * β.wavenumber * γ.wavenumber =
      Real.sqrt 8 * (S_br * u₁ * u₂ * u₃) := by
    dsimp only [S_br]; rw [← hprod_K]; ring
  rw [hden]
  change -(u₂ * u₃ * (c₂ * s₃ - s₂ * c₃) / (Real.sqrt 8 * (S_br * u₁ * u₂ * u₃))) *
      ((u₂ - u₃) * (u₁ + u₂ + u₃)) =
    (S_br / (N * Real.sqrt 8)) * (s₁ + s₂ + s₃) * (u₁ + u₂ + u₃) * (α.branch.sign * N * α.cosAngle)
  have hω_c1 : α.branch.sign * N * α.cosAngle = N * c₁ := by dsimp only [c₁]; ring
  rw [hω_c1]
  calc -(u₂ * u₃ * (c₂ * s₃ - s₂ * c₃) / (Real.sqrt 8 * (S_br * u₁ * u₂ * u₃))) *
        ((u₂ - u₃) * (u₁ + u₂ + u₃))
      = (u₂ * u₃ * (-(c₂ * s₃ - s₂ * c₃) * (u₂ - u₃)) * (u₁ + u₂ + u₃)) /
          (Real.sqrt 8 * (S_br * u₁ * u₂ * u₃)) := by ring
    _ = (u₂ * u₃ * (u₁ * c₁ * (s₁ + s₂ + s₃)) * (u₁ + u₂ + u₃)) /
          (Real.sqrt 8 * (S_br * u₁ * u₂ * u₃)) := by rw [htrig_key]
    _ = (1 / (S_br * Real.sqrt 8)) * (s₁ + s₂ + s₃) * (u₁ + u₂ + u₃) * c₁ := by
          field_simp [hs8, hs_prod_ne, hu1_ne, hu2_ne, hu3_ne]
    _ = (S_br ^ 2 / (S_br * Real.sqrt 8)) * (s₁ + s₂ + s₃) * (u₁ + u₂ + u₃) * c₁ := by
          rw [hsq_all]
    _ = (S_br / (N * Real.sqrt 8)) * (s₁ + s₂ + s₃) * (u₁ + u₂ + u₃) * (N * c₁) := by
          field_simp [hN, hs8, hs_prod_ne]

/-- All-plus-branch specialization: when `α.branch = β.branch = γ.branch = .plus` and `N = 1`,
`boussinesqGammaRepaired 1 α β γ` agrees identically with `boussinesqGammaPrinted α β γ`. -/
theorem boussinesqGammaRepaired_all_plus_unit_N (k_a k_b k_g : EuclideanSpace ℝ (Fin 2)) :
    boussinesqGammaRepaired 1 ⟨.plus, k_a⟩ ⟨.plus, k_b⟩ ⟨.plus, k_g⟩ =
      boussinesqGammaPrinted ⟨.plus, k_a⟩ ⟨.plus, k_b⟩ ⟨.plus, k_g⟩ := by
  unfold boussinesqGammaRepaired boussinesqGammaPrinted
  simp only [WaveBranch.sign_plus, one_mul]
  ring

/-- Genuine mixed-branch resonant-triad counterexample to the printed `eq:gamma` formula
(`main.tex` line 352): there exist `N = 1 > 0` and wave modes `α = (+1, (1, 0))`,
`β = (-1, (1, z))`, `γ = (+1, (-2, -z))` (`z ∈ [2, 3]`) satisfying `k_α + k_β + k_γ = 0`,
`ω_α + ω_β + ω_γ = 0`, `k_i ≠ 0`, `k_{ix} ≠ 0`, and `ω_i ≠ 0`, on which the PDE vertex satisfies
`boussinesqVertex 1 α β γ = boussinesqGammaRepaired 1 α β γ * boussinesqDispersion 1 α` while
`boussinesqVertex 1 α β γ ≠ boussinesqGammaPrinted α β γ * boussinesqDispersion 1 α`. -/
theorem boussinesqGammaPrinted_resonant_counterexample :
    ∃ (N : ℝ) (α β γ : WaveMode2D),
      0 < N ∧
      α.k ≠ 0 ∧ β.k ≠ 0 ∧ γ.k ≠ 0 ∧
      α.kx ≠ 0 ∧ β.kx ≠ 0 ∧ γ.kx ≠ 0 ∧
      α.k + β.k + γ.k = 0 ∧
      boussinesqDispersion N α + boussinesqDispersion N β + boussinesqDispersion N γ = 0 ∧
      boussinesqVertex N α β γ = boussinesqGammaRepaired N α β γ * boussinesqDispersion N α ∧
      boussinesqVertex N α β γ ≠ boussinesqGammaPrinted α β γ * boussinesqDispersion N α := by
  let g : ℝ → ℝ := fun z ↦ 1 - 1 / Real.sqrt (1 + z ^ 2) - 2 / Real.sqrt (4 + z ^ 2)
  have hg_cont : ContinuousOn g (Set.Icc 2 3) := by
    refine ContinuousOn.sub (ContinuousOn.sub continuousOn_const ?_) ?_
    · refine ContinuousOn.div continuousOn_const ?_ (fun z _ ↦ ?_)
      · exact (continuous_const.add (continuous_pow 2)).continuousOn.sqrt
      · exact Real.sqrt_ne_zero'.mpr (by positivity)
    · refine ContinuousOn.div continuousOn_const ?_ (fun z _ ↦ ?_)
      · exact (continuous_const.add (continuous_pow 2)).continuousOn.sqrt
      · exact Real.sqrt_ne_zero'.mpr (by positivity)
  have hg2 : g 2 < 0 := by
    dsimp only [g]
    have hs5 : Real.sqrt (1 + (2 : ℝ) ^ 2) < 5 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have hs8 : Real.sqrt (4 + (2 : ℝ) ^ 2) < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have hp5 : 0 < Real.sqrt (1 + (2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    have hp8 : 0 < Real.sqrt (4 + (2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    have h1 : (2 / 5 : ℝ) < 1 / Real.sqrt (1 + (2 : ℝ) ^ 2) := by
      have heq5 : (2 / 5 : ℝ) = 1 / (5 / 2 : ℝ) := by norm_num
      rw [heq5]
      exact div_lt_div_of_pos_left one_pos hp5 hs5
    have h2 : (2 / 3 : ℝ) < 2 / Real.sqrt (4 + (2 : ℝ) ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) hp8 hs8
    linarith
  have hg3 : 0 < g 3 := by
    dsimp only [g]
    have hs10 : (31 / 10 : ℝ) < Real.sqrt (1 + (3 : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 31 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs13 : (7 / 2 : ℝ) < Real.sqrt (4 + (3 : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h1 : 1 / Real.sqrt (1 + (3 : ℝ) ^ 2) < (10 / 31 : ℝ) := by
      have heq10 : (10 / 31 : ℝ) = 1 / (31 / 10 : ℝ) := by norm_num
      rw [heq10]
      exact div_lt_div_of_pos_left one_pos (by norm_num) hs10
    have h2 : 2 / Real.sqrt (4 + (3 : ℝ) ^ 2) < (4 / 7 : ℝ) := by
      have heq13 : (4 / 7 : ℝ) = 2 / (7 / 2 : ℝ) := by norm_num
      rw [heq13]
      exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hs13
    linarith
  have hmem0 : (0 : ℝ) ∈ Set.Icc (g 2) (g 3) := ⟨hg2.le, hg3.le⟩
  obtain ⟨z, ⟨hz2, hz3⟩, hgz⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3) hg_cont hmem0
  let α : WaveMode2D := ⟨.plus, !₂[1, 0]⟩
  let β : WaveMode2D := ⟨.minus, !₂[1, z]⟩
  let γ : WaveMode2D := ⟨.plus, !₂[-2, -z]⟩
  have hkxα : α.kx ≠ 0 := by simp [WaveMode2D.kx_def, α]
  have hkxβ : β.kx ≠ 0 := by simp [WaveMode2D.kx_def, β]
  have hkxγ : γ.kx ≠ 0 := by simp [WaveMode2D.kx_def, γ]
  have hkα : α.k ≠ 0 := fun h ↦ hkxα (by simp [WaveMode2D.kx_def, h])
  have hkβ : β.k ≠ 0 := fun h ↦ hkxβ (by simp [WaveMode2D.kx_def, h])
  have hkγ : γ.k ≠ 0 := fun h ↦ hkxγ (by simp [WaveMode2D.kx_def, h])
  have hres_k : α.k + β.k + γ.k = 0 := by
    ext i; fin_cases i
    · simp [α, β, γ]; norm_num
    · simp [α, β, γ]
  have hKα : α.wavenumber = 1 := by
    have hsq : α.wavenumber ^ 2 = 1 := by
      rw [α.wavenumber_sq]; simp [WaveMode2D.kx_def, WaveMode2D.kz_def, α]
    nlinarith [α.wavenumber_nonneg]
  have hKβ : β.wavenumber = Real.sqrt (1 + z ^ 2) := by
    have hsq : β.wavenumber ^ 2 = 1 + z ^ 2 := by
      rw [β.wavenumber_sq]; simp [WaveMode2D.kx_def, WaveMode2D.kz_def, β]
    rw [← Real.sqrt_sq β.wavenumber_nonneg, hsq]
  have hKγ : γ.wavenumber = Real.sqrt (4 + z ^ 2) := by
    have hsq : γ.wavenumber ^ 2 = 4 + z ^ 2 := by
      rw [γ.wavenumber_sq]; simp [WaveMode2D.kx_def, WaveMode2D.kz_def, γ]; ring
    rw [← Real.sqrt_sq γ.wavenumber_nonneg, hsq]
  have hres_ω :
      boussinesqDispersion 1 α + boussinesqDispersion 1 β + boussinesqDispersion 1 γ = 0 := by
    simp only [boussinesqDispersion_def, WaveMode2D.cosAngle_def, WaveMode2D.kx_def,
      hKα, hKβ, hKγ, α, β, γ, WaveBranch.sign_plus, WaveBranch.sign_minus,
      Matrix.cons_val_zero]
    dsimp only [g] at hgz
    have hrew : 1 * 1 * (1 / 1) + -1 * 1 * (1 / Real.sqrt (1 + z ^ 2)) +
        1 * 1 * (-2 / Real.sqrt (4 + z ^ 2)) =
        1 - 1 / Real.sqrt (1 + z ^ 2) - 2 / Real.sqrt (4 + z ^ 2) := by ring
    rw [hrew, hgz]
  have hrep := boussinesqVertex_eq_gammaRepaired_mul_dispersion one_ne_zero
    hkα hkβ hkγ hkxα hkxβ hkxγ hres_k hres_ω
  refine ⟨1, α, β, γ, zero_lt_one, hkα, hkβ, hkγ, hkxα, hkxβ, hkxγ, hres_k, hres_ω, hrep, ?_⟩
  rw [hrep]
  have hωα : boussinesqDispersion 1 α = 1 := by
    simp [boussinesqDispersion_def, WaveMode2D.cosAngle_def, WaveMode2D.kx_def, hKα, α]
  rw [hωα, mul_one, mul_one]
  intro hEq
  have hKb_lt_Kg : β.wavenumber < γ.wavenumber := by
    rw [hKβ, hKγ]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hu_sum_pos : 0 < α.branch.sign * α.wavenumber + β.branch.sign * β.wavenumber +
      γ.branch.sign * γ.wavenumber := by
    simp only [α, β, γ, WaveBranch.sign_plus, WaveBranch.sign_minus, one_mul, neg_one_mul]
    linarith [α.wavenumber_pos hkα]
  have hsinα : α.sinAngle = 0 := by
    simp [WaveMode2D.sinAngle_def, WaveMode2D.kz_def, α]
  have hsinβ_pos : 0 < β.sinAngle := by
    rw [WaveMode2D.sinAngle_def]
    have hkzβ : β.kz = z := by simp [WaveMode2D.kz_def, β]
    rw [hkzβ]
    exact div_pos (by linarith) (β.wavenumber_pos hkβ)
  have hsinγ_neg : γ.sinAngle < 0 := by
    rw [WaveMode2D.sinAngle_def]
    have hkzγ : γ.kz = -z := by simp [WaveMode2D.kz_def, γ]
    rw [hkzγ, neg_div]
    exact neg_neg_of_pos (div_pos (by linarith) (γ.wavenumber_pos hkγ))
  have hsinβ_gt : -γ.sinAngle < β.sinAngle := by
    rw [WaveMode2D.sinAngle_def, WaveMode2D.sinAngle_def]
    have hkzβ : β.kz = z := by simp [WaveMode2D.kz_def, β]
    have hkzγ : γ.kz = -z := by simp [WaveMode2D.kz_def, γ]
    rw [hkzβ, hkzγ, neg_div, neg_neg]
    exact div_lt_div_of_pos_left (by linarith) (β.wavenumber_pos hkβ) hKb_lt_Kg
  have hrep_pos : 0 < boussinesqGammaRepaired 1 α β γ := by
    unfold boussinesqGammaRepaired
    rw [hsinα]
    have hbr_s : α.branch.sign * β.branch.sign * γ.branch.sign = -1 := by
      simp [α, β, γ]
    have hsin_lin :
        α.branch.sign * 0 + β.branch.sign * β.sinAngle + γ.branch.sign * γ.sinAngle =
        -β.sinAngle + γ.sinAngle := by
      simp [α, β, γ]
    rw [hbr_s, hsin_lin, one_mul]
    have hfac1 : 0 < (-1 / Real.sqrt 8) * (-β.sinAngle + γ.sinAngle) := by
      apply mul_pos_of_neg_of_neg
      · exact div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
      · linarith
    exact mul_pos hfac1 hu_sum_pos
  have hprint_pos_diff : boussinesqGammaPrinted α β γ < boussinesqGammaRepaired 1 α β γ := by
    unfold boussinesqGammaPrinted boussinesqGammaRepaired
    rw [hsinα]
    have hbr_s : α.branch.sign * β.branch.sign * γ.branch.sign = -1 := by
      simp [α, β, γ]
    have hsin_lin : α.branch.sign * 0 + β.branch.sign * β.sinAngle + γ.branch.sign * γ.sinAngle =
        -β.sinAngle + γ.sinAngle := by
      simp [α, β, γ]
    rw [hbr_s, hsin_lin, one_mul]
    have hlt_mid : (0 + β.sinAngle + γ.sinAngle) / Real.sqrt 8 <
        (-1 / Real.sqrt 8) * (-β.sinAngle + γ.sinAngle) := by
      have hs8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
      have heq_r : (-1 / Real.sqrt 8) * (-β.sinAngle + γ.sinAngle) =
          (β.sinAngle - γ.sinAngle) / Real.sqrt 8 := by ring
      rw [heq_r, div_lt_div_iff_of_pos_right hs8_pos]
      linarith
    exact mul_lt_mul_of_pos_right hlt_mid hu_sum_pos
  linarith

end Papers.arxiv_2311_04183
