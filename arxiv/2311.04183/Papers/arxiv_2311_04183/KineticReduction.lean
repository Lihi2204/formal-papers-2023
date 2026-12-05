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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2311_04183.ModalInteraction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triad Orthogonal Reduction, Simplified Kinetic Equation, and Conservation Laws

Formalizes the geometric orthogonal-complement argument on three-wave triads (`eq:constraints`,
`eq:23`), the simplification of the generic three-wave kinetic equation (`eq:cont`) into the
symmetric resonant form (`eq:kin sim`), the uniqueness of diagonal quadratic invariants for the
full dynamics (including the concrete Boussinesq non-conservation theorem for vertical
pseudomomentum), the emergence of `d - 1` additional pseudomomentum conservation laws on the
resonant manifold (`main.tex` lines 362–365), entropy production (`H`-theorem, line 361), and
equipartition steady states (line 388).

## Main declarations
- `Papers.arxiv_2311_04183.IsTriadConservative`: triad energy and pseudomomentum constraints
  `V_α^{βγ} + V_β^{αγ} + V_γ^{βα} = 0` and `s_α V_α^{βγ} + s_β V_β^{αγ} + s_γ V_γ^{βα} = 0`
  (`eq:constraints`).
- `Papers.arxiv_2311_04183.unique_diagonal_quadratic_invariant`,
  `Papers.arxiv_2311_04183.boussinesq_verticalSlowness_not_triad_conserved`: uniqueness of
  diagonal quadratic invariants in `span(E, P)` and concrete Boussinesq triad witness showing
  vertical slowness `s_α^z = k_z / ω_α` is not conserved by the full triad dynamics (`main.tex`
  lines 337–339).
- `Papers.arxiv_2311_04183.triad_collinear_with_frequency`,
  `Papers.arxiv_2311_04183.triad_collinear_gamma_symm`: collinearity `(V_α^{βγ}, V_β^{αγ},
  V_γ^{βα}) = Γ_{αβγ} (ω_α, ω_β, ω_γ)` on the resonant manifold (`eq:23`) and total symmetry of
  `Γ_{αβγ}` (`main.tex` line 349).
- `Papers.arxiv_2311_04183.genericCollisionIntegrand`,
  `Papers.arxiv_2311_04183.simplifiedCollisionIntegrand`,
  `Papers.arxiv_2311_04183.kinetic_collision_integrand_eq`: reduction of `eq:cont` to
  `eq:kin sim`.
- `Papers.arxiv_2311_04183.collision_weak_symmetrization`: three-way permutation identity for
  the simplified collision integral.
- `Papers.arxiv_2311_04183.kinetic_energy_conserved`,
  `Papers.arxiv_2311_04183.kinetic_all_pseudomomenta_conserved`: conservation of energy and all
  `d` components of pseudomomentum `P^{(j)} = ∑_α (k_{α,j} / ω_α) n_α` on the resonant manifold.
- `Papers.arxiv_2311_04183.kinetic_entropy_deriv`,
  `Papers.arxiv_2311_04183.kinetic_entropy_production_nonneg`: Boltzmann-type `H`-theorem
  `dH/dt ≥ 0` for `H(t) = ∑_{α ∈ S} Real.log (n_α(t))` (`main.tex` line 361).
- `Papers.arxiv_2311_04183.equipartition_is_steady`: equipartition `n_α = c` annihilates the
  simplified collision integrand on the resonant manifold.

## Source correspondence
- `main.tex` (`arXiv:2311.04183v1`), lines 318–366 and 388:
  `eq:cont`, `eq:constraints`, `eq:23`, `eq:kin sim`, vertical pseudomomentum non-conservation in
  the full flow vs conservation in the kinetic equation, and entropy `H(t) = ∫ dα log n_α`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2311_04183

/-- Triad conservation constraints (`eq:constraints`, lines 331–332) for energy `E = ∑ E_α`
and horizontal pseudomomentum `P = ∑ s_α E_α`:
`V_α^{βγ} + V_β^{αγ} + V_γ^{βα} = 0` and `s_α V_α^{βγ} + s_β V_β^{αγ} + s_γ V_γ^{βα} = 0`. -/
def IsTriadConservative (V1 V2 V3 s1 s2 s3 : ℝ) : Prop :=
  V1 + V2 + V3 = 0 ∧ s1 * V1 + s2 * V2 + s3 * V3 = 0

lemma isTriadConservative_def (V1 V2 V3 s1 s2 s3 : ℝ) :
    IsTriadConservative V1 V2 V3 s1 s2 s3 ↔
      V1 + V2 + V3 = 0 ∧ s1 * V1 + s2 * V2 + s3 * V3 = 0 := by
  unfold IsTriadConservative; exact Iff.rfl

/-- Every non-resonant Boussinesq triad (`k_α + k_β + k_γ = 0`) satisfies `IsTriadConservative`
for `V_α^{βγ}` and horizontal slownesses `s_α` (`eq:constraints`, `main.tex` lines 331–332). -/
theorem boussinesqVertex_isTriadConservative {N : ℝ} (hN : N ≠ 0)
    {α β γ : WaveMode2D}
    (hkα : α.k ≠ 0) (hkβ : β.k ≠ 0) (hkγ : γ.k ≠ 0)
    (hkxα : α.kx ≠ 0) (hkxβ : β.kx ≠ 0) (hkxγ : γ.kx ≠ 0)
    (hres_k : α.k + β.k + γ.k = 0) :
    IsTriadConservative
      (boussinesqVertex N α β γ) (boussinesqVertex N β α γ) (boussinesqVertex N γ β α)
      (horizontalSlowness N α) (horizontalSlowness N β) (horizontalSlowness N γ) :=
  ⟨boussinesqVertex_triad_energy_conserved hN hkα hkβ hkγ hkxα hkxβ hkxγ hres_k,
   boussinesqVertex_triad_pseudomomentum_conserved hN hkα hkβ hkγ hkxα hkxβ hkxγ hres_k⟩

private lemma orthogonal_proportional_to_cross {V1 V2 V3 s1 s2 s3 : ℝ}
    (hV : IsTriadConservative V1 V2 V3 s1 s2 s3)
    (hs : ¬(s1 = s2 ∧ s2 = s3)) :
    ∃ c : ℝ, V1 = c * (s3 - s2) ∧ V2 = c * (s1 - s3) ∧ V3 = c * (s2 - s1) := by
  rcases hV with ⟨h1, h2⟩
  have h12 : V1 * (s1 - s3) = V2 * (s3 - s2) := by
    linear_combination -s3 * h1 + h2
  have h23 : V2 * (s2 - s1) = V3 * (s1 - s3) := by
    linear_combination -s1 * h1 + h2
  have h31 : V3 * (s3 - s2) = V1 * (s2 - s1) := by
    linear_combination -s2 * h1 + h2
  by_cases hn1 : s3 - s2 ≠ 0
  · refine ⟨V1 / (s3 - s2), ?_, ?_, ?_⟩
    · field_simp [hn1]
    · field_simp [hn1]; linarith
    · field_simp [hn1]; linarith
  · push Not at hn1
    have hs23 : s3 = s2 := sub_eq_zero.mp hn1
    have hn3 : s2 - s1 ≠ 0 := by
      intro hzero
      exact hs ⟨(sub_eq_zero.mp hzero).symm, hs23.symm⟩
    refine ⟨V3 / (s2 - s1), ?_, ?_, ?_⟩
    · field_simp [hn3]; linarith
    · field_simp [hn3]; linarith
    · field_simp [hn3]

private lemma orthogonal_to_cross_affine {q1 q2 q3 s1 s2 s3 : ℝ}
    (hs : ¬(s1 = s2 ∧ s2 = s3))
    (hq : q1 * (s3 - s2) + q2 * (s1 - s3) + q3 * (s2 - s1) = 0) :
    ∃ a b : ℝ, q1 = a + b * s1 ∧ q2 = a + b * s2 ∧ q3 = a + b * s3 := by
  by_cases hs12 : s2 - s1 ≠ 0
  · refine ⟨q1 - ((q2 - q1) / (s2 - s1)) * s1, (q2 - q1) / (s2 - s1), ?_, ?_, ?_⟩
    · ring
    · field_simp [hs12]; ring
    · field_simp [hs12]; linarith
  · push Not at hs12
    have hs_eq12 : s1 = s2 := (sub_eq_zero.mp hs12).symm
    have hs23 : s3 - s2 ≠ 0 := by
      intro hzero
      exact hs ⟨hs_eq12, (sub_eq_zero.mp hzero).symm⟩
    have hq12 : q1 = q2 := by
      rw [hs_eq12] at hq
      have hfac : (q1 - q2) * (s3 - s2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hs23)
    refine ⟨q2 - ((q3 - q2) / (s3 - s2)) * s2, (q3 - q2) / (s3 - s2), ?_, ?_, ?_⟩
    · rw [hs_eq12, hq12]; ring
    · ring
    · field_simp [hs23]; ring

/-- Uniqueness of diagonal quadratic invariants (`main.tex` lines 337–339):
if `(V₁, V₂, V₃) ≠ 0` is orthogonal to `(1, 1, 1)` and `(s₁, s₂, s₃)` in `ℝ³` with
`¬(s₁ = s₂ ∧ s₂ = s₃)`, then any vector `(q₁, q₂, q₃)` orthogonal to `(V₁, V₂, V₃)` must be a
linear combination `q_i = a + b s_i`. -/
theorem unique_diagonal_quadratic_invariant {V1 V2 V3 s1 s2 s3 q1 q2 q3 : ℝ}
    (hV : IsTriadConservative V1 V2 V3 s1 s2 s3)
    (hs : ¬(s1 = s2 ∧ s2 = s3))
    (hnonzero : V1 ≠ 0 ∨ V2 ≠ 0 ∨ V3 ≠ 0)
    (hq : q1 * V1 + q2 * V2 + q3 * V3 = 0) :
    ∃ a b : ℝ, q1 = a + b * s1 ∧ q2 = a + b * s2 ∧ q3 = a + b * s3 := by
  obtain ⟨c, hV1, hV2, hV3⟩ := orthogonal_proportional_to_cross hV hs
  have hc : c ≠ 0 := by
    intro hc0
    subst hc0
    rcases hnonzero with h | h | h
    · exact h (by rw [hV1]; ring)
    · exact h (by rw [hV2]; ring)
    · exact h (by rw [hV3]; ring)
  have hq_cross : q1 * (s3 - s2) + q2 * (s1 - s3) + q3 * (s2 - s1) = 0 := by
    have hmul : c * (q1 * (s3 - s2) + q2 * (s1 - s3) + q3 * (s2 - s1)) = 0 := by
      calc c * (q1 * (s3 - s2) + q2 * (s1 - s3) + q3 * (s2 - s1)) =
            q1 * (c * (s3 - s2)) + q2 * (c * (s1 - s3)) + q3 * (c * (s2 - s1)) := by ring
        _ = q1 * V1 + q2 * V2 + q3 * V3 := by rw [← hV1, ← hV2, ← hV3]
        _ = 0 := hq
    exact (mul_eq_zero.mp hmul).resolve_left hc
  exact orthogonal_to_cross_affine hs hq_cross

/-- Non-conservation of vertical pseudomomentum in the full 2D Boussinesq dynamics
(`main.tex` lines 338–339): there exist `N = 1 > 0` and wave modes `α = (+1, (3, 4))`,
`β = (+1, (1, -2))`, `γ = (+1, (-4, -2))` (`k_α + k_β + k_γ = 0`, `k_i ≠ 0`, `k_{ix} ≠ 0`) with
non-degenerate `V` and distinct horizontal slownesses `s_i^x`, such that vertical slowness
`s_i^z = k_{iz} / ω_i` is not an affine function `a + b s_i^x` and hence fails triad conservation:
`s_α^z V_α^{βγ} + s_β^z V_β^{αγ} + s_γ^z V_γ^{βα} ≠ 0`. -/
theorem boussinesq_verticalSlowness_not_triad_conserved :
    ∃ (N : ℝ) (α β γ : WaveMode2D),
      0 < N ∧
      α.k ≠ 0 ∧ β.k ≠ 0 ∧ γ.k ≠ 0 ∧
      α.kx ≠ 0 ∧ β.kx ≠ 0 ∧ γ.kx ≠ 0 ∧
      α.k + β.k + γ.k = 0 ∧
      boussinesqVertex N α β γ ≠ 0 ∧
      verticalSlowness N α * boussinesqVertex N α β γ +
        verticalSlowness N β * boussinesqVertex N β α γ +
        verticalSlowness N γ * boussinesqVertex N γ β α ≠ 0 := by
  let α : WaveMode2D := ⟨.plus, !₂[3, 4]⟩
  let β : WaveMode2D := ⟨.plus, !₂[1, -2]⟩
  let γ : WaveMode2D := ⟨.plus, !₂[-4, -2]⟩
  have hkxα : α.kx ≠ 0 := by simp [WaveMode2D.kx_def, α]
  have hkxβ : β.kx ≠ 0 := by simp [WaveMode2D.kx_def, β]
  have hkxγ : γ.kx ≠ 0 := by simp [WaveMode2D.kx_def, γ]
  have hkα : α.k ≠ 0 := fun h ↦ hkxα (by simp [WaveMode2D.kx_def, h])
  have hkβ : β.k ≠ 0 := fun h ↦ hkxβ (by simp [WaveMode2D.kx_def, h])
  have hkγ : γ.k ≠ 0 := fun h ↦ hkxγ (by simp [WaveMode2D.kx_def, h])
  have hres_k : α.k + β.k + γ.k = 0 := by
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
    rw [boussinesqVertex_def, hsα, hsβ, hsγ]
    have hcr : wavevectorCross β.k γ.k = -10 := by
      rw [wavevectorCross_def]; simp [β, γ]; norm_num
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
  refine ⟨1, α, β, γ, zero_lt_one, hkα, hkβ, hkγ, hkxα, hkxβ, hkxγ, hres_k, hV_ne, ?_⟩
  intro hq
  have hcons := boussinesqVertex_isTriadConservative one_ne_zero hkα hkβ hkγ hkxα hkxβ hkxγ hres_k
  have hsxα : horizontalSlowness 1 α = 5 := by
    rw [horizontalSlowness_eq one_ne_zero hkα hkxα, hKα]
    simp [α]
  have hsxβ : horizontalSlowness 1 β = β.wavenumber := by
    rw [horizontalSlowness_eq one_ne_zero hkβ hkxβ]
    simp [β]
  have hsxγ : horizontalSlowness 1 γ = 2 * β.wavenumber := by
    rw [horizontalSlowness_eq one_ne_zero hkγ hkxγ, hKγ_eq]
    simp [γ]
  have hsx_distinct : ¬(horizontalSlowness 1 α = horizontalSlowness 1 β ∧
      horizontalSlowness 1 β = horizontalSlowness 1 γ) := by
    rw [hsxβ, hsxγ]
    rintro ⟨_, h23⟩
    linarith [hKβ_pos]
  obtain ⟨a, b, hq1, hq2, hq3⟩ :=
    (unique_diagonal_quadratic_invariant hcons hsx_distinct (Or.inl hV_ne) hq)
  have hszα : verticalSlowness 1 α = 20 / 3 := by
    simp only [verticalSlowness_def, boussinesqDispersion_def, WaveMode2D.cosAngle_def,
      WaveMode2D.kx_def, WaveMode2D.kz_def, hKα, α, WaveBranch.sign_plus]
    norm_num
  have hszβ : verticalSlowness 1 β = -2 * β.wavenumber := by
    simp only [verticalSlowness_def, boussinesqDispersion_def, WaveMode2D.cosAngle_def,
      WaveMode2D.kx_def, WaveMode2D.kz_def, β, WaveBranch.sign_plus]
    have hKβ_ne : β.wavenumber ≠ 0 := hKβ_pos.ne'
    field_simp [hKβ_ne]
    norm_num
  have hszγ : verticalSlowness 1 γ = β.wavenumber := by
    simp only [verticalSlowness_def, boussinesqDispersion_def, WaveMode2D.cosAngle_def,
      WaveMode2D.kx_def, WaveMode2D.kz_def, hKγ_eq, γ, WaveBranch.sign_plus]
    have hKβ_ne : β.wavenumber ≠ 0 := hKβ_pos.ne'
    field_simp [hKβ_ne]
    norm_num
  rw [hszα, hsxα] at hq1
  rw [hszβ, hsxβ] at hq2
  rw [hszγ, hsxγ] at hq3
  have hb3 : b * β.wavenumber = 3 * β.wavenumber := by linarith
  have hb : b = 3 := mul_right_cancel₀ hKβ_pos.ne' hb3
  rw [hb] at hq1 hq2
  have ha : a = -5 * β.wavenumber := by linarith
  rw [ha] at hq1
  nlinarith [hKβ_sq, hKβ_pos]


/-- Collinearity on the resonant manifold (`eq:23`, lines 340–349):
if `(V_α^{βγ}, V_β^{αγ}, V_γ^{βα})` satisfies the energy and horizontal pseudomomentum triad
constraints (`eq:constraints`) and `(ω_α, ω_β, ω_γ) ≠ 0` lies on the resonant manifold
`ω_α + ω_β + ω_γ = 0`, `k_{αx} + k_{βx} + k_{γx} = 0` with linearly independent slownesses
`s_i = k_{ix} / ω_i`, then there exists a unique scalar `Γ_{αβγ} ∈ ℝ` such that
`V_α^{βγ} = Γ_{αβγ} ω_α`, `V_β^{αγ} = Γ_{αβγ} ω_β`, and `V_γ^{βα} = Γ_{αβγ} ω_γ`. -/
theorem triad_collinear_with_frequency {V1 V2 V3 ω1 ω2 ω3 kx1 kx2 kx3 : ℝ}
    (hω1 : ω1 ≠ 0) (hω2 : ω2 ≠ 0) (hω3 : ω3 ≠ 0)
    (hV : IsTriadConservative V1 V2 V3 (kx1 / ω1) (kx2 / ω2) (kx3 / ω3))
    (hs : ¬(kx1 / ω1 = kx2 / ω2 ∧ kx2 / ω2 = kx3 / ω3))
    (hres_ω : ω1 + ω2 + ω3 = 0)
    (hres_kx : kx1 + kx2 + kx3 = 0) :
    ∃! Γ : ℝ, V1 = Γ * ω1 ∧ V2 = Γ * ω2 ∧ V3 = Γ * ω3 := by
  have hω_cons : IsTriadConservative ω1 ω2 ω3 (kx1 / ω1) (kx2 / ω2) (kx3 / ω3) := by
    refine ⟨hres_ω, ?_⟩
    have h1 : (kx1 / ω1) * ω1 = kx1 := div_mul_cancel₀ kx1 hω1
    have h2 : (kx2 / ω2) * ω2 = kx2 := div_mul_cancel₀ kx2 hω2
    have h3 : (kx3 / ω3) * ω3 = kx3 := div_mul_cancel₀ kx3 hω3
    linarith
  obtain ⟨cV, hV1, hV2, hV3⟩ := orthogonal_proportional_to_cross hV hs
  obtain ⟨cω, hω1_eq, hω2_eq, hω3_eq⟩ := orthogonal_proportional_to_cross hω_cons hs
  have hcω : cω ≠ 0 := by
    intro hc0
    have h0 : ω1 = 0 := by rw [hω1_eq, hc0]; ring
    exact hω1 h0
  refine ⟨cV / cω, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hV1, hω1_eq]; field_simp [hcω]
  · rw [hV2, hω2_eq]; field_simp [hcω]
  · rw [hV3, hω3_eq]; field_simp [hcω]
  · rintro Γ' ⟨h1', _, _⟩
    have : Γ' * ω1 = (cV / cω) * ω1 := by
      rw [← h1', hV1, hω1_eq]
      field_simp [hcω]
    exact mul_right_cancel₀ hω1 this

/-- Total permutation symmetry of the collinearity factor `Γ_{αβγ} = V_α^{βγ} / ω_α`
(`main.tex` line 349): whenever `V` is symmetric in its upper two indices (`V α β γ = V α γ β`)
and `V α β γ = Γ_{αβγ} ω α`, `V β α γ = Γ_{αβγ} ω β`, `V γ β α = Γ_{αβγ} ω γ` with
`ω α, ω β, ω γ ≠ 0`, `Γ_{αβγ}` is invariant under all swaps `(α ↔ β)` and `(β ↔ γ)`. -/
theorem triad_collinear_gamma_symm {ι : Type*}
    (V : ι → ι → ι → ℝ) (ω : ι → ℝ) (Γ : ι → ι → ι → ℝ)
    (hV_symm : ∀ a b g, V a b g = V a g b)
    (hcol : ∀ a b g,
      V a b g = Γ a b g * ω a ∧
      V b a g = Γ a b g * ω b ∧
      V g b a = Γ a b g * ω g)
    (hω_ne : ∀ a, ω a ≠ 0) (α β γ : ι) :
    Γ α β γ = Γ β α γ ∧ Γ α β γ = Γ α γ β := by
  constructor
  · have h1 := (hcol α β γ).2.1
    have h2 := (hcol β α γ).1
    have hprod : Γ α β γ * ω β = Γ β α γ * ω β := by linarith
    exact mul_right_cancel₀ (hω_ne β) hprod
  · have h1 := (hcol α β γ).1
    have h2 := (hcol α γ β).1
    have hvs := hV_symm α β γ
    have hprod : Γ α β γ * ω α = Γ α γ β * ω α := by linarith
    exact mul_right_cancel₀ (hω_ne α) hprod

/-- Generic three-wave collision integrand in `eq:cont` (line 321):
`V_α^{βγ} (V_β^{αγ} n_α n_γ + V_γ^{αβ} n_β n_α + V_α^{βγ} n_β n_γ)`. -/
def genericCollisionIntegrand (V_abg V_bag V_gab n_a n_b n_g : ℝ) : ℝ :=
  V_abg * (V_bag * n_a * n_g + V_gab * n_b * n_a + V_abg * n_b * n_g)

/-- Simplified three-wave collision integrand in `eq:kin sim` (lines 358–359):
`ω_α Γ_{αβγ}² (ω_α n_β n_γ + ω_β n_α n_γ + ω_γ n_α n_β)`. -/
def simplifiedCollisionIntegrand (Γ ω_a ω_b ω_g n_a n_b n_g : ℝ) : ℝ :=
  ω_a * Γ ^ 2 * (ω_a * n_b * n_g + ω_b * n_a * n_g + ω_g * n_a * n_b)

lemma simplifiedCollisionIntegrand_def (Γ ω_a ω_b ω_g n_a n_b n_g : ℝ) :
    simplifiedCollisionIntegrand Γ ω_a ω_b ω_g n_a n_b n_g =
      ω_a * Γ ^ 2 * (ω_a * n_b * n_g + ω_b * n_a * n_g + ω_g * n_a * n_b) := by
  unfold simplifiedCollisionIntegrand; rfl

/-- Exact algebraic reduction of the generic three-wave collision integrand (`eq:cont`) to the
simplified symmetric form (`eq:kin sim`) when `V_α^{βγ} = Γ_{αβγ} ω_α`,
`V_β^{αγ} = Γ_{αβγ} ω_β`, and `V_γ^{αβ} = Γ_{αβγ} ω_γ` (`eq:23`). -/
theorem kinetic_collision_integrand_eq (Γ ω_a ω_b ω_g n_a n_b n_g : ℝ) :
    genericCollisionIntegrand (Γ * ω_a) (Γ * ω_b) (Γ * ω_g) n_a n_b n_g =
      simplifiedCollisionIntegrand Γ ω_a ω_b ω_g n_a n_b n_g := by
  unfold genericCollisionIntegrand simplifiedCollisionIntegrand
  ring

private lemma finset_sum_triple_cyc {ι : Type*} (S : Finset ι) (F : ι → ι → ι → ℝ) :
    ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S, F α β γ =
      ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S, F β γ α := by
  calc ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S, F α β γ
      = ∑ α ∈ S, ∑ γ ∈ S, ∑ β ∈ S, F α β γ := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        exact Finset.sum_comm
    _ = ∑ γ ∈ S, ∑ α ∈ S, ∑ β ∈ S, F α β γ := Finset.sum_comm
    _ = ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S, F β γ α := rfl

/-- Three-way cyclic symmetrization of the simplified collision kernel (`main.tex` lines 361–365):
for any symmetric resonant weight `W(α, β, γ)` and test observable `ψ : ι → ℝ`,
`∑_{α, β, γ} W(α, β, γ) ψ(α) ω(α) Q(α, β, γ) =
  (1/3) ∑_{α, β, γ} W(α, β, γ) (ψ(α) ω(α) + ψ(β) ω(β) + ψ(γ) ω(γ)) Q(α, β, γ)`
where `Q(α, β, γ) = ω(α) n(β) n(γ) + ω(β) n(α) n(γ) + ω(γ) n(α) n(β)`. -/
theorem collision_weak_symmetrization {ι : Type*} (S : Finset ι)
    (W : ι → ι → ι → ℝ)
    (hW_cyc : ∀ α β γ, W α β γ = W β γ α)
    (ω n ψ : ι → ℝ) :
    ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S,
      W α β γ * ψ α * ω α * (ω α * n β * n γ + ω β * n α * n γ + ω γ * n α * n β) =
    (1 / 3 : ℝ) * ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S,
      W α β γ * (ψ α * ω α + ψ β * ω β + ψ γ * ω γ) *
        (ω α * n β * n γ + ω β * n α * n γ + ω γ * n α * n β) := by
  let Q : ι → ι → ι → ℝ := fun α β γ ↦ ω α * n β * n γ + ω β * n α * n γ + ω γ * n α * n β
  have hQ_cyc : ∀ α β γ, Q α β γ = Q β γ α := by
    intro α β γ
    dsimp only [Q]
    ring
  have hsum1 : ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S, W α β γ * ψ α * ω α * Q α β γ =
      ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S, W α β γ * ψ β * ω β * Q α β γ := by
    rw [finset_sum_triple_cyc S (fun α β γ ↦ W α β γ * ψ α * ω α * Q α β γ)]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [hW_cyc α β γ, hQ_cyc α β γ]
  have hsum2 : ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S, W α β γ * ψ β * ω β * Q α β γ =
      ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S, W α β γ * ψ γ * ω γ * Q α β γ := by
    rw [finset_sum_triple_cyc S (fun α β γ ↦ W α β γ * ψ β * ω β * Q α β γ)]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [hW_cyc α β γ, hQ_cyc α β γ]
  have h3 : 3 * (∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S, W α β γ * ψ α * ω α * Q α β γ) =
      ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S,
        W α β γ * (ψ α * ω α + ψ β * ω β + ψ γ * ω γ) * Q α β γ := by
    calc 3 * (∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S, W α β γ * ψ α * ω α * Q α β γ)
        = (∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S, W α β γ * ψ α * ω α * Q α β γ) +
          (∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S, W α β γ * ψ β * ω β * Q α β γ) +
          (∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S, W α β γ * ψ γ * ω γ * Q α β γ) := by
          linarith [hsum1, hsum2]
      _ = ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S,
            W α β γ * (ψ α * ω α + ψ β * ω β + ψ γ * ω γ) * Q α β γ := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          ring
  linarith

/-- Conservation of total wave energy `E = ∑_α n_α` under the simplified kinetic equation
(`main.tex` line 361) whenever `W(α, β, γ)` is supported on the frequency-resonant manifold
`ω_α + ω_β + ω_γ = 0`. -/
theorem kinetic_energy_conserved {ι : Type*} (S : Finset ι)
    (W : ι → ι → ι → ℝ)
    (hW_cyc : ∀ α β γ, W α β γ = W β γ α)
    (ω n : ι → ℝ)
    (hres : ∀ α β γ, W α β γ ≠ 0 → ω α + ω β + ω γ = 0) :
    ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S,
      W α β γ * ω α * (ω α * n β * n γ + ω β * n α * n γ + ω γ * n α * n β) = 0 := by
  have hsymm := collision_weak_symmetrization S W hW_cyc ω n (fun _ ↦ 1)
  simp only [mul_one, one_mul] at hsymm
  rw [hsymm]
  suffices hzero : ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S,
      W α β γ * (ω α + ω β + ω γ) *
        (ω α * n β * n γ + ω β * n α * n γ + ω γ * n α * n β) = 0 by
    rw [hzero, mul_zero]
  refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
  by_cases hW0 : W α β γ = 0
  · simp [hW0]
  · rw [hres α β γ hW0]
    ring

/-- Conservation of **all `d` components of pseudomomentum** (`main.tex` lines 362–365):
for any dimension `d`, any coordinate `j : Fin d`, and slowness `s_α^{(j)} = k_{α, j} / ω_α`,
the `j`-th pseudomomentum `P^{(j)} = ∑_α s_α^{(j)} n_α` is conserved by the simplified kinetic
equation on the wavenumber-resonant manifold `k_α + k_β + k_γ = 0`. In `d = 2` Boussinesq,
this includes the vertical pseudomomentum `P^z = ∫ dα (k_z / ω_α) n_α`. -/
theorem kinetic_all_pseudomomenta_conserved {ι : Type*} {d : ℕ} (S : Finset ι)
    (W : ι → ι → ι → ℝ)
    (hW_cyc : ∀ α β γ, W α β γ = W β γ α)
    (ω n : ι → ℝ) (k : ι → EuclideanSpace ℝ (Fin d))
    (hω_ne : ∀ α, ω α ≠ 0)
    (hres_k : ∀ α β γ, W α β γ ≠ 0 → k α + k β + k γ = 0)
    (j : Fin d) :
    ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S,
      W α β γ * (k α j / ω α) * ω α *
        (ω α * n β * n γ + ω β * n α * n γ + ω γ * n α * n β) = 0 := by
  have hsymm := collision_weak_symmetrization S W hW_cyc ω n (fun α ↦ k α j / ω α)
  rw [hsymm]
  suffices hzero : ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S,
      W α β γ * ((k α j / ω α) * ω α + (k β j / ω β) * ω β + (k γ j / ω γ) * ω γ) *
        (ω α * n β * n γ + ω β * n α * n γ + ω γ * n α * n β) = 0 by
    rw [hzero, mul_zero]
  refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
  by_cases hW0 : W α β γ = 0
  · simp [hW0]
  · have hkj : k α j + k β j + k γ j = 0 := by
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) (hres_k α β γ hW0)
      simpa using hk
    rw [div_mul_cancel₀ _ (hω_ne α), div_mul_cancel₀ _ (hω_ne β),
      div_mul_cancel₀ _ (hω_ne γ), hkj]
    simp

/-- Entropy production identity (`main.tex` line 361): for positive spectral energy densities
`n_α(t) > 0` evolving under the simplified kinetic equation
`dn_α / dt = ∑_{β, γ ∈ S} W(α, β, γ) ω_α Q(α, β, γ)`, the Boltzmann wave entropy
`H(t) = ∑_{α ∈ S} Real.log (n_α(t))` has derivative
`dH/dt = ∑_{α, β, γ ∈ S} W(α, β, γ) (1 / n_α(t)) ω_α Q(α, β, γ)`. -/
theorem kinetic_entropy_deriv {ι : Type*} (S : Finset ι)
    (W : ι → ι → ι → ℝ) (ω : ι → ℝ) (n : ℝ → ι → ℝ) (t : ℝ)
    (hn_pos : ∀ α ∈ S, 0 < n t α)
    (hode : ∀ α ∈ S,
      HasDerivAt (fun s ↦ n s α)
        (∑ β ∈ S, ∑ γ ∈ S,
          W α β γ * ω α *
            (ω α * n t β * n t γ + ω β * n t α * n t γ + ω γ * n t α * n t β)) t) :
    HasDerivAt (fun s ↦ ∑ α ∈ S, Real.log (n s α))
      (∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S,
        W α β γ * (1 / n t α) * ω α *
          (ω α * n t β * n t γ + ω β * n t α * n t γ + ω γ * n t α * n t β)) t := by
  have hterm : ∀ α ∈ S,
      HasDerivAt (fun s ↦ Real.log (n s α))
        (∑ β ∈ S, ∑ γ ∈ S,
          W α β γ * (1 / n t α) * ω α *
            (ω α * n t β * n t γ + ω β * n t α * n t γ + ω γ * n t α * n t β)) t := by
    intro α hα
    have hlog := HasDerivAt.log (hode α hα) (hn_pos α hα).ne'
    have hval :
        (∑ β ∈ S, ∑ γ ∈ S,
          W α β γ * ω α *
            (ω α * n t β * n t γ + ω β * n t α * n t γ + ω γ * n t α * n t β)) / n t α =
        ∑ β ∈ S, ∑ γ ∈ S,
          W α β γ * (1 / n t α) * ω α *
            (ω α * n t β * n t γ + ω β * n t α * n t γ + ω γ * n t α * n t β) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      ring
    exact hval ▸ hlog
  convert HasDerivAt.sum fun α hα ↦ hterm α hα using 1
  ext s
  simp

/-- Boltzmann-type `H`-theorem (`main.tex` line 361): for positive spectral energy density
`n_α > 0` and non-negative symmetric resonant weight `W(α, β, γ) ≥ 0`, the time derivative of the
wave entropy `H = ∑_α Real.log n_α` is non-negative:
`dH/dt = ∑_{α, β, γ} W(α, β, γ) (ω_α / n_α) Q(α, β, γ) =
  (1/3) ∑_{α, β, γ} W(α, β, γ) Q(α, β, γ)² / (n_α n_β n_γ) ≥ 0`. -/
theorem kinetic_entropy_production_nonneg {ι : Type*} (S : Finset ι)
    (W : ι → ι → ι → ℝ)
    (hW_cyc : ∀ α β γ, W α β γ = W β γ α)
    (hW_nonneg : ∀ α β γ, 0 ≤ W α β γ)
    (ω n : ι → ℝ)
    (hn_pos : ∀ α, 0 < n α) :
    0 ≤ ∑ α ∈ S, ∑ β ∈ S, ∑ γ ∈ S,
      W α β γ * (1 / n α) * ω α *
        (ω α * n β * n γ + ω β * n α * n γ + ω γ * n α * n β) := by
  have hsymm := collision_weak_symmetrization S W hW_cyc ω n (fun α ↦ 1 / n α)
  rw [hsymm]
  apply mul_nonneg (by norm_num)
  refine Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ Finset.sum_nonneg fun γ _ ↦ ?_
  have hna : n α ≠ 0 := (hn_pos α).ne'
  have hnb : n β ≠ 0 := (hn_pos β).ne'
  have hnc : n γ ≠ 0 := (hn_pos γ).ne'
  have hident :
      ((1 / n α) * ω α + (1 / n β) * ω β + (1 / n γ) * ω γ) *
        (ω α * n β * n γ + ω β * n α * n γ + ω γ * n α * n β) =
      (ω α * n β * n γ + ω β * n α * n γ + ω γ * n α * n β) ^ 2 / (n α * n β * n γ) := by
    field_simp [hna, hnb, hnc]
  rw [mul_assoc (W α β γ), hident]
  apply mul_nonneg (hW_nonneg α β γ)
  exact div_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (hn_pos α).le (hn_pos β).le) (hn_pos γ).le)

/-- Equipartition steady solution (`main.tex` line 388): for constant energy density
`n_α = c` (`w = 0`), the simplified collision integrand vanishes identically on the resonant
manifold `ω_α + ω_β + ω_γ = 0`. -/
theorem equipartition_is_steady (Γ ω_a ω_b ω_g c : ℝ) (hres : ω_a + ω_b + ω_g = 0) :
    simplifiedCollisionIntegrand Γ ω_a ω_b ω_g c c c = 0 := by
  unfold simplifiedCollisionIntegrand
  have hfac : ω_a * c * c + ω_b * c * c + ω_g * c * c = (ω_a + ω_b + ω_g) * c ^ 2 := by ring
  rw [hfac, hres]
  ring

end Papers.arxiv_2311_04183
