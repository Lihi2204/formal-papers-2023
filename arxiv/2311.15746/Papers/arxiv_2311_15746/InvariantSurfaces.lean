module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15746.KeplerBoundedness

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Invariant Surfaces and Parameter Regimes

Formalization of Section 3 (amplitude/phase invariants, parameter regimes, and cylindrical and
Cartesian invariant surface loci) of the Heisenberg Kepler problem:
- Conserved amplitude $J = \sqrt{F_1^2 + F_2^2}$ and phase offset $\theta_0 \in [0, \pi)$,
  together with the general ($F_3 > 0, J > 0$), minimum-energy ($F_3 > 0, J = 0$), and degenerate
  ($F_3 = 0$) parameter regimes.
- Invariant surfaces in cylindrical (`invariantSurfaceCyl`) and Cartesian (`invariantSurfaceCart`)
  coordinates, the physical negative-energy bounded sublevel surface (`invariantSurfaceCartBounded`,
  `invariantSurfaceCylBounded`), and pointwise membership, minimum-energy ellipsoid, and
  degenerate-line characterizations.

## Main declarations

- **Amplitude, phase offset & regimes**: `firstIntegralJ`, `firstIntegralJ_def`,
  `firstIntegralJ_nonneg`, `firstIntegralJ_eq_sqrt`, `existsUnique_phaseOffset`, `phaseOffset`,
  `phaseOffset_def`, `phaseOffset_mem_Ico`, `sin_two_mul_phaseOffset`, `cos_two_mul_phaseOffset`,
  `phaseOffset_eq`, `firstIntegral_sin_add_cos_eq_cos_sub`, `hamiltonian_gt_of_general_regime`,
  `min_energy_regime_eq`, `degenerate_regime_eq`.
- **Invariant surfaces**: `invariantSurfaceCyl`, `invariantSurfaceCyl_def`,
  `mem_invariantSurfaceCyl_iff`, `invariantSurfaceCart`, `invariantSurfaceCart_def`,
  `mem_invariantSurfaceCart_iff`, `cylToCart_pos_mem_invariantSurfaceCart_iff`,
  `invariantSurfaceCartBounded`, `invariantSurfaceCartBounded_def`,
  `mem_invariantSurfaceCartBounded_iff`, `invariantSurfaceCylBounded`,
  `invariantSurfaceCylBounded_def`, `mem_invariantSurfaceCylBounded_iff`,
  `cylToCart_pos_mem_invariantSurfaceCartBounded_iff`, `mem_invariantSurfaceCyl_of_pos`,
  `mem_invariantSurfaceCart_of_pos`, `mem_invariantSurfaceCartBounded_of_neg_hamiltonian`,
  `ellipsoid_eq_of_min_energy`, `degenerate_line_of_F3_eq_zero`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 3):
- Amplitude $J$, phase offset $\theta_0 \in [0, \pi)$, and three parameter regimes:
  `firstIntegralJ`, `existsUnique_phaseOffset`, `phaseOffset`,
  `hamiltonian_gt_of_general_regime`, `min_energy_regime_eq`, `degenerate_regime_eq`.
- `\label{PropSurfaces}`, `\eqref{EqSurface}`, `\eqref{EqSurfaceMinH}`,
  `\eqref{EqSurfaceMinF3}`: `invariantSurfaceCyl`, `invariantSurfaceCart`,
  `invariantSurfaceCartBounded`, `invariantSurfaceCylBounded`, `mem_invariantSurfaceCyl_of_pos`,
  `ellipsoid_eq_of_min_energy`, `degenerate_line_of_F3_eq_zero`.

## Formalization Notes

In `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 3), the
raw negative-energy surface equation `\eqref{EqSurface}` admits an unbounded outer sheet (proved
in `SurfaceQuarticBranches.lean`); restricting by the Korányi energy bound
$\rho(x, y, z)^2 \le k / |H|$ selects the compact inner sheet `invariantSurfaceCartBounded`
(`mem_invariantSurfaceCartBounded_of_neg_hamiltonian`).
-/

@[expose] public section

namespace Papers.arxiv_2311_15746

open Set
open scoped Topology

namespace HeisenbergKepler

/-! ### 1. Conserved Amplitude J, Phase Offset, and Parameter Regimes -/

section AmplitudeAndPhase

/-- Conserved amplitude `J = √(F₁^2 + F₂^2)` associated with the quadratic integrals `F₁, F₂`. -/
noncomputable def firstIntegralJ (k : ℝ) (u : Fin 5 → ℝ) : ℝ :=
  √(firstIntegralF1 k u ^ 2 + firstIntegralF2 k u ^ 2)

lemma firstIntegralJ_def (k : ℝ) (u : Fin 5 → ℝ) :
    firstIntegralJ k u = √(firstIntegralF1 k u ^ 2 + firstIntegralF2 k u ^ 2) := rfl

/-- Nonnegativity of `firstIntegralJ`. -/
theorem firstIntegralJ_nonneg (k : ℝ) (u : Fin 5 → ℝ) : 0 ≤ firstIntegralJ k u :=
  Real.sqrt_nonneg _

/-- Expresses `firstIntegralJ k u` as `√(2 H F₃ + k^2)` whenever `u 0 ≠ 0`. -/
theorem firstIntegralJ_eq_sqrt (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    firstIntegralJ k u = √(2 * cylHamiltonian k u * firstIntegralF3 k u + k ^ 2) := by
  rw [firstIntegralJ_def, firstIntegralF1_sq_add_firstIntegralF2_sq k hu]

/-- Existence and uniqueness of the phase offset `θ₀ ∈ [0, π)` satisfying
`F₁ = J sin(2θ₀)` and `F₂ = J cos(2θ₀)` whenever `J = √(F₁^2 + F₂^2) > 0`. -/
theorem existsUnique_phaseOffset {F₁ F₂ : ℝ} (hJ : 0 < √(F₁ ^ 2 + F₂ ^ 2)) :
    ∃! θ₀ : ℝ, θ₀ ∈ Ico 0 Real.pi ∧
      F₁ = √(F₁ ^ 2 + F₂ ^ 2) * Real.sin (2 * θ₀) ∧
      F₂ = √(F₁ ^ 2 + F₂ ^ 2) * Real.cos (2 * θ₀) := by
  let z : ℂ := ⟨F₂, F₁⟩
  have hz_norm : ‖z‖ = √(F₁ ^ 2 + F₂ ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    ring
  have hz_ne : z ≠ 0 := by
    rw [← norm_ne_zero_iff, hz_norm]
    exact hJ.ne'
  let α : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
  have harg := Complex.arg_mem_Ioc z
  have hα_mem : α ∈ Ico 0 (2 * Real.pi) := by
    dsimp [α]
    split_ifs with h0
    · exact ⟨h0, harg.2.trans_lt (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [harg.1, Real.pi_pos], by linarith [not_le.mp h0]⟩
  have hsin_α : Real.sin α = Real.sin z.arg := by
    dsimp [α]
    split_ifs with h0
    · rfl
    · exact Real.sin_add_two_pi z.arg
  have hcos_α : Real.cos α = Real.cos z.arg := by
    dsimp [α]
    split_ifs with h0
    · rfl
    · exact Real.cos_add_two_pi z.arg
  refine ⟨α / 2, ⟨⟨by linarith [hα_mem.1], by linarith [hα_mem.2]⟩, ?_, ?_⟩, ?_⟩
  · rw [show 2 * (α / 2) = α by ring, hsin_α, ← hz_norm]
    exact (Complex.norm_mul_sin_arg z).symm
  · rw [show 2 * (α / 2) = α by ring, hcos_α, ← hz_norm]
    exact (Complex.norm_mul_cos_arg z).symm
  · rintro θ ⟨hθ_mem, hθ1, hθ2⟩
    have hcos_diff : Real.cos (2 * (θ - α / 2)) = 1 := by
      have hsin_eq : Real.sin (2 * θ) = Real.sin α := by
        have hm : √(F₁ ^ 2 + F₂ ^ 2) * Real.sin (2 * θ) =
            √(F₁ ^ 2 + F₂ ^ 2) * Real.sin α := by
          rw [← hθ1, hsin_α, ← hz_norm, Complex.norm_mul_sin_arg]
        exact mul_left_cancel₀ hJ.ne' hm
      have hcos_eq : Real.cos (2 * θ) = Real.cos α := by
        have hm : √(F₁ ^ 2 + F₂ ^ 2) * Real.cos (2 * θ) =
            √(F₁ ^ 2 + F₂ ^ 2) * Real.cos α := by
          rw [← hθ2, hcos_α, ← hz_norm, Complex.norm_mul_cos_arg]
        exact mul_left_cancel₀ hJ.ne' hm
      rw [show 2 * (θ - α / 2) = 2 * θ - α by ring, Real.cos_sub, hcos_eq, hsin_eq]
      linear_combination Real.cos_sq_add_sin_sq α
    rcases (Real.cos_eq_one_iff _).mp hcos_diff with ⟨n, hn⟩
    have hmul : θ - α / 2 = (n : ℝ) * Real.pi := by linarith
    have hlt1 : -(Real.pi) < θ - α / 2 := by linarith [hθ_mem.1, hα_mem.2]
    have hlt2 : θ - α / 2 < Real.pi := by linarith [hθ_mem.2, hα_mem.1]
    have hn1 : (-1 : ℤ) < n := by
      rw [← Int.cast_lt (R := ℝ), Int.cast_neg, Int.cast_one]
      nlinarith [Real.pi_pos]
    have hn2 : n < 1 := by
      rw [← Int.cast_lt (R := ℝ), Int.cast_one]
      nlinarith [Real.pi_pos]
    have hn0 : n = 0 := by omega
    rw [hn0, Int.cast_zero, zero_mul] at hmul
    linarith

/-- Canonical phase offset `θ₀ ∈ [0, π)` associated with `(F₁, F₂)` (defaulting to `0` when
`F₁ = F₂ = 0`). -/
noncomputable def phaseOffset (F₁ F₂ : ℝ) : ℝ := by
  classical
  exact if h : 0 < √(F₁ ^ 2 + F₂ ^ 2) then (existsUnique_phaseOffset h).choose else 0

lemma phaseOffset_def (F₁ F₂ : ℝ) :
    phaseOffset F₁ F₂ = by
      classical
      exact if h : 0 < √(F₁ ^ 2 + F₂ ^ 2) then (existsUnique_phaseOffset h).choose else 0 := rfl

/-- `phaseOffset F₁ F₂` lies in `[0, π)`. -/
theorem phaseOffset_mem_Ico (F₁ F₂ : ℝ) : phaseOffset F₁ F₂ ∈ Ico 0 Real.pi := by
  classical
  rw [phaseOffset_def]
  split_ifs with h
  · exact (existsUnique_phaseOffset h).choose_spec.1.1
  · exact ⟨le_rfl, Real.pi_pos⟩

/-- Specification identity `√(F₁^2 + F₂^2) * sin(2 * phaseOffset F₁ F₂) = F₁`. -/
theorem sin_two_mul_phaseOffset (F₁ F₂ : ℝ) :
    √(F₁ ^ 2 + F₂ ^ 2) * Real.sin (2 * phaseOffset F₁ F₂) = F₁ := by
  classical
  rw [phaseOffset_def]
  split_ifs with h
  · exact (existsUnique_phaseOffset h).choose_spec.1.2.1.symm
  · have hle : √(F₁ ^ 2 + F₂ ^ 2) ≤ 0 := not_lt.mp h
    have h0 : F₁ ^ 2 + F₂ ^ 2 = 0 := by
      have hsqrt0 : √(F₁ ^ 2 + F₂ ^ 2) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
      exact (Real.sqrt_eq_zero (by positivity)).mp hsqrt0
    have hF1 : F₁ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg F₂])
    simp [hF1]

/-- Specification identity `√(F₁^2 + F₂^2) * cos(2 * phaseOffset F₁ F₂) = F₂`. -/
theorem cos_two_mul_phaseOffset (F₁ F₂ : ℝ) :
    √(F₁ ^ 2 + F₂ ^ 2) * Real.cos (2 * phaseOffset F₁ F₂) = F₂ := by
  classical
  rw [phaseOffset_def]
  split_ifs with h
  · exact (existsUnique_phaseOffset h).choose_spec.1.2.2.symm
  · have hle : √(F₁ ^ 2 + F₂ ^ 2) ≤ 0 := not_lt.mp h
    have h0 : F₁ ^ 2 + F₂ ^ 2 = 0 := by
      have hsqrt0 : √(F₁ ^ 2 + F₂ ^ 2) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
      exact (Real.sqrt_eq_zero (by positivity)).mp hsqrt0
    have hF1 : F₁ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg F₂])
    have hF2 : F₂ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg F₁])
    rw [h0, Real.sqrt_zero, zero_mul, hF2]

/-- Uniqueness characterization of `phaseOffset F₁ F₂` when `√(F₁^2 + F₂^2) > 0`. -/
theorem phaseOffset_eq {F₁ F₂ θ₀ : ℝ} (hJ : 0 < √(F₁ ^ 2 + F₂ ^ 2))
    (hmem : θ₀ ∈ Ico 0 Real.pi)
    (h1 : F₁ = √(F₁ ^ 2 + F₂ ^ 2) * Real.sin (2 * θ₀))
    (h2 : F₂ = √(F₁ ^ 2 + F₂ ^ 2) * Real.cos (2 * θ₀)) :
    θ₀ = phaseOffset F₁ F₂ := by
  classical
  rw [phaseOffset_def]
  split_ifs
  exact (existsUnique_phaseOffset ‹_›).choose_spec.2 θ₀ ⟨hmem, h1, h2⟩

/-- Harmonic combination identity `F₁ sin(2θ) + F₂ cos(2θ) = J cos(2(θ - θ₀))`. -/
theorem firstIntegral_sin_add_cos_eq_cos_sub (F₁ F₂ θ : ℝ) :
    F₁ * Real.sin (2 * θ) + F₂ * Real.cos (2 * θ) =
      √(F₁ ^ 2 + F₂ ^ 2) * Real.cos (2 * (θ - phaseOffset F₁ F₂)) := by
  rw [show 2 * (θ - phaseOffset F₁ F₂) = 2 * θ - 2 * phaseOffset F₁ F₂ by ring,
    Real.cos_sub, mul_add]
  have hs := sin_two_mul_phaseOffset F₁ F₂
  have hc := cos_two_mul_phaseOffset F₁ F₂
  linear_combination Real.sin (2 * θ) * hs.symm + Real.cos (2 * θ) * hc.symm

/-- General parameter regime (`F₃ > 0`, `J > 0`): `-k^2 / (2 F₃) < H`. -/
theorem hamiltonian_gt_of_general_regime {k : ℝ} {u : Fin 5 → ℝ} (hu : u 0 ≠ 0)
    (hF3 : 0 < firstIntegralF3 k u) (hJ : 0 < firstIntegralJ k u) :
    -k ^ 2 / (2 * firstIntegralF3 k u) < cylHamiltonian k u := by
  have hsq : 0 < firstIntegralJ k u ^ 2 := sq_pos_of_pos hJ
  rw [firstIntegralJ_eq_sqrt k hu, Real.sq_sqrt] at hsq
  · have hpos : 0 < 2 * firstIntegralF3 k u := by positivity
    rw [div_lt_iff₀ hpos]
    linarith
  · rw [← firstIntegralF1_sq_add_firstIntegralF2_sq k hu]
    positivity

/-- Minimum-energy regime (`F₃ > 0`, `J = 0`): `F₁ = 0`, `F₂ = 0`, and `H = -k^2 / (2 F₃)`. -/
theorem min_energy_regime_eq {k : ℝ} {u : Fin 5 → ℝ} (hu : u 0 ≠ 0)
    (hF3 : 0 < firstIntegralF3 k u) (hJ : firstIntegralJ k u = 0) :
    firstIntegralF1 k u = 0 ∧ firstIntegralF2 k u = 0 ∧
      cylHamiltonian k u = -k ^ 2 / (2 * firstIntegralF3 k u) := by
  have hsq0 : firstIntegralF1 k u ^ 2 + firstIntegralF2 k u ^ 2 = 0 := by
    rw [firstIntegralJ_def] at hJ
    exact (Real.sqrt_eq_zero (by positivity)).mp hJ
  have hF1 : firstIntegralF1 k u = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (firstIntegralF2 k u)])
  have hF2 : firstIntegralF2 k u = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (firstIntegralF1 k u)])
  have hrel := firstIntegralF1_sq_add_firstIntegralF2_sq k hu
  rw [hF1, hF2] at hrel
  have hF3ne : 2 * firstIntegralF3 k u ≠ 0 := by positivity
  refine ⟨hF1, hF2, ?_⟩
  field_simp [hF3ne]
  linarith

/-- Degenerate parameter regime (`k > 0`, `F₃ = 0`): `z = 0`, `p_S = 0`, and `J = k`. -/
theorem degenerate_regime_eq {k : ℝ} (hk : 0 < k) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0)
    (hF3 : firstIntegralF3 k u = 0) :
    u 2 = 0 ∧ u 4 = 0 ∧ firstIntegralJ k u = k := by
  have hpos : 0 < (u 0) ^ 4 + 16 * (u 2) ^ 2 := by positivity
  have hspos : 0 < √((u 0) ^ 4 + 16 * (u 2) ^ 2) := Real.sqrt_pos.mpr hpos
  have hterm : 0 < (u 4) ^ 2 / (u 0) ^ 2 + 2 * k / √((u 0) ^ 4 + 16 * (u 2) ^ 2) := by
    positivity
  rw [firstIntegralF3_def] at hF3
  have ha : (2 * u 2 * u 3 - u 0 * u 4) ^ 2 = 0 := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * (u 2) ^ 2) hterm.le]
  have hb : 4 * (u 2) ^ 2 *
      ((u 4) ^ 2 / (u 0) ^ 2 + 2 * k / √((u 0) ^ 4 + 16 * (u 2) ^ 2)) = 0 := by
    nlinarith [sq_nonneg (2 * u 2 * u 3 - u 0 * u 4)]
  have hz : u 2 = 0 := by
    rcases mul_eq_zero.mp hb with h4z | hzero
    · exact sq_eq_zero_iff.mp (by linarith)
    · exact absurd hzero hterm.ne'
  have hpS : u 4 = 0 := by
    have h0 : 2 * u 2 * u 3 - u 0 * u 4 = 0 := sq_eq_zero_iff.mp ha
    rw [hz] at h0
    have hmul : u 0 * u 4 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hu
  have hJ : firstIntegralJ k u = k := by
    rw [firstIntegralJ_eq_sqrt k hu, firstIntegralF3_def] at *
    have hF3' : (2 * u 2 * u 3 - u 0 * u 4) ^ 2 +
        4 * (u 2) ^ 2 * ((u 4) ^ 2 / (u 0) ^ 2 + 2 * k / √((u 0) ^ 4 + 16 * (u 2) ^ 2)) = 0 :=
      hF3
    rw [hF3', mul_zero, zero_add, Real.sqrt_sq hk.le]
  exact ⟨hz, hpS, hJ⟩

end AmplitudeAndPhase

/-! ### 2. Invariant Surfaces in Cylindrical and Cartesian Coordinates -/

section InvariantSurfaces

/-- Invariant surface in cylindrical coordinates `(r, θ, z)`:
`F₃ = 8 z^2 H + k √(r^4 + 16 z^2) - √(k^2 + 2 H F₃) r^2 cos(2(θ - θ₀))`. -/
def invariantSurfaceCyl (k H F₃ θ₀ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | F₃ = 8 * p.2.2 ^ 2 * H + k * √(p.1 ^ 4 + 16 * p.2.2 ^ 2) -
    √(k ^ 2 + 2 * H * F₃) * p.1 ^ 2 * Real.cos (2 * (p.2.1 - θ₀))}

lemma invariantSurfaceCyl_def (k H F₃ θ₀ : ℝ) :
    invariantSurfaceCyl k H F₃ θ₀ =
      {p : ℝ × ℝ × ℝ | F₃ = 8 * p.2.2 ^ 2 * H + k * √(p.1 ^ 4 + 16 * p.2.2 ^ 2) -
        √(k ^ 2 + 2 * H * F₃) * p.1 ^ 2 * Real.cos (2 * (p.2.1 - θ₀))} := rfl

@[simp, grind =] lemma mem_invariantSurfaceCyl_iff (k H F₃ θ₀ r θ z : ℝ) :
    (r, θ, z) ∈ invariantSurfaceCyl k H F₃ θ₀ ↔
      F₃ = 8 * z ^ 2 * H + k * √(r ^ 4 + 16 * z ^ 2) -
        √(k ^ 2 + 2 * H * F₃) * r ^ 2 * Real.cos (2 * (θ - θ₀)) := Iff.rfl

/-- Invariant surface in Cartesian coordinates `(x, y, z)`:
`F₃ = 8 z^2 H + k √((x^2 + y^2)^2 + 16 z^2) - √(k^2 + 2 H F₃) (cos(2θ₀)(x^2 - y^2) +
2 sin(2θ₀) x y)`. -/
def invariantSurfaceCart (k H F₃ θ₀ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | F₃ = 8 * p.2.2 ^ 2 * H + k * √((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2) -
    √(k ^ 2 + 2 * H * F₃) *
      (Real.cos (2 * θ₀) * (p.1 ^ 2 - p.2.1 ^ 2) + 2 * Real.sin (2 * θ₀) * p.1 * p.2.1)}

lemma invariantSurfaceCart_def (k H F₃ θ₀ : ℝ) :
    invariantSurfaceCart k H F₃ θ₀ =
      {p : ℝ × ℝ × ℝ |
        F₃ = 8 * p.2.2 ^ 2 * H + k * √((p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + 16 * p.2.2 ^ 2) -
          √(k ^ 2 + 2 * H * F₃) *
            (Real.cos (2 * θ₀) * (p.1 ^ 2 - p.2.1 ^ 2) +
              2 * Real.sin (2 * θ₀) * p.1 * p.2.1)} := rfl

@[simp, grind =] lemma mem_invariantSurfaceCart_iff (k H F₃ θ₀ x y z : ℝ) :
    (x, y, z) ∈ invariantSurfaceCart k H F₃ θ₀ ↔
      F₃ = 8 * z ^ 2 * H + k * √((x ^ 2 + y ^ 2) ^ 2 + 16 * z ^ 2) -
        √(k ^ 2 + 2 * H * F₃) *
          (Real.cos (2 * θ₀) * (x ^ 2 - y ^ 2) + 2 * Real.sin (2 * θ₀) * x * y) := Iff.rfl

/-- Equivalence between Cartesian and cylindrical invariant surface membership under
`(x, y, z) = (r cos θ, r sin θ, z)`. -/
theorem cylToCart_pos_mem_invariantSurfaceCart_iff (k H F₃ θ₀ r θ z : ℝ) :
    (r * Real.cos θ, r * Real.sin θ, z) ∈ invariantSurfaceCart k H F₃ θ₀ ↔
      (r, θ, z) ∈ invariantSurfaceCyl k H F₃ θ₀ := by
  rw [mem_invariantSurfaceCart_iff, mem_invariantSurfaceCyl_iff]
  have hsum : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  have hquad : Real.cos (2 * θ₀) * ((r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2) +
      2 * Real.sin (2 * θ₀) * (r * Real.cos θ) * (r * Real.sin θ) =
      r ^ 2 * Real.cos (2 * (θ - θ₀)) := by
    have hcos2 : Real.cos θ ^ 2 - Real.sin θ ^ 2 = Real.cos (2 * θ) :=
      (Real.cos_two_mul' θ).symm
    have hsin2 : 2 * Real.sin θ * Real.cos θ = Real.sin (2 * θ) := (Real.sin_two_mul θ).symm
    have hsub : Real.cos (2 * (θ - θ₀)) =
        Real.cos (2 * θ) * Real.cos (2 * θ₀) + Real.sin (2 * θ) * Real.sin (2 * θ₀) := by
      rw [show 2 * (θ - θ₀) = 2 * θ - 2 * θ₀ by ring, Real.cos_sub]
    linear_combination (r ^ 2 * Real.cos (2 * θ₀)) * hcos2 +
      (r ^ 2 * Real.sin (2 * θ₀)) * hsin2 - r ^ 2 * hsub
  rw [hsum, hquad]
  ring_nf

/-- Physical bounded invariant surface in Cartesian coordinates for negative energy `H < 0`,
selected by the Korányi energy bound `rhoSq p ≤ k / |H|`. -/
def invariantSurfaceCartBounded (k H F₃ θ₀ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  invariantSurfaceCart k H F₃ θ₀ ∩ {p | rhoSq p ≤ k / |H|}

lemma invariantSurfaceCartBounded_def (k H F₃ θ₀ : ℝ) :
    invariantSurfaceCartBounded k H F₃ θ₀ =
      invariantSurfaceCart k H F₃ θ₀ ∩ {p | rhoSq p ≤ k / |H|} := rfl

@[simp, grind =] lemma mem_invariantSurfaceCartBounded_iff (k H F₃ θ₀ x y z : ℝ) :
    (x, y, z) ∈ invariantSurfaceCartBounded k H F₃ θ₀ ↔
      (x, y, z) ∈ invariantSurfaceCart k H F₃ θ₀ ∧ rhoSq (x, y, z) ≤ k / |H| := Iff.rfl

/-- Physical bounded invariant surface in cylindrical coordinates for negative energy `H < 0`,
selected by `√(r^4 + 16 z^2) ≤ k / |H|`. -/
def invariantSurfaceCylBounded (k H F₃ θ₀ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  invariantSurfaceCyl k H F₃ θ₀ ∩ {p | √(p.1 ^ 4 + 16 * p.2.2 ^ 2) ≤ k / |H|}

lemma invariantSurfaceCylBounded_def (k H F₃ θ₀ : ℝ) :
    invariantSurfaceCylBounded k H F₃ θ₀ =
      invariantSurfaceCyl k H F₃ θ₀ ∩ {p | √(p.1 ^ 4 + 16 * p.2.2 ^ 2) ≤ k / |H|} := rfl

@[simp, grind =] lemma mem_invariantSurfaceCylBounded_iff (k H F₃ θ₀ r θ z : ℝ) :
    (r, θ, z) ∈ invariantSurfaceCylBounded k H F₃ θ₀ ↔
      (r, θ, z) ∈ invariantSurfaceCyl k H F₃ θ₀ ∧ √(r ^ 4 + 16 * z ^ 2) ≤ k / |H| := Iff.rfl

/-- Equivalence between bounded Cartesian and cylindrical invariant surface membership under
`(x, y, z) = (r cos θ, r sin θ, z)`. -/
theorem cylToCart_pos_mem_invariantSurfaceCartBounded_iff (k H F₃ θ₀ r θ z : ℝ) :
    (r * Real.cos θ, r * Real.sin θ, z) ∈ invariantSurfaceCartBounded k H F₃ θ₀ ↔
      (r, θ, z) ∈ invariantSurfaceCylBounded k H F₃ θ₀ := by
  rw [mem_invariantSurfaceCartBounded_iff, mem_invariantSurfaceCylBounded_iff,
    cylToCart_pos_mem_invariantSurfaceCart_iff, rhoSq_def]
  have hsum : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  dsimp only
  rw [hsum]
  ring_nf

/-- Pointwise cylindrical invariant surface identity: any state `u` with `u 0 ≠ 0` lies on
`invariantSurfaceCyl k H F₃ θ₀` where `θ₀ = phaseOffset F₁ F₂`. -/
theorem mem_invariantSurfaceCyl_of_pos (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    (u 0, u 1, u 2) ∈ invariantSurfaceCyl k (cylHamiltonian k u) (firstIntegralF3 k u)
      (phaseOffset (firstIntegralF1 k u) (firstIntegralF2 k u)) := by
  rw [mem_invariantSurfaceCyl_iff]
  have hsq := firstIntegralF1_sq_add_firstIntegralF2_sq k hu
  have hid := eqSurfProof1 k hu
  have htrig := firstIntegral_sin_add_cos_eq_cos_sub
    (firstIntegralF1 k u) (firstIntegralF2 k u) (u 1)
  rw [htrig] at hid
  have hJeq : √(k ^ 2 + 2 * cylHamiltonian k u * firstIntegralF3 k u) =
      √(firstIntegralF1 k u ^ 2 + firstIntegralF2 k u ^ 2) := by
    congr 1; linarith
  rw [hJeq, hid]
  ring

/-- Pointwise Cartesian invariant surface identity for any state `u` with `u 0 ≠ 0`. -/
theorem mem_invariantSurfaceCart_of_pos (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    (u 0 * Real.cos (u 1), u 0 * Real.sin (u 1), u 2) ∈
      invariantSurfaceCart k (cylHamiltonian k u) (firstIntegralF3 k u)
        (phaseOffset (firstIntegralF1 k u) (firstIntegralF2 k u)) :=
  (cylToCart_pos_mem_invariantSurfaceCart_iff _ _ _ _ _ _ _).mpr
    (mem_invariantSurfaceCyl_of_pos k hu)

/-- Pointwise bounded Cartesian invariant surface membership when `cylHamiltonian k u < 0`. -/
theorem mem_invariantSurfaceCartBounded_of_neg_hamiltonian {k : ℝ} {u : Fin 5 → ℝ}
    (hu : u 0 ≠ 0) (hH : cylHamiltonian k u < 0) :
    (u 0 * Real.cos (u 1), u 0 * Real.sin (u 1), u 2) ∈
      invariantSurfaceCartBounded k (cylHamiltonian k u) (firstIntegralF3 k u)
        (phaseOffset (firstIntegralF1 k u) (firstIntegralF2 k u)) := by
  rw [mem_invariantSurfaceCartBounded_iff]
  refine ⟨mem_invariantSurfaceCart_of_pos k hu, ?_⟩
  rw [rhoSq_def]
  have hsum : (u 0 * Real.cos (u 1)) ^ 2 + (u 0 * Real.sin (u 1)) ^ 2 = (u 0) ^ 2 := by
    linear_combination (u 0) ^ 2 * Real.cos_sq_add_sin_sq (u 1)
  dsimp only
  rw [hsum, show ((u 0) ^ 2) ^ 2 = (u 0) ^ 4 by ring]
  exact cylHamiltonian_neg_imp_koranyi_le hu hH

private lemma ellipsoid_eq_of_values {k H F₃ r z : ℝ} (hk : 0 < k) (hF3 : 0 < F₃)
    (hH_eq : H = -k ^ 2 / (2 * F₃))
    (hsurf : F₃ = 8 * z ^ 2 * H + k * √(r ^ 4 + 16 * z ^ 2))
    (hbdd : √(r ^ 4 + 16 * z ^ 2) ≤ k / |H|) :
    4 * k ^ 2 * z ^ 2 + k * F₃ * r ^ 2 = F₃ ^ 2 := by
  have hH_neg : H < 0 := by
    rw [hH_eq]
    have hpos : 0 < k ^ 2 / (2 * F₃) := by positivity
    linarith [show -k ^ 2 / (2 * F₃) = -(k ^ 2 / (2 * F₃)) by ring]
  have habsH : |H| = k ^ 2 / (2 * F₃) := by
    rw [abs_of_neg hH_neg, hH_eq]; ring
  have hkor : √(r ^ 4 + 16 * z ^ 2) ≤ 2 * F₃ / k := by
    refine hbdd.trans_eq ?_
    rw [habsH]
    field_simp [hk.ne', hF3.ne']
  have h4z : 4 * |z| ≤ √(r ^ 4 + 16 * z ^ 2) := by
    have h4 : (4 * |z|) ^ 2 = 16 * z ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * |z|), h4]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (r ^ 2)])
  have h2kz : 2 * k * |z| ≤ F₃ := by
    have hmul : 4 * |z| * k ≤ 2 * F₃ := (le_div_iff₀ hk).mp (h4z.trans hkor)
    linarith
  have hnonneg : 0 ≤ F₃ ^ 2 - 4 * k ^ 2 * z ^ 2 := by
    have hsq : (2 * k * |z|) ^ 2 = 4 * k ^ 2 * z ^ 2 := by rw [mul_pow, sq_abs]; ring
    nlinarith [sq_le_sq' (by linarith [show 0 ≤ 2 * k * |z| by positivity] :
      -(F₃) ≤ 2 * k * |z|) h2kz]
  have hlin : F₃ ^ 2 + 4 * k ^ 2 * z ^ 2 = k * F₃ * √(r ^ 4 + 16 * z ^ 2) := by
    have hmul : F₃ * F₃ =
        8 * z ^ 2 * H * F₃ + k * F₃ * √(r ^ 4 + 16 * z ^ 2) := by
      linear_combination F₃ * hsurf
    rw [hH_eq] at hmul
    have h8 : 8 * z ^ 2 * (-k ^ 2 / (2 * F₃)) * F₃ = -(4 * k ^ 2 * z ^ 2) := by
      field_simp [hF3.ne']; ring
    linarith
  have hsq : (F₃ ^ 2 - 4 * k ^ 2 * z ^ 2) ^ 2 = (k * F₃ * r ^ 2) ^ 2 := by
    have hr : (k * F₃ * √(r ^ 4 + 16 * z ^ 2)) ^ 2 =
        k ^ 2 * F₃ ^ 2 * (r ^ 4 + 16 * z ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    linear_combination (F₃ ^ 2 + 4 * k ^ 2 * z ^ 2 + k * F₃ * √(r ^ 4 + 16 * z ^ 2)) *
      hlin + hr
  have hrt : F₃ ^ 2 - 4 * k ^ 2 * z ^ 2 = k * F₃ * r ^ 2 := by
    rw [← Real.sqrt_sq hnonneg, hsq, Real.sqrt_sq (by positivity)]
  linarith

/-- Pointwise minimum-energy ellipsoid identity (`J = 0`, `F₃ > 0`, `k > 0`):
`4 k^2 z^2 + k F₃ r^2 = F₃^2`. -/
theorem ellipsoid_eq_of_min_energy {k : ℝ} (hk : 0 < k) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0)
    (hF3 : 0 < firstIntegralF3 k u) (hJ : firstIntegralJ k u = 0) :
    4 * k ^ 2 * (u 2) ^ 2 + k * firstIntegralF3 k u * (u 0) ^ 2 =
      firstIntegralF3 k u ^ 2 := by
  obtain ⟨hF1, hF2, hH⟩ := min_energy_regime_eq hu hF3 hJ
  have hH_neg : cylHamiltonian k u < 0 := by
    rw [hH]
    have hpos : 0 < k ^ 2 / (2 * firstIntegralF3 k u) := by positivity
    linarith [show -k ^ 2 / (2 * firstIntegralF3 k u) =
      -(k ^ 2 / (2 * firstIntegralF3 k u)) by ring]
  have hsurf := eqSurfProof1 k hu
  rw [hF1, hF2, zero_mul, zero_mul, add_zero, mul_zero, sub_zero] at hsurf
  exact ellipsoid_eq_of_values hk hF3 hH hsurf (cylHamiltonian_neg_imp_koranyi_le hu hH_neg)

/-- Pointwise degenerate-case horizontal line (`F₃ = 0`, `k > 0`): `z = 0`, `θ ≡ θ₀ (mod π)`,
and `(x, y, z)` lies on the horizontal line `z = 0, x sin θ₀ - y cos θ₀ = 0`. -/
theorem degenerate_line_of_F3_eq_zero {k : ℝ} (hk : 0 < k) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0)
    (hF3 : firstIntegralF3 k u = 0) :
    let θ₀ := phaseOffset (firstIntegralF1 k u) (firstIntegralF2 k u)
    u 2 = 0 ∧ (∃ n : ℤ, u 1 - θ₀ = n * Real.pi) ∧
      (u 0 * Real.cos (u 1)) * Real.sin θ₀ - (u 0 * Real.sin (u 1)) * Real.cos θ₀ = 0 := by
  intro θ₀
  obtain ⟨hz, _, hJ⟩ := degenerate_regime_eq hk hu hF3
  have hsurf := eqSurfProof1 k hu
  rw [hF3, hz, firstIntegral_sin_add_cos_eq_cos_sub, ← firstIntegralJ_def, hJ] at hsurf
  have hcos : Real.cos (2 * (u 1 - θ₀)) = 1 := by
    have h0 : (u 0) ^ 4 + 16 * (0 : ℝ) ^ 2 = ((u 0) ^ 2) ^ 2 := by ring
    rw [h0, Real.sqrt_sq (sq_nonneg (u 0))] at hsurf
    have hmul : k * (u 0) ^ 2 * Real.cos (2 * (u 1 - θ₀)) = k * (u 0) ^ 2 * 1 := by linarith
    exact mul_left_cancel₀ (mul_ne_zero hk.ne' (pow_ne_zero 2 hu)) hmul
  rcases (Real.cos_eq_one_iff _).mp hcos with ⟨n, hn⟩
  refine ⟨hz, ⟨n, by linarith⟩, ?_⟩
  have hsin_eq : Real.sin (u 1 - θ₀) = 0 := by
    rw [show u 1 - θ₀ = (n : ℝ) * Real.pi by linarith]
    exact Real.sin_int_mul_pi n
  rw [Real.sin_sub] at hsin_eq
  linear_combination -(u 0) * hsin_eq

end InvariantSurfaces

end HeisenbergKepler

end Papers.arxiv_2311_15746
