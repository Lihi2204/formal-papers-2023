module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaywan Chung, Yong-Jung Kim, Min-Gi Lee,
   "Random walk with heterogeneous sojourn time", arXiv:2302.06275,
   https://arxiv.org/abs/2302.06275, DOI: https://doi.org/10.1007/s10884-025-10409-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06275.HalfLineBVP
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Explicit Interface Green's Function `W(t, y; a)` and `G(t, x; a)`

Formalization of the explicit Green's function formulas (`\eqref{W0}`, `\eqref{W+}`,
`\eqref{W-}`, `\eqref{G}`), improper boundary-integral integrability, strict positivity,
Duhamel change-of-variables identity, and interface continuity at `y = 0` from Section 5.1 of
Jaywan Chung, Yong-Jung Kim, and Min-Gi Lee, *Random walk with heterogeneous sojourn time*
(`SojournTime_arxiv.tex`).

## Main declarations

- **Explicit Green's functions**: `interfaceBoundaryG`, `greensIntegrand`, `greensBoundaryTerm`,
  `greensReflectedTerm`, `greensW`, `greensG`, with exact branch evaluations `greensW_at_zero`,
  `greensW_of_a_eq_zero`, `greensW_of_pos_pos`, `greensW_of_pos_neg`, `greensW_of_neg_pos`,
  `greensW_of_neg_neg`.
- **Integrability, positivity, Duhamel identity, and interface continuity**:
  `integrableOn_greensIntegrand`, `greensBoundaryTerm_zero`, `greensW_pos`, `greensG_pos`,
  `duhamel_change_of_variables`, `tendsto_greensW_zero`.

## Source correspondence

- `SojournTime_arxiv.tex` (Section 5.1, lines 728–774).
- `\eqref{W0}`, `\eqref{W+}`, `\eqref{W-}`, `\eqref{G}`: `interfaceBoundaryG`, `greensW`, `greensG`.
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval
open TauCeti.Real

namespace Papers.arxiv_2302_06275

/-! ### Section 5.1–5.2: Explicit Green's Function `W(t, y; a)` and `G(t, x; a)` -/

section ExplicitGreensFunction

/-- Interface boundary value `g(t) = ((√2 - 1) / √(π t)) exp(-a² / (4 γ(a) t))` at `y = 0`
(Section 5.1, lines 728, 741, 756). -/
def interfaceBoundaryG (a t : ℝ) : ℝ :=
  ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) * Real.exp (-a ^ 2 / (4 * gammaDiff a * t))

/-- Definitional unfolding lemma for `interfaceBoundaryG`. -/
theorem interfaceBoundaryG_def (a t : ℝ) :
    interfaceBoundaryG a t =
      ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) *
        Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) := by
  unfold interfaceBoundaryG; rfl

@[simp]
theorem interfaceBoundaryG_zero (t : ℝ) :
    interfaceBoundaryG 0 t = (Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t) := by
  simp [interfaceBoundaryG_def]

@[simp]
theorem interfaceBoundaryG_of_pos {a : ℝ} (ha : 0 < a) (t : ℝ) :
    interfaceBoundaryG a t =
      ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) * Real.exp (-a ^ 2 / (2 * t)) := by
  rw [interfaceBoundaryG_def, gammaDiff_of_pos ha]
  ring_nf

@[simp]
theorem interfaceBoundaryG_of_neg {a : ℝ} (ha : a < 0) (t : ℝ) :
    interfaceBoundaryG a t =
      ((Real.sqrt 2 - 1) / Real.sqrt (Real.pi * t)) * Real.exp (-a ^ 2 / (4 * t)) := by
  rw [interfaceBoundaryG_def, gammaDiff_of_neg ha]
  ring_nf

/-- Integrand of the improper boundary integral in `\eqref{W0}`, `\eqref{W+}`, and `\eqref{W-}`. -/
def greensIntegrand (t y a η : ℝ) : ℝ :=
  Real.exp (-a ^ 2 / (4 * gammaDiff a * (t - y ^ 2 / (4 * gammaDiff y * η ^ 2)))) *
    (Real.exp (-η ^ 2) / Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * η ^ 2)))

/-- Definitional unfolding lemma for `greensIntegrand`. -/
theorem greensIntegrand_def (t y a η : ℝ) :
    greensIntegrand t y a η =
      Real.exp (-a ^ 2 / (4 * gammaDiff a * (t - y ^ 2 / (4 * gammaDiff y * η ^ 2)))) *
        (Real.exp (-η ^ 2) / Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * η ^ 2))) := by
  unfold greensIntegrand; rfl

/-- Boundary-contribution integral term in `W(t, y; a)` (`\eqref{W0}`, `\eqref{W+}`,
`\eqref{W-}`). -/
def greensBoundaryTerm (t y a : ℝ) : ℝ :=
  (2 * (Real.sqrt 2 - 1) / Real.pi) *
    ∫ η in Ioi (|y| / Real.sqrt (4 * gammaDiff y * t)), greensIntegrand t y a η

/-- Definitional unfolding lemma for `greensBoundaryTerm`. -/
theorem greensBoundaryTerm_def (t y a : ℝ) :
    greensBoundaryTerm t y a =
      (2 * (Real.sqrt 2 - 1) / Real.pi) *
        ∫ η in Ioi (|y| / Real.sqrt (4 * gammaDiff y * t)), greensIntegrand t y a η := by
  unfold greensBoundaryTerm; rfl

/-- Reflected Gaussian difference term in `W(t, y; a)` when `y` and `a` lie on the same side of
the interface (`\eqref{W+}` for `a > 0, y > 0` and `\eqref{W-}` for `a < 0, y < 0`). -/
def greensReflectedTerm (t y a : ℝ) : ℝ :=
  if (0 < a ∧ 0 < y) ∨ (a < 0 ∧ y < 0) then
    (gammaDiff y / Real.sqrt (4 * Real.pi * gammaDiff y * t)) *
      (Real.exp (-((y - a) ^ 2) / (4 * gammaDiff y * t)) -
        Real.exp (-((y + a) ^ 2) / (4 * gammaDiff y * t)))
  else 0

/-- Definitional unfolding lemma for `greensReflectedTerm`. -/
theorem greensReflectedTerm_def (t y a : ℝ) :
    greensReflectedTerm t y a =
      if (0 < a ∧ 0 < y) ∨ (a < 0 ∧ y < 0) then
        (gammaDiff y / Real.sqrt (4 * Real.pi * gammaDiff y * t)) *
          (Real.exp (-((y - a) ^ 2) / (4 * gammaDiff y * t)) -
            Real.exp (-((y + a) ^ 2) / (4 * gammaDiff y * t)))
      else 0 := by
  unfold greensReflectedTerm; rfl

/-- Explicit Green's function `W(t, y; a)` solving `w_t = γ(y) w_{yy}` with
`w(0, y) = γ(y) δ(y - a)` (`\eqref{W0}`, `\eqref{W+}`, `\eqref{W-}`). -/
def greensW (t y a : ℝ) : ℝ :=
  if y = 0 then interfaceBoundaryG a t
  else greensBoundaryTerm t y a + greensReflectedTerm t y a

/-- Definitional unfolding lemma for `greensW`. -/
theorem greensW_def (t y a : ℝ) :
    greensW t y a =
      if y = 0 then interfaceBoundaryG a t
      else greensBoundaryTerm t y a + greensReflectedTerm t y a := by
  unfold greensW; rfl

/-- Explicit Green's function `G(t, x; a) = (1 / γ(x)) W(t, x; a) = τ(x) W(t, x; a)` solving
`v_t = ((1 / τ) v)_{xx}` with `v(0, x) = δ(x - a)` (`\eqref{G}`). -/
def greensG (t x a : ℝ) : ℝ :=
  tauSojourn x * greensW t x a

/-- Definitional unfolding lemma for `greensG`. -/
theorem greensG_def (t x a : ℝ) :
    greensG t x a = tauSojourn x * greensW t x a := by
  unfold greensG; rfl

@[simp]
theorem greensW_at_zero (t a : ℝ) :
    greensW t 0 a = interfaceBoundaryG a t := by
  simp [greensW_def]

/-- Exact formula `\eqref{W0}` for `a = 0` and `y ≠ 0`. -/
theorem greensW_of_a_eq_zero {t y : ℝ} (hy : y ≠ 0) :
    greensW t y 0 =
      (2 * (Real.sqrt 2 - 1) / Real.pi) *
        ∫ η in Ioi (|y| / Real.sqrt (4 * gammaDiff y * t)),
          Real.exp (-η ^ 2) / Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * η ^ 2)) := by
  rw [greensW_def, greensBoundaryTerm_def, greensReflectedTerm_def]
  split_ifs with h1 h2
  · exact absurd h1 hy
  · simp at h2
  · rw [add_zero]
    congr 1
    refine setIntegral_congr_fun (measurableSet_Ioi (α := ℝ)) fun η _ ↦ ?_
    rw [greensIntegrand_def]
    simp

/-- Exact formula `\eqref{W+}` on `{y > 0}` when `a > 0`. -/
theorem greensW_of_pos_pos {t y a : ℝ} (ha : 0 < a) (hy : 0 < y) :
    greensW t y a =
      (2 * (Real.sqrt 2 - 1) / Real.pi) *
          (∫ η in Ioi (|y| / Real.sqrt (2 * t)),
            Real.exp (-(a ^ 2 / 2) / (t - y ^ 2 / (2 * η ^ 2))) *
              (Real.exp (-η ^ 2) / Real.sqrt (t - y ^ 2 / (2 * η ^ 2)))) +
        (1 / (2 * Real.sqrt (2 * Real.pi * t))) *
          (Real.exp (-((y - a) ^ 2) / (2 * t)) - Real.exp (-((y + a) ^ 2) / (2 * t))) := by
  rw [greensW_def, greensBoundaryTerm_def, greensReflectedTerm_def]
  split_ifs with h1 h2
  · exact absurd h1 hy.ne'
  · rw [gammaDiff_of_pos hy]
    have h4 : (2⁻¹ : ℝ) / Real.sqrt (4 * Real.pi * 2⁻¹ * t) =
        1 / (2 * Real.sqrt (2 * Real.pi * t)) := by
      rw [show 4 * Real.pi * (2⁻¹ : ℝ) * t = 2 * Real.pi * t by ring]
      ring
    rw [show 4 * (2⁻¹ : ℝ) * t = 2 * t by ring, h4]
    refine congrArg (fun I : ℝ ↦
        (2 * (Real.sqrt 2 - 1) / Real.pi) * I +
          (1 / (2 * Real.sqrt (2 * Real.pi * t))) *
            (Real.exp (-((y - a) ^ 2) / (2 * t)) - Real.exp (-((y + a) ^ 2) / (2 * t)))) ?_
    refine setIntegral_congr_fun (measurableSet_Ioi (α := ℝ)) fun η _ ↦ ?_
    rw [greensIntegrand_def, gammaDiff_of_pos ha, gammaDiff_of_pos hy]
    congr 1
    · congr 1
      rw [show 4 * (2⁻¹ : ℝ) * (t - y ^ 2 / (4 * (2⁻¹ : ℝ) * η ^ 2)) =
        2 * (t - y ^ 2 / (2 * η ^ 2)) by ring, ← div_div]
      ring
    · congr 2; ring
  · exact absurd (Or.inl ⟨ha, hy⟩) h2

/-- Exact formula `\eqref{W+}` on `{y < 0}` when `a > 0`. -/
theorem greensW_of_pos_neg {t y a : ℝ} (ha : 0 < a) (hy : y < 0) :
    greensW t y a =
      (2 * (Real.sqrt 2 - 1) / Real.pi) *
        ∫ η in Ioi (|y| / (2 * Real.sqrt t)),
          Real.exp (-(a ^ 2 / 2) / (t - y ^ 2 / (4 * η ^ 2))) *
            (Real.exp (-η ^ 2) / Real.sqrt (t - y ^ 2 / (4 * η ^ 2))) := by
  rw [greensW_def, greensBoundaryTerm_def, greensReflectedTerm_def]
  split_ifs with h1 h2
  · exact absurd h1 hy.ne
  · rcases h2 with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  · rw [add_zero, gammaDiff_of_neg hy]
    have hsq : Real.sqrt (4 * (1 : ℝ) * t) = 2 * Real.sqrt t := by
      rw [show 4 * (1 : ℝ) * t = 2 ^ 2 * t by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    rw [hsq]
    congr 1
    refine setIntegral_congr_fun (measurableSet_Ioi (α := ℝ)) fun η _ ↦ ?_
    rw [greensIntegrand_def, gammaDiff_of_pos ha, gammaDiff_of_neg hy]
    congr 1
    · congr 1
      rw [show 4 * (2⁻¹ : ℝ) * (t - y ^ 2 / (4 * (1 : ℝ) * η ^ 2)) =
        2 * (t - y ^ 2 / (4 * η ^ 2)) by ring, ← div_div]
      ring
    · congr 2; ring

/-- Exact formula `\eqref{W-}` on `{y > 0}` when `a < 0`. -/
theorem greensW_of_neg_pos {t y a : ℝ} (ha : a < 0) (hy : 0 < y) :
    greensW t y a =
      (2 * (Real.sqrt 2 - 1) / Real.pi) *
        ∫ η in Ioi (|y| / Real.sqrt (2 * t)),
          Real.exp (-(a ^ 2 / 4) / (t - y ^ 2 / (2 * η ^ 2))) *
            (Real.exp (-η ^ 2) / Real.sqrt (t - y ^ 2 / (2 * η ^ 2))) := by
  rw [greensW_def, greensBoundaryTerm_def, greensReflectedTerm_def]
  split_ifs with h1 h2
  · exact absurd h1 hy.ne'
  · rcases h2 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
  · rw [add_zero, gammaDiff_of_pos hy, show 4 * (2⁻¹ : ℝ) * t = 2 * t by ring]
    congr 1
    refine setIntegral_congr_fun (measurableSet_Ioi (α := ℝ)) fun η _ ↦ ?_
    rw [greensIntegrand_def, gammaDiff_of_neg ha, gammaDiff_of_pos hy]
    congr 1
    · congr 1
      rw [show 4 * (1 : ℝ) * (t - y ^ 2 / (4 * (2⁻¹ : ℝ) * η ^ 2)) =
        4 * (t - y ^ 2 / (2 * η ^ 2)) by ring, ← div_div]
      ring
    · congr 2; ring

/-- Exact formula `\eqref{W-}` on `{y < 0}` when `a < 0`. -/
theorem greensW_of_neg_neg {t y a : ℝ} (ha : a < 0) (hy : y < 0) :
    greensW t y a =
      (2 * (Real.sqrt 2 - 1) / Real.pi) *
          (∫ η in Ioi (|y| / (2 * Real.sqrt t)),
            Real.exp (-(a ^ 2 / 4) / (t - y ^ 2 / (4 * η ^ 2))) *
              (Real.exp (-η ^ 2) / Real.sqrt (t - y ^ 2 / (4 * η ^ 2)))) +
        (1 / (2 * Real.sqrt (Real.pi * t))) *
          (Real.exp (-((y - a) ^ 2) / (4 * t)) - Real.exp (-((y + a) ^ 2) / (4 * t))) := by
  rw [greensW_def, greensBoundaryTerm_def, greensReflectedTerm_def]
  split_ifs with h1 h2
  · exact absurd h1 hy.ne
  · rw [gammaDiff_of_neg hy]
    have hsq1 : Real.sqrt (4 * (1 : ℝ) * t) = 2 * Real.sqrt t := by
      rw [show 4 * (1 : ℝ) * t = 2 ^ 2 * t by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    have hsq2 : Real.sqrt (4 * Real.pi * (1 : ℝ) * t) = 2 * Real.sqrt (Real.pi * t) := by
      rw [show 4 * Real.pi * (1 : ℝ) * t = 2 ^ 2 * (Real.pi * t) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [hsq1, hsq2, show 4 * (1 : ℝ) * t = 4 * t by ring]
    refine congrArg (fun I : ℝ ↦
        (2 * (Real.sqrt 2 - 1) / Real.pi) * I +
          (1 / (2 * Real.sqrt (Real.pi * t))) *
            (Real.exp (-((y - a) ^ 2) / (4 * t)) - Real.exp (-((y + a) ^ 2) / (4 * t)))) ?_
    refine setIntegral_congr_fun (measurableSet_Ioi (α := ℝ)) fun η _ ↦ ?_
    rw [greensIntegrand_def, gammaDiff_of_neg ha, gammaDiff_of_neg hy]
    congr 1
    · congr 1
      rw [show 4 * (1 : ℝ) * (t - y ^ 2 / (4 * (1 : ℝ) * η ^ 2)) =
        4 * (t - y ^ 2 / (4 * η ^ 2)) by ring, ← div_div]
      ring
    · congr 2; ring
  · exact absurd (Or.inr ⟨ha, hy⟩) h2

@[simp]
theorem greensG_of_neg {t x a : ℝ} (hx : x < 0) :
    greensG t x a = greensW t x a := by
  rw [greensG_def, tauSojourn_of_neg hx, one_mul]

@[simp]
theorem greensG_of_nonneg {t x a : ℝ} (hx : 0 ≤ x) :
    greensG t x a = 2 * greensW t x a := by
  rw [greensG_def, tauSojourn_of_nonneg hx]

/-! ### Integrability, Positivity, and Duhamel Change of Variables -/

private theorem integrableOn_rpow_neg_half {a b : ℝ} (hab : a < b) :
    IntegrableOn (fun η : ℝ ↦ (η - a) ^ (-(1 / 2 : ℝ))) (Ioc a b) volume := by
  have hsub : 0 < b - a := sub_pos.mpr hab
  have hIoo : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (Ioo 0 (b - a)) volume := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff hsub]
    norm_num
  have hIoc : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (Ioc 0 (b - a)) volume := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hmp : MeasurePreserving (fun u : ℝ ↦ u + a) volume volume :=
    measurePreserving_add_right volume a
  have hpre : (fun u : ℝ ↦ u + a) ⁻¹' Ioc a b = Ioc 0 (b - a) := by
    ext u
    simp only [mem_preimage, mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hcomp :
      IntegrableOn (fun u : ℝ ↦ ((u + a) - a) ^ (-(1 / 2 : ℝ))) (Ioc 0 (b - a)) volume := by
    simpa [add_sub_cancel_right] using hIoc
  rw [← hpre] at hcomp
  exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.addRight a).measurableEmbedding).mp hcomp

private theorem sub_div_sq_eq {t y η : ℝ} (ht : 0 < t) (_ : y ≠ 0) (hη : η ≠ 0) :
    let η₀ := |y| / Real.sqrt (4 * gammaDiff y * t)
    t - y ^ 2 / (4 * gammaDiff y * η ^ 2) =
      t * ((η - η₀) * (η + η₀)) / η ^ 2 := by
  intro η₀
  have hγ : 0 < gammaDiff y := gammaDiff_pos y
  have hγ_ne : gammaDiff y ≠ 0 := hγ.ne'
  have hη₀_sq : η₀ ^ 2 = y ^ 2 / (4 * gammaDiff y * t) := by
    dsimp [η₀]
    rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
  have hη2 : η ^ 2 ≠ 0 := pow_ne_zero 2 hη
  calc
    t - y ^ 2 / (4 * gammaDiff y * η ^ 2)
        = t - (y ^ 2 / (4 * gammaDiff y * t)) * (t / η ^ 2) := by field_simp
    _ = t - η₀ ^ 2 * (t / η ^ 2) := by rw [hη₀_sq]
    _ = t * ((η - η₀) * (η + η₀)) / η ^ 2 := by field_simp; ring

private theorem greensIntegrand_nonneg {t y a η : ℝ} :
    0 ≤ greensIntegrand t y a η := by
  rw [greensIntegrand_def]
  exact mul_nonneg (Real.exp_nonneg _) (div_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))

private theorem greensIntegrand_pos {t y a η : ℝ} (ht : 0 < t)
    (hη : |y| / Real.sqrt (4 * gammaDiff y * t) < η) :
    0 < greensIntegrand t y a η := by
  have hγ : 0 < gammaDiff y := gammaDiff_pos y
  have hη₀_nn : 0 ≤ |y| / Real.sqrt (4 * gammaDiff y * t) := by positivity
  have hη_pos : 0 < η := lt_of_le_of_lt hη₀_nn hη
  have hden_pos : 0 < t - y ^ 2 / (4 * gammaDiff y * η ^ 2) := by
    by_cases hy : y = 0
    · simp [hy, ht]
    · rw [sub_div_sq_eq ht hy hη_pos.ne']
      have h1 : 0 < η - |y| / Real.sqrt (4 * gammaDiff y * t) := sub_pos.mpr hη
      have h2 : 0 < η + |y| / Real.sqrt (4 * gammaDiff y * t) := by linarith
      positivity
  rw [greensIntegrand_def]
  exact mul_pos (Real.exp_pos _) (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hden_pos))

/-- Improper integrability of `greensIntegrand t y a` on `Ioi (|y| / √(4 γ(y) t))` for all
`t > 0` and `y, a : ℝ`. -/
theorem integrableOn_greensIntegrand {t y a : ℝ} (ht : 0 < t) :
    IntegrableOn (greensIntegrand t y a) (Ioi (|y| / Real.sqrt (4 * gammaDiff y * t))) volume := by
  let η₀ : ℝ := |y| / Real.sqrt (4 * gammaDiff y * t)
  have hγ : 0 < gammaDiff y := gammaDiff_pos y
  have hη₀_nn : 0 ≤ η₀ := by dsimp [η₀]; positivity
  by_cases hy : y = 0
  · subst hy
    have hfun : EqOn (greensIntegrand t 0 a)
        (fun η ↦ (Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) / Real.sqrt t) *
          Real.exp (-1 * η ^ 2)) (Ioi 0) := by
      intro η _
      rw [greensIntegrand_def]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
        neg_one_mul]
      ring
    rw [show (|0| / Real.sqrt (4 * gammaDiff 0 * t)) = 0 by simp]
    refine Integrable.congr ((integrable_exp_neg_mul_sq zero_lt_one).integrableOn.const_mul
      (Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) / Real.sqrt t)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with η hη
    exact (hfun hη).symm
  · have hη₀_pos : 0 < η₀ := by dsimp [η₀]; positivity
    have hmeas_all : AEStronglyMeasurable (greensIntegrand t y a) volume := by
      refine Measurable.aestronglyMeasurable ?_
      unfold greensIntegrand
      have hden : Measurable (fun η : ℝ ↦ t - y ^ 2 / (4 * gammaDiff y * η ^ 2)) :=
        measurable_const.sub
          (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2)))
      exact (Real.continuous_exp.measurable.comp
          (measurable_const.div (measurable_const.mul hden))).mul
        ((Real.continuous_exp.measurable.comp (measurable_id.pow_const 2).neg).div
          (Real.continuous_sqrt.measurable.comp hden))
    have hIoc : IntegrableOn (greensIntegrand t y a) (Ioc η₀ (η₀ + 1)) volume := by
      let C₁ : ℝ := Real.sqrt ((η₀ + 1) / t)
      have hdom : IntegrableOn (fun η ↦ C₁ * (η - η₀) ^ (-(1 / 2 : ℝ)))
          (Ioc η₀ (η₀ + 1)) volume :=
        (integrableOn_rpow_neg_half (by linarith : η₀ < η₀ + 1)).const_mul C₁
      refine hdom.mono' (hmeas_all.mono_measure Measure.restrict_le_self) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun η ⟨hη1, hη2⟩ ↦ ?_
      have hη_pos : 0 < η := lt_trans hη₀_pos hη1
      have hden : t - y ^ 2 / (4 * gammaDiff y * η ^ 2) =
          t * ((η - η₀) * (η + η₀)) / η ^ 2 := sub_div_sq_eq ht hy hη_pos.ne'
      have hden_ge : (t / (η₀ + 1)) * (η - η₀) ≤ t - y ^ 2 / (4 * gammaDiff y * η ^ 2) := by
        rw [hden]
        have h1 : 0 < η - η₀ := sub_pos.mpr hη1
        have h2 : η ≤ η + η₀ := by linarith
        have h3 : η ^ 2 ≤ (η₀ + 1) * η := by nlinarith
        have h4 : 1 / (η₀ + 1) ≤ (η + η₀) / η ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        calc
          (t / (η₀ + 1)) * (η - η₀) = t * (η - η₀) * (1 / (η₀ + 1)) := by ring
          _ ≤ t * (η - η₀) * ((η + η₀) / η ^ 2) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = t * ((η - η₀) * (η + η₀)) / η ^ 2 := by ring
      have hden_pos : 0 < t - y ^ 2 / (4 * gammaDiff y * η ^ 2) :=
        lt_of_lt_of_le (by positivity) hden_ge
      rw [Real.norm_eq_abs, abs_of_nonneg greensIntegrand_nonneg, greensIntegrand_def]
      have hexp1 : Real.exp (-a ^ 2 / (4 * gammaDiff a * (t - y ^ 2 / (4 * gammaDiff y * η ^ 2)))) ≤
          1 := by
        rw [Real.exp_le_one_iff]
        have hγa : 0 < gammaDiff a := gammaDiff_pos a
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg a]) (by positivity)
      have hexp2 : Real.exp (-η ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg η])
      have hsqrt_le : 1 / Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * η ^ 2)) ≤
          C₁ * (η - η₀) ^ (-(1 / 2 : ℝ)) := by
        have hsub_pos : 0 < η - η₀ := sub_pos.mpr hη1
        have hsq_ge : Real.sqrt ((t / (η₀ + 1)) * (η - η₀)) ≤
            Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * η ^ 2)) := Real.sqrt_le_sqrt hden_ge
        rw [Real.sqrt_mul (by positivity)] at hsq_ge
        calc
          1 / Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * η ^ 2))
              ≤ 1 / (Real.sqrt (t / (η₀ + 1)) * Real.sqrt (η - η₀)) :=
                one_div_le_one_div_of_le (by positivity) hsq_ge
          _ = C₁ * (η - η₀) ^ (-(1 / 2 : ℝ)) := by
                dsimp [C₁]
                rw [Real.rpow_neg hsub_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity),
                  Real.sqrt_div (by positivity)]
                have hs1 : 0 < Real.sqrt (η₀ + 1) := Real.sqrt_pos.mpr (by positivity)
                have hs2 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
                have hs3 : 0 < Real.sqrt (η - η₀) := Real.sqrt_pos.mpr hsub_pos
                field_simp
      have h2 : Real.exp (-η ^ 2) / Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * η ^ 2)) ≤
          1 * (C₁ * (η - η₀) ^ (-(1 / 2 : ℝ))) := by
        rw [one_div] at hsqrt_le
        rw [div_eq_mul_inv]
        exact mul_le_mul hexp2 hsqrt_le (by positivity) zero_le_one
      simpa using mul_le_mul hexp1 h2 (by positivity) zero_le_one
    have hIoi : IntegrableOn (greensIntegrand t y a) (Ioi (η₀ + 1)) volume := by
      let c₀ : ℝ := t * (2 * η₀ + 1) / (η₀ + 1) ^ 2
      have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
      let C₂ : ℝ := 1 / Real.sqrt c₀
      have hdom : IntegrableOn (fun η : ℝ ↦ C₂ * Real.exp (-1 * η ^ 2)) (Ioi (η₀ + 1)) volume :=
        (integrable_exp_neg_mul_sq zero_lt_one).integrableOn.const_mul C₂
      refine hdom.mono' (hmeas_all.mono_measure Measure.restrict_le_self) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun η hη ↦ ?_
      have hη_gt : η₀ < η := by linarith [mem_Ioi.mp hη]
      have hη_pos : 0 < η := lt_trans hη₀_pos hη_gt
      have hden : t - y ^ 2 / (4 * gammaDiff y * η ^ 2) =
          t * ((η - η₀) * (η + η₀)) / η ^ 2 := sub_div_sq_eq ht hy hη_pos.ne'
      have hden_ge : c₀ ≤ t - y ^ 2 / (4 * gammaDiff y * η ^ 2) := by
        rw [hden]
        dsimp [c₀]
        have h1 : η₀ + 1 < η := mem_Ioi.mp hη
        have hdiff_id : (η - η₀) * (η + η₀) = η ^ 2 - η₀ ^ 2 := by ring
        have hdiff_ge : 2 * η₀ + 1 ≤ η ^ 2 - η₀ ^ 2 := by
          nlinarith [sq_nonneg (η - (η₀ + 1))]
        have hsq_ge : (η₀ + 1) ^ 2 ≤ η ^ 2 := by nlinarith
        have h2 : (2 * η₀ + 1) * η ^ 2 ≤ ((η - η₀) * (η + η₀)) * (η₀ + 1) ^ 2 := by
          rw [hdiff_id]
          nlinarith [sq_nonneg η₀]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hden_pos : 0 < t - y ^ 2 / (4 * gammaDiff y * η ^ 2) := lt_of_lt_of_le hc₀_pos hden_ge
      rw [Real.norm_eq_abs, abs_of_nonneg greensIntegrand_nonneg, greensIntegrand_def]
      have hexp1 : Real.exp (-a ^ 2 / (4 * gammaDiff a * (t - y ^ 2 / (4 * gammaDiff y * η ^ 2)))) ≤
          1 := by
        rw [Real.exp_le_one_iff]
        have hγa : 0 < gammaDiff a := gammaDiff_pos a
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg a]) (by positivity)
      have hsqrt_le : 1 / Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * η ^ 2)) ≤ C₂ :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hc₀_pos) (Real.sqrt_le_sqrt hden_ge)
      have h2 : Real.exp (-η ^ 2) / Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * η ^ 2)) ≤
          Real.exp (-η ^ 2) * C₂ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hsqrt_le) (Real.exp_nonneg _)
      calc
        Real.exp (-a ^ 2 / (4 * gammaDiff a * (t - y ^ 2 / (4 * gammaDiff y * η ^ 2)))) *
            (Real.exp (-η ^ 2) / Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * η ^ 2)))
            ≤ 1 * (Real.exp (-η ^ 2) * C₂) :=
              mul_le_mul hexp1 h2 (by positivity) zero_le_one
        _ = C₂ * Real.exp (-1 * η ^ 2) := by ring
    have hunion : Ioi η₀ = Ioc η₀ (η₀ + 1) ∪ Ioi (η₀ + 1) :=
      (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    change IntegrableOn (greensIntegrand t y a) (Ioi η₀) volume
    rw [hunion]
    exact hIoc.union hIoi

/-- At `y = 0`, `greensBoundaryTerm t 0 a` equals `interfaceBoundaryG a t` for `t > 0`. -/
theorem greensBoundaryTerm_zero {t a : ℝ} (ht : 0 < t) :
    greensBoundaryTerm t 0 a = interfaceBoundaryG a t := by
  rw [greensBoundaryTerm_def, interfaceBoundaryG_def]
  simp only [abs_zero, zero_div, greensIntegrand_def, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero]
  have hconst : ∀ η : ℝ,
      Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * (Real.exp (-η ^ 2) / Real.sqrt t) =
        (Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) / Real.sqrt t) * Real.exp (-1 * η ^ 2) :=
    fun η ↦ by ring
  simp_rw [hconst]
  rw [MeasureTheory.integral_const_mul, integral_gaussian_Ioi 1, div_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt (Real.pi * t) = Real.sqrt Real.pi * Real.sqrt t :=
    Real.sqrt_mul hpi.le t
  rw [hsq]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have ht_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp
  rw [Real.sq_sqrt hpi.le]

/-- Strict positivity `0 < W(t, y; a)` for all `t > 0` and `y, a : ℝ`. -/
theorem greensW_pos {t y a : ℝ} (ht : 0 < t) : 0 < greensW t y a := by
  have hsqrt2 : 0 < Real.sqrt 2 - 1 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  rw [greensW_def]
  split_ifs with hy
  · rw [interfaceBoundaryG_def]
    have hpi : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)
    exact mul_pos (div_pos hsqrt2 hpi) (Real.exp_pos _)
  · have hb_pos : 0 < greensBoundaryTerm t y a := by
      rw [greensBoundaryTerm_def]
      have hpre : 0 < 2 * (Real.sqrt 2 - 1) / Real.pi := by positivity
      refine mul_pos hpre ?_
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ greensIntegrand_nonneg)
        (integrableOn_greensIntegrand ht)]
      have hsupp : Ioi (|y| / Real.sqrt (4 * gammaDiff y * t)) ⊆
          Function.support (greensIntegrand t y a) ∩
            Ioi (|y| / Real.sqrt (4 * gammaDiff y * t)) := fun η hη ↦
        ⟨Function.mem_support.mpr (greensIntegrand_pos ht hη).ne', hη⟩
      have hvol : volume (Ioi (|y| / Real.sqrt (4 * gammaDiff y * t))) ≠ 0 := by
        simp [Real.volume_Ioi]
      rw [pos_iff_ne_zero]
      exact fun h0 ↦ hvol (measure_mono_null hsupp h0)
    have hr_nn : 0 ≤ greensReflectedTerm t y a := by
      rw [greensReflectedTerm_def]
      split_ifs with hcond
      · have hγ : 0 < gammaDiff y := gammaDiff_pos y
        have hya : 0 < y * a := by
          rcases hcond with ⟨ha, hy'⟩ | ⟨ha, hy'⟩
          · exact mul_pos hy' ha
          · exact mul_pos_of_neg_of_neg hy' ha
        have hlt : -((y + a) ^ 2) / (4 * gammaDiff y * t) <
            -((y - a) ^ 2) / (4 * gammaDiff y * t) := by
          rw [div_lt_div_iff_of_pos_right (by positivity)]
          linarith [show (y - a) ^ 2 < (y + a) ^ 2 by nlinarith]
        have hexp_diff : 0 < Real.exp (-((y - a) ^ 2) / (4 * gammaDiff y * t)) -
            Real.exp (-((y + a) ^ 2) / (4 * gammaDiff y * t)) :=
          sub_pos.mpr (Real.exp_lt_exp.mpr hlt)
        exact mul_nonneg (by positivity) hexp_diff.le
      · exact le_rfl
    linarith

/-- Strict positivity `0 < G(t, x; a)` for all `t > 0` and `x, a : ℝ`. -/
theorem greensG_pos {t x a : ℝ} (ht : 0 < t) : 0 < greensG t x a :=
  mul_pos (tauSojourn_pos x) (greensW_pos ht)

/-- Exact Duhamel change-of-variables identity (`s = t - y² / (4 γ(y) η²)`) connecting the
improper `η`-integral in `\eqref{W0}`/`\eqref{W+}`/`\eqref{W-}` to the time-convolution integral
on `(0, t)` (Section 5.1, line 731). -/
theorem duhamel_change_of_variables {t y a : ℝ} (ht : 0 < t) (hy : y ≠ 0) :
    (∫ η in Ioi (|y| / Real.sqrt (4 * gammaDiff y * t)), greensIntegrand t y a η) =
      ∫ s in (0 : ℝ)..t,
        Real.exp (-a ^ 2 / (4 * gammaDiff a * s)) *
          (|y| / (4 * Real.sqrt (gammaDiff y) * Real.sqrt s * (t - s) ^ ((3 : ℝ) / 2))) *
          Real.exp (-y ^ 2 / (4 * gammaDiff y * (t - s))) := by
  let η₀ : ℝ := |y| / Real.sqrt (4 * gammaDiff y * t)
  have hγ : 0 < gammaDiff y := gammaDiff_pos y
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; positivity
  have hη₀_sq : η₀ ^ 2 = y ^ 2 / (4 * gammaDiff y * t) := by
    dsimp [η₀]
    rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
  let φ : ℝ → ℝ := fun η ↦ t - y ^ 2 / (4 * gammaDiff y * η ^ 2)
  let φ' : ℝ → ℝ := fun η ↦ y ^ 2 / (2 * gammaDiff y * η ^ 3)
  let g : ℝ → ℝ := fun s ↦
    Real.exp (-a ^ 2 / (4 * gammaDiff a * s)) *
      (|y| / (4 * Real.sqrt (gammaDiff y) * Real.sqrt s * (t - s) ^ ((3 : ℝ) / 2))) *
      Real.exp (-y ^ 2 / (4 * gammaDiff y * (t - s)))
  have hφ_deriv : ∀ η ∈ Ioi η₀, HasDerivWithinAt φ (φ' η) (Ioi η₀) η := by
    intro η hη
    have hη_pos : 0 < η := lt_trans hη₀_pos (mem_Ioi.mp hη)
    have hη_ne : η ≠ 0 := hη_pos.ne'
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * η) η := by
      simpa using (hasDerivAt_pow 2 η)
    have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * η) / (η ^ 2) ^ 2) η :=
      hpow.inv (pow_ne_zero 2 hη_ne)
    have hsub : HasDerivAt (fun x : ℝ ↦ t - (y ^ 2 / (4 * gammaDiff y)) * (x ^ 2)⁻¹)
        (-((y ^ 2 / (4 * gammaDiff y)) * (-(2 * η) / (η ^ 2) ^ 2))) η :=
      (hinv.const_mul (y ^ 2 / (4 * gammaDiff y))).const_sub t
    have hfun : (fun x : ℝ ↦ t - (y ^ 2 / (4 * gammaDiff y)) * (x ^ 2)⁻¹) = φ := by
      ext x; dsimp [φ]; ring
    rw [hfun] at hsub
    refine hsub.hasDerivWithinAt.congr_deriv ?_
    dsimp [φ']
    have hγ_ne : gammaDiff y ≠ 0 := hγ.ne'
    field_simp
    ring
  have hφ_inj : InjOn φ (Ioi η₀) := by
    intro η₁ hη₁ η₂ hη₂ heq
    have h1 : 0 < η₁ := lt_trans hη₀_pos (mem_Ioi.mp hη₁)
    have h2 : 0 < η₂ := lt_trans hη₀_pos (mem_Ioi.mp hη₂)
    dsimp [φ] at heq
    have hdiv : y ^ 2 / (4 * gammaDiff y * η₁ ^ 2) = y ^ 2 / (4 * gammaDiff y * η₂ ^ 2) := by
      linarith
    have hsq : η₁ ^ 2 = η₂ ^ 2 := by
      have hγ_ne : gammaDiff y ≠ 0 := hγ.ne'
      have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
      have h1_ne : η₁ ^ 2 ≠ 0 := pow_ne_zero 2 h1.ne'
      have h2_ne : η₂ ^ 2 ≠ 0 := pow_ne_zero 2 h2.ne'
      field_simp at hdiv
      linarith
    nlinarith
  have hφ_image : φ '' Ioi η₀ = Ioo 0 t := by
    ext s
    simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨η, hη, rfl⟩
      have hη_pos : 0 < η := lt_trans hη₀_pos hη
      have hlt1 : y ^ 2 / (4 * gammaDiff y * η ^ 2) < t := by
        have hsq : η₀ ^ 2 < η ^ 2 := by nlinarith
        calc
          y ^ 2 / (4 * gammaDiff y * η ^ 2)
              < y ^ 2 / (4 * gammaDiff y * η₀ ^ 2) :=
                div_lt_div_of_pos_left (sq_pos_of_ne_zero hy) (by positivity)
                  (mul_lt_mul_of_pos_left hsq (by positivity))
          _ = t := by rw [hη₀_sq]; have hγ_ne : gammaDiff y ≠ 0 := hγ.ne'; field_simp
      have hpos1 : 0 < y ^ 2 / (4 * gammaDiff y * η ^ 2) := by positivity
      dsimp [φ]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hs0, hst⟩
      let η : ℝ := |y| / Real.sqrt (4 * gammaDiff y * (t - s))
      have hη_gt : η₀ < η := by
        dsimp [η, η₀]
        refine div_lt_div_of_pos_left (abs_pos.mpr hy) (by positivity) ?_
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      refine ⟨η, hη_gt, ?_⟩
      have hη_sq : η ^ 2 = y ^ 2 / (4 * gammaDiff y * (t - s)) := by
        dsimp [η]
        rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
      dsimp [φ]
      rw [hη_sq]
      have hγ_ne : gammaDiff y ≠ 0 := hγ.ne'
      have hts_ne : t - s ≠ 0 := sub_ne_zero.mpr hst.ne'
      field_simp
      ring
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hφ_deriv hφ_inj g
  rw [hφ_image] at hjac
  have hcongr : (∫ η in Ioi η₀, |φ' η| • g (φ η)) = ∫ η in Ioi η₀, greensIntegrand t y a η := by
    refine setIntegral_congr_fun measurableSet_Ioi fun η hη ↦ ?_
    have hη_pos : 0 < η := lt_trans hη₀_pos (mem_Ioi.mp hη)
    have hφ_gt : 0 < φ η := by
      have : φ η ∈ Ioo 0 t := hφ_image ▸ mem_image_of_mem φ hη
      exact this.1
    have hts : t - φ η = y ^ 2 / (4 * gammaDiff y * η ^ 2) := by
      dsimp [φ]; ring
    have hts_pos : 0 < t - φ η := by rw [hts]; positivity
    have hsqrt_ts : Real.sqrt (t - φ η) = |y| / (2 * Real.sqrt (gammaDiff y) * η) := by
      rw [hts, show y ^ 2 / (4 * gammaDiff y * η ^ 2) =
        (|y| / (2 * Real.sqrt (gammaDiff y) * η)) ^ 2 by
          rw [div_pow, sq_abs, mul_pow, mul_pow, Real.sq_sqrt hγ.le]; ring]
      exact Real.sqrt_sq (by positivity)
    have hrpow_ts : (t - φ η) ^ ((3 : ℝ) / 2) = (Real.sqrt (t - φ η)) ^ 3 := by
      rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) * 3 by norm_num, Real.rpow_mul hts_pos.le,
        ← Real.sqrt_eq_rpow]
      norm_cast
    have hexp_y : -y ^ 2 / (4 * gammaDiff y * (t - φ η)) = -η ^ 2 := by
      rw [hts]
      have hγ_ne : gammaDiff y ≠ 0 := hγ.ne'
      have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
      have hη_ne : η ^ 2 ≠ 0 := pow_ne_zero 2 hη_pos.ne'
      field_simp
    have hφ'_pos : 0 < φ' η := by dsimp [φ']; positivity
    rw [smul_eq_mul, abs_of_pos hφ'_pos]
    dsimp [φ', g]
    rw [hrpow_ts, hsqrt_ts, hexp_y, greensIntegrand_def]
    change (y ^ 2 / (2 * gammaDiff y * η ^ 3)) *
        (Real.exp (-a ^ 2 / (4 * gammaDiff a * φ η)) *
          (|y| / (4 * Real.sqrt (gammaDiff y) * Real.sqrt (φ η) *
            (|y| / (2 * Real.sqrt (gammaDiff y) * η)) ^ 3)) * Real.exp (-η ^ 2)) =
      Real.exp (-a ^ 2 / (4 * gammaDiff a * φ η)) * (Real.exp (-η ^ 2) / Real.sqrt (φ η))
    have hγ_ne : gammaDiff y ≠ 0 := hγ.ne'
    have hsqrtγ_ne : Real.sqrt (gammaDiff y) ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
    have hsqrtγ_sq : Real.sqrt (gammaDiff y) ^ 2 = gammaDiff y := Real.sq_sqrt hγ.le
    have habs_ne : |y| ≠ 0 := abs_ne_zero.mpr hy
    have habs_sq : |y| ^ 2 = y ^ 2 := sq_abs y
    have hη_ne : η ≠ 0 := hη_pos.ne'
    have hφ_ne : Real.sqrt (φ η) ≠ 0 := (Real.sqrt_pos.mpr hφ_gt).ne'
    calc
      (y ^ 2 / (2 * gammaDiff y * η ^ 3)) *
          (Real.exp (-a ^ 2 / (4 * gammaDiff a * φ η)) *
            (|y| / (4 * Real.sqrt (gammaDiff y) * Real.sqrt (φ η) *
              (|y| / (2 * Real.sqrt (gammaDiff y) * η)) ^ 3)) * Real.exp (-η ^ 2))
          = Real.exp (-a ^ 2 / (4 * gammaDiff a * φ η)) *
              (Real.exp (-η ^ 2) / Real.sqrt (φ η)) *
              ((y ^ 2 * |y| * (2 * Real.sqrt (gammaDiff y) * η) ^ 3) /
                (2 * gammaDiff y * η ^ 3 * 4 * Real.sqrt (gammaDiff y) * |y| ^ 3)) := by
              field_simp
      _ = Real.exp (-a ^ 2 / (4 * gammaDiff a * φ η)) * (Real.exp (-η ^ 2) / Real.sqrt (φ η)) := by
            have hnum : y ^ 2 * |y| * (2 * Real.sqrt (gammaDiff y) * η) ^ 3 =
                2 * gammaDiff y * η ^ 3 * 4 * Real.sqrt (gammaDiff y) * |y| ^ 3 := by
              calc
                y ^ 2 * |y| * (2 * Real.sqrt (gammaDiff y) * η) ^ 3
                    = |y| ^ 2 * |y| *
                        (8 * (Real.sqrt (gammaDiff y) ^ 2 * Real.sqrt (gammaDiff y)) * η ^ 3) := by
                      rw [habs_sq]; ring
                _ = 2 * gammaDiff y * η ^ 3 * 4 * Real.sqrt (gammaDiff y) * |y| ^ 3 := by
                      rw [hsqrtγ_sq]; ring
            rw [hnum, div_self (by positivity), mul_one]
  rw [← hcongr, ← hjac, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]

/-! ### Interface Continuity at `y = 0` -/

/-- Interface continuity of `W(t, y; a)` as `y → 0` for `t > 0` (Section 5.1, line 684). -/
theorem tendsto_greensW_zero {t a : ℝ} (ht : 0 < t) :
    Tendsto (fun y ↦ greensW t y a) (𝓝 0) (𝓝 (greensW t 0 a)) := by
  have hrefl_lim : Tendsto (fun y ↦ greensReflectedTerm t y a) (𝓝 0) (𝓝 0) := by
    have hpos : Tendsto (fun y ↦ greensReflectedTerm t y a) (𝓝[>] 0) (𝓝 0) := by
      by_cases ha : 0 < a
      · let fpos : ℝ → ℝ := fun y ↦
          (1 / (2 * Real.sqrt (2 * Real.pi * t))) *
            (Real.exp (-((y - a) ^ 2) / (2 * t)) - Real.exp (-((y + a) ^ 2) / (2 * t)))
        have hev : (fun y ↦ greensReflectedTerm t y a) =ᶠ[𝓝[>] 0] fpos := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          rw [greensReflectedTerm_def]
          split_ifs with hcond
          · rw [gammaDiff_of_pos hy]
            dsimp [fpos]
            have h4 : (2⁻¹ : ℝ) / Real.sqrt (4 * Real.pi * 2⁻¹ * t) =
                1 / (2 * Real.sqrt (2 * Real.pi * t)) := by
              rw [show 4 * Real.pi * (2⁻¹ : ℝ) * t = 2 * Real.pi * t by ring]
              ring
            rw [show 4 * (2⁻¹ : ℝ) * t = 2 * t by ring, h4]
          · exact absurd (Or.inl ⟨ha, hy⟩) hcond
        have hcont : Continuous fpos := by dsimp [fpos]; fun_prop
        have h0 : fpos 0 = 0 := by
          dsimp [fpos]
          have : -(((0 : ℝ) - a) ^ 2) = -(((0 : ℝ) + a) ^ 2) := by ring
          rw [this, sub_self, mul_zero]
        have hlim : Tendsto fpos (𝓝[>] 0) (𝓝 0) := by
          have := hcont.continuousWithinAt (s := Ioi 0) (x := 0)
          rw [ContinuousWithinAt, h0] at this
          exact this
        exact hlim.congr' hev.symm
      · have hev : (fun y ↦ greensReflectedTerm t y a) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          rw [greensReflectedTerm_def]
          split_ifs with hcond
          · rcases hcond with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 ha
            · linarith [mem_Ioi.mp hy]
          · rfl
        exact tendsto_const_nhds.congr' hev.symm
    have hneg : Tendsto (fun y ↦ greensReflectedTerm t y a) (𝓝[<] 0) (𝓝 0) := by
      by_cases ha : a < 0
      · let fneg : ℝ → ℝ := fun y ↦
          (1 / (2 * Real.sqrt (Real.pi * t))) *
            (Real.exp (-((y - a) ^ 2) / (4 * t)) - Real.exp (-((y + a) ^ 2) / (4 * t)))
        have hev : (fun y ↦ greensReflectedTerm t y a) =ᶠ[𝓝[<] 0] fneg := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          rw [greensReflectedTerm_def]
          split_ifs with hcond
          · rw [gammaDiff_of_neg hy]
            dsimp [fneg]
            rw [show 4 * Real.pi * (1 : ℝ) * t = 2 ^ 2 * (Real.pi * t) by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
            ring
          · exact absurd (Or.inr ⟨ha, hy⟩) hcond
        have hcont : Continuous fneg := by dsimp [fneg]; fun_prop
        have h0 : fneg 0 = 0 := by
          dsimp [fneg]
          have : -(((0 : ℝ) - a) ^ 2) = -(((0 : ℝ) + a) ^ 2) := by ring
          rw [this, sub_self, mul_zero]
        have hlim : Tendsto fneg (𝓝[<] 0) (𝓝 0) := by
          have := hcont.continuousWithinAt (s := Iio 0) (x := 0)
          rw [ContinuousWithinAt, h0] at this
          exact this
        exact hlim.congr' hev.symm
      · have hev : (fun y ↦ greensReflectedTerm t y a) =ᶠ[𝓝[<] 0] fun _ ↦ 0 := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          rw [greensReflectedTerm_def]
          split_ifs with hcond
          · rcases hcond with ⟨_, h1⟩ | ⟨h2, _⟩
            · linarith [mem_Iio.mp hy]
            · exact absurd h2 ha
          · rfl
        exact tendsto_const_nhds.congr' hev.symm
    rw [Metric.tendsto_nhds] at hpos hneg ⊢
    intro ε hε
    have h1 := eventually_nhdsWithin_iff.mp (hpos ε hε)
    have h2 := eventually_nhdsWithin_iff.mp (hneg ε hε)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp h1
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp h2
    rw [Metric.eventually_nhds_iff]
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun y hy ↦ ?_⟩
    rcases lt_trichotomy y 0 with hlt | rfl | hgt
    · exact hδ₂ (lt_of_lt_of_le hy (min_le_right _ _)) hlt
    · simp [greensReflectedTerm_def, hε]
    · exact hδ₁ (lt_of_lt_of_le hy (min_le_left _ _)) hgt
  -- Boundary term continuity via translated dominated convergence on `Ioi 0`
  let η₀ : ℝ → ℝ := fun y ↦ |y| / Real.sqrt (4 * gammaDiff y * t)
  have hshift : ∀ y : ℝ,
      (∫ η in Ioi (η₀ y), greensIntegrand t y a η) =
        ∫ u in Ioi (0 : ℝ), greensIntegrand t y a (η₀ y + u) := by
    intro y
    have hmp : MeasurePreserving (fun u : ℝ ↦ u + η₀ y) volume volume :=
      measurePreserving_add_right volume (η₀ y)
    have hpre : (fun u : ℝ ↦ u + η₀ y) ⁻¹' Ioi (η₀ y) = Ioi 0 := by
      ext u; simp [mem_Ioi]
    have h1 := (hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight (η₀ y)).measurableEmbedding
      (greensIntegrand t y a) (Ioi (η₀ y))).symm
    rw [hpre] at h1
    refine h1.trans (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_)
    ring_nf
  let M : ℝ → ℝ := fun u ↦
    (Real.sqrt 2 / Real.sqrt t) * (if u ≤ 1 then u ^ (-(1 / 2 : ℝ)) else Real.exp (-1 * u ^ 2))
  have hM_int : Integrable M (volume.restrict (Ioi (0 : ℝ))) := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    change IntegrableOn M (Ioi 0) volume
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · refine ((integrableOn_rpow_neg_half zero_lt_one).const_mul
        (Real.sqrt 2 / Real.sqrt t)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      dsimp [M]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu.2 h, sub_zero]
    · refine ((integrable_exp_neg_mul_sq zero_lt_one).integrableOn.const_mul
        (Real.sqrt 2 / Real.sqrt t)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      dsimp [M]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (mem_Ioi.mp hu))]
  have hη₀_bound : ∀ y ∈ Metric.ball (0 : ℝ) (Real.sqrt (2 * t)),
      0 ≤ η₀ y ∧ η₀ y ≤ 1 := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    refine ⟨by dsimp [η₀]; positivity, ?_⟩
    have hγ : 1 / 2 ≤ gammaDiff y := half_le_gammaDiff y
    have hden : Real.sqrt (2 * t) ≤ Real.sqrt (4 * gammaDiff y * t) :=
      Real.sqrt_le_sqrt (by nlinarith)
    dsimp [η₀]
    rw [div_le_one (Real.sqrt_pos.mpr (mul_pos (by positivity) ht))]
    exact le_trans hy.le hden
  have hη₀_tendsto : Tendsto η₀ (𝓝 0) (𝓝 0) := by
    have hupper : Tendsto (fun a : ℝ ↦ |a| / Real.sqrt (2 * t)) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto 0).div_const (Real.sqrt (2 * t))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun y ↦ by dsimp [η₀]; positivity) (fun y ↦ ?_)
    dsimp [η₀]
    exact div_le_div_of_nonneg_left (abs_nonneg y) (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by nlinarith [half_le_gammaDiff y]))
  have hb_int : Tendsto (fun y ↦ ∫ u in Ioi (0 : ℝ), greensIntegrand t y a (η₀ y + u))
      (𝓝 0) (𝓝 (∫ u in Ioi (0 : ℝ), greensIntegrand t 0 a (η₀ 0 + u))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence M ?_ ?_ hM_int ?_
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      refine Measurable.aestronglyMeasurable ?_
      unfold greensIntegrand
      have hden : Measurable (fun u : ℝ ↦ t - y ^ 2 / (4 * gammaDiff y * (η₀ y + u) ^ 2)) :=
        measurable_const.sub (measurable_const.div (measurable_const.mul
          ((measurable_const.add measurable_id).pow_const 2)))
      exact (Real.continuous_exp.measurable.comp
          (measurable_const.div (measurable_const.mul hden))).mul
        ((Real.continuous_exp.measurable.comp
            ((measurable_const.add measurable_id).pow_const 2).neg).div
          (Real.continuous_sqrt.measurable.comp hden))
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (Real.sqrt_pos.mpr (mul_pos two_pos ht))] with
        y hy
      obtain ⟨hη₀_nn, hη₀_le⟩ := hη₀_bound y hy
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun u hu ↦ ?_
      have hu_pos : 0 < u := mem_Ioi.mp hu
      rw [Real.norm_eq_abs, abs_of_nonneg greensIntegrand_nonneg]
      have hden_ge : t * (u / (1 + u)) ≤ t - y ^ 2 / (4 * gammaDiff y * (η₀ y + u) ^ 2) := by
        by_cases hy0 : y = 0
        · simp only [hy0, η₀, abs_zero, zero_div, zero_add, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, sub_zero]
          have : u / (1 + u) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          nlinarith
        · have hη_pos : 0 < η₀ y + u := by linarith
          rw [sub_div_sq_eq ht hy0 hη_pos.ne']
          change t * (((η₀ y + u) - η₀ y) * ((η₀ y + u) + η₀ y)) / (η₀ y + u) ^ 2 ≥
            t * (u / (1 + u))
          have h1 : (η₀ y + u) - η₀ y = u := by ring
          have h2 : η₀ y + u ≤ (η₀ y + u) + η₀ y := by linarith
          have h3 : 1 ≤ ((η₀ y + u) + η₀ y) / (η₀ y + u) :=
            (one_le_div hη_pos).mpr h2
          have h4 : u / (1 + u) ≤ u / (η₀ y + u) :=
            div_le_div_of_nonneg_left hu_pos.le hη_pos (by linarith)
          calc
            t * (u / (1 + u)) ≤ t * (u / (η₀ y + u)) :=
              mul_le_mul_of_nonneg_left h4 ht.le
            _ = t * (u / (η₀ y + u)) * 1 := (mul_one _).symm
            _ ≤ t * (u / (η₀ y + u)) * (((η₀ y + u) + η₀ y) / (η₀ y + u)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = t * (((η₀ y + u) - η₀ y) * ((η₀ y + u) + η₀ y)) / (η₀ y + u) ^ 2 := by
              rw [h1]; field_simp
      have hden_pos : 0 < t - y ^ 2 / (4 * gammaDiff y * (η₀ y + u) ^ 2) :=
        lt_of_lt_of_le (by positivity) hden_ge
      rw [greensIntegrand_def]
      have hexp1 : Real.exp (-a ^ 2 / (4 * gammaDiff a *
          (t - y ^ 2 / (4 * gammaDiff y * (η₀ y + u) ^ 2)))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hγa : 0 < gammaDiff a := gammaDiff_pos a
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg a]) (by positivity)
      have hsqrt_le : 1 / Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * (η₀ y + u) ^ 2)) ≤
          (Real.sqrt 2 / Real.sqrt t) *
            (if u ≤ 1 then u ^ (-(1 / 2 : ℝ)) else 1) := by
        have hsq1 : Real.sqrt (t * (u / (1 + u))) ≤
            Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * (η₀ y + u) ^ 2)) :=
          Real.sqrt_le_sqrt hden_ge
        calc
          1 / Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * (η₀ y + u) ^ 2))
              ≤ 1 / Real.sqrt (t * (u / (1 + u))) :=
                one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsq1
          _ = Real.sqrt ((1 + u) / u) / Real.sqrt t := by
                rw [Real.sqrt_mul ht.le, Real.sqrt_div (by positivity),
                  Real.sqrt_div (by positivity)]
                have hs1 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
                have hs2 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
                have hs3 : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.mpr (by positivity)
                field_simp
          _ ≤ (Real.sqrt 2 / Real.sqrt t) *
                (if u ≤ 1 then u ^ (-(1 / 2 : ℝ)) else 1) := by
                split_ifs with hu1
                · have hle : (1 + u) / u ≤ 2 * u⁻¹ := by
                    calc
                      (1 + u) / u = (1 + u) * u⁻¹ := div_eq_mul_inv _ _
                      _ ≤ 2 * u⁻¹ :=
                          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hu_pos.le)
                  have hsq_le : Real.sqrt ((1 + u) / u) ≤ Real.sqrt 2 * u ^ (-(1 / 2 : ℝ)) := by
                    calc
                      Real.sqrt ((1 + u) / u) ≤ Real.sqrt (2 * u⁻¹) := Real.sqrt_le_sqrt hle
                      _ = Real.sqrt 2 * Real.sqrt u⁻¹ := Real.sqrt_mul two_pos.le _
                      _ = Real.sqrt 2 * u ^ (-(1 / 2 : ℝ)) := by
                            rw [Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
                  calc
                    Real.sqrt ((1 + u) / u) / Real.sqrt t
                        ≤ (Real.sqrt 2 * u ^ (-(1 / 2 : ℝ))) / Real.sqrt t :=
                          div_le_div_of_nonneg_right hsq_le (Real.sqrt_nonneg _)
                    _ = (Real.sqrt 2 / Real.sqrt t) * u ^ (-(1 / 2 : ℝ)) := by ring
                · push Not at hu1
                  have hle : (1 + u) / u ≤ 2 := by rw [div_le_iff₀ hu_pos]; linarith
                  have hsq_le : Real.sqrt ((1 + u) / u) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hle
                  calc
                    Real.sqrt ((1 + u) / u) / Real.sqrt t
                        ≤ Real.sqrt 2 / Real.sqrt t :=
                          div_le_div_of_nonneg_right hsq_le (Real.sqrt_nonneg _)
                    _ = (Real.sqrt 2 / Real.sqrt t) * 1 := (mul_one _).symm
      dsimp [M]
      split_ifs with hu1
      · have hexp2 : Real.exp (-(η₀ y + u) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (η₀ y + u)])
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hu1 h] at hsqrt_le
        rw [one_div] at hsqrt_le
        have h2 : Real.exp (-(η₀ y + u) ^ 2) /
            Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * (η₀ y + u) ^ 2)) ≤
            1 * ((Real.sqrt 2 / Real.sqrt t) * u ^ (-(1 / 2 : ℝ))) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul hexp2 hsqrt_le (by positivity) zero_le_one
        simpa using mul_le_mul hexp1 h2 (by positivity) zero_le_one
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu1] at hsqrt_le
        have hexp2 : Real.exp (-(η₀ y + u) ^ 2) ≤ Real.exp (-1 * u ^ 2) := by
          rw [Real.exp_le_exp]
          nlinarith
        have h2 : Real.exp (-(η₀ y + u) ^ 2) /
            Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * (η₀ y + u) ^ 2)) ≤
            Real.exp (-1 * u ^ 2) * ((Real.sqrt 2 / Real.sqrt t) * 1) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul hexp2 (by simpa [one_div] using hsqrt_le) (by positivity)
            (Real.exp_nonneg _)
        calc
          Real.exp (-a ^ 2 / (4 * gammaDiff a *
              (t - y ^ 2 / (4 * gammaDiff y * (η₀ y + u) ^ 2)))) *
              (Real.exp (-(η₀ y + u) ^ 2) /
                Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * (η₀ y + u) ^ 2)))
              ≤ 1 * (Real.exp (-1 * u ^ 2) * ((Real.sqrt 2 / Real.sqrt t) * 1)) :=
                mul_le_mul hexp1 h2 (by positivity) zero_le_one
          _ = (Real.sqrt 2 / Real.sqrt t) * Real.exp (-1 * u ^ 2) := by ring
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun u hu ↦ ?_
      have hu_pos : 0 < u := mem_Ioi.mp hu
      have hη₀_zero : η₀ 0 = 0 := by simp [η₀]
      have hratio : Tendsto (fun y : ℝ ↦ y ^ 2 / (4 * gammaDiff y * (η₀ y + u) ^ 2))
          (𝓝 0) (𝓝 0) := by
        have hupper : Tendsto (fun y : ℝ ↦ y ^ 2 / (2 * u ^ 2)) (𝓝 0) (𝓝 0) := by
          have := (continuous_pow 2 |>.tendsto 0).div_const (2 * u ^ 2)
          simpa only [zero_pow two_ne_zero, zero_div] using this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
          (fun y ↦ div_nonneg (sq_nonneg y)
            (by have := gammaDiff_pos y
                have : 0 ≤ η₀ y + u := add_nonneg (div_nonneg (abs_nonneg y) (Real.sqrt_nonneg _))
                  hu_pos.le
                positivity))
          (fun y ↦ ?_)
        have hγ : 1 / 2 ≤ gammaDiff y := half_le_gammaDiff y
        have hη₀_nn : 0 ≤ η₀ y := by dsimp [η₀]; positivity
        have hu_le : u ^ 2 ≤ (η₀ y + u) ^ 2 := by nlinarith
        exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by nlinarith)
      have hden_lim : Tendsto (fun y : ℝ ↦ t - y ^ 2 / (4 * gammaDiff y * (η₀ y + u) ^ 2))
          (𝓝 0) (𝓝 t) := by
        simpa using tendsto_const_nhds.sub hratio
      have h1 : Tendsto (fun y : ℝ ↦
          Real.exp (-a ^ 2 / (4 * gammaDiff a *
            (t - y ^ 2 / (4 * gammaDiff y * (η₀ y + u) ^ 2)))))
          (𝓝 0) (𝓝 (Real.exp (-a ^ 2 / (4 * gammaDiff a * t)))) := by
        refine Real.continuous_exp.continuousAt.tendsto.comp ?_
        have hγa : 0 < gammaDiff a := gammaDiff_pos a
        exact tendsto_const_nhds.div (hden_lim.const_mul (4 * gammaDiff a)) (by positivity)
      have h2 : Tendsto (fun y : ℝ ↦ Real.exp (-(η₀ y + u) ^ 2)) (𝓝 0) (𝓝 (Real.exp (-u ^ 2))) := by
        refine Real.continuous_exp.continuousAt.tendsto.comp ?_
        have hsum : Tendsto (fun y : ℝ ↦ η₀ y + u) (𝓝 0) (𝓝 u) := by
          simpa using hη₀_tendsto.add tendsto_const_nhds
        simpa using (hsum.pow 2).neg
      have h3 : Tendsto (fun y : ℝ ↦
          Real.sqrt (t - y ^ 2 / (4 * gammaDiff y * (η₀ y + u) ^ 2)))
          (𝓝 0) (𝓝 (Real.sqrt t)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hden_lim
      have hlim_rhs : greensIntegrand t 0 a (η₀ 0 + u) =
          Real.exp (-a ^ 2 / (4 * gammaDiff a * t)) * (Real.exp (-u ^ 2) / Real.sqrt t) := by
        rw [hη₀_zero, zero_add, greensIntegrand_def]
        simp
      rw [hlim_rhs]
      simp_rw [greensIntegrand_def]
      exact h1.mul (h2.div h3 (Real.sqrt_pos.mpr ht).ne')
  have hb_lim :
      Tendsto (fun y ↦ greensBoundaryTerm t y a) (𝓝 0) (𝓝 (greensBoundaryTerm t 0 a)) := by
    have hfun : (fun y ↦ greensBoundaryTerm t y a) = fun y ↦
        (2 * (Real.sqrt 2 - 1) / Real.pi) *
          ∫ u in Ioi (0 : ℝ), greensIntegrand t y a (η₀ y + u) := by
      ext y; rw [greensBoundaryTerm_def, ← hshift y]
    rw [hfun]
    change Tendsto _ (𝓝 0) (𝓝 ((2 * (Real.sqrt 2 - 1) / Real.pi) *
      ∫ η in Ioi (η₀ 0), greensIntegrand t 0 a η))
    rw [hshift 0]
    exact hb_int.const_mul (2 * (Real.sqrt 2 - 1) / Real.pi)
  have hsum : Tendsto (fun y ↦ greensBoundaryTerm t y a + greensReflectedTerm t y a)
      (𝓝 0) (𝓝 (greensW t 0 a)) := by
    rw [greensW_at_zero, ← greensBoundaryTerm_zero ht, ← add_zero (greensBoundaryTerm t 0 a)]
    exact hb_lim.add hrefl_lim
  refine hsum.congr fun y ↦ ?_
  rw [greensW_def]
  split_ifs with hy0
  · subst hy0
    rw [greensBoundaryTerm_zero ht, greensReflectedTerm_def]
    split_ifs with hcond
    · rcases hcond with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    · rw [add_zero]
  · rfl

end ExplicitGreensFunction

end Papers.arxiv_2302_06275
