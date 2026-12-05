module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Matthew D. Kvalheim,
   "Koopman Embedding and Super-Linearization Counterexamples with Isolated Equilibria",
   arXiv:2306.15126, https://arxiv.org/abs/2306.15126. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.GraphlikeEmbedding
public import PaperLib.Dynamics.Flow.KoopmanLinearization
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import PaperLib.Analysis.Calculus.HyperbolicTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Hyperbolic Saddle-Center Linear Flow and Stacked Bridge Coordinates

Defines the foundational 3D linear flow and surface parametrization for Examples 1–2 and
Remarks 2–3 in Arathoon–Kvalheim (`arXiv:2306.15126v1`, `bridge.tex` lines 197–235):

1. **3D hyperbolic saddle-center linear system (`saddleCenterGen3`,
   `linearFlow_saddleCenterGen3`, `saddleCenter_firstIntegral`, `saddleCenter_fixed_iff`)**:
   the linear ODE $\dot{x} = y$, $\dot{y} = x$, $\dot{z} = 0$, its hyperbolic-function flow,
   conservation of $x^2 - y^2$, and equilibrium axis $\{x = 0, y = 0\}$.
2. **Smooth bridge profiles and stacked bridge maps (`smoothBlend`, `bridgeWave`, `cellDrop`,
   `bridgeHeight`, `bridgeEmbed`, `bridgeEquilibriumParam`)**: constructs the $C^\infty$ map
   $f_l : \mathbb{R}^2 \to \mathbb{R}^3$ ($l \ge 2$) parametrized by horizontal wave `bridgeWave l`
   and vertical staircase `bridgeHeight l`, mapping `bridgeEquilibriumParam j = (2j - 1, 0)`
   ($0 \le j < l$) to `(0, 0, l - 1 - j)`.

## Source correspondence

Corresponds to Equation (2) (`linflow`) and the stacked-surface constructions of
Example 1 (`first_example`) and Remark 2 (`extended`) in `bridge.tex`.
-/

@[expose] public section

open Filter Set Topology
open scoped Manifold ContDiff BigOperators

namespace Papers.arxiv_2306_15126

open Dynamics.Flow

/-! ### 1. The 3D hyperbolic saddle-center linear system -/

section SaddleCenterLinearSystem

/-- The 3D linear infinitesimal generator `A(x, y, z) = (y, x, 0)` from Equation (2)
(`\label{linflow}`). -/
noncomputable def saddleCenterGen3 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![v 1, v 0, 0]
      map_add' := fun v w ↦ by
        ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] }

@[simp]
lemma saddleCenterGen3_apply_zero (v : Fin 3 → ℝ) : saddleCenterGen3 v 0 = v 1 := rfl

@[simp]
lemma saddleCenterGen3_apply_one (v : Fin 3 → ℝ) : saddleCenterGen3 v 1 = v 0 := rfl

@[simp]
lemma saddleCenterGen3_apply_two (v : Fin 3 → ℝ) : saddleCenterGen3 v 2 = 0 := rfl

/-- Closed-form solution of `linearFlow saddleCenterGen3 t v`:
`(cosh t * x + sinh t * y, sinh t * x + cosh t * y, z)`. -/
theorem linearFlow_saddleCenterGen3 (t : ℝ) (v : Fin 3 → ℝ) :
    linearFlow saddleCenterGen3 t v =
      ![Real.cosh t * v 0 + Real.sinh t * v 1,
        Real.sinh t * v 0 + Real.cosh t * v 1,
        v 2] := by
  let γ : ℝ → (Fin 3 → ℝ) := fun s ↦
    ![Real.cosh s * v 0 + Real.sinh s * v 1,
      Real.sinh s * v 0 + Real.cosh s * v 1,
      v 2]
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (saddleCenterGen3 (γ s)) s := by
    intro s
    have h0 : HasDerivAt (fun r ↦ γ r 0) (saddleCenterGen3 (γ s) 0) s := by
      have hd := ((Real.hasDerivAt_cosh s).mul_const (v 0)).add
        ((Real.hasDerivAt_sinh s).mul_const (v 1))
      convert hd using 1
      · funext r; simp [γ]
      · simp [γ, add_comm]
    have h1 : HasDerivAt (fun r ↦ γ r 1) (saddleCenterGen3 (γ s) 1) s := by
      have hd := ((Real.hasDerivAt_sinh s).mul_const (v 0)).add
        ((Real.hasDerivAt_cosh s).mul_const (v 1))
      convert hd using 1
      · funext r; simp [γ]
      · simp [γ, add_comm]
    have h2 : HasDerivAt (fun r ↦ γ r 2) (saddleCenterGen3 (γ s) 2) s :=
      hasDerivAt_const s (v 2)
    have hpi : HasFDerivAt (fun r (i : Fin 3) ↦ γ r i)
        (ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.toSpanSingleton ℝ (saddleCenterGen3 (γ s) i)) s :=
      hasFDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact h0.hasFDerivAt
        · exact h1.hasFDerivAt
        · exact h2.hasFDerivAt
    convert hpi.hasDerivAt using 1
    ext i
    fin_cases i <;> simp
  have hdiff_exp : ∀ s : ℝ, HasDerivAt
      (fun r : ℝ ↦ NormedSpace.exp ((t - r) • saddleCenterGen3))
      (-(NormedSpace.exp ((t - s) • saddleCenterGen3) * saddleCenterGen3)) s := by
    intro s
    have hsub : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have h1 := hasDerivAt_exp_smul_const' saddleCenterGen3 (t - s)
    have h1' : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • saddleCenterGen3))
        (NormedSpace.exp ((t - s) • saddleCenterGen3) * saddleCenterGen3) (t - s) := by
      convert h1 using 1
      exact ((Commute.refl saddleCenterGen3).smul_left (t - s)).exp_left.eq
    have h2 := HasDerivAt.scomp (g₁ := fun r ↦ NormedSpace.exp (r • saddleCenterGen3))
      (h := fun r ↦ t - r) s h1' hsub
    convert h2 using 1
    · rfl
    · rw [neg_one_smul]
  let δ : ℝ → (Fin 3 → ℝ) := fun s ↦ NormedSpace.exp ((t - s) • saddleCenterGen3) (γ s)
  have hδ_deriv : ∀ s : ℝ, HasDerivAt δ 0 s := by
    intro s
    have hfull := (hdiff_exp s).clm_apply (hγ_deriv s)
    convert hfull using 1
    simp only [neg_apply, mul_apply_eq_comp]
    abel
  have hδ0 : δ t = δ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hδ_deriv s).differentiableAt)
      (fun s ↦ (hδ_deriv s).deriv) t 0
  simp only [δ, sub_self, sub_zero, zero_smul, NormedSpace.exp_zero,
    one_apply_eq_self, γ, Real.cosh_zero, Real.sinh_zero, one_mul, zero_mul,
    add_zero, zero_add] at hδ0
  have hγ0 : ![v 0, v 1, v 2] = v := by
    ext i; fin_cases i <;> rfl
  rw [hγ0] at hδ0
  rw [linearFlow_apply]
  exact hδ0.symm

/-- Conservation of `x^2 - y^2` along every orbit of `linearFlow saddleCenterGen3`. -/
theorem saddleCenter_firstIntegral (t : ℝ) (v : Fin 3 → ℝ) :
    (linearFlow saddleCenterGen3 t v 0) ^ 2 - (linearFlow saddleCenterGen3 t v 1) ^ 2 =
      v 0 ^ 2 - v 1 ^ 2 := by
  rw [linearFlow_saddleCenterGen3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
  linear_combination (v 0 ^ 2 - v 1 ^ 2) * hcs

/-- The equilibria of `linearFlow saddleCenterGen3` are precisely the `z`-axis `{x = 0, y = 0}`. -/
theorem saddleCenter_fixed_iff (v : Fin 3 → ℝ) :
    (∀ t : ℝ, linearFlow saddleCenterGen3 t v = v) ↔ v 0 = 0 ∧ v 1 = 0 := by
  constructor
  · intro hfix
    have h1 := congr_fun (hfix 1) 0
    have h2 := congr_fun (hfix 1) 1
    rw [linearFlow_saddleCenterGen3] at h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have hexp1 : Real.exp 1 ≠ 1 := ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one)
    have hadd : (Real.exp 1 - 1) * (v 0 + v 1) = 0 := by
      have hcs : Real.cosh 1 + Real.sinh 1 = Real.exp 1 := Real.cosh_add_sinh 1
      linear_combination h1 + h2 - (v 0 + v 1) * hcs
    have huv : v 0 + v 1 = 0 :=
      (mul_eq_zero.mp hadd).resolve_left (sub_ne_zero.mpr hexp1)
    have hsub_exp : Real.cosh 1 - Real.sinh 1 = Real.exp (-1) := Real.cosh_sub_sinh 1
    have hexp_neg1 : Real.exp (-1) ≠ 1 :=
      ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num))
    have hsub : (Real.exp (-1) - 1) * (v 0 - v 1) = 0 := by
      linear_combination h1 - h2 - (v 0 - v 1) * hsub_exp
    have huv' : v 0 - v 1 = 0 :=
      (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hexp_neg1)
    constructor <;> linarith
  · rintro ⟨hx, hy⟩ t
    rw [linearFlow_saddleCenterGen3]
    ext i
    fin_cases i <;> simp [hx, hy]

end SaddleCenterLinearSystem

/-! ### 2. Smooth bridge profile and stacked bridge surfaces `Σ^l` -/

section StackedBridgeSurfaces

/-- Smooth blend `(1 - ψ((u - a)/(b - a))) * f u + ψ((u - a)/(b - a)) * g u` joining `f` for
`u ≤ a` to `g` for `u ≥ b` in `C^∞(ℝ)`. -/
noncomputable def smoothBlend (a b : ℝ) (f g : ℝ → ℝ) (u : ℝ) : ℝ :=
  let s := Real.smoothTransition ((u - a) / (b - a))
  (1 - s) * f u + s * g u

lemma smoothBlend_def (a b : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    smoothBlend a b f g u =
      (1 - Real.smoothTransition ((u - a) / (b - a))) * f u +
        Real.smoothTransition ((u - a) / (b - a)) * g u := rfl

lemma contDiff_smoothBlend {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (smoothBlend a b f g) := by
  have hs : ContDiff ℝ ∞ (fun u : ℝ ↦ Real.smoothTransition ((u - a) / (b - a))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b - a))
  exact ((contDiff_const.sub hs).mul hf).add (hs.mul hg)

lemma smoothBlend_of_le {a b : ℝ} (hab : a < b) (f g : ℝ → ℝ) {u : ℝ} (hu : u ≤ a) :
    smoothBlend a b f g u = f u := by
  have h0 : (u - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (by linarith)
  simp [smoothBlend, Real.smoothTransition.zero_of_nonpos h0]

lemma smoothBlend_of_ge {a b : ℝ} (hab : a < b) (f g : ℝ → ℝ) {u : ℝ} (hu : b ≤ u) :
    smoothBlend a b f g u = g u := by
  have h1 : 1 ≤ (u - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
  simp [smoothBlend, Real.smoothTransition.one_of_one_le h1]

/-- Smooth horizontal wave profile `bridgeWave l u` for the `l`-level stacked surface `Σ^l`:
- grows linearly to `+∞` as `u → -∞` (blended smoothly on `[-2, -1]`),
- equals `-cos((π/2) * u)` on `[-1, 2*l - 3]`,
- grows linearly to `(-1)^l * ∞` as `u → +∞` (blended smoothly on `[2*l - 3, 2*l - 2]`). -/
noncomputable def bridgeWave (l : ℕ) (u : ℝ) : ℝ :=
  let bnd : ℝ := 2 * (l : ℝ) - 3
  smoothBlend (-2) (-1) (fun x ↦ (Real.pi / 2) * (-x - 1))
    (smoothBlend bnd (bnd + 1) (fun x ↦ -Real.cos ((Real.pi / 2) * x))
      (fun x ↦ ((-1 : ℝ) ^ l) * (Real.pi / 2) * (x - bnd))) u

lemma bridgeWave_def (l : ℕ) (u : ℝ) :
    bridgeWave l u =
      smoothBlend (-2) (-1) (fun x ↦ (Real.pi / 2) * (-x - 1))
        (smoothBlend (2 * (l : ℝ) - 3) (2 * (l : ℝ) - 3 + 1)
          (fun x ↦ -Real.cos ((Real.pi / 2) * x))
          (fun x ↦ ((-1 : ℝ) ^ l) * (Real.pi / 2) * (x - (2 * (l : ℝ) - 3)))) u := rfl

lemma contDiff_bridgeWave (l : ℕ) : ContDiff ℝ ∞ (bridgeWave l) := by
  refine contDiff_smoothBlend ?_ (contDiff_smoothBlend ?_ ?_)
  · exact contDiff_const.mul (contDiff_id.neg.sub contDiff_const)
  · exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg
  · exact contDiff_const.mul (contDiff_id.sub contDiff_const)

lemma bridgeWave_eq_neg_cos {l : ℕ} (hl : 2 ≤ l) {u : ℝ} (hu1 : -1 ≤ u)
    (hu2 : u ≤ 2 * (l : ℝ) - 3) :
    bridgeWave l u = -Real.cos ((Real.pi / 2) * u) := by
  have hbnd : (-1 : ℝ) < 2 * (l : ℝ) - 3 := by
    have : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
    linarith
  dsimp only [bridgeWave]
  rw [smoothBlend_of_ge (by norm_num : (-2 : ℝ) < -1) _ _ hu1,
    smoothBlend_of_le (by linarith : 2 * (l : ℝ) - 3 < 2 * (l : ℝ) - 3 + 1) _ _ hu2]

lemma bridgeWave_eq_smoothBlend_left {l : ℕ} (hl : 2 ≤ l) {u : ℝ} (hu : u ≤ -1) :
    bridgeWave l u =
      smoothBlend (-2) (-1) (fun x ↦ (Real.pi / 2) * (-x - 1))
        (fun x ↦ -Real.cos ((Real.pi / 2) * x)) u := by
  have hbnd : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
  have hinner : smoothBlend (2 * (l : ℝ) - 3) (2 * (l : ℝ) - 3 + 1)
      (fun x ↦ -Real.cos ((Real.pi / 2) * x))
      (fun x ↦ ((-1 : ℝ) ^ l) * (Real.pi / 2) * (x - (2 * (l : ℝ) - 3))) u =
      -Real.cos ((Real.pi / 2) * u) :=
    smoothBlend_of_le (by linarith) _ _ (by linarith)
  dsimp only [bridgeWave, smoothBlend]
  dsimp only [smoothBlend] at hinner
  rw [hinner]

lemma bridgeWave_of_le_neg_two {l : ℕ} {u : ℝ} (hu : u ≤ -2) :
    bridgeWave l u = (Real.pi / 2) * (-u - 1) := by
  dsimp only [bridgeWave]
  rw [smoothBlend_of_le (by norm_num : (-2 : ℝ) < -1) _ _ hu]

lemma bridgeWave_of_ge_top {l : ℕ} (hl : 2 ≤ l) {u : ℝ} (hu : 2 * (l : ℝ) - 2 ≤ u) :
    bridgeWave l u = ((-1 : ℝ) ^ l) * (Real.pi / 2) * (u - (2 * (l : ℝ) - 3)) := by
  have hu1 : (-1 : ℝ) ≤ u := by
    have : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
    linarith
  dsimp only [bridgeWave]
  rw [smoothBlend_of_ge (by norm_num : (-2 : ℝ) < -1) _ _ hu1,
    smoothBlend_of_ge (by linarith : 2 * (l : ℝ) - 3 < 2 * (l : ℝ) - 3 + 1) _ _ (by linarith)]

/-- Smooth normalized transition `s(m, u, v) = √2 * sin((π/2)*(u - 2m)) * √(v^2 + 1/2)` satisfying
`s(m, u, v)^2 = 1 - 2 * (cos((π/2)*u)^2 * (v^2 + 1/2) - v^2)`. -/
noncomputable def cellBridgeCoord (m : ℕ) (u v : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ))) * Real.sqrt (v ^ 2 + 1 / 2)

lemma cellBridgeCoord_def (m : ℕ) (u v : ℝ) :
    cellBridgeCoord m u v =
      Real.sqrt 2 * Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ))) * Real.sqrt (v ^ 2 + 1 / 2) := rfl

lemma cellBridgeCoord_sq (m : ℕ) (u v : ℝ) :
    cellBridgeCoord m u v ^ 2 =
      1 - 2 * (Real.cos ((Real.pi / 2) * u) ^ 2 * (v ^ 2 + 1 / 2) - v ^ 2) := by
  have hsin_shift : Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ))) ^ 2 =
      Real.sin ((Real.pi / 2) * u) ^ 2 := by
    have harg : (Real.pi / 2) * (u - 2 * (m : ℝ)) = (Real.pi / 2) * u - (m : ℝ) * Real.pi := by
      ring
    rw [harg, Real.sin_sub_nat_mul_pi]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hev : (-1 : ℝ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [hev, one_mul]
    · have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      rw [hodd]; ring
  have hsc : Real.sin ((Real.pi / 2) * u) ^ 2 + Real.cos ((Real.pi / 2) * u) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  dsimp only [cellBridgeCoord]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hsin_shift]
  linear_combination (1 + 2 * v ^ 2) * hsc

/-- Smooth bridge height profile `Real.smoothTransition (cellBridgeCoord m u v + 1/2)` on the
`m`-th bridge cell. -/
noncomputable def cellDropAux (m : ℕ) (u v : ℝ) : ℝ :=
  Real.smoothTransition (cellBridgeCoord m u v + 1 / 2)

lemma cellDropAux_def (m : ℕ) (u v : ℝ) :
    cellDropAux m u v = Real.smoothTransition (cellBridgeCoord m u v + 1 / 2) := rfl

lemma contDiff_cellDropAux (m : ℕ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ cellDropAux m p.1 p.2) := by
  have hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1) := contDiff_fst
  have hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
  have hsin : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      Real.sin ((Real.pi / 2) * (p.1 - 2 * (m : ℝ)))) :=
    Real.contDiff_sin.comp (contDiff_const.mul (hu.sub contDiff_const))
  have hsqrt : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.sqrt (p.2 ^ 2 + 1 / 2)) :=
    ContDiff.sqrt ((hv.pow 2).add contDiff_const) (fun p ↦ by positivity)
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ cellBridgeCoord m p.1 p.2 + 1 / 2) :=
    ((contDiff_const.mul hsin).mul hsqrt).add contDiff_const
  exact Real.smoothTransition.contDiff.comp hs

/-- Single cell height drop `cellDrop m u v` across the `m`-th bridge `[2m - 1, 2m + 1]`:
equals `0` for `u ≤ 2m - 1`, `Real.smoothTransition (cellBridgeCoord m u v + 1/2)` on
`(2m - 1, 2m + 1)`, and `1` for `u ≥ 2m + 1`. -/
noncomputable def cellDrop (m : ℕ) (u v : ℝ) : ℝ :=
  if u ≤ 2 * (m : ℝ) - 1 then 0
  else if 2 * (m : ℝ) + 1 ≤ u then 1
  else cellDropAux m u v

lemma cellDrop_def (m : ℕ) (u v : ℝ) :
    cellDrop m u v =
      if u ≤ 2 * (m : ℝ) - 1 then 0
      else if 2 * (m : ℝ) + 1 ≤ u then 1
      else cellDropAux m u v := rfl

lemma cellDrop_of_le {m : ℕ} {u v : ℝ} (hu : u ≤ 2 * (m : ℝ) - 1) :
    cellDrop m u v = 0 := by
  simp [cellDrop, hu]

lemma cellDrop_of_ge {m : ℕ} {u v : ℝ} (hu : 2 * (m : ℝ) + 1 ≤ u) :
    cellDrop m u v = 1 := by
  have hnot : ¬ u ≤ 2 * (m : ℝ) - 1 := by linarith
  simp [cellDrop, hnot, hu]

lemma cellDrop_eq_cellDropAux_of_mem_Ioo {m : ℕ} {u v : ℝ}
    (hu1 : 2 * (m : ℝ) - 3 / 2 < u) (hu2 : u < 2 * (m : ℝ) + 3 / 2) :
    cellDrop m u v = cellDropAux m u v := by
  have hsqrt_ge : 1 / Real.sqrt 2 ≤ Real.sqrt (v ^ 2 + 1 / 2) := by
    rw [show 1 / Real.sqrt 2 = Real.sqrt (1 / 2) by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
  have hsq2_le2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hinv : 1 / 2 ≤ 1 / Real.sqrt 2 := one_div_le_one_div_of_le (by positivity) hsq2_le2
  by_cases hle : u ≤ 2 * (m : ℝ) - 1
  · rw [cellDrop_of_le hle]
    have hθ1 : -(3 * Real.pi / 4) < (Real.pi / 2) * (u - 2 * (m : ℝ)) := by nlinarith [Real.pi_pos]
    have hθ2 : (Real.pi / 2) * (u - 2 * (m : ℝ)) ≤ -(Real.pi / 2) := by nlinarith [Real.pi_pos]
    have hsin_le : Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ))) ≤ -(Real.sqrt 2 / 2) := by
      have h1 : Real.pi / 4 < (Real.pi / 2) * (u - 2 * (m : ℝ)) + Real.pi := by linarith
      have h2 : (Real.pi / 2) * (u - 2 * (m : ℝ)) + Real.pi ≤ Real.pi / 2 := by linarith
      have hmon := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 h1.le
      rw [Real.sin_pi_div_four, Real.sin_add_pi] at hmon
      linarith
    have hs_le : cellBridgeCoord m u v ≤ -(1 / 2) := by
      have hmul : Real.sqrt 2 * Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ))) ≤ -1 := by
        calc Real.sqrt 2 * Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ)))
            ≤ Real.sqrt 2 * (-(Real.sqrt 2 / 2)) :=
              mul_le_mul_of_nonneg_left hsin_le (Real.sqrt_nonneg _)
          _ = -(Real.sqrt 2 ^ 2 / 2) := by ring
          _ = -1 := by rw [Real.sq_sqrt zero_le_two]; norm_num
      have hsqrt_pos : 0 < Real.sqrt (v ^ 2 + 1 / 2) := by positivity
      calc cellBridgeCoord m u v
          = (Real.sqrt 2 * Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ)))) *
              Real.sqrt (v ^ 2 + 1 / 2) := rfl
        _ ≤ (-1) * (1 / Real.sqrt 2) := by nlinarith
        _ ≤ -(1 / 2) := by linarith
    symm
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · by_cases hge : 2 * (m : ℝ) + 1 ≤ u
    · rw [cellDrop_of_ge hge]
      have hθ1 : Real.pi / 2 ≤ (Real.pi / 2) * (u - 2 * (m : ℝ)) := by nlinarith [Real.pi_pos]
      have hθ2 : (Real.pi / 2) * (u - 2 * (m : ℝ)) < 3 * Real.pi / 4 := by nlinarith [Real.pi_pos]
      have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ))) := by
        have h1 : Real.pi / 4 < Real.pi - (Real.pi / 2) * (u - 2 * (m : ℝ)) := by linarith
        have h2 : Real.pi - (Real.pi / 2) * (u - 2 * (m : ℝ)) ≤ Real.pi / 2 := by linarith
        have hmon := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 h1.le
        rw [Real.sin_pi_div_four, Real.sin_pi_sub] at hmon
        exact hmon
      have hs_ge : 1 / 2 ≤ cellBridgeCoord m u v := by
        have hmul : 1 ≤ Real.sqrt 2 * Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ))) := by
          calc 1 = Real.sqrt 2 ^ 2 / 2 := by rw [Real.sq_sqrt zero_le_two]; norm_num
            _ = Real.sqrt 2 * (Real.sqrt 2 / 2) := by ring
            _ ≤ Real.sqrt 2 * Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hsin_ge (Real.sqrt_nonneg _)
        have hsqrt_pos : 0 < Real.sqrt (v ^ 2 + 1 / 2) := by positivity
        calc (1 : ℝ) / 2 ≤ 1 / Real.sqrt 2 := hinv
          _ = 1 * (1 / Real.sqrt 2) := (one_mul _).symm
          _ ≤ (Real.sqrt 2 * Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ)))) *
              Real.sqrt (v ^ 2 + 1 / 2) := by nlinarith
          _ = cellBridgeCoord m u v := rfl
      symm
      exact Real.smoothTransition.one_of_one_le (by linarith)
    · simp [cellDrop, hle, hge]

lemma contDiff_cellDrop (m : ℕ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ cellDrop m p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro ⟨u, v⟩
  rcases lt_or_ge u (2 * (m : ℝ) - 1) with hu1 | hu1
  · have hev : (fun p : ℝ × ℝ ↦ cellDrop m p.1 p.2) =ᶠ[𝓝 (u, v)] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {p : ℝ × ℝ | p.1 < 2 * (m : ℝ) - 1} :=
        isOpen_lt continuous_fst continuous_const
      filter_upwards [hopen.mem_nhds hu1] with p hp
      exact cellDrop_of_le (le_of_lt hp)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · rcases lt_or_ge (2 * (m : ℝ) + 1) u with hu2 | hu2
    · have hev : (fun p : ℝ × ℝ ↦ cellDrop m p.1 p.2) =ᶠ[𝓝 (u, v)] fun _ ↦ (1 : ℝ) := by
        have hopen : IsOpen {p : ℝ × ℝ | 2 * (m : ℝ) + 1 < p.1} :=
          isOpen_lt continuous_const continuous_fst
        filter_upwards [hopen.mem_nhds hu2] with p hp
        exact cellDrop_of_ge (le_of_lt hp)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hev : (fun p : ℝ × ℝ ↦ cellDrop m p.1 p.2) =ᶠ[𝓝 (u, v)]
          fun p : ℝ × ℝ ↦ cellDropAux m p.1 p.2 := by
        have hopen : IsOpen {p : ℝ × ℝ |
            2 * (m : ℝ) - 3 / 2 < p.1 ∧ p.1 < 2 * (m : ℝ) + 3 / 2} :=
          (isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt continuous_fst continuous_const)
        filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with p hp
        exact cellDrop_eq_cellDropAux_of_mem_Ioo hp.1 hp.2
      exact (contDiff_cellDropAux m).contDiffAt.congr_of_eventuallyEq hev

lemma cellDrop_mid (m : ℕ) (v : ℝ) : cellDrop m (2 * (m : ℝ)) v = 1 / 2 := by
  have h1 : ¬ 2 * (m : ℝ) ≤ 2 * (m : ℝ) - 1 := by linarith
  have h2 : ¬ 2 * (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
  simpa [cellDrop, h1, h2, cellDropAux, cellBridgeCoord] using Real.smoothTransition_half

lemma cellDrop_mem_Icc (m : ℕ) (u v : ℝ) : cellDrop m u v ∈ Icc (0 : ℝ) 1 := by
  by_cases h1 : u ≤ 2 * (m : ℝ) - 1
  · simp [cellDrop_of_le h1]
  by_cases h2 : 2 * (m : ℝ) + 1 ≤ u
  · simp [cellDrop_of_ge h2]
  simp only [cellDrop, h1, h2, ↓reduceIte, cellDropAux, mem_Icc]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma cellDrop_lt_half {m : ℕ} {u v : ℝ} (hu : u < 2 * (m : ℝ)) :
    cellDrop m u v < 1 / 2 := by
  by_cases h1 : u ≤ 2 * (m : ℝ) - 1
  · rw [cellDrop_of_le h1]; norm_num
  have h2 : ¬ 2 * (m : ℝ) + 1 ≤ u := by linarith
  simp only [cellDrop, h1, h2, ↓reduceIte, cellDropAux]
  conv_rhs => rw [← Real.smoothTransition_half]
  have hsin_neg : Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ))) < 0 := by
    rw [← neg_pos, ← Real.sin_neg]
    have hpos : 0 < -((Real.pi / 2) * (u - 2 * (m : ℝ))) := by nlinarith [Real.pi_pos]
    have hlt : -((Real.pi / 2) * (u - 2 * (m : ℝ))) < Real.pi := by nlinarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have hs_neg : cellBridgeCoord m u v < 0 := by
    have hmul : Real.sqrt 2 * Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ))) < 0 :=
      mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr zero_lt_two) hsin_neg
    exact mul_neg_of_neg_of_pos hmul (by positivity)
  have hlt1 : cellBridgeCoord m u v + 1 / 2 < 1 / 2 := by linarith
  by_cases hle0 : cellBridgeCoord m u v + 1 / 2 ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos hle0]
    exact Real.smoothTransition.pos_of_pos (by norm_num)
  · push Not at hle0
    have hlt : Real.smoothTransition (cellBridgeCoord m u v + 1 / 2) ≤
        Real.smoothTransition (1 / 2) := Real.smoothTransition.monotone hlt1.le
    rcases lt_or_eq_of_le hlt with hstrict | heq
    · exact hstrict
    · exfalso
      set a := cellBridgeCoord m u v + 1 / 2
      have ha1 : 0 < 1 - a := by linarith
      have heq_symm : Real.smoothTransition a = Real.smoothTransition (1 - a) := by
        rw [Real.smoothTransition_symm, heq, Real.smoothTransition_half]
        norm_num
      simp only [Real.smoothTransition, sub_sub_cancel,
        add_comm (expNegInvGlue (1 - a))] at heq_symm
      have hden_pos : 0 < expNegInvGlue a + expNegInvGlue (1 - a) :=
        Real.smoothTransition.pos_denom a
      have hexp_eq : expNegInvGlue a = expNegInvGlue (1 - a) :=
        (div_left_inj₀ hden_pos.ne').mp heq_symm
      simp only [expNegInvGlue, not_le.mpr hle0, not_le.mpr ha1, ↓reduceIte,
        Real.exp_eq_exp, neg_inj, inv_inj] at hexp_eq
      linarith

lemma cellDrop_gt_half {m : ℕ} {u v : ℝ} (hu : 2 * (m : ℝ) < u) :
    1 / 2 < cellDrop m u v := by
  by_cases h2 : 2 * (m : ℝ) + 1 ≤ u
  · rw [cellDrop_of_ge h2]; norm_num
  have h1 : ¬ u ≤ 2 * (m : ℝ) - 1 := by linarith
  have hsymm : cellDrop m u v = 1 - cellDrop m (4 * (m : ℝ) - u) v := by
    have h1' : ¬ 4 * (m : ℝ) - u ≤ 2 * (m : ℝ) - 1 := by linarith
    have h2' : ¬ 2 * (m : ℝ) + 1 ≤ 4 * (m : ℝ) - u := by linarith
    simp only [cellDrop, h1, h2, h1', h2', ↓reduceIte, cellDropAux, cellBridgeCoord]
    have harg : (Real.pi / 2) * (4 * (m : ℝ) - u - 2 * (m : ℝ)) =
        -((Real.pi / 2) * (u - 2 * (m : ℝ))) := by ring
    rw [harg, Real.sin_neg, mul_neg, neg_mul, ← sub_eq_neg_add,
      show (1 : ℝ) / 2 - Real.sqrt 2 * Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ))) *
        Real.sqrt (v ^ 2 + 1 / 2) =
        1 - (Real.sqrt 2 * Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ))) *
          Real.sqrt (v ^ 2 + 1 / 2) + 1 / 2) by ring,
      Real.smoothTransition_symm]
    ring
  rw [hsymm]
  linarith [cellDrop_lt_half (m := m) (v := v) (by linarith : 4 * (m : ℝ) - u < 2 * (m : ℝ))]

lemma cellDrop_of_c_nonpos_left {m : ℕ} {u v : ℝ} (hu : u < 2 * (m : ℝ))
    (hc : Real.cos ((Real.pi / 2) * u) ^ 2 * (v ^ 2 + 1 / 2) - v ^ 2 ≤ 0) :
    cellDrop m u v = 0 := by
  by_cases h1 : u ≤ 2 * (m : ℝ) - 1
  · exact cellDrop_of_le h1
  have h2 : ¬ 2 * (m : ℝ) + 1 ≤ u := by linarith
  simp only [cellDrop, h1, h2, ↓reduceIte, cellDropAux]
  have hsq : 1 ≤ cellBridgeCoord m u v ^ 2 := by
    rw [cellBridgeCoord_sq]; linarith
  have hsin_neg : Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ))) < 0 := by
    rw [← neg_pos, ← Real.sin_neg]
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hs_neg : cellBridgeCoord m u v < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr zero_lt_two) hsin_neg)
      (by positivity)
  have hs_le : cellBridgeCoord m u v ≤ -1 := by nlinarith
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cellDrop_of_c_nonpos_right {m : ℕ} {u v : ℝ} (hu : 2 * (m : ℝ) < u)
    (hc : Real.cos ((Real.pi / 2) * u) ^ 2 * (v ^ 2 + 1 / 2) - v ^ 2 ≤ 0) :
    cellDrop m u v = 1 := by
  by_cases h2 : 2 * (m : ℝ) + 1 ≤ u
  · exact cellDrop_of_ge h2
  have h1 : ¬ u ≤ 2 * (m : ℝ) - 1 := by linarith
  simp only [cellDrop, h1, h2, ↓reduceIte, cellDropAux]
  have hsq : 1 ≤ cellBridgeCoord m u v ^ 2 := by
    rw [cellBridgeCoord_sq]; linarith
  have hsin_pos : 0 < Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hs_pos : 0 < cellBridgeCoord m u v :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hsin_pos) (by positivity)
  have hs_ge : 1 ≤ cellBridgeCoord m u v := by nlinarith
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- Vertical height profile `bridgeHeight l u v = (l - 1) - ∑_{m < l - 1} cellDrop m u v` for the
`l`-level stacked surface `Σ^l`. -/
noncomputable def bridgeHeight (l : ℕ) (u v : ℝ) : ℝ :=
  ((l : ℝ) - 1) - ∑ m ∈ Finset.range (l - 1), cellDrop m u v

lemma bridgeHeight_def (l : ℕ) (u v : ℝ) :
    bridgeHeight l u v = ((l : ℝ) - 1) - ∑ m ∈ Finset.range (l - 1), cellDrop m u v := rfl

lemma contDiff_bridgeHeight (l : ℕ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ bridgeHeight l p.1 p.2) :=
  contDiff_const.sub (ContDiff.sum fun m _ ↦ contDiff_cellDrop m)

/-- Horizontal coordinate `bridgeWave l (u 0) * √(u 1 ^ 2 + 1 / 2)` of `bridgeEmbed l`. -/
noncomputable def bridgeCoord0 (l : ℕ) (u : Fin 2 → ℝ) : ℝ :=
  bridgeWave l (u 0) * Real.sqrt (u 1 ^ 2 + 1 / 2)

lemma bridgeCoord0_def (l : ℕ) (u : Fin 2 → ℝ) :
    bridgeCoord0 l u = bridgeWave l (u 0) * Real.sqrt (u 1 ^ 2 + 1 / 2) := rfl

lemma contDiff_bridgeCoord0 (l : ℕ) : ContDiff ℝ ∞ (bridgeCoord0 l) := by
  have h0 : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ u 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ u 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  exact ((contDiff_bridgeWave l).comp h0).mul
    (ContDiff.sqrt ((h1.pow 2).add contDiff_const) (fun u ↦ by positivity))

/-- Vertical coordinate `bridgeHeight l (u 0) (u 1)` of `bridgeEmbed l`. -/
noncomputable def bridgeCoord2 (l : ℕ) (u : Fin 2 → ℝ) : ℝ :=
  bridgeHeight l (u 0) (u 1)

lemma bridgeCoord2_def (l : ℕ) (u : Fin 2 → ℝ) :
    bridgeCoord2 l u = bridgeHeight l (u 0) (u 1) := rfl

lemma contDiff_bridgeCoord2 (l : ℕ) : ContDiff ℝ ∞ (bridgeCoord2 l) := by
  have h0 : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ u 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ u 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  exact (contDiff_bridgeHeight l).comp (h0.prodMk h1)

/-- The `l`-level stacked bridge embedding `f_l : (Fin 2 → ℝ) → (Fin 3 → ℝ)` (`l ≥ 2`) whose
image is `Σ^l ⊂ ℝ^3`. -/
noncomputable def bridgeEmbed (l : ℕ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i with
    | 0 => bridgeCoord0 l u
    | 1 => u 1
    | 2 => bridgeCoord2 l u

@[simp]
lemma bridgeEmbed_apply_zero (l : ℕ) (u : Fin 2 → ℝ) :
    bridgeEmbed l u 0 = bridgeWave l (u 0) * Real.sqrt (u 1 ^ 2 + 1 / 2) := rfl

@[simp]
lemma bridgeEmbed_apply_one (l : ℕ) (u : Fin 2 → ℝ) : bridgeEmbed l u 1 = u 1 := rfl

@[simp]
lemma bridgeEmbed_apply_two (l : ℕ) (u : Fin 2 → ℝ) :
    bridgeEmbed l u 2 = bridgeHeight l (u 0) (u 1) := rfl

lemma contDiff_bridgeEmbed (l : ℕ) : ContDiff ℝ ∞ (bridgeEmbed l) := by
  have h1 : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ u 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  refine contDiff_pi.mpr fun i ↦ ?_
  match i with
  | 0 => exact contDiff_bridgeCoord0 l
  | 1 => exact h1
  | 2 => exact contDiff_bridgeCoord2 l

/-- The `l` equilibrium points `u_j = (2j - 1, 0)` (`j : Fin l`) on the parameter plane `ℝ^2`
mapping under `bridgeEmbed l` to `(0, 0, l - 1 - j)`. -/
noncomputable def bridgeEquilibriumParam (j : ℕ) : Fin 2 → ℝ :=
  ![2 * (j : ℝ) - 1, 0]

lemma bridgeEquilibriumParam_def (j : ℕ) :
    bridgeEquilibriumParam j = ![2 * (j : ℝ) - 1, 0] := rfl

lemma bridgeEmbed_bridgeEquilibriumParam {l : ℕ} (hl : 2 ≤ l) {j : ℕ} (hj : j < l) :
    bridgeEmbed l (bridgeEquilibriumParam j) = ![0, 0, (l : ℝ) - 1 - (j : ℝ)] := by
  ext i
  fin_cases i
  · change bridgeCoord0 l (bridgeEquilibriumParam j) = ![0, 0, (l : ℝ) - 1 - (j : ℝ)] 0
    simp only [bridgeCoord0, bridgeEquilibriumParam, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hu1 : (-1 : ℝ) ≤ 2 * (j : ℝ) - 1 := by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hu2 : 2 * (j : ℝ) - 1 ≤ 2 * (l : ℝ) - 3 := by
      have : (j : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hj
      linarith
    rw [bridgeWave_eq_neg_cos hl hu1 hu2]
    have hcos : Real.cos ((Real.pi / 2) * (2 * (j : ℝ) - 1)) = 0 := by
      have harg : (Real.pi / 2) * (2 * (j : ℝ) - 1) = (j : ℝ) * Real.pi - Real.pi / 2 := by ring
      rw [harg, Real.cos_sub_pi_div_two, Real.sin_nat_mul_pi]
    simp [hcos]
  · simp [bridgeEmbed, bridgeEquilibriumParam]
  · change bridgeCoord2 l (bridgeEquilibriumParam j) = ![0, 0, (l : ℝ) - 1 - (j : ℝ)] 2
    simp only [bridgeCoord2, bridgeHeight, bridgeEquilibriumParam, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hsum : ∑ m ∈ Finset.range (l - 1), cellDrop m (2 * (j : ℝ) - 1) 0 = (j : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (l - 1)) (· < j)]
      have hlt_set : (Finset.range (l - 1)).filter (· < j) = Finset.range j := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hlt_set]
      have h1 : ∑ m ∈ Finset.range j, cellDrop m (2 * (j : ℝ) - 1) 0 = (j : ℝ) := by
        have hterm : ∀ m ∈ Finset.range j, cellDrop m (2 * (j : ℝ) - 1) 0 = 1 := by
          intro m hm
          have hmj : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Finset.mem_range.mp hm
          exact cellDrop_of_ge (by linarith)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have h2 : ∑ m ∈ (Finset.range (l - 1)).filter (fun m ↦ ¬ m < j),
          cellDrop m (2 * (j : ℝ) - 1) 0 = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hjm : (j : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.not_lt.mp (Finset.mem_filter.mp hm).2
        exact cellDrop_of_le (by linarith)
      rw [h1, h2, add_zero]
    rw [hsum]
    rfl

end StackedBridgeSurfaces

end Papers.arxiv_2306_15126
